#!/usr/bin/env python3
"""Clean dependency-ordered check. Run under 'lake env' after fetching mathlib.
No files outside the newly created run directory are written by this script.
"""
from __future__ import annotations
import argparse
import concurrent.futures as futures
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parent
SOURCE = ROOT / "Juntas"
FLAGS = ["-DautoImplicit=false", "-DwarningAsError=true", "-DmaxHeartbeats=800000"]
IMPORT = re.compile(r"^import\s+(Juntas(?:\.\w+)*)\s*$", re.MULTILINE)


def sha(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def inventory():
    files = {"Juntas." + p.stem: p for p in sorted(SOURCE.glob("*.lean"))}
    umbrella = ROOT / "Juntas.lean"
    names = IMPORT.findall(umbrella.read_text(encoding="utf-8"))
    if set(names) != set(files) or len(names) != len(files):
        raise SystemExit("Juntas.lean must list each library module exactly once")
    files.update({"Juntas": umbrella, "Audit": ROOT / "Audit.lean"})
    graph = {m: set(IMPORT.findall(p.read_text(encoding="utf-8"))) for m, p in files.items()}
    for m, deps in graph.items():
        if deps.difference(files):
            raise ValueError(f"Missing dependencies of {m}: {deps.difference(files)}")
    return files, graph


def read_env(lib: Path):
    env = os.environ.copy()
    external = []
    for item in env.get("LEAN_PATH", "").split(os.pathsep):
        if not item:
            continue
        p = Path(item).resolve()
        # Ignore the project's previous library, including any Lake build.
        if ((p / "Juntas.olean").exists() or (p / "Juntas").exists()
                or p == ROOT or p == (ROOT / ".lake" / "build" / "lib" / "lean")):
            continue
        if p.is_dir():
            external.append(p)
    if not any((p / "Mathlib").is_dir() for p in external):
        raise SystemExit("Mathlib missing from LEAN_PATH. Use lake env python verify.py")
    env["LEAN_PATH"] = os.pathsep.join(str(p) for p in [lib, *external])
    return env


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--jobs", type=int, default=2, help="concurrent Lean processes")
    cli.add_argument("--threads", type=int, default=2, help="Lean threads per process")
    cli.add_argument("--out", type=Path, help="new directory; defaults to a temporary one")
    cli.add_argument("--lean", default="lean", help="Lean executable")
    opt = cli.parse_args()
    if opt.jobs < 1 or opt.threads < 1:
        cli.error("thread and worker counts must be positive")
    files, graph = inventory()
    out = opt.out.resolve() if opt.out else Path(tempfile.mkdtemp(prefix="juntas-verify-"))
    if opt.out:
        out.mkdir(parents=True, exist_ok=False)
    lib = out / "lib"
    (lib / "Juntas").mkdir(parents=True)
    logs = out / "logs"
    logs.mkdir()
    env = read_env(lib)
    started = time.monotonic()
    version = subprocess.check_output([opt.lean, "--version"], text=True, cwd=ROOT, env=env).strip()
    expected = (ROOT / "lean-toolchain").read_text().strip().split(":v")[-1]
    if "version " + expected + "," not in version and "version " + expected + ")" not in version:
        raise SystemExit(f"Expected Lean {expected}, got {version}")
    files["Replay"] = ROOT / "Replay.lean"
    digests = {k: sha(v) for k, v in files.items()}
    done: set[str] = set()
    checks = []
    print(f"{version}\n{len(graph)-2} library modules\nOutput: {out}", flush=True)

    def check(m):
        t0 = time.monotonic()
        src = files[m].relative_to(ROOT)
        args = [opt.lean, "-j" + str(opt.threads), *FLAGS]
        if m == "Replay":
            args += ["--run"]
        elif m != "Audit":
            args += ["-o", str(lib / src.with_suffix(".olean"))]
        proc = subprocess.run([*args, str(src)], cwd=ROOT, env=env,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        (logs / (m + ".log")).write_bytes(proc.stdout)
        report = proc.stdout.decode("utf-8", "replace").strip().replace("\r", "")
        if proc.returncode or sha(files[m]) != digests[m]:
            raise RuntimeError(f"{m} failed, stopped with code {proc.returncode}\n{report}")
        if m == "Audit" and "Checked " + str(len(graph)-2) + " modules," not in report:
            raise RuntimeError("Incomplete axiom report\n" + report)
        if m == "Replay" and "Kernel replay passed." not in report:
            raise RuntimeError("Incomplete kernel replay\n" + report)
        return {"module": m, "source": src.as_posix(), "sha256": digests[m],
                "seconds": round(time.monotonic() - t0, 2), "exit": 0, "output": report}

    def completed(row):
        name = row["module"]
        done.add(name)
        checks.append(row)
        if row["output"]:
            print(row["output"], flush=True)
        print(f"[{len(done)}/{len(files)}] PASS {name} ({row['seconds']}s)", flush=True)
        with (out / "steps.jsonl").open("a", encoding="utf-8") as f:
            print(json.dumps(row, ensure_ascii=False), file=f)

    pending = set(graph)
    # Prioritize shared dependencies to keep the ready queue populated.
    fanout = {m: sum(m in ds for ds in graph.values()) for m in graph}
    running = {}
    with futures.ThreadPoolExecutor(max_workers=opt.jobs) as pool:
        while pending or running:
            ready = sorted((m for m in pending if graph[m] <= done),
                           key=lambda m: (-fanout[m], m))
            for m in ready[:opt.jobs-len(running)]:
                pending.remove(m)
                running[pool.submit(check, m)] = m
            if not running:
                raise RuntimeError("Cyclic dependencies: " + str(sorted(pending)))
            finished, _ = futures.wait(running, return_when=futures.FIRST_COMPLETED)
            for task in finished:
                running.pop(task)
                completed(task.result())
    completed(check("Replay"))
    if digests != {k: sha(v) for k, v in files.items()} or files.keys() - {"Replay"} != inventory()[0].keys():
        raise RuntimeError("Sources changed during verification")
    record = {"lean": version, "flags": FLAGS, "jobs": opt.jobs, "threads": opt.threads,
              "seconds": round(time.monotonic() - started, 2),
              "modules": len(graph)-2, "checks": checks}
    (out / "verification.json").write_text(json.dumps(record, indent=2,
        ensure_ascii=False) + "\n", encoding="utf-8")
    print(f"All checks passed in {record['seconds']} seconds.", flush=True)


if __name__ == "__main__":
    main()
