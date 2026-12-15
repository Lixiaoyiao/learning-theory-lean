"""Clean verification using an existing binary Lean + mathlib cache (Python 3.10+).
For normal Lake use the instructions in README.md. This script never downloads
a dependency or edits the source/cache. It creates one fresh build directory.
"""
from __future__ import annotations
import argparse
import concurrent.futures as cf
import hashlib
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parent
SNAPSHOT = Path("2026-12-07/cha/work")
VERSION = "4.29.1"

def default_snapshot():
    for p in ROOT.parents:
        path = p / SNAPSHOT
        if (path / f"lean-{VERSION}-windows/bin/lean.exe").is_file():
            return path
    return None

def sources():
    all_files = [ROOT / "DT.lean"] + sorted((ROOT / "DT").rglob("*.lean"))
    paths = {".".join(p.relative_to(ROOT).with_suffix("").parts): p for p in all_files}
    deps = {}
    for n, path in paths.items():
        s = path.read_text(encoding="utf8")
        deps[n] = set(re.findall(r"^import (DT(?:\.\w+)*)\s*$",s,re.M))
        missing = deps[n] - paths.keys()
        if missing:
            raise RuntimeError(f"Missing imports in {n}: {missing}")
        blocked = re.search(r"\b(sorry|admit|axiom|sorryAx|native_decide|unsafe|implemented_by|extern)\b",s)
        if blocked:
            raise RuntimeError(f"Review {blocked[0]} in {path}")
    seen = set()
    def visit(n):
        if n not in seen:
            seen.add(n)
            for dep in deps[n]:
                visit(dep)
    visit("DT")
    if set(paths) != seen:
        raise RuntimeError(f"Unreachable files: {set(paths)-seen}")
    return paths, deps

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--snapshot",type=Path,default=default_snapshot())
    parser.add_argument("--build-root",type=Path,default=ROOT / ".lake" / "verification")
    parser.add_argument("--jobs",type=int,default=1)
    args = parser.parse_args()
    if not args.snapshot or args.jobs < 1:
        parser.error("Specify --snapshot with an existing Lean/mathlib bundle, and --jobs >= 1")
    cache = args.snapshot.resolve()
    lean = cache / f"lean-{VERSION}-windows/bin/lean.exe"
    mathlib = cache / f"mathlib4-{VERSION}"
    deps = [p / ".lake/build/lib/lean" for p in sorted((cache/"snapshot-packages").iterdir())
            if (p/".lake/build/lib/lean").is_dir()]
    if (mathlib/"lean-toolchain").read_text().strip() != (ROOT/"lean-toolchain").read_text().strip():
        raise RuntimeError("Wrong mathlib toolchain")
    if not (mathlib/".lake/build/lib/lean/Mathlib.olean").is_file():
        raise RuntimeError("Precompiled mathlib required")
    paths, edges = sources()
    build_root = args.build_root.resolve()
    build_root.mkdir(parents=True,exist_ok=True)
    target = Path(tempfile.mkdtemp(prefix="clean-",dir=build_root))
    print(target,flush=True)
    (target/"DT").mkdir()
    env = dict(os.environ)
    env["LEAN_PATH"] = os.pathsep.join(map(str,[target,mathlib/".lake/build/lib/lean",*deps]))
    log = target / "build.txt"
    def record(line):
        print(line,flush=True)
        with log.open("a",encoding="utf8") as out:
            print(line,file=out)
    def run(*args, report=None):
        proc = subprocess.run([str(lean),*map(str,args)],cwd=ROOT,env=env,
            stdout=subprocess.PIPE,stderr=subprocess.STDOUT,encoding="utf8",errors="replace")
        if report is not None:
            (target/report).write_text(proc.stdout,encoding="utf8")
        if proc.returncode:
            raise RuntimeError(f"Lean exited with {proc.returncode} on {args}\n{proc.stdout}")
        return proc.stdout
    version = run("--version").strip()
    if ("version "+VERSION+",") not in version:
        raise RuntimeError(version)
    record(version)
    flags = ["-j2","-DautoImplicit=false","-DmaxHeartbeats=900000","-DwarningAsError=true"]
    record(" ".join(flags))
    record(f"{len(paths)} modules. Empty output directory. External dependencies only.")
    start = time.monotonic()
    def compile_module(name):
        t = time.monotonic()
        src = paths[name].relative_to(ROOT)
        dest = target / src.with_suffix(".olean")
        result = run(*flags,"-o",dest,src)
        if not dest.is_file():
            raise RuntimeError(f"No output: {name}")
        return time.monotonic()-t,result
    done, running = set(), {}
    with cf.ThreadPoolExecutor(max_workers=args.jobs) as thread:
        while len(done) < len(paths):
            for n in paths:
                if len(running) >= args.jobs:
                    break
                if n not in done and n not in running.values() and edges[n] <= done:
                    running[thread.submit(compile_module,n)] = n
            if not running:
                raise RuntimeError("Cycle in dependency graph")
            finished,_ = cf.wait(running, return_when=cf.FIRST_COMPLETED)
            for fut in finished:
                n = running.pop(fut)
                elapsed,msg = fut.result()
                done.add(n)
                record(f"[{len(done):02}/{len(paths)}] {n} OK ({elapsed:.1f}s)")
                if msg.strip():
                    record(msg.strip())
    audit = run(*flags,"Audit.lean",report="axioms.txt")
    if f"Axiom audit passed for {len(paths)} modules" not in audit:
        raise RuntimeError("Audit did not cover all modules")
    record(audit[audit.index("Axiom audit passed"):].strip())
    replay = run(*flags,"--run","Replay.lean",report="replay.txt")
    if "Kernel replay passed" not in replay:
        raise RuntimeError("Missing replay result")
    record(replay.strip())
    files = list(paths.values())+[ROOT/s for s in
        ("Audit.lean","Replay.lean","lakefile.toml","lean-toolchain","verify.py")]
    (target/"sources.sha256").write_text("".join(
        f"{hashlib.sha256(p.read_bytes()).hexdigest()}  {p.relative_to(ROOT).as_posix()}\n"
        for p in sorted(files)),encoding="utf8")
    record(f"PASS. {len(paths)} modules, axiom audit, kernel replay. {time.monotonic()-start:.1f}s.")

if __name__ == "__main__":
    main()
