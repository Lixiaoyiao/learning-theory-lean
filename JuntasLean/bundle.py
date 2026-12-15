"""Build a fresh copy for the same grouped check as in VERIFICATION.md.
Run 'lake env python bundle.py --out path' in this source directory.
The target must not exist. Never overwrites a source file.
"""
from pathlib import Path
from graphlib import TopologicalSorter
import argparse
import json
import re
import shutil
import subprocess
import sys

root = Path(__file__).resolve().parent
sources = {f.stem: f.read_text(encoding="utf-8") for f in sorted((root / "Juntas").glob("*.lean"))}
imports = {m: re.findall(r"^import\s+(\S+)", s, re.M) for m, s in sources.items()}
graph = {m: [x[7:] for x in deps if x.startswith("Juntas.")] for m, deps in imports.items()}
order = list(TopologicalSorter(graph).static_order())
data = json.loads((root / "grouping.json").read_text(encoding="utf-8"))
grouped = set(data["group"])
ordinary = set(sources) - grouped
assert all(set(graph[m]) <= ordinary for m in ordinary)
assert grouped <= set(sources)
assert len(data["group"]) == len(grouped)
ready = set(ordinary)
for name in data["group"]:
    assert set(graph[name]) <= ready
    ready.add(name)
order = data["group"]
output_name = data["name"]
extra = (["Juntas." + i for i in sorted(ordinary)] if ordinary else
         sorted({d for deps in imports.values() for d in deps if not d.startswith("Juntas.")}))
chunks = ["\n".join("import " + x for x in extra) + "\n\n"]
for m in order:
    if m not in grouped:
        continue
    text = sources[m]
    anon = len(re.findall(r"^(?:noncomputable )?section\s*$",text,re.M)) - len(re.findall(r"^end\s*$",text,re.M))
    assert anon >= 0
    text = re.sub(r"^import [^\n]*","",text,flags=re.M)
    if re.search(r"\bπ\b\s*[:=]|⟨[^\n⟩]*\bπ\b|\(π\s+:|\.π\b",text):
        text = re.sub(r"\bπ\b","«π»",text)
    chunks.append("-- Juntas." + m + "\nsection File" + m + "\n")
    chunks.append(text.rstrip() + "\n" + "end\n" * anon + "end File" + m + "\n\n")
cli = argparse.ArgumentParser(description=__doc__)
cli.add_argument("--out", required=True, type=Path)
cli.add_argument("--jobs", type=int, default=2)
cli.add_argument("--threads", type=int, default=3)
cli.add_argument("--generate-only", action="store_true")
opt = cli.parse_args()
out = opt.out.resolve()
out.mkdir(parents=True, exist_ok=False)
lib = out / "Juntas"
lib.mkdir()
for m in sorted(ordinary):
    shutil.copyfile(root / "Juntas" / (m + ".lean"), lib / (m + ".lean"))
(lib / (output_name + ".lean")).write_text("".join(chunks), encoding="utf-8")
(out / "Juntas.lean").write_text("".join("import Juntas." + n + "\n" for n in sorted(ordinary | {output_name})), encoding="utf-8")
for filename in ("Audit.lean", "Replay.lean", "verify.py", "lean-toolchain", "lakefile.toml"):
    shutil.copyfile(root / filename, out / filename)
print(f"Grouped {len(grouped)} files, kept {len(ordinary)} ordinary imports in {out}", flush=True)
if not opt.generate_only:
    raise SystemExit(subprocess.call([sys.executable, "-B", str(out / "verify.py"),
        "--jobs", str(opt.jobs), "--threads", str(opt.threads), "--out", str(out / "checks")]))
