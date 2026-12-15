"""Emit a standalone .lean file from exactly the modules imported by DT.
The generated file requires only the pinned mathlib distribution."""
from pathlib import Path
from verify import ROOT, sources
import argparse

def build():
    paths, deps = sources()
    imports = []
    chunks = []
    done = set()
    def emit(n):
        if n in done:
            return
        done.add(n)
        text = paths[n].read_text(encoding='utf8').splitlines()
        for line in text:
            if not line.startswith("import "):
                continue
            dep = line[7:].strip()
            if dep in deps[n]:
                emit(dep)
            elif dep not in imports:
                imports.append(dep)
        body = "\n".join(l for l in text if not l.startswith("import ")).strip()
        if body and n != "DT":
            chunks.append(f"-- ===== {n} =====\n{body}\n")
    emit("DT")
    if done != set(paths):
        raise ValueError("Some local modules were not inlined")
    head = "\n".join("import "+i for i in imports)
    setup = """/-!
# The cost of returning a decision tree under the uniform distribution

Single-file edition. Lean v4.29.1, mathlib v4.29.1. The finite reduction is
DT.theorem7. DT.theorem7_search packages the finite search guarantee.
DT.Instance and DT.Star are separate test cases.
-/

set_option autoImplicit false
set_option maxHeartbeats 900000
"""
    audit = "\n".join(l for l in (ROOT/"Audit.lean").read_text(encoding="utf8").splitlines()
                      if l.startswith("#print axioms "))
    return head+"\n\n"+setup+"\n"+"\n".join(chunks)+"\n"+audit+"\n"

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("dest",type=Path,nargs="?",default=ROOT/"DecisionTrees.lean")
    args = parser.parse_args()
    args.dest.write_text(build(),encoding="utf8",newline="\n")
    print(args.dest)
