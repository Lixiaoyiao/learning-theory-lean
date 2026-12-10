"""Build the pinned Lean project and audit both theorem sets and the public endpoints."""

import argparse
import hashlib
from pathlib import Path
import os
import re
import subprocess
import sys


ROOT = Path(__file__).resolve().parent.parent
SCRIPTS = ROOT / "scripts"
FACADES = (
    "PublicInterface/DirectSumsMain.lean",
    "PublicInterface/LowRankCutsMain.lean",
)
FROZEN_PATHS = ("lean-toolchain", *FACADES)
LAKE = os.environ.get("LEANPAPERS_LAKE", "lake")
BUILD = ROOT / ".lake" / "verification"
LEAN_VERSION = "4.29.1"
MAIN_THEOREMS = 11_800
A4_THEOREMS = 5_821
A4_MODULES = 624
MAIN_MODULES = 759
STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
SKIP_DIRS = {".git", ".lake", "build", "work", "elan", ".venv", "__pycache__"}

# Match Lean identifiers and proof placeholders, not substrings of longer names.
PROHIBITED = re.compile(r"(?<![\w'])\b(?:sorry|admit|axiom|sorryAx)\b(?![\w'])")
# Quoted identifiers, nested comments, and strings are handled below. Character
# literals are matched before comment markers so that their values stay inert.
LEAN_TOKEN = re.compile(r"--|/-|\"|«|(?<![\w'])'(?:\\.|[^'\\\n])'|(?<!\w)r#+\"")
COMMENT_TOKEN = re.compile(r"/-|-/")
STRING_TOKEN = re.compile(r'\\.|"', re.DOTALL)
EXPORT = re.compile(r"^export ([A-Za-z0-9_.]+) \(([A-Za-z0-9_]+)\)$", re.MULTILINE)


def source_text(path):
    return path.read_text(encoding="utf-8-sig")


def verify_frozen_sources():
    entries = {}
    for line in source_text(SCRIPTS / "frozen.sha256").splitlines():
        digest, path = line.split("  ", 1)
        if path in entries or not re.fullmatch(r"[0-9a-f]{64}", digest):
            raise ValueError(f"Invalid frozen SHA-256 manifest entry for {path}")
        entries[path] = digest
    if set(entries) != set(FROZEN_PATHS):
        raise ValueError("Frozen SHA-256 manifest must name exactly the toolchain and the two facades")
    for name, digest in entries.items():
        if hashlib.sha256((ROOT / name).read_bytes()).hexdigest() != digest:
            raise ValueError(f"Frozen SHA-256 mismatch for {name}")


def lean_code_chunks(text):
    """Yield regions of Lean code outside comments, strings, and quoted names."""
    start = 0
    while (match := LEAN_TOKEN.search(text, start)) is not None:
        yield start, text[start:match.start()]
        token = match.group()
        start = match.end()
        if token == "--":
            end = text.find("\n", start)
            start = len(text) if end < 0 else end + 1
        elif token == "/-":
            depth = 1
            while depth:
                marker = COMMENT_TOKEN.search(text, start)
                if marker is None:
                    raise ValueError("Unterminated Lean block comment")
                depth += 1 if marker.group() == "/-" else -1
                start = marker.end()
        elif token == '"':
            for marker in STRING_TOKEN.finditer(text, start):
                if marker.group() == '"':
                    start = marker.end()
                    break
            else:
                raise ValueError("Unterminated Lean string")
        elif token.startswith("r#"):
            closer = '"' + token[1:-1]
            end = text.find(closer, start)
            if end < 0:
                raise ValueError("Unterminated raw Lean string")
            start = end + len(closer)
        elif token == "«":
            end = text.find("»", start)
            if end < 0:
                raise ValueError("Unterminated Lean quoted identifier")
            start = end + 1
    yield start, text[start:]


def check_source_tokens():
    checked = 0
    for directory, folders, files in os.walk(ROOT):
        folders[:] = sorted(set(folders) - SKIP_DIRS)
        for name in sorted(files):
            if not name.endswith(".lean"):
                continue
            path = Path(directory) / name
            source = source_text(path)
            for start, code in lean_code_chunks(source):
                match = PROHIBITED.search(code)
                if match:
                    line = 1 + source.count("\n", 0, start + match.start())
                    raise ValueError(f"{path.relative_to(ROOT)}:{line}: prohibited Lean token {match[0]}")
            checked += 1
    print(f"Lean source scan passed ({checked} files).", flush=True)


def audit_text(imports, module_prefix, expected_count, allowed_axioms, *, audit_a4=False):
    imports_text = "\n".join(f"import {name}" for name in imports)
    allowed = ", ".join(f'"{name}"' for name in sorted(allowed_axioms))
    if audit_a4:
        from_group = "auditModules.contains moduleName"
        a4_names = ",\n  ".join(f"`{name}" for name in imports if name.startswith("A4"))
        group = f"let auditModules : Array Name := #[{a4_names}]\n  "
        vendor_and_facades = (" || (`Flypitch4).isPrefixOf moduleName || "
                              "(`PublicInterface).isPrefixOf moduleName")
    else:
        from_group = f"(`{module_prefix}).isPrefixOf moduleName"
        group = ""
        vendor_and_facades = ""
    return f"""{imports_text}

open Lean Elab Command in
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let modules := env.header.moduleNames
  {group}let expectedAxioms : Array String := #[{allowed}]
  let moduleModes := modules.map fun moduleName =>
    let inAuditGroup := {from_group}
    (inAuditGroup, inAuditGroup{vendor_and_facades})
  let mut theoremNames : Array Name := #[]
  let mut declarationNames : Array Name := #[]
  for (name, info) in env.constants do
    if let some idx := env.getModuleIdxFor? name then
      if let some (inAuditGroup, checkDeclaration) := moduleModes[idx.toNat]? then
        if checkDeclaration then
          declarationNames := declarationNames.push name
          if let .axiomInfo _ := info then
            unless expectedAxioms.contains name.toString do
              throwError "Unexpected axiom declaration {{name}} in {{modules[idx.toNat]!}}"
        if inAuditGroup then
          if let .thmInfo _ := info then
            theoremNames := theoremNames.push name
  unless theoremNames.size == {expected_count} do
    throwError "Theorem count changed. Expected {expected_count}, found {{theoremNames.size}}"
  let (_, theoremState) := ((theoremNames.forM CollectAxioms.collect).run env).run {{}}
  let observedAxioms := theoremState.axioms.map Name.toString
  unless observedAxioms.all expectedAxioms.contains && expectedAxioms.all observedAxioms.contains do
    throwError "Unexpected theorem axiom dependency set: {{observedAxioms}}"
  let (_, declarationState) := ((declarationNames.forM CollectAxioms.collect).run env).run theoremState
  if declarationState.axioms.contains `sorryAx then
    throwError "A release declaration depends on sorryAx"
  logInfo m!"Theorem declarations checked: {{theoremNames.size}}"
  logInfo "sorryAx dependencies: 0"
  for ax in observedAxioms.qsort (· < ·) do
    logInfo m!"Axiom dependency: {{ax}}"
"""


def public_print_commands():
    checks = []
    for relative in FACADES:
        path = ROOT / relative
        names = EXPORT.findall(source_text(path))
        if not names:
            raise ValueError(f"No public theorem exports found in {relative}")
        for namespace, name in names:
            # Use the canonical constant, which is the same declaration as the export alias.
            checks.append(f"#print axioms {namespace}.{name}")
    return "\n".join(checks) + "\n"


def write_audit(name, source, log_name):
    path = BUILD / name
    path.write_text(source, encoding="utf-8", newline="\n")
    result = subprocess.run(
        [LAKE, "env", "lean", "-DwarningAsError=true", path.relative_to(ROOT).as_posix()],
        cwd=ROOT, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, encoding="utf-8",
    )
    (BUILD / log_name).write_text(result.stdout, encoding="utf-8", newline="\n")
    print(result.stdout, end="", flush=True)
    if result.returncode:
        raise subprocess.CalledProcessError(result.returncode, result.args)


def verify(*, offline):
    # Bound memory pressure on many-core hosts while allowing local overrides.
    os.environ.setdefault("LEAN_NUM_THREADS", str(min(6, os.cpu_count() or 1)))
    os.environ.setdefault("LEAN_ABORT_ON_PANIC", "1")
    verify_frozen_sources()
    check_source_tokens()
    subprocess.run([sys.executable, str(SCRIPTS / "prepare-certificates.py")], cwd=ROOT, check=True)
    main_count = 1 + sum(1 for _ in ROOT.joinpath("LeanPapers").rglob("*.lean"))
    modules = sorted(path.stem for path in ROOT.joinpath("verification").glob("A4*.lean"))
    if main_count != MAIN_MODULES or len(modules) != A4_MODULES:
        raise ValueError(f"Release source counts changed: {main_count} main modules, {len(modules)} A.4 modules")
    version = subprocess.check_output([LAKE, "--version"], cwd=ROOT, text=True).strip()
    if re.search(rf"\bLean version {re.escape(LEAN_VERSION)}\)", version) is None:
        raise ValueError(f"Expected Lean {LEAN_VERSION}; got {version}")
    print(version, flush=True)
    if not offline:
        subprocess.run([LAKE, "exe", "cache", "get"], cwd=ROOT, check=True)
    subprocess.run([LAKE, "build"], cwd=ROOT, check=True)

    BUILD.mkdir(parents=True, exist_ok=True)
    known_axioms = set(source_text(SCRIPTS / "main-axioms.txt").splitlines())
    if not STANDARD_AXIOMS.issubset(known_axioms) or len(known_axioms) != 28:
        raise ValueError("The main theorem axiom list must contain the 3 standard and 25 certificate entries")
    write_audit("AuditMain.lean", audit_text(["LeanPapers"], "LeanPapers", MAIN_THEOREMS, known_axioms),
                "AUDIT_MAIN.txt")
    imports = ["PublicInterface.DirectSumsMain", "PublicInterface.LowRankCutsMain", *modules]
    write_audit("AuditA4.lean", audit_text(imports, "", A4_THEOREMS, STANDARD_AXIOMS, audit_a4=True)
                + "\n" + public_print_commands(), "AUDIT_A4_AND_PUBLIC.txt")
    print(f"Verified {MAIN_THEOREMS + A4_THEOREMS:,} frozen theorem declarations with zero sorryAx dependencies.")
    print("Audit output is in .lake/verification/.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--offline", action="store_true",
                        help="skip Mathlib cache download; use already available dependencies")
    try:
        verify(offline=parser.parse_args().offline)
    except (OSError, ValueError, subprocess.CalledProcessError) as failure:
        print(f"Verification failed: {failure}", file=sys.stderr)
        sys.exit(1)
