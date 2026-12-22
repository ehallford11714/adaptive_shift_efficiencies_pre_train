#!/usr/bin/env python3
"""Re-elaborate each file and inspect the axioms of every named theorem.

Run inside the Mathlib environment with lake env python3 check.py.
Python uses only its standard library. The original sources are never modified.
"""
import re, subprocess, tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent
SOURCES = ("extras/Groups.lean", "extras/Retention.lean", "AdaptiveDimensionShifting.lean")
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}

def run(args):
    p = subprocess.run(args, cwd=ROOT, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                       text=True, encoding="utf-8")
    if p.returncode:
        print(p.stdout)
        raise SystemExit(p.returncode)
    return p.stdout

def audit(path):
    source = (ROOT/path).read_text(encoding="utf-8")
    if re.search(r"\b(sorry|admit|axiom|native_decide)\b", source):
        raise SystemExit(f"Review forbidden proof shortcut in {path}")
    ns, names = [], []
    for line in source.splitlines():
        if line.startswith("namespace "):
            ns.append(line.split()[1])
        elif line.startswith("end ") and ns and ns[-1]==line.split()[1]:
            ns.pop()
        elif re.match(r"^(?:private )?theorem ", line):
            name = line.split("theorem ", 1)[1].split()[0]
            names.append(".".join(ns+[name]))
    if ns or not names or len(names) != len(set(names)):
        raise SystemExit(f"Unable to enumerate statements in {path}")
    with tempfile.TemporaryDirectory(dir=ROOT) as work:
        test = Path(work) / "Audit.lean"
        test.write_text(source+"\n"+"".join(
            f"#print axioms {name}\n" for name in names), encoding="utf-8")
        log = run(["lean", "-DwarningAsError=true", str(test.relative_to(ROOT))])
    print(log.replace(Path(work).name + ".Audit.", "Check.Audit."), end="")
    deps = re.findall(r"depends on axioms:\s*\[([^\]]*)\]", log)
    if len(deps) + log.count("does not depend on any axioms") != len(names):
        raise SystemExit(f"Unexpected axiom report format for {path}")
    used = {a.strip() for row in deps for a in row.split(",")}
    if not used.issubset(ALLOWED):
        raise SystemExit("Unexpected dependencies: "+str(used - ALLOWED))
    print(f"PASS  {path}  {len(names)} theorem declarations", flush=True)
    return len(names)

if __name__ == "__main__":
    version=run(["lean","--version"]).strip()
    print(version,flush=True)
    if "version 4.24.0," not in version:
        raise SystemExit("Use the Lean release in lean-toolchain.")
    count=sum(audit(p) for p in SOURCES)
    print(f"PASS  {count} declarations in {len(SOURCES)} sources. Standard Lean axioms only.")
