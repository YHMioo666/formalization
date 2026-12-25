import os
from pathlib import Path
import re
import subprocess
import sys

root = Path(__file__).resolve().parent
lean = os.environ.get("LEAN", "lean")
version = (root / "lean-toolchain").read_text().strip().split(":v")[-1]
actual = subprocess.check_output([lean, "--version"], cwd=root, text=True)
if f"version {version}," not in actual:
    sys.exit(f"Expected Lean {version}, got {actual.strip()}")
source = (root / "ABC.lean").read_text(encoding="utf8")
expected = re.findall(r"^#print axioms (\S+)$", source, re.M)
if expected != ["ABC." + n for n in re.findall(r"^theorem (\w+)", source, re.M)] or len(expected) != 6 or len(expected) != len(set(expected)) or len(expected) != len(re.findall(r"^theorem ", source, re.M)):
    sys.exit("Missing or duplicated axiom reports")
if re.search(r"\b(sorry|admit|axiom|unsafe|native_decide)\b", re.sub(r"/-.*?-/", "", source, flags=re.S)):
    sys.exit("Forbidden declaration or placeholder")
run = subprocess.run([lean, "-DwarningAsError=true", "ABC.lean"], cwd=root,
                     stdout=subprocess.PIPE, stderr=subprocess.STDOUT, encoding="utf8")
print(run.stdout)
if run.returncode:
    sys.exit(run.returncode)
for name in expected:
    label = re.escape("'" + name + "'")
    if re.search(label + " does not depend on any axioms", run.stdout):
        continue
    report = re.search(label + r" depends on axioms:\s*\[([^\]]*)\]", run.stdout)
    if not report or set(re.split(r",\s*", report[1])) - {"propext", "Quot.sound"}:
        sys.exit("Unexpected dependencies or missing report for " + name)
print(f"PASS: {len(expected)} theorems, Lean {version}")
