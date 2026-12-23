"""Rebuild and audit the Lean project. Python 3.10+ with Lean 4.38.0-rc2 and Lake."""
from hashlib import sha256
from pathlib import Path
import json
import os
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
os.chdir(ROOT)
os.environ.setdefault("LEAN_NUM_THREADS", "3")
MODULES = ["Cube","Walsh","Edge","Arrays","Branch","Linear","Witness","Seed","Family","Small","Consequences","Variance","Faithful"]
THEOREMS = ["openProblem1","theorem1","theorem2","equal_small","threshold","variance","no18","no19","size18","size19","five14","five15"]
CHECKS = ["cube_complete","chi_parity","db_differential"]
ALLOWED = {"propext","Classical.choice","Quot.sound"}
EDITS = [
    ("table.set 4 71188", "table.set 4 70164", "one output bit in the length-18 code"),
    ("(witness 15) 10", "(witness 15) 11", "distance 11 for the length-19 code"),
    ("cols4) 8", "cols4) 9", "linear witness at 9 instead of 8"),
    ("≤ 160", "≤ 159", "edge multiplier cap lowered to 159"),
    ("209215870591827968", "209215870591827969", "one output bit of the family seed"),
    ("cols5) 9", "cols5) 10", "five-output linear witness raised to 10"),
]


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def run(args, stdin=None, failed=False):
    print("$", " ".join(args), flush=True)
    p = subprocess.run(args, input=stdin, text=True, encoding="utf-8",
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if not failed or p.returncode != 1:
        print(p.stdout, end="", flush=True)
        require(p.returncode == 0 and not failed, "Unexpected process result")
    return p.stdout


def digest(text):
    return sha256(text.replace("\r\n", "\n").encode()).hexdigest()


def frozen():
    for row in Path("audit/source.sha256").read_text().splitlines():
        expected, path = row.split("  ", 1)
        data = Path(path).read_text(encoding="utf-8")
        require(digest(data) == expected, "Unexpected modification to " + path)
        if path.endswith(".lean"):
            require(data.startswith("module\n"), "Missing module header in " + path)
        if path == "Challenge.lean":
            # Each compared theorem is stated once and left as a hole.
            names = json.loads(Path("comparator.json").read_text())["theorem_names"]
            stated = re.findall(r"(?m)^theorem (\w+)", data)
            require(sorted(names) == sorted("Branch." + n for n in stated), "Challenge and comparator.json disagree")
            require(data.count(":= sorry") == len(re.findall(r"\bsorry\b", data)) == len(stated), "Unexpected hole in Challenge")
        elif path.endswith(".lean"):
            require(not re.search(r"\b(sorry|admit|sorryAx|native_decide|ofReduceBool|axiom|unsafe|extern)\b",data), path)
        if path == "audit/Spec.lean":
            weak = data.replace("OptD 4 14 9", "OptD 4 14 8")
            require(digest(weak) != expected, "Weakened specification survived")
    print("Source hashes passed. A weakened statement failed the hash guard.")


def negative_tests():
    original = Path("audit/Control.lean").read_text(encoding="utf-8")
    args = ["lake", "env", "lean", "-DwarningAsError=true", "--stdin"]
    run(args, original)
    print("Control accepted", flush=True)
    locations = {}
    mutant = original
    for old, new, description in EDITS:
        require(mutant.count(old) == 1, "Mutation site ambiguous")
        locations[mutant[:mutant.index(old)].count("\n")+1] = description
        mutant = mutant.replace(old, new)
    output = run(args, mutant, failed=True)
    errors = re.findall(r"(?m)^.*?:(\d+):\d+: error[^\n]*", output)
    if sorted(map(int, errors)) != sorted(locations) or "unknownIdentifier" in output:
        raise SystemExit(output)
    for line, description in locations.items():
        print(f"Rejected at line {line}: {description}")


def main():
    frozen()
    version = run(["lean","--version"])
    require("version 4.38.0-rc2," in version, "Check the lean-toolchain pin")
    build = run(["lake","build"])
    for name in THEOREMS:
        target = f"'Branch.{name}' depends on axioms: [propext, Classical.choice, Quot.sound]"
        require(build.count(target) == 1, "Unexpected axiom list for " + name)
    for name in CHECKS:
        found = re.findall(rf"'Branch\.{name}' depends on axioms: \[([^\]]*)\]", build)
        require(len(found) == 1 and set(found[0].split(", ")) <= ALLOWED, "Unexpected axiom list for " + name)
    run(["lake","env","lean","-DwarningAsError=true","audit/Spec.lean"])
    # leanchecker in Lean 4.38 reads an export file.
    with tempfile.TemporaryDirectory() as scratch:
        export_path = str(Path(scratch) / "BranchSeparation.export")
        with open(export_path, "w", encoding="utf-8") as f:
            subprocess.run(["lake","env","leanexport","BranchSeparation","--"] + ["Branch."+t for t in THEOREMS + CHECKS],
                           stdout=f, check=True)
        replay = run(["lake","env","leanchecker","--from-export",export_path])
    require("accepts" in replay, "Kernel replay did not accept the export")
    run([sys.executable,"audit/check.py"])
    negative_tests()
    print("AUDIT PASSED")


if __name__ == "__main__":
    main()
