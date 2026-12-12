"""Compile the exact ten-point proof in a fresh directory and audit its axioms."""
from argparse import ArgumentParser
from hashlib import sha1
from pathlib import Path
import os
import re
import shutil
import subprocess
from tempfile import TemporaryDirectory

MATHLIB_REV = "0df444a360eaa60ab8c11dca51a86af692955474"
PINS = {
    "Erdos650Nine.lean": "a1901f053fc1687fc925f1be24a214cda80b8213",
    "TenCore.lean": "04d3e0ab55d0a7b86d0d12927acaf94419cffcaf",
}
NAMES = {
    "Erdos650.fScale_three_nine",
    "Erdos650Ten.unique_deficiency",
    "Erdos650Ten.saturated_impossible",
    "Erdos650Ten.closure_falsifier",
    "Erdos650Ten.pooled_count_falsifier",
    "Erdos650Ten.capacity_boundary",
    "Erdos650.Ten.integer_matching",
    "Erdos650.Ten.hasMatching_three_of_card_le_ten",
    "Erdos650.Ten.fScale_three_eq_self_of_le_ten",
    "Erdos650.Ten.fScale_three_ten",
}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def main():
    p = ArgumentParser()
    p.add_argument("--mathlib", type=Path, required=True)
    p.add_argument("--lean", default="lean")
    args = p.parse_args()
    mathlib = args.mathlib.resolve()
    base = Path(__file__).resolve().parent
    require(subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=mathlib,
                                    text=True).strip() == MATHLIB_REV,
            "Mathlib revision mismatch")
    subprocess.run(["git", "diff", "--exit-code", "HEAD", "--", "Mathlib"],
                   cwd=mathlib, check=True)
    version = subprocess.check_output([args.lean, "--version"], text=True)
    print(version, end="", flush=True)
    require("version 4.33.1," in version, "Expected Lean 4.33.1")
    sources = [base.parent / "erdos-650-123-1005" / "Erdos650Nine.lean",
               base / "TenCore.lean", base / "TenHall.lean"]
    with TemporaryDirectory(prefix="erdos650-ten-") as scratch:
        scratch = Path(scratch)
        env = os.environ.copy()
        env["LEAN_PATH"] = ":".join(map(str, [scratch,
            mathlib / ".lake/build/lib/lean", *sorted(
                (mathlib / ".lake/packages").glob("*/.lake/build/lib/lean"))]))
        output = ""
        for source in sources:
            data = source.read_bytes()
            require(not re.search(rb"\b(sorry|admit|native_decide)\b", data),
                    "Proof escape in " + source.name)
            if source.name in PINS:
                blob = sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
                require(blob == PINS[source.name], "Donor changed: " + source.name)
            shutil.copyfile(source, scratch / source.name)
            r = subprocess.run([args.lean, "-DwarningAsError=true", "-o",
                source.stem + ".olean", source.name], cwd=scratch, env=env,
                text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            print(r.stdout, end="", flush=True)
            require(r.returncode == 0, "Lean failed: " + source.name)
            output += r.stdout
        rows = re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|"
                          r"does not depend on any axioms)$", output, re.M)
        require(len(rows) == len(NAMES) and {name for name, _ in rows} == NAMES,
                "Missing, unexpected, or duplicate named axiom report")
        for name, axioms in rows:
            require({a.strip() for a in axioms.split(",") if a.strip()} <= ALLOWED,
                    "Nonstandard axiom in " + name)
    print("PASS: ten named declarations, standard axioms only, fresh proof directory")


if __name__ == "__main__":
    main()
