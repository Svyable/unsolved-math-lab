"""Check every named arithmetic theorem and reject proof escapes in the shipped Lean sources."""
from pathlib import Path
import re
import sys

def require(ok, message):
    if not ok:
        raise RuntimeError(message)

prefix = "Erdos307.SupportParity."
names = """selectedProduct_power cofactor_implies_parity signResidue_mul
signResidue_injective optional_array_checked arithmetic_checked_implies_holds
checkedRows_member tagged_first_checked tagged_second_checked
arithmetic_rows_checked no_optional_cofactor_system prod_selectedList
prod_forcedPrimes forced_support_gate_checked certificate_prime_forced
no_support_multiple no_support_numerator no_support_divisibility""".split()
expected = {prefix + name for name in names}
expected.update(prefix + f"row{i:03d}_arithmetic" for i in range(322))
expected.update("Erdos307.CofactorBridge." + name for name in
                ["residue_of_add_four_mod", "forced_support_cofactor", "prod_eq_foldr"])
require(len(expected) == 343, "internal audit manifest count")

log_directory = Path(sys.argv[1])
text = "\n".join(p.read_text() for p in sorted(log_directory.glob("*.proof.log")))
records = re.findall(
    r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",
    text)
require(len(records) == len(expected), f"Expected 343 audits; found {len(records)}")
require({name for name, _ in records} == expected, "Missing, duplicate or unexpected theorem audit")
allowed = {"propext", "Classical.choice", "Quot.sound"}
for name, axiom_text in records:
    axioms = {item.strip() for item in axiom_text.split(",") if item.strip()}
    require(axioms <= allowed, f"{name}: unexpected axioms {axioms - allowed}")

source_directory = Path(__file__).resolve().parent
sources = sorted(source_directory.glob("*.lean"))
require(len(sources) >= 17, "Missing Lean source bundle")
for source in sources:
    code = re.sub(r"/-[\s\S]*?-/|--[^\n]*", "", source.read_text())
    require(not re.search(r"\b(?:sorry|admit|native_decide)\b|^\s*(?:axiom|unsafe)\b",
                          code, re.M),
            str(source) + ": proof escape hatch")
print("PASS: 343 named arithmetic declarations, standard axioms only")
print(f"PASS: {len(sources)} Lean source files contain no admissions or custom axioms")
