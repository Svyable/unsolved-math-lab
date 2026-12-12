"""Audit named kernel declarations and bind the Lean literals to the JSON certificate."""
from pathlib import Path
from hashlib import sha256
import json
import re
import sys

ROOT = Path(__file__).resolve().parent
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
EXPECTED = {
    "CharacterCertificate.lean": ("Erdos307.SupportParity.", """
        no_solution_of_certificate certificate_dimensions forced_product_checked
        certificate_mask_zero certificate_rhs_one certificate_unsat modPow_correct
    """.split()),
    "CofactorBridge.lean": ("Erdos307.CofactorBridge.", """
        prod_append numer_append prod_map_pow prod_insert numer_insert
        cofactor_add_four_mod cofactor_add_four_dvd cofactor_mod
        cofactor_power_mod cofactor_power_residue
    """.split()),
}

def require(ok, message):
    if not ok:
        raise RuntimeError(message)

def uncomment(text):
    # These modules have block and line comments but no nested block comments.
    return re.sub(r"/-[\s\S]*?-/|--[^\n]*", "", text)

def audit(source_name, log_path):
    source = ROOT / source_name
    text = uncomment(source.read_text())
    require(not re.search(r"\b(?:sorry|admit|native_decide)\b|^\s*(?:axiom|unsafe)\b",
                          text, re.M), source_name + ": proof escape hatch")
    prefix, names = EXPECTED[source_name]
    expected = {prefix + name for name in names}
    records = re.findall(
        r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",
        Path(log_path).read_text())
    require(len(records) == len(expected), f"{source_name}: wrong audit count")
    require({name for name, _ in records} == expected, source_name + ": wrong audit names")
    for name, axioms in records:
        actual = {item.strip() for item in axioms.split(",") if item.strip()}
        require(actual <= ALLOWED, f"{name}: unexpected axioms {actual - ALLOWED}")
    print(f"PASS: {source_name}: {len(names)} named declarations, standard axioms only")
    print(f"{source_name}_sha256=" + sha256(source.read_bytes()).hexdigest())

def bind_literals():
    text = uncomment((ROOT / "CharacterCertificate.lean").read_text())
    cert = json.loads((ROOT / "certificate.json").read_text())
    def block(name, lean_type):
        match = re.search(r"def " + name + r" : " + lean_type + r" := \[([\s\S]*?)\]", text)
        require(match is not None, name + ": missing literal")
        return match.group(1)
    for name, key in [("optionalPrimes", "optional"), ("forcedPrimes", "forced"),
                      ("certificatePrimes", "contradiction_rows")]:
        values = [int(x) for x in re.findall(r"\d+", block(name, "List Nat"))]
        require(values == cert[key], name + ": Lean/JSON mismatch")
    rows = re.findall(r"⟨(\d+), (true|false)⟩", block("certificateRows", "List Row"))
    require([m for m, _ in rows] == cert["matrix_masks"], "Lean/JSON masks differ")
    require([r == "true" for _, r in rows] == cert["matrix_rhs"], "Lean/JSON RHS differs")
    product_match = re.search(r"def forcedProduct : Nat :=\s*(\d+)", text)
    require(product_match is not None and product_match.group(1) == cert["forced_product"],
            "Lean/JSON forced product differs")
    print("PASS: Lean literal lists, matrix and forced product match the independent certificate")

if __name__ == "__main__":
    require(len(sys.argv) == 3, "usage: audit.py character.log cofactor.log")
    for source, log in zip(EXPECTED, sys.argv[1:]):
        audit(source, log)
    bind_literals()
