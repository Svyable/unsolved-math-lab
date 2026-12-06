"""Local-only triage. Does not fetch, submit, modify a status upstream, or run commands from dossiers."""
from hashlib import sha256
import argparse
import json
from pathlib import Path
import re
import sys

COMMON = ("material_delta", "nearest_prior_art", "statement_alignment", "independent_review")
LANES = {
    "formal-conjectures": ("immutable_certificate", "trust_audit", "catalogue_duplicate", "registry"),
    "formal-papers": ("paper_duplicate", "license", "dependency_audit"),
}
KINDS = {"new_result", "strict_strengthening", "material_correction",
         "first_formalization", "rediscovery", "conditional_note", "technical_scaffold"}
MATERIAL = {"new_result", "strict_strengthening", "material_correction", "first_formalization"}
SHA = re.compile(r"[0-9a-f]{64}")
REV = re.compile(r"[0-9a-f]{40}")
ID = re.compile(r"[a-z][a-z0-9-]*")


def nonempty(value):
    return isinstance(value, str) and bool(value.strip())


def inspect(case, root):
    ident, lane, kind = (case[k] for k in ("id", "lane", "kind"))
    if not ID.fullmatch(ident) or lane not in LANES or kind not in KINDS:
        raise ValueError("unknown candidate id, lane, or kind")
    if not all(nonempty(case.get(k)) for k in ("claim", "nearest_result", "delta", "next_test")):
        raise ValueError("claim, nearest_result, delta and next_test are required")
    source = case.get("baseline", {})
    name, rev = source.get("repo", ""), source.get("revision", "")
    if not re.fullmatch(r"https://github\.com/[\w.-]+/[\w.-]+", name) or not REV.fullmatch(rev):
        raise ValueError("baseline must pin a GitHub repository to a full commit")
    gates = case["evidence"]
    expected = set(COMMON + LANES[lane])
    if set(gates) != expected:
        raise ValueError(f"missing or unknown gates: {sorted(set(gates) ^ expected)}")
    blocks = []
    for key in COMMON + LANES[lane]:
        value = gates[key]
        if set(value) != {"state", "note"} or value["state"] not in {"pass", "hold", "fail"}:
            raise ValueError(f"bad evidence state: {key}")
        if not nonempty(value["note"]):
            raise ValueError(f"missing evidence note: {key}")
        if value["state"] != "pass":
            blocks.append({"gate": key, **value})
    if kind not in MATERIAL:
        blocks.append({"gate": "claim_kind", "state": "hold",
                       "note": "Do not promote this claim class as a material contribution."})
    artifacts = case["artifacts"]
    if not isinstance(artifacts, dict) or not artifacts:
        raise ValueError("no artifact byte pins")
    for relative, digest in artifacts.items():
        path = Path(relative)
        if path.is_absolute() or ".." in path.parts or not isinstance(digest, str) or not SHA.fullmatch(digest):
            raise ValueError(f"invalid artifact pin: {relative}")
        target = (root / path).resolve(strict=True)
        if not target.is_relative_to(root.resolve()) or not target.is_file():
            raise ValueError(f"artifact is not a file within the replay checkout: {relative}")
        if sha256(target.read_bytes()).hexdigest() != digest:
            raise ValueError(f"artifact hash mismatch: {relative}")
    return {"id": ident, "lane": lane, "kind": kind, "claim": case["claim"],
            "nearest_result": case["nearest_result"], "delta": case["delta"],
            "status": "hold" if blocks else "manual review required",
            "holds": blocks, "pinned_artifacts": len(artifacts), "next_test": case["next_test"]}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("dossier", type=Path)
    p.add_argument("--root", type=Path, required=True, help="directory holding pinned replay artifacts")
    args = p.parse_args()
    try:
        data = json.loads(args.dossier.read_text())
        if data.get("schema") != 1 or not isinstance(data.get("cases"), list) or not data["cases"]:
            raise ValueError("expected a nonempty schema-1 dossier")
        results = [inspect(case, args.root) for case in data["cases"]]
        if len({r["id"] for r in results}) != len(results):
            raise ValueError("duplicate candidate identifier")
    except (OSError, ValueError, KeyError, TypeError, AttributeError) as err:
        print(f"invalid dossier: {err}", file=sys.stderr)
        return 2
    print(json.dumps(results, indent=2))
    return 0  # A hold is a valid result, not a successful promotion.


if __name__ == "__main__":
    sys.exit(main())
