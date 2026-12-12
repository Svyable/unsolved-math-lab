"""Require the exact named axiom reports; absent and untrusted reports fail."""
from pathlib import Path
import re
EXPECTED = {
    "Critical": ["bitCode_injective_mod"],
    "Window": ["coverExponent_covers", "smooth_window_iff", "windowWeight_injective",
      "windowWeight_mono", "active_column_iff", "windowSum_upper",
      "windowSum_double_gap", "windowWeight_step", "windowSum_step_bound",
      "window_example", "even_multiplier_collision",
      "actualWindowSum_double_gap", "actualWindowSum_step_dyadic"],
    "Concentration": ["subsetSums_length", "centered_second_moment", "mass_filter_bound", "subset_sum_three_quarters"],
    "Packing": ["greedy_nonempty", "greedy_mem_lower", "greedy_pairwise",
      "greedy_sublist", "greedy_span_aux", "greedy_span_le",
      "greedy_count_budget", "packing_fixture", "jump_bound_falsifier",
      "separation_falsifier"],
}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
total=0
for mod, names in EXPECTED.items():
    text=Path(mod+".log").read_text()
    prefix="Erdos845Critical."+("Packing." if mod=="Packing" else "")
    found={}
    for full, ax in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", text):
        found[full]=set(x.strip() for x in ax.split(",") if x.strip())
    for full in re.findall(r"'([^']+)' does not depend on any axioms", text):
        found[full]=set()
    expected={prefix+n for n in names}
    if set(found) != expected:
        raise SystemExit(f"{mod}: missing or unexpected reports: {set(found)^expected}")
    for full, axioms in found.items():
        if not axioms <= ALLOWED:
            raise SystemExit(f"{full}: disallowed axioms {axioms-ALLOWED}")
    total+=len(found)
print(f"PASS: {total} named declarations; only standard axioms")
