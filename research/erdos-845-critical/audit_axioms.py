"""Require the complete named axiom inventory for this exact replay."""
from pathlib import Path
import re

EXPECTED = {
    "Window": ["coverExponent_covers", "smooth_window_iff", "windowWeight_injective",
        "windowWeight_mono", "active_column_iff", "windowSum_upper",
        "windowSum_double_gap", "windowWeight_step", "windowSum_step_bound",
        "window_example", "even_multiplier_collision",
        "actualWindowSum_double_gap", "actualWindowSum_step_dyadic"],
    "Concentration": ["mass_filter_bound", "subset_sum_three_quarters",
        "subsetSums_length", "centered_second_moment", "positive_concentrated_half",
        "energy_le_uniform", "positiveGood_band"],
    "Packing": ["greedy_nonempty", "greedy_mem_lower", "greedy_pairwise",
        "greedy_sublist", "greedy_span_aux", "greedy_span_le",
        "greedy_count_budget", "packing_fixture", "jump_bound_falsifier",
        "separation_falsifier"],
    "Bands": ["separated_bands_lt", "flatMap_nodup", "flatMap_count",
        "mem_flatMap_iff", "flatMap_preserves", "positive_fixture",
        "touching_bands_falsifier", "within_band_falsifier"],
    "CenterSequence": ["selectedCenters_spec", "actual_center_packing", "center_fixture"],
    "Budget": ["final_budget", "packing_unit_le", "strict_band_separation",
        "band_supply_falsifier", "zero_q_boundary"],
    "Critical": ["bitCode_injective_mod"],
    "WindowInjection": ["bitCode_eq_actualChoiceSum", "actualChoiceSum_injective_mod",
        "actualChoiceSum_injective", "actualChoiceSum_bounds", "actual_choice_fixture",
        "closed_window_collision", "even_code_collision"],
    "ChoiceEnumeration": ["allChoices_length", "allChoices_member_length",
        "allChoices_nodup", "subsetSums_eq_map_chooseSum",
        "subsetSums_nodup_of_choice_injective", "mem_subsetSums"],
    "WindowFamily": ["actualWeights_nodup", "total_full_actualWeights",
        "full_actualWeights_bounds", "full_actualWeights_dyadic_bound",
        "chooseSum_actualWeights", "subsetSums_actualWeights_nodup",
        "subsetSum_shortRepresentation", "subsetSums_le_total",
        "subsetSum_actualWindow_upper", "columnCount_ge_two", "actualWeights_fixture"],
    "WindowBand": ["criticalValues_nodup", "criticalValues_mem", "criticalValues_energy",
        "criticalValues_count", "criticalValues_fixture"],
    "FiniteCount": ["critical_density_finite"],
    "ActualSortedTail": ["total_perm", "subsetSums_of_sublist", "subsetSums_perm_mem", "choice_mem", "actual_sorted_tail_crossing"],
    "AdjacentSwap": ["packed_canonical", "packed_unique", "advance_or_packed", "advance_length", "advance_selected", "advance_value", "cross_fuel", "fixed_cardinality_crossing", "chooseSum_multiple", "fixed_cardinality_residue_crossing", "swap_fixture", "unbounded_gap_falsifier"],
    "LocalResidues": ["bitCode_surjective", "actual_prefix_residue", "choice_append", "fill_interval", "center_crossing", "local_scale", "residue_at_scale", "global_column_comparison", "critical_local_residue_coverage"],
}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
NESTED = {"Packing", "Bands", "CenterSequence", "Budget"}

def main():
    total = 0
    for mod, names in EXPECTED.items():
        text = Path(mod + ".log").read_text()
        prefix = "Erdos845Critical." + ("SortedTail." if mod == "ActualSortedTail" else "Swap." if mod == "AdjacentSwap" else ("Local." if mod == "LocalResidues" else (mod + "." if mod in NESTED else "")))
        found = {}
        for full, ax in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", text):
            if full in found:
                raise SystemExit(f"{mod}: duplicate axiom report for {full}")
            found[full] = set(x.strip() for x in ax.split(",") if x.strip())
        for full in re.findall(r"'([^']+)' does not depend on any axioms", text):
            if full in found:
                raise SystemExit(f"{mod}: duplicate axiom report for {full}")
            found[full] = set()
        expected = {prefix + n for n in names}
        if set(found) != expected:
            raise SystemExit(f"{mod}: missing or unexpected reports: {set(found) ^ expected}")
        for full, axioms in found.items():
            if not axioms <= ALLOWED:
                raise SystemExit(f"{full}: disallowed axioms {axioms - ALLOWED}")
        total += len(found)
        print(f"PASS: {mod}: {len(found)} exact named axiom reports")
    print(f"PASS: {total} named declarations; only standard axioms")

if __name__ == "__main__":
    main()
