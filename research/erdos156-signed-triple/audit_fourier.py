import re,sys
from pathlib import Path
names=["cExpect_mass","two_harmonic_constraint","two_harmonic_scalar_gap","phase_norm","phase_add","phase_neg","phase_double","complex_tv_bound","pushWeight_cExpect","signed_character_factor","signed_character_norm","gridBase_norm","grid_phase_pow","grid_character_geometric","gridBase_pow","grid_first_harmonic","grid_second_harmonic","signed_grid_tv_fourier","maximalStrongSidon_fourier_gap"]
expected=set(names)
s=Path(sys.argv[1]).read_text()
rows=re.findall(r"'Erdos156MomentDeficit\.(\w+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",s)
if len(rows)!=len(expected) or {k for k,_ in rows}!=expected:
    raise SystemExit("missing or duplicate theorem audit")
for k,axes in rows:
    if not set(filter(None,axes.split(", "))) <= {"propext","Classical.choice","Quot.sound"}:
        raise SystemExit(f"forbidden axiom in {k}: {axes}")
print(f"PASS {len(rows)} new named transitive audits")
