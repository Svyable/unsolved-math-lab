import re,sys
from pathlib import Path
names=set("prefix_size base_checked loss_checked rounded_antitone slot_loss loss_budget two_exceptions_of_budget mass_margin_checked expansion tail_iff_factor first_factor_pos factor_search_bound".split())
def require(ok,msg):
    if not ok: raise RuntimeError(msg)
records=re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",Path(sys.argv[1]).read_text())
require(len(records)==len(names) and {n for n,_ in records}=={"Erdos307.TwoException."+n for n in names},"audit names")
for n,a in records:
    require({x.strip() for x in a.split(",") if x.strip()}<={"propext","Classical.choice","Quot.sound"},n)
s=re.sub(r"/-[\s\S]*?-/|--[^\n]*","",Path(sys.argv[2]).read_text())
require(not re.search(r"\b(?:sorry|admit|native_decide)\b|^\s*(?:axiom|unsafe)\b",s,re.M),"proof escape")
print("PASS: 12 named standard-axiom audits")
