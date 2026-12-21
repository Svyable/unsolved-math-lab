"""Separate large parity blocks into checked modules with bounded memory."""
from pathlib import Path
import sys, subprocess

def emit(name,lines):
    Path(name+".lean").write_text("\n".join(lines)+"\n")
    print(name,flush=True)

i=int(sys.argv[1])
name=f"EccentricPolyaShard{i}"
ids=[f"{i},0",f"{i},1"] if i<21 else [f"{i//2},{i%2}"]
lines=subprocess.check_output([sys.executable,str(Path(__file__).with_name("project.py")),*ids],text=True).splitlines()
if i<21:
    emit(name,lines)
    sys.exit()
head=lines[1:5]
tail=lines[-2:]
def at(s):
    return next(j for j,v in enumerate(lines) if v.startswith(s))
def part(label,imports,body):
    mod=name+label
    emit(mod,["import "+x for x in imports]+head+body+tail)
    return mod

base=part("Base",["EccentricPolyaGram"],[lines[5]])
grams=[]
for j in range(6,at("def G "),32):
    grams.append(part("Gram"+str(j),[base],lines[j:min(j+32,at("def G "))]))
table=part("Table",grams,lines[at("def G "):at("theorem r0 ")])
checks=[]
for j in range(at("theorem r0 "),at("theorem ok "),6):
    checks.append(part("Check"+str(j),[table],lines[j:min(j+6,at("theorem ok "))]))
part("",checks,lines[at("theorem ok "):-2])

