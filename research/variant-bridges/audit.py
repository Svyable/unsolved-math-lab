import re
import subprocess
from pathlib import Path

files = sorted(Path(".").glob("*.lean"))
if not files:
    raise ValueError("missing proof modules")

for path in files:
    src = path.read_text()
    if re.search(r"\b(sorry|admit|axiom|native_decide|unsafe)\b",src):
        raise ValueError("non-kernel marker")
    result = subprocess.run(["lean","-DwarningAsError=true",str(path)],text=True,
                            stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    print(result.stdout,flush=True)
    result.check_returncode()
    names = set(re.findall(r"^#print axioms (\w+)",src,re.M))
    found = set()
    for name,dep in re.findall(r"'[\w.]*\.(\w+)' (depends on axioms: \[[^\]]*\]|does not depend on any axioms)",result.stdout):
        found.add(name)
        if dep.startswith("depends"):
            bad = set(dep.split("[")[1][:-1].split(", ")) - {"propext","Classical.choice","Quot.sound"}
            if bad:
                raise ValueError(bad)
    public = set(re.findall(r"^theorem (\w+)",src,re.M))
    if not names or found != names or names != public:
        raise ValueError((names,found))
    print("audited",path,sorted(found))

