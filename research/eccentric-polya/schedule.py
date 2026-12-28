"""Generate kernel-checked interval coverage from the archived schedule."""
from pathlib import Path

lines = Path(__file__).with_name("chain_inputs.txt").read_text().splitlines()
values = list(map(int, lines[0].split()))
print("import EccentricPolyaSchedule\nnamespace EccentricPolya.Window")
print("set_option maxRecDepth 8192\nset_option maxHeartbeats 8000000")
names = []
for j,line in enumerate(lines[1:],10):
    k,*ids = map(int,line.split())
    if k != j or len(ids)%2:
        raise ValueError(k)
    panels = []
    for i in range(0,len(ids),2):
        t,u = values[ids[i]],values[ids[i+1]]
        w = k*10**6
        if t < 0:
            t,u,w = 10**10,u*u,10**10-t*t
        panels.append(f"⟨{t},{u},{w}⟩")
    names.append(f"row{k}")
    print(f"def row{k} : List Panel := ["+",".join(panels)+"]")
print("def rows := ["+",".join(names)+"]")
print("""example : walk 10 0 1 row10.tail = false := by decide +kernel
theorem checked : audit 10 rows = true := by decide +kernel
theorem allRows (k : Nat) (lo : 10 ≤ k) (hi : k < 301) :
    ∃ xs, rows[k-10]? = some xs ∧ walk k 0 1 xs = true := by
  have len : rows.length = 291 := by decide +kernel
  exact audited checked lo (by rw [len]; exact hi)
end EccentricPolya.Window
#print axioms EccentricPolya.Window.allRows""")
