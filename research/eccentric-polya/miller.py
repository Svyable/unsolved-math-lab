"""Untrusted proposals from the independent series checker."""
from pathlib import Path
from math import isqrt
from disk_windows import count, Q

points = sorted({int(v) for v in Path(__file__).with_name("chain_inputs.txt")
                 .read_text().splitlines()[0].split() if int(v)>0})
print("""import EccentricPolyaBook
import EccentricPolyaRows
namespace EccentricPolya.Miller
open Window
set_option maxRecDepth 16384
set_option maxHeartbeats 16000000""")

def emit(xs, name):
    if not xs:
        return ".empty"
    i = len(xs)//2
    p = xs[i]
    m = isqrt(4*p//1000000)+32
    v = count(Q(p,1000000))
    l = emit(xs[:i], name+"L")
    r = emit(xs[i+1:], name+"R")
    s = f"(.node {p} {m} {v} {l} {r})"
    if len(xs)<40:
        return s
    print(f"def {name} : Tree := {s}")
    print(f"theorem {name}OK : valid {name} = true := by")
    if len(xs)<81:
        print("  decide +kernel")
    else:
        print(f"  rw [{name}, valid, {l}OK, {r}OK]\n  decide +kernel")
    return name

emit(points, "ledger")
print("""theorem tack {k : Nat} {xs : List Panel} {xss : List (List Panel)}
    (h : xs.all (panelOK ledger k) = true) (tail : booked ledger (k+1) xss = true) :
    booked ledger k (xs::xss) = true := by
  rw [booked,h,tail]; rfl""")
for k in range(10,301):
    print(f"theorem pay{k} : row{k}.all (panelOK ledger {k}) = true := by decide +kernel")
print("theorem charged : booked ledger 10 rows = true := by")
for k in range(10,301):
    print(f"  refine tack pay{k} ?_")
print("""  rfl
example : valid (.node 847489 33 999 .empty .empty) = false := by decide +kernel
example : read 5959611691 155 = 0 := by decide +kernel
end EccentricPolya.Miller
#print axioms EccentricPolya.Miller.ledgerOK
#print axioms EccentricPolya.Miller.charged""")
