"""Generate exact Lean terms from proposed integer combinations. No numerical libraries."""
from functools import cache
from math import comb, lcm
from pathlib import Path
import json,sys

data=json.loads(Path(__file__).with_name('w.json').read_text())

def gram(cell,odd):
 k,l,h,a,b=cell
 q=200000
 c=a+b
 big,small=2*h+b-a,2*l-b+a
 degree = {11:6,13:7,17:9,19:10,79:30}[k]
 basis=[(m+j,j) for m in range(odd,degree+1) for j in range(3 if k==79 else 2)]
 scale=lcm(*range(1,72))*q**70
 @cache
 def M(i,j,r):
    if min(i,j)<0:return 0
    return (scale//(i+1) if i==j else 0)-sum(comb(i,t)*comb(j,t)*c**(i+j-2*t)*r**(2*t+2)*(scale//(t+1)//q**(i+j+2)) for t in range(min(i,j)+1))
 def H(i,j,x,y):
    return 4*k*q*q*M(i+y,j+x,big)-2*(q*q-4*l*l)*(i*x+j*y)*M(i+y-1,j+x-1,small)
 return [[H(i,j,x,y)+(-1)**odd*H(i,j,y,x) for x,y in basis] for i,j in basis]

def vec(x,row=None):
 return '['+','.join(f'⟨{max(0,z)+offset},{max(0,-z)+offset}⟩' for col,z in enumerate(x) for offset in [0 if row is None else row*100+col+1])+']'

def block(j,o):
 s,v,w=data[j]
 xs=[v,w][o]
 G=gram(s,o)
 print(f"namespace C{j}P{o}")
 print("def cell : Cell := ⟨"+','.join(map(str,s))+"⟩")
 for i,row in enumerate(G):
    print(f'def g{i} : List Z := '+vec(row,i))
    print(f'theorem eq{i} : gramRow cell {o} {i} = g{i} := by decide +kernel')
 print('def G : Block := ['+','.join('g'+str(i) for i in range(len(G)))+']')
 print(f'theorem exactG : matrix cell {o} = G := by')
 print('  exact '+' '.join(f'gc eq{i} (' for i in range(len(G)))+'rfl'+')'*len(G))
 for i,x in enumerate(xs):
    print(f'def v{i} : List Z := '+vec(x))
 print('def vs : Block := ['+','.join('v'+str(i) for i in range(len(xs)))+']')
 for i in range(len(xs)):
    print(f'theorem r{i} : checkRow G vs {i} v{i} = true := by decide +kernel')
 print(f'theorem ok : check (matrix cell {o}) vs = true := by')
 print('  rw [exactG]')
 print('  exact '+' '.join(f'ac r{i} (' for i in range(len(xs)))+'rfl'+')'*len(xs))
 print(f'end C{j}P{o}')

print("""import EccentricPolyaGram
namespace EccentricPolya.Trial
set_option maxRecDepth 16384
set_option maxHeartbeats 16000000""")
for k in sys.argv[1:]:
 block(*map(int,k.split(',')))
print("end EccentricPolya.Trial")

