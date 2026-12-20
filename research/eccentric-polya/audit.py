"""Independent complex-moment reconstruction of the five input blocks."""
import re
from pathlib import Path
import sympy as s

ROOT = Path(__file__).resolve().parents[2] / 'formalization' / 'lean'
r,d,u,v = s.symbols("r d u v")
X,Y = (u+v)/2, (u-v)/(2*s.I)
R = u*v
# Real and imaginary parts of (X+iY)^m.
def co(m):
    return (u**m+v**m)/2
def si(m):
    return (u**m-v**m)/(2*s.I)

def integrate(p, radius, center):
    translated = s.Poly(p.subs({u:u+center,v:v+center}, simultaneous=True),u,v)
    return sum(c*radius**(2*i+2)/(i+1)
               for (i,j),c in translated.terms() if i == j)

def verify(module, name, k, scale, basis):
    src = (ROOT / ("EccentricPolya"+module+".lean")).read_text()
    for i,a in enumerate(basis):
        for j,b in enumerate(basis[i:],i):
            # Gradient product = 2(a_u b_v + a_v b_u).
            grad = 2*(s.diff(a,u)*s.diff(b,v)+s.diff(a,v)*s.diff(b,u))
            q = 4*k*a*b-(1-r*r)*grad
            field = name+"S0"+str(i)+str(j)
            match = re.search(r"^def "+field+r" .* := (.*)$",src,re.M)
            if not match:
                raise ValueError(field)
            value = match[1]
            if not re.fullmatch(r"[0-9rd +*^\-]+",value):
                raise ValueError(value)
            expected = scale*(integrate(q,s.Integer(1),0)-integrate(q,r,d))
            if s.expand(expected-s.sympify(value)) != 0:
                raise ValueError("wrong moment: "+field)
    print("checked",name,len(basis)*(len(basis)+1)//2)

E = [s.Integer(1),X,co(2),co(3)]
O = [Y,si(2)/2,si(3),si(4)*(3-2*R)/2]
verify("Frontier","rad",7,30,E+[R])
verify("Frontier","ang",7,30,O)
verify("Eight","low",8,210,E+[R])
verify("Eight","high",8,210,E+[co(4)*(3-2*R)])
verify("Eight","odd",8,210,O)
