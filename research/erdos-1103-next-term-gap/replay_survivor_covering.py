from fractions import Fraction
from math import isqrt, prod

k, L = 2, 17
small, tail = [3, 5, 7], [11, 13, 17]
d = Fraction(1, 4) * prod(Fraction(p*p-2, p*p) for p in small)
H = min(int((k-1)*len(tail)/d), L*L//16-1)
T = 4 * prod(p*p for p in small+tail)

def initial_pass(x):
    return x % 4 == 1 and all(x%(p*p) not in {0, p*p-1} for p in small)

X0 = next(x for x in range(4*prod(p*p for p in small))
          if initial_pass(x) and sum(initial_pass(x+j) for j in range(1,H+1)) <= (k-1)*len(tail))
J = [j for j in range(1,H+1) if initial_pass(X0+j)]
R = {p:{1, X0%(p*p)} for p in small}
R.update({p:{1}|{(-1-j)%(p*p) for j in J[i*(k-1):(i+1)*(k-1)]} for i,p in enumerate(tail)})
for p, r in R.items():
    for a in range(1,p*p):
        if len(r)==k: break
        if a not in r and (-a)%(p*p) not in r: r.add(a)
    assert len(r)==k and 0 not in r and not r.intersection({-a%(p*p) for a in r})
mods = [4]+[p*p for p in small+tail]
last = [1]+[X0%(p*p) for p in small]+[1]*len(tail)
first = [1]+[next(iter(R[p]-{a})) for p,a in zip(small+tail,last[1:])]
def crt(row):
    return sum(a*(T//q)*pow(T//q,-1,q) for a,q in zip(row,mods))%T
A = [crt(first), crt(last)+T]
M = A[-1]
assert A == [116459709977,260620460101]
assert A[0]<A[1] and all({a%(p*p) for a in A}==R[p] for p in R)
assert d==Fraction(1081,6300) and H==17 and J==[4,12]

# Exact prime-square divisibility checks through sqrt(2*(M+20)).
limit = isqrt(2*(M+20))
sieve = bytearray(b'\x01')*(limit+1)
sieve[:2] = b'\x00\x00'
for p in range(2,isqrt(limit)+1):
    if sieve[p]: sieve[p*p::p] = b'\x00'*((limit-p*p)//p+1)
squares = [p*p for p in range(2,limit+1) if sieve[p]]
def squarefree(n):
    for q in squares:
        if q>n: break
        if n%q==0: return False
    return True
assert all(squarefree(a+b) for a in A for b in A)
for j in range(1,H+1):
    x=M+j
    assert any((x+a)%(p*p)==0 for a in A+[x] for p in [2]+small+tail)
def legal(x):
    return all(squarefree(x+a) for a in A+[x])
assert not any(legal(M+j) for j in range(1,20))
assert legal(M+20)
print(f'k={k}, L={L}, density={d}, H={H}, small-sieve survivors={J}')
print(f'A={A}, first legal next term={M+20}, gap=20')
