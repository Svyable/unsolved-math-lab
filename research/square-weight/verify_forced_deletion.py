"""Exact author-side symbolic replay, no dependencies. F2[s,t,x,y,z]."""
ONE = { (0,0,0,0,0) }
ZERO = set()

def var(i):
    return {tuple(int(j == i) for j in range(5))}

def add(*args):
    out = set()
    for a in args:
        out ^= a
    return out

def mul(a,b):
    out = set()
    for u in a:
        for v in b:
            out ^= {tuple(i+j for i,j in zip(u,v))}
    return out

def dot(a,b):
    return add(*(mul(x,y) for x,y in zip(a,b)))

def basis(i):
    return [ONE if i == j else ZERO for j in range(4)]

def tr(v,i,B):
    u = list(v)
    u[i] = add(u[i],dot(v,B[i]))
    return u

def word(v,h,B):
    for i,e in reversed(h):
        for _ in range(e):
            v = tr(tr(v,0,B),i,B)
    return v

def f(h,B):
    return dot(word(basis(0),h,B),B[0])

s,t,x,y,z = [var(i) for i in range(5)]
B = [[ZERO,ONE,s,t],[ONE,ZERO,x,z],[s,x,ZERO,y],[t,z,y,ZERO]]
H = [(1,1),(2,1),(3,1)]
J = [(2,1),(1,2),(2,1),(3,1)]
L = add(mul(s,x),ONE)
F1 = add(mul(mul(s,mul(t,t)),x),mul(s,x),mul(t,t),mul(mul(t,x),y),mul(t,z),ONE)
assert f(H,B) == F1
assert add(f(J,B),mul(L,F1)) == mul(t,t)
# Stronger identity: for every test vector v, row functional annihilates
# rho(ba^-1 b) + (sx+1) rho(ab) + I. Extra coordinates are generic.
for i in range(4):
    v = basis(i)
    assert not add(dot(word(v,J[:-1],B),B[0]),mul(L,dot(word(v,H[:-1],B),B[0])),dot(v,B[0]))
# If a is deleted, the words become bc and b^2 c. This is a
# two-factor identity over arbitrary central pairings s,t.
K = [[ZERO,ZERO,s,t],[ZERO,ZERO,ZERO,ZERO],[s,ZERO,ZERO,y],[t,ZERO,y,ZERO]]
assert add(f([(2,2),(3,1)],K),mul(mul(s,s),f([(2,1),(3,1)],K))) == mul(t,t)
# If b is deleted, the words are ac and a^-1 c (a^-1=a^2).
K = [[ZERO,ONE,ZERO,t],[ONE,ZERO,ZERO,z],[ZERO,ZERO,ZERO,ZERO],[t,z,ZERO,ZERO]]
assert add(f([(1,2),(3,1)],K),f([(1,1),(3,1)],K)) == mul(t,t)
# If c is deleted, the first relation is sx+1, and the second
# is its multiple by sx+1. Both vanish at x=s^-1.
K = [[ZERO,ONE,s,ZERO],[ONE,ZERO,x,ZERO],[s,x,ZERO,ZERO],[ZERO,ZERO,ZERO,ZERO]]
assert f(H[:-1],K)==L
assert f(J[:-1],K)==mul(L,L)
print('PASS: generic row identity, full-active contradiction, deletion cases, surviving pair')
