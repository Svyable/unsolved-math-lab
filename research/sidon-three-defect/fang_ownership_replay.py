"""Exact replay of Fang's equal-block law and a finite ownership obstruction.
Source: https://hexagonmath.org/2612.01079v1, Section 2, exact subfamily.
Ownership definition: PR 29, MIDDLE-MULTISCALE.md.
No asymptotic or improved-bound claim.
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import comb

def hist(a):
    return Counter(y-x for x,y in combinations(sorted(a),2))

def law(m):
    L=m*m*(m-1)+1
    N=m*L
    u=Fraction(m*(m-1),L*(L-1))
    v=Fraction(m*m,L*L)
    for d in range(1,N):
        e=m*(L-d)*u+(m-1)*d*v if d<=L else (N-d)*v
        expected=1-Fraction(d,L*L) if d<=L else Fraction((N-d)*m*m,L*L)
        assert e==expected and 0<=e<=1
    return L,N

def inspect(a,w,H):
    a=sorted(a)
    groups=[a[:w],a[w:-w],a[-w:]]
    I=sum((hist(g) for g in groups),Counter())
    R=hist(a)
    X=R-I
    assert all(R[d]==I[d]+X[d] for d in R)
    C=lambda c:sum(comb(v,2) for v in c.values())
    mixed=sum(I[d]*X[d] for d in R)
    assert C(R)==C(I)+mixed+C(X)
    return (sum(I[d]==0 for d in range(1,H+1)),
            C(I),mixed,C(X),C(R),
            not any(x+z==2*y for x,y,z in combinations(a,3)))

def main():
    L,N=law(2)
    samples=list(product(*[list(combinations(range(i*L+1,(i+1)*L+1),2)) for i in range(2)]))
    sums=Counter()
    bad=zero=both=0
    for blocks in samples:
        a=sum(blocks,())
        sums.update(hist(a))
        holes,_,_,_,collisions,_=inspect(a,1,1)
        bad+=collisions>0
        zero+=holes==0
        both+=(holes==0 and collisions>0)
    assert (len(samples),bad,zero,both)==(100,66,16,14)
    for d in range(1,N):
        expected=1-Fraction(d,L*L) if d<=L else Fraction((N-d)*4,L*L)
        assert Fraction(sums[d],len(samples))==expected
    L,N=law(3)
    a=[2,10,12,35,37,38,42,45,51]
    assert all(sum(i*L<x<=(i+1)*L for x in a)==3 for i in range(3))
    result=inspect(a,2,8)
    assert result==(0,0,5,3,8,True)
    print("m=2: 100 support sets, 66 non-Sidon, 16 strict cover-zero, 14 both")
    print("m=3:",a,"holes/internal/mixed/cross/total/AP-free:",result)
    print("all exact assertions passed")

if __name__=="__main__":
    main()
