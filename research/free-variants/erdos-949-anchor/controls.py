from fractions import Fraction as F
from itertools import combinations, product
C=(-3,-2,2,3)
def sumfree(S):
    return all(x+y not in S for x,y in product(S,repeat=2))
def avoids(S,A):
    return not (S&A) and all(x+y not in S for x,y in product(A,repeat=2))
def finite_good_anchors(S):
    return [s for s in sorted(S) if avoids(S,{x-s for x in S})]
def band(r,x):
    return any(c-r<x<c+r for c in C)
def test():
    S=set(C)
    assert sumfree(S) and finite_good_anchors(S)==[]
    assert finite_good_anchors({2,3})==[3]
    assert -2 in finite_good_anchors(S-{-3})
    for r in (F(1,1000),F(1,4),F(1,3)):
        for c,d,e in product(C,repeat=3):
            assert abs(c+d-e)>=3*r
        for c in C:
            for t in (F(-999,1000),F(-1,2),F(0),F(1,2),F(999,1000)):
                a=c+t*r
                assert band(r,a)
                direction=1 if c in (-3,2) else -1
                assert band(r,a+direction) and band(r,2*direction)
        assert not band(r,F(1)) and not band(r,F(-1))
    assert not band(F(0),F(2))
    assert not band(F(1,3),F(5,3)) and not band(F(1,3),F(10,3))
    for r in (F(1,3)+F(1,1000),F(1,2),F(1)):
        assert band(r,F(5,3)) and band(r,F(10,3))
    census=[]
    for n in range(1,4):
        U=[x for x in range(-n,n+1) if x]
        sets=[set(s) for k in range(1,len(U)+1) for s in combinations(U,k) if sumfree(set(s))]
        bad=[s for s in sets if not finite_good_anchors(s)]
        census.append((n,len(sets),len(bad)))
    assert census==[(1,3,0),(2,8,0),(3,29,1)],census
    print("All controls passed; finite null census:",census)
if __name__=="__main__": test()
