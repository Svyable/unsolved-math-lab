from collections import Counter
from fractions import Fraction
from itertools import combinations, product

def hist(A):
    return Counter(y-x for x,y in combinations(sorted(A),2))
def collision(r):
    return sum(v*(v-1)//2 for v in r.values())
def owner(A,N,H):
    E={x for x in A if x<=H or x>N-H}
    assert E and min(A)<=H and max(A)>N-H
    r=hist(A)
    return all(r[y-x]==1 for x,y in combinations(sorted(A),2) if x in E or y in E)
def law(m):
    L=m*m*(m-1)+1; N=m*L
    u=Fraction(m*(m-1),L*(L-1)); v=Fraction(m*m,L*L)
    for d in range(1,N):
        actual=m*(L-d)*u+(m-1)*d*v if d<=L else (N-d)*v
        expected=1-Fraction(d,L*L) if d<=L else (N-d)*v
        assert actual==expected and 0<=actual<=1
    return N-1
A2=[a+b for a,b in product(combinations(range(1,6),2),combinations(range(6,11),2))]
total=Counter(); non=coll=both=0
for a in A2:
    r=hist(a); total.update(r); c=collision(r); coll+=c; non+=bool(c)
    if c and min(a)<=2 and max(a)>=9:
        both+=1; assert not owner(a,10,2)
assert (len(A2),non,coll,both)==(100,66,108,29)
assert [Fraction(total[d],100) for d in range(1,10)]==[Fraction(t,25) for t in [24,23,22,21,20,16,12,8,4]]
checks=sum(law(m) for m in (2,3,4,8,16))
A=[4,10,13,24,28,29,45,55,57]; B=[3,5,6,28,33,34,43,47,54]
for a in (A,B):
    assert [sum(19*j<x<=19*(j+1) for x in a) for j in range(3)]==[3,3,3]
    r=hist(a); assert collision(r)>0 and owner(a,57,4)
    assert all(r[d]>0 for d in range(1,5))
    for T in (5,17,57):
        C=lambda d:Fraction(max(T-d,0),T*T)
        true=sum((C(d) for d in range(1,57) if not r[d]),Fraction(0))
        excess=sum((C(d)*max(r[d]-1,0) for d in range(1,57)),Fraction(0))
        signed=sum((C(d)*(1-r[d]) for d in range(1,57)),Fraction(0))
        assert signed==true-excess
        if a==A and T==5: assert true==signed==0
assert [d for d,v in sorted(hist(A).items()) if v>1]==[16]
assert hist(A)[16]==2 and all(hist(A)[d]==1 for d in range(1,5))
assert [d for d,v in sorted(hist(B).items()) if v>1]==[1,28]
print('m=2: 100 draws, 66 non-Sidon, 108 collisions, 29 endpoint-occupied non-Sidon draws rejected')
print('exact averaged-cap checks:',checks)
print('two endpoint-ownership witnesses and six weighted-slack identities passed')
