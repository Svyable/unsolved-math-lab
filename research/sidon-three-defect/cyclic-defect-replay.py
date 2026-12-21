from itertools import combinations
from math import isqrt

def diffs(A):
    return [b-a for a,b in combinations(sorted(A),2)]

def check(A,v):
    ds=diffs(A); S=set(ds); k=len(A); assert len(ds)==len(S)
    r=[int(d in S)+int(v-d in S) for d in range(1,(v+1)//2)]
    Z=r.count(0); P=r.count(2)
    assert Z-P==(v-1)//2-k*(k-1)//2
    for h in range(1,(v+1)//2):
        short=sum(d not in S for d in range(1,h+1))
        long=sum(v-d in S for d in range(1,h+1))
        p=r[:h].count(2); z=r[:h].count(0)
        assert p-z==long-short
        assert z<=short and long-short<=p<=long
        X=[sum((a-c)%v<h for a in A) for c in range(v)]
        V=sum((v*x-k*h)**2 for x in X)
        assert V==v*v*((k-1)*h+h*h+2*sum((h-d)*(r[d-1]-1) for d in range(1,h)))-v*k*k*h*h
    return (v-1)//2

sets=windows=cuts=translations=trim_checks=0
for v in range(5,18,2):
    for k in range(1,7):
        for tail in combinations(range(1,v),k-1):
            A=(0,)+tail; ds=diffs(A)
            if len(set(ds))!=len(ds): continue
            sets+=1; windows+=check(A,v)
            middle=A[1:-1]
            if middle:
                H0=min(v-1,isqrt(k**3))
                weight=lambda d: isqrt(H0//d) if 0<d<=H0 else 0
                degrees={a:sum(weight(abs(a-b)) for b in A) for a in middle}
                order=sorted(middle,key=lambda a:(degrees[a],a))
                for K in range(1,len(middle)+1):
                    removed=set(order[:K]); B=set(A)-removed
                    charge=sum(degrees[a] for a in removed)
                    assert charge*len(middle)<=K*sum(degrees.values())
                    assert sum(degrees.values())<=2*sum(weight(d) for d in range(1,H0+1))
                    lost=set(ds)-set(diffs(B))
                    for h in range(1,H0+1):
                        assert sum(d<=h for d in lost)*weight(h)<=charge
                        trim_checks+=1
            for c in range(v):
                B=sorted((a-c)%v for a in A); bs=diffs(B)
                if len(set(bs))==len(bs):
                    assert sorted(min(d,v-d) for d in ds)==sorted(min(d,v-d) for d in bs)
                    cuts+=1
for v,D in [(7,[0,1,3]),(13,[0,1,3,9]),(21,[0,1,4,14,16]),(31,[0,1,3,8,12,18]),(57,[0,1,3,13,32,36,43,52]),(73,[1,2,4,8,16,32,64,55,37])]:
    assert len({(a-b)%v for a in D for b in D if a!=b})==v-1
    sums=[0]*((v-1)//2)
    for t in range(v):
        B={(a+t)%v for a in D}; S=set(diffs(B))
        if t: assert len(set(D)&B)==1
        for d in range(1,(v+1)//2): sums[d-1]+=int(d not in S)
        translations+=1
    assert sums==list(range(1,(v+1)//2))
print(dict(sidon_sets=sets,window_identities=windows,valid_cut_checks=cuts,translations=translations,trim_checks=trim_checks))
