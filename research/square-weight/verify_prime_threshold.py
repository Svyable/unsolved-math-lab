"""Exact standard-library verification; finite checks supplement the proof."""
from itertools import permutations
from math import factorial

def ident(m): return tuple(range(m))
def mul(a,b): return tuple(b[x] for x in a)
def inv(a):
    z=list(a)
    for i,j in enumerate(a): z[j]=i
    return tuple(z)
def power(a,n):
    z=ident(len(a))
    while n:
        if n&1: z=mul(z,a)
        a=mul(a,a);n//=2
    return z

def cycles(m,cs):
    a=list(range(m));used=set()
    for c in cs:
        assert len(set(c))==len(c) and not used.intersection(c)
        used.update(c)
        for x,y in zip(c,c[1:]+c[:1]): a[x]=y
    return tuple(a)

def orbit(gens,x):
    seen={x}; todo=[x]
    while todo:
        i=todo.pop()
        for g in gens:
            y=g[i]
            if y not in seen: seen.add(y);todo.append(y)
    return seen

def build(p,b,pi=None):
    assert p>=5 and p%2==1 and b>=1
    r=(p-1)//2;n=p-1;d=r*b;m=2*d+n*b
    if pi is None: pi=tuple(range(b))
    X=lambda j,i:2*(j*r+i)
    Y=lambda j,i:2*(j*r+i)+1
    leaf=lambda k,j:2*d+k*b+j
    block=lambda j:[(j,i) for i in range(r)]
    def seq(k,j,P): return [leaf(k,j)]+[X(*s) for s in P]+[Y(*s) for s in reversed(P)]
    t=cycles(m,[[X(j,i),Y(j,i)] for j in range(b) for i in range(r)])
    a=cycles(m,[seq(0,j,block(j)) for j in range(b)])
    B=[seq(1,j,block(j)) for j in range(b)]
    B[0]=[B[0][(2*i)%p] for i in range(p)]
    z=cycles(m,B)
    c=cycles(m,[seq(2,j,block(j)[:-1]+[((j+1)%b,r-1)]) for j in range(b)])
    rest=[cycles(m,[seq(k,j,block(j)) for j in range(b)]) for k in range(3,n-1)]
    last=cycles(m,[seq(n-1,j,block(j)[:-1]+[(pi[j],r-1)]) for j in range(b)])
    return t,[a,z,c]+rest+[last],set(seq(0,0,block(0))+[leaf(1,0)]),m-b

def check(p,b,pi=None):
    t,gs,S,core=build(p,b,pi); m=len(t);I=ident(m);a,z=gs[:2]
    assert m==4*((p-1)//2)*b and sum(x!=i for i,x in enumerate(t))*2==m
    for g in gs:
        assert g!=I and power(g,p)==I and mul(mul(t,g),t)==inv(g)
    marker=power(mul(a,inv(z)),3)
    assert marker!=I and all(marker[i]==i for i in range(m) if i not in S)
    assert orbit(gs[:2],next(iter(S)))==S
    assert all(S.intersection(g[i] for i in S) for g in gs[:-1])
    assert orbit(gs[:-1],0)==set(range(core))
    assert orbit(gs,0)==set(range(m))
    assert set(range(core)).intersection(gs[-1][:core])
    return tuple(gs[-1])

if __name__=='__main__':
    ps=(5,7,11,13,17,19,23,29,31)
    for p in ps:
        for b in range(1,21): check(p,b)
    count=0
    for p in (5,7,11):
        for b in range(1,7):
            signatures=set()
            for pi in permutations(range(b)):
                f=check(p,b,pi);r=(p-1)//2;core=len(f)-b
                signatures.add(tuple(tuple(sorted(orbit([f],2*j*r)&set(range(core)))) for j in range(b)))
                count+=1
            assert len(signatures)==factorial(b)
    print('PASS: 180 prime/size constructions;',count,'last-generator choices with distinct old-point partitions.')
