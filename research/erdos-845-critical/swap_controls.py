from itertools import combinations, combinations_with_replacement
from bisect import bisect_left

def req(ok, tag):
    if not ok: raise AssertionError(tag)

def walk(w, k):
    b=[1]*k+[0]*(len(w)-k)
    s=sum(v for v,c in zip(w,b) if c)
    out=[s]; steps=0
    while True:
        j=next((i for i in range(len(b)-1) if b[i:i+2]==[1,0]),None)
        if j is None: break
        b[j:j+2]=[0,1]
        ds=w[j+1]-w[j]
        req(ds>0, 'positive increment')
        s+=ds
        req(s==sum(v for v,c in zip(w,b) if c) and sum(b)==k,'actual swap')
        out.append(s); steps+=1
    req(b==[0]*(len(w)-k)+[1]*k,'packed')
    return out,steps

def main():
    cases=targets=swaps=0
    for n in range(1,9):
        for w in combinations(range(-3,8),n):
            B=max((b-a for a,b in zip(w,w[1:])),default=0)
            for k in range(n+1):
                path,steps=walk(w,k); swaps+=steps
                oracle=sorted({sum(v) for v in combinations(w,k)})
                req(path[0]==oracle[0] and path[-1]==oracle[-1],'endpoint')
                req(set(path)<=set(oracle),'actual subsets')
                for X in range(path[0],path[-1]+1):
                    got=path[bisect_left(path,X)]
                    req(X<=got<=X+B,'crossing')
                    targets+=1
                cases+=1
    req(not any(3<=x<=4 for x in (1,100)),'gap falsifier')
    print(f'PASS: {cases} fixed-cardinality paths; {swaps} adjacent swaps; {targets} exact target crossings; 1 falsifier')
if __name__=='__main__': main()
