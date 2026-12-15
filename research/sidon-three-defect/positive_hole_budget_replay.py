"""Exact replay of the same-set positive-hole and translated-family budgets."""
from fractions import Fraction
from itertools import combinations, combinations_with_replacement
from collections import Counter

def need(ok,*ctx):
    if not ok:
        raise AssertionError(ctx)

def subsets(xs):
    xs=tuple(xs)
    for k in range(len(xs)+1):
        yield from combinations(xs,k)

def spectra(A):
    s=[a+b for a,b in combinations_with_replacement(A,2)]
    return ({a-b for a in A for b in A},set(s),len(s)==len(set(s)))

def H(A,x,delta,sigma):
    return [a for a in A if x-a not in delta and x+a in sigma]

A=(0,1,8,10,13)
delta,sigma,ok=spectra(A)
need(ok and 6 not in delta and {1,13}<=set(H(A,7,delta,sigma)), "one-fold correction sharp")
A=(0,1,5,8)
delta,sigma,ok=spectra(A)
need(ok and 6 not in delta and 2 not in delta,"actual translation holes")
need(all(b in H(A,b+6,delta,sigma) for b in (0,1,5)),"diagonal overload")
need(8 in H(A,2,delta,sigma) and 1 in H(A,7,delta,sigma),"two-sign sharpness")
need((0+2-8,5+2-1)==(-6,6),"opposite signed lags")

sets=local=translations=rows=windows=0
for A in subsets(range(12)):
    delta,sigma,ok=spectra(A)
    if not ok: continue
    sets+=1
    for x in range(-2,14):
        if x in A: continue
        ls=[abs(x-a) for a in H(A,x,delta,sigma)]
        need(all(d>0 and d not in delta for d in ls),A,x)
        counts=Counter(ls)
        need(sum(k-1 for k in counts.values())<=1,A,x,ls)
        for h in (3,7,15):
            U=[d for d in range(1,h+1) if d not in delta]
            w=lambda d: Fraction(h+1-d,h+1)
            L=[d for d in ls if d<=h]
            bound=sum(map(w,U),Fraction())
            cap=max(map(w,U),default=Fraction())
            mass=sum(map(w,L),Fraction())
            need(mass<=bound+cap,A,x,h,L)
            if 2*x not in sigma:
                need(mass<=bound,A,x,h,"no reflection")
            local+=1
    for t in range(-12,13):
        if t in delta or t==0: continue
        L=[b+t-a for b in A for a in H(A,b+t,delta,sigma) if a!=b]
        need(len(L)==len(set(L)),A,t,L,"global signed injectivity")
        need(all(b+t not in A for b in A),A,t)
        need(all(d!=0 and d not in delta and -d not in delta for d in L),A,t,L)
        translations+=1;rows+=len(L)
        for h in (1,3,7,12,24):
            U=[d for d in range(1,h+1) if d not in delta]
            w=lambda d: Fraction((h+1-d)**2,(h+1)**2)
            V=[d for d in L if abs(d)<=h]
            budget=sum(map(w,U),Fraction())
            pos=sum((w(d) for d in V if d>0),Fraction())
            neg=sum((w(-d) for d in V if d<0),Fraction())
            need(pos<=budget and neg<=budget and pos+neg<=2*budget,A,t,h,V)
            windows+=1
print(f"PASS: {sets} actual sets, {local} local windows, {translations} translations, {rows} off-diagonal rows, {windows} weighted translated windows.")
