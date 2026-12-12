"""Exact controls. No solver or external dependencies. Run with python3 -O."""
from itertools import combinations
from fractions import Fraction

def check(ok, reason):
    if not ok:
        raise RuntimeError(reason)

def replay(N,k,S):
    G = {b for b in range(k+1,k+3*N) if any(b%a == 0 for a in S)}
    L = {x for x in G if x <= k+N}
    M = {x for x in G if k+N < x <= k+2*N}
    R = G-L-M
    Lo = {x for x in M if 2*x <= 2*k+3*N}
    Hi = M-Lo
    P,Q,C = set(),set(),set()
    loss = 0
    for a in S:
        pts = sorted(x for x in G if x%a==0)
        u = max(set(pts)&L)
        v = min(set(pts)&M)
        w = max(set(pts)&M)
        if not set(pts)&R:
            check(a==N and k%N==0 and pts==[k+N,k+2*N], "loss")
            loss += 1
            continue
        z = min(set(pts)&R)
        check(v-u==a==z-w, "adjacency")
        if v in Lo: P.add((u,v))
        if w in Hi: Q.add((w,z))
        if v==w: C.add((u,z))
        else: check(v in Lo and w in Hi, "straddle")
    t = len(S)-loss
    check(len(P)+len(Q)+len(C)==2*t and len(Q)+len(C)>=t,"double count")
    check(not loss or t<=(len(L)-1)*len(M), "shifted cut")
    check(len(S)<=len(G),"Hall")
    return loss,len(P),len(Q),len(C)

def cases(s, relaxed=False):
    for l in range(s):
        for r in range(s-l):
            m=s-1-l-r
            for t in [s-1,s]:
                if s>l*m or t>m*r or (s!=t and t>(l-1)*m): continue
                for i in range(m+1):
                    j=m-i
                    if t>j*r+l*r: continue
                    if relaxed or 2*t<=l*i+j*r+l*r:
                        yield s,t,l,m,r,i,j

check(not any(list(cases(s)) for s in range(1,12)), "profiles through eleven")
check((11,11,3,4,3,2,2) in cases(11,True), "weakened model should survive")
check((12,12,4,3,4,1,2) in cases(12), "twelve is a genuine capacity wall")
check(replay(1,1,[1])==(1,0,0,0),"strict endpoints")
check(replay(4,1,[4])[-1]==1,"N without boundary loss")
check(replay(6,6,[3])[1:]==(1,1,0),"midpoint equality")
count=0
for n in range(1,10):
    for k in range(1,19):
        for size in range(1,n+1):
            for S in combinations(range(1,n+1),size):
                replay(n,k,S)
                count+=1
for k in range(1,40):
    replay(11,k,range(1,12))
    for f in [Fraction(0),Fraction(1,3),Fraction(999,1000)]:
        x=k+f
        check(all(x<b<x+33 for b in range(k+1,k+33)),"floor inclusion")
print("PASS",count,"nonempty subset checks, 39 full-size starts and 117 real-window checks")
