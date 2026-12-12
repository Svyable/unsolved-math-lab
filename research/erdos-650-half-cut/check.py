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
    c=len(C)
    b=len(M-{k+2*N})
    h=min(len(L),len(R))
    check(4*c<=h*(len(L)*len(R)-c)+6*b,"opposite corners")
    check(2*c<=h*(len(L)*len(R)-c)+2*b,"low-density opposite corners")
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
def energy_cases(s):
    for g in range(s):
        for l in range(g+1):
            for r in range(g+1-l):
                m=g-l-r
                for t in [s-1,s]:
                    if s>l*m or t>m*r or (s!=t and t>max(0,l-1)*m): continue
                    b=m-(s-t)
                    if b<0: continue
                    for i in range(m+1):
                        j=m-i
                        for c in range(l*r+1):
                            if 2*t>l*i+j*r+c or t>l*i+c or t>j*r+c: continue
                            if 4*c<=min(l,r)*(l*r-c)+6*b:
                                yield s,t,l,m,r,i,j,c

check(not any(list(energy_cases(s)) for s in range(1,13)), "energy through twelve")
check((13,13,4,4,4,2,2,10) in energy_cases(13), "thirteen relaxed model")
# Distinct outer gaps are essential. A 4-by-4 grid with all 16 pairs
# and only seven sums would give 64 <= 42 if that input were erased.
bad=[(i,10+j) for i in range(4) for j in range(4)]
check(len({z-u for u,z in bad})==7 and 4*len(bad)>6*len({z+u for u,z in bad}),"gap deletion")
for k in range(1,40):
    replay(12,k,range(1,13))
print("PASS",count,"nonempty subset checks, 39 starts each at eleven and twelve and 117 real-window checks")

old13 = list(energy_cases(13))
new13 = []
removed13 = []
for row in old13:
    s,t,l,m,r,i,j,c = row
    b = m-(s-t)
    if 2*c <= min(l,r)*(l*r-c)+2*b:
        new13.append(row)
    else:
        removed13.append(row)
expected_removed = {
    (13,12,3,6,3,i,6-i,8) for i in (2,3,4)
} | {
    (13,13,3,6,3,i,6-i,c) for i in (2,3,4) for c in (8,9)
} | {(13,12,4,6,2,3,3,7)}
check(len(old13)==51 and len(new13)==41,"thirteen profile ledger")
check(set(removed13)==expected_removed,"exact eliminated profiles")
check((13,13,4,4,4,2,2,10) in new13,"thirteen still has a relaxed obstruction")
# An actual natural-midpoint grid falsifies deletion of distinct gaps.
Lbad,Rbad = (0,2,4,6),(20,22,24,26)
pairs = [(u,z) for u in Lbad for z in Rbad]
marks = {(u+z)//2 for u,z in pairs}
check(len(marks)==7 and all((u+z)%2==0 for u,z in pairs),"integer midpoint falsifier")
check(2*len(pairs)>2*len(marks),"low-density gap deletion")
print("LOW-DENSITY",len(old13),"to",len(new13),"profiles; exact ten removed")

sharp13 = [row for row in new13 if not (
    row[2] == row[4] == 4 and row[3]-(row[0]-row[1]) <= 4 and row[7] > 10)]
sharp_removed = set(new13)-set(sharp13)
check(sharp_removed == {(13,13,4,4,4,i,4-i,11) for i in (1,2,3)},
      "exact sharp four-by-four exclusions")
check(len(sharp13)==38, "sharp thirteen profile ledger")
check((13,13,4,4,4,2,2,10) in sharp13, "sharp cap must preserve ten-row wall")
print("SHARP-FOUR",len(new13),"to",len(sharp13),"profiles; exact three removed")
