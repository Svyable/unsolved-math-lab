"""Exact controls for the split-midpoint refinement; no solver dependency."""
from itertools import combinations, product
EXCLUDED = [[13,3,5,4,2,3,9],[12,3,6,3,2,4,8],[12,3,6,3,3,3,8],[12,3,6,3,4,2,8],[13,3,6,3,2,4,8],[13,3,6,3,2,4,9],[13,3,6,3,3,3,8],[13,3,6,3,3,3,9],[13,3,6,3,4,2,8],[13,3,6,3,4,2,9],[12,3,7,2,4,3,6],[12,4,4,4,1,3,10],[12,4,5,3,1,4,8],[13,4,5,3,3,2,9],[12,4,6,2,3,3,6],[12,4,6,2,3,3,7],[12,5,3,4,1,2,11],[12,5,3,4,2,1,10],[12,5,3,4,2,1,11]]

def require(ok, why):
    if not ok:
        raise RuntimeError(why)

def energy(c,b):
    if b == 0:
        return 0 if c == 0 else float("inf")
    q,r = divmod(c,b)
    return b*q*(q-1)+2*q*r

def old_profiles():
    for l in range(13):
        for m in range(13-l):
            r=12-l-m
            for t in [12,13]:
                if 13>l*m or t>m*r or (t==12 and t>(l-1)*m):
                    continue
                for i in range(m+1):
                    j=m-i
                    for c in range(l*r+1):
                        if 2*t>l*i+j*r+c or t>l*i+c or t>j*r+c:
                            continue
                        if 4*c<=min(l,r)*(l*r-c)+6*(m-(13-t)):
                            yield t,l,m,r,i,j,c

def survives(row):
    t,l,m,r,i,j,c=row
    for a in range(c+1):
        b=c-a
        if t>j*r+a or t>l*i+b:
            continue
        if energy(a,i)+energy(b,j-(13-t))<=min(l,r)*(l*r-c):
            return True
    return False

def grid(L,R,rows,B0,B1,q0,q1):
    c0=sum(v in B0 for u,v,z in rows)
    c1=sum(v in B1 for u,v,z in rows)
    lhs=2*q0*c0+2*q1*c1
    rhs=min(len(L),len(R))*(len(L)*len(R)-len(rows))
    rhs+=q0*(q0+1)*len(B0)+q1*(q1+1)*len(B1)
    return lhs,rhs

def replay(n,k,S):
    G={b for b in range(k+1,k+3*n) if any(b%a==0 for a in S)}
    L={b for b in G if b<=k+n}
    M={b for b in G if k+n<b<=k+2*n}
    R={b for b in G if k+2*n<b}
    B0={b for b in M if 2*b<=2*k+3*n}
    B1={b for b in M if 2*b>2*k+3*n and b!=k+2*n}
    C=[]
    for a in S:
        u=(k+n)//a*a
        v=u+a
        w=(k+2*n)//a*a
        z=w+a
        if v==w and z<k+3*n:
            require(u in L and v in B0|B1 and z in R, "arithmetic maps")
            C.append((u,v,z))
    require(len({z-u for u,v,z in C})==len(C), "stride gap injectivity")
    require(not(B0&B1), "split disjointness")
    for q0,q1 in product(range(6),repeat=2):
        lhs,rhs=grid(L,R,C,B0,B1,q0,q1)
        require(lhs<=rhs, "actual split energy")
    return C,B0,B1

old=list(old_profiles())
bad=[list(row) for row in old if not survives(row)]
require(len(old)==51 and len(bad)==19, "profile counts")
require({tuple(r) for r in bad}=={tuple(r) for r in EXCLUDED}, "Lean exclusion list")
require(sum(map(survives,old))==32, "remaining frontier")
require(survives((13,4,4,4,2,2,10)), "remaining symmetric wall")

count=0
for n in range(1,9):
    for k in range(1,13):
        for r in range(n+1):
            for S in combinations(range(1,n+1),r):
                replay(n,k,S)
                count+=1
C,B0,B1=replay(6,3,[4])
require(C==[(8,12,16)] and 12 in B0 and 12 not in B1, "midpoint equality goes left")
require(replay(1,1,[1])[0]==[], "strict endpoint loss")

# Sharp positive control; duplicated inventory falsifies an overstrong version.
L,R={0,2},{4,6}
C=[(0,3,6),(2,3,4),(0,2,4)]
require(len({z-u for u,v,z in C})==3, "control distinct gaps")
require(grid(L,R,C,{3},{2},1,1)==(6,6), "sharp split control")
require(grid(L,R,C,{2,3},{2,3},1,1)==(12,10), "overlap falsifier")
# Dropping distinct gaps allows repeated midpoints without unused outer cells.
C=[(u,(u+z)//2,z) for u in L for z in R]
require(grid(L,R,C,{2,3,4},set(),1,0)==(8,6), "gap deletion falsifier")
# This is the existing finite frontier, not a search for new arithmetic grids.
def remainder_cap(k,e):
    require(k>=2 and e>=0, "remainder cap domain")
    q,r=divmod(e,k-1)
    return k*(k-1)*q+r*(r+1)

def survives_remainder(row):
    t,l,m,r,i,j,c=row
    upper=remainder_cap(min(l,r),l*r-c)
    for a in range(c+1):
        b=c-a
        if t>j*r+a or t>l*i+b:
            continue
        if energy(a,i)+energy(b,j-(13-t))<=upper:
            return True
    return False

split_frontier=[row for row in old if survives(row)]
remainder_removed=[row for row in split_frontier if not survives_remainder(row)]
expected_remainder={(13,4,4,4,1,3,11),(13,4,4,4,2,2,11),(13,4,4,4,3,1,11)}
require(set(remainder_removed)==expected_remainder, "three further remainder exclusions")
require(sum(map(survives_remainder,split_frontier))==29, "remaining scalar frontier")
require(remainder_cap(4,5)==18 and 4*(16-11)==20, "strict improvement over linear cap")
fiber_cases=[]
for q in range(5):
    for t in range(6):
        for d in range(9):
            s=16-4*q-3*t-2*d
            if s>=0 and s+d+t+q>=11:
                fiber_cases.append((s,d,t,q,2*d+6*t+12*q))
require(max(row[4] for row in fiber_cases)==18, "four-fiber budget")
require((9,0,1,1,18) in fiber_cases, "sharp four-fiber control")
require(8+4*2==16 and 8+2==10 and 12*2>18, "ten-value falsifier")
print("PASS",count,"actual windows; split 51 -> 32, remainder 32 -> 29; sharp and hypothesis-deletion controls")
