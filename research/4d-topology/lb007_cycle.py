"""Integer cycle witness in the transcribed LB-007 dual 2-skeleton.
Geometric identification of the quotient is a separate obligation.
Run with Python 3.10+, without -O.
"""
from collections import Counter
from lb_exact import edges, tet, adj, colors, span
H={0,63,64,127}
par=lambda x:x.bit_count()%2
reps=lambda S:sorted({min(x^s for s in S) for x in range(128)})
q=lambda x:min(x^h for h in H)
for I in tet:
    st=span(colors[i] for i in I)&H
    assert st in ({0},{0,64})
E=[]; emap={}
for i,c in enumerate(colors):
    S=span([c,*H])
    for x in reps(S):
        j=len(E);E.append((i,x))
        for h in H:
            emap[i,x^h]=(j,1);emap[i,x^c^h]=(j,-1)
branch={}; genera=[]
for a,b in edges:
    if colors[a]^colors[b]!=64:continue
    S=span([colors[a],colors[b]]+[colors[j] for j in adj[a]&adj[b]])
    assert 63 not in S
    n=next(m for m in range(128) if par(m&colors[a]) and par(m&colors[b]) and all(not par(m&colors[j]) for j in adj[a]&adj[b]))
    J={}
    for y in reps(span(list(S)+list(H))):
        j=len(genera);genera.append(1+len(S)//32)
        for h in H:
            for s in S:
                val=(j,(-1)**par(n&s));x=y^h^s
                assert x not in J or J[x]==val
                J[x]=val
    branch[a,b]=J
assert Counter(genera)=={2:80,3:20}
C=[];nb=0
for a,b in edges:
    S=span([colors[a],colors[b],*H]); branched=colors[a]^colors[b] in H
    assert (len(S)==8)==branched
    for x in reps(S):
        r=Counter()
        for i,y,s in [(b,x^colors[a],1),(b,x,-1),(a,x^colors[b],-1),(a,x,1)]:
            j,t=emap[i,y];r[j]+=s*t
        if branched:
            assert all(v%2==0 for v in r.values());r=Counter({j:v//2 for j,v in r.items()});nb+=1
        check=Counter()
        for j,v in r.items():
            i,y=E[j];check[q(y^colors[i])]+=v;check[q(y)]-=v
        assert not any(check.values())
        if branched:
            j,s=branch[a,b][x];r[len(E)+j]=s
        C.append({j:v for j,v in r.items() if v})
assert (len(E),len(C),nb)==(1920,6240,960)
plus=[22,54,139,167,246,278,363,391,462,494,571,599,670,702,779,807,878,910,979,1007,1761,1843,1889,1921,1969,1995,2049,2097,2115,2177,2225,2243,2305,2353,2363,3022,3079,3134,3191,3198,3263,3318,3375,3438,3487,3929,3955,4046,4071,4145,4171,4262,4287,4361,4387,4470,4495,4577,4603,4694,4719,4793,4819,4894,4919,5422,5486,5558,5606,5670]
minus=[30,46,143,163,254,270,367,387,470,486,575,595,678,694,783,803,886,902,983,1003,1102,1191,1222,1295,1366,1439,1510,1583,1654,1727,1809,1818,1883,1897,1906,1963,2025,2034,2091,2153,2162,2219,2281,2290,2347,2433,2499,2553,2611,2665,2723,2745,2819,2873,2931,3931,3953,4047,4070,4147,4169,4263,4286,4363,4385,4471,4494,4579,4601,4695,4718,4795,4817,4895,4918,5382,5387,5415,5446,5451,5479,5510,5515,5551,5566,5571,5599,5630,5635,5663]
z={**dict.fromkeys(plus,1),**dict.fromkeys(minus,-1)}
assert len(z)==160
v=([1,1,-1,-1,1,-1,-1,1]*5+[-2]*10)*2
assert len(v)==len(genera) and all(abs(x)==g-1 for x,g in zip(v,genera))
target={len(E)+j:x for j,x in enumerate(v)}
def apply(z):
    r=Counter()
    for i,x in z.items():
        for j,y in C[i].items():r[j]+=x*y
    return {j:x for j,x in r.items() if x}
assert apply(z)==target
mutant=z.copy();mutant[22]+=1
assert apply(mutant)!=target
print('LB-007: exact 160-cell cycle realizes all 100 half-evaluations; mutant rejected.')
