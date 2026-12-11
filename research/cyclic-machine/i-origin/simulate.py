import itertools, cmath, math, json
from collections import defaultdict
# dirs R U L D angles 0,90,180,270; displacement, turning sum (signed smallest), reversals, corners
D=[(1,0),(0,1),(-1,0),(0,-1)]
def stats(word):
    x=sum(D[d][0] for d in word); y=sum(D[d][1] for d in word)
    turn=0; rev=0; corner=0
    for a,b in zip(word, word[1:]+word[:1]):
        d=(b-a)%4
        if d==1: turn+=1; corner+=1
        elif d==3: turn-=1; corner+=1
        elif d==2: rev+=1
    return (x,y),turn,rev,corner
out={}
for N in [4,6,8,10]:
    amps={k:defaultdict(complex) for k in ['uniform','winding_i','winding_exp','checker_i_rev','corner_i','signed_turn']}
    counts=defaultdict(int)
    for word in itertools.product(range(4),repeat=N):
        r,turn,rev,corner=stats(word); counts[r]+=1
        amps['uniform'][r]+=1
        amps['winding_i'][r]+= (1j)**turn  # quarter-turn phase
        amps['winding_exp'][r]+= cmath.exp(1j*math.pi/2*turn)
        amps['checker_i_rev'][r]+= (1j)**rev
        amps['corner_i'][r]+= (1j)**corner
        amps['signed_turn'][r]+= (-1)**turn
    out[N]={}
    for k,v in amps.items():
        # anisotropy: compare axis vs diagonal at same |r|^2 where possible; total variation from radial mean
        shells=defaultdict(list)
        for r,a in v.items(): shells[r[0]**2+r[1]**2].append(abs(a))
        aniso=max((max(s)-min(s))/(max(s)+min(s)) if max(s)+min(s)>0 else 0 for s in shells.values() if len(s)>1)
        out[N][k]={'anisotropy_shell':aniso,'amp_00':[v[(0,0)].real,v[(0,0)].imag],'count_00':counts[(0,0)],
                   'amp_axis_max':[v[(N,0)].real,v[(N,0)].imag]}
    print(N, json.dumps(out[N],indent=1))
json.dump(out,open('/home/hatch/workspace/cyclic-machine/i-origin/results.json','w'),indent=1)
