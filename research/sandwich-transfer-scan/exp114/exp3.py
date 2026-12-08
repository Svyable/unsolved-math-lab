# random 'spike + tail' configurations: k critical points random in disk radius R (sum forced to zero), rest at 0; random origin repulsion
import numpy as np, json, sys
from flint import arb
from lem4 import poly_from_crit, length
rng=np.random.default_rng(20261207)
n=int(sys.argv[1]); N=int(sys.argv[2])
import lem4; lem4.setprec(n)
l0=length(*poly_from_crit([0j]*(n-1),arb(-1)),panels=12)
out=[]
for t in range(N):
    k=int(rng.integers(2,6)); R=float(rng.choice([0.2,0.5,1.0,1.5]))
    z=R*np.sqrt(rng.random(k))*np.exp(2j*np.pi*rng.random(k)); z=z-z.mean()
    a0=float(rng.choice([0.0,0.0,0.3,1.0])); sgn=rng.choice([-1,1])
    p0=-1+sgn*(arb(a0)/n)**n if a0>0 else arb(-1)
    zs=list(z)+[0j]*(n-1-k)
    c,dc=poly_from_crit(zs,p0)
    l=length(c,dc,panels=12); l2=length(c,dc,panels=24)
    n1=float(np.abs(z).sum()); D=l0-l2
    out.append(dict(n=n,k=k,R=R,a0=a0,D=D,n1=n1,n0=a0,ratio=D/(n1+a0),qerr=abs(l-l2),z=[[float(w.real),float(w.imag)] for w in z]))
    print(f"t={t} k={k} R={R} a0={a0} D={D:+.4f} |p|={n1+a0:.3f} D/|p|={D/(n1+a0):+.4f} qerr={abs(l-l2):.1e}",flush=True)
json.dump(out,open(f'exp3_n{n}.json','w'),indent=1)
r=[o['ratio'] for o in out if o['qerr']<1e-3]; print('min ratio',min(r),'max',max(r),'count',len(r))
