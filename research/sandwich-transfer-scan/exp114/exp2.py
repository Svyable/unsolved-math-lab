import numpy as np, json, sys
from flint import arb
from lem4 import poly_from_crit, length
def L(zs,p0):
    c,dc=poly_from_crit(zs,p0)
    a=length(c,dc,panels=12); b=length(c,dc,panels=24)
    return b, abs(a-b)
ns=[int(x) for x in sys.argv[1:]] or [8,16,32,48,64]
out=[]
for n in ns:
    import lem4; lem4.setprec(n)
    l0,e0=L([0j]*(n-1),arb(-1))
    print(f"n={n} l(p0)={l0:.8f} l-2n={l0-2*n:.6f} qerr={e0:.1e}",flush=True)
    for a in [0.1,0.5,1.0]:
        eps=(arb(a)/n)**n
        fams=[('A: crit +-a',[a+0j,-a+0j]+[0j]*(n-3),arb(-1)),
              ('B: p0=-1-(a/n)^n',[0j]*(n-1),-1-eps),
              ('B-: p0=-1+(a/n)^n',[0j]*(n-1),-1+eps),
              ('C: 4 crit radius a',[a*np.exp(2j*np.pi*j/4) for j in range(4)]+[0j]*(n-5),arb(-1)),
              ('AB',[a+0j,-a+0j]+[0j]*(n-3),-1-eps)]
        for name,zs,p0 in fams:
            l,err=L(zs,p0)
            n1=sum(abs(z) for z in zs); n0=a if name.startswith(('B','AB')) else 0.0
            D=l0-l
            out.append(dict(n=n,fam=name,a=a,D=D,n1=n1,n0=n0,qerr=max(err,e0)))
            print(f"  {name:20s} a={a:.1f} D={D:+.5f} |p|1={n1:.2f} |p|0={n0:.2f} D/|p|={D/(n1+n0):+.4f} qerr={max(err,e0):.1e}",flush=True)
json.dump(out,open(f"exp2_{'_'.join(map(str,ns))}.json",'w'),indent=1)
