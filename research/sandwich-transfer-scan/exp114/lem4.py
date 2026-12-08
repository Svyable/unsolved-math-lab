import numpy as np, flint
from flint import acb, acb_poly, arb
flint.ctx.prec=384
def setprec(n): flint.ctx.prec=max(384,26*n+256)
def poly_from_crit(zetas, p0):
    # p0: acb/arb exact-ish constant term
    n=len(zetas)+1
    d=acb_poly([1])
    for z in zetas: d=d*acb_poly([-acb(z.real,z.imag),1])
    d=d*n
    cs=[acb(p0)]+[a/(k+1) for k,a in enumerate(d.coeffs())]
    return acb_poly(cs), d
def _f(c,dc,w,jac=None):
    cc=c.coeffs(); cc[0]=cc[0]-w
    j=arb(1) if jac is None else jac
    return float(sum((j/abs(dc(z))).mid() for z in acb_poly(cc).roots()))
def length(c, dc, panels=16, gl=16):
    n=c.degree(); q=n
    x,w=np.polynomial.legendre.leggauss(gl)
    tot=0.0
    # near part: theta = pi + s*v^q, v in [0,1]
    br=sorted(set([0.0]+[2.0**-k for k in range(1,25)]+list(np.linspace(0,1,panels+1))))
    for a,b in zip(br[:-1],br[1:]):
        for vi,wi in zip((a+b)/2+(b-a)/2*x, w*(b-a)/2):
            jac=arb(q)*arb(vi)**(q-1)
            for s in (1,-1):
                d=arb(vi)**q*s
                tot+=wi*_f(c,dc,-acb(0,d).exp(),jac)
    # bulk: |theta-pi| in [1,pi]
    for a,b in zip(np.linspace(1,np.pi,panels+1)[:-1],np.linspace(1,np.pi,panels+1)[1:]):
        for ti,wi in zip((a+b)/2+(b-a)/2*x, w*(b-a)/2):
            for s in (1,-1):
                tot+=wi*_f(c,dc,-acb(0,arb(ti)*s).exp())
    return tot
