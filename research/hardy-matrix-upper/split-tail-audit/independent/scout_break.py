# Floating-point scout (NOT rigorous): try to break each half of the sandwich and the final ratio.
import numpy as np, math
from scipy.integrate import quad
from scipy.optimize import minimize
from scipy.special import gammaln
rng = np.random.default_rng(1)
def h_true(beta):
    f = lambda u: (1 - np.prod((1 + 2*u*u*beta) ** -0.5)) / (u*u) if u > 0 else 1.0
    return (quad(f, 0, 50, limit=400)[0] + (1 - np.prod((1+2*2500*beta)**-0.5))/50) / math.sqrt(math.pi)
def h_gamma(m, ell):
    S = 1 - m
    f = lambda u: (1 - (1+2*u*u*m)**-0.5 * (1+2*u*u*S/ell)**(-ell/2)) / (u*u) if u > 0 else 1.0
    return (quad(f, 0, 50, limit=400)[0] + (1 - (1+5000*m)**-0.5*(1+5000*S/ell)**(-ell/2))/50) / math.sqrt(math.pi)
def Phi4(beta):
    def neg(z):
        w = np.exp(z - z.max()); w /= w.sum()
        return -(np.sum(np.sqrt(w*beta))**4 / (1 + 2*np.sum(w*w)))
    r = minimize(neg, np.log(beta + 1e-300) * 0.5, method='L-BFGS-B'); return -r.fun
def F(n): return (n*(n+2))**0.25 * math.sqrt(2)*math.exp(gammaln((n+1)/2)-gammaln(n/2)) / n
def limit_bound4(m, q):
    S = 1 - m
    o = lambda v: (1+2*v[0]**2+2*v[1]**2)*(m/(1+2*abs(v[0]))+S*q/(1+2*abs(v[1]))+S*(1-q))**2 if abs(v[0])+abs(v[1])<=1 else 9
    return min(minimize(o, [x, y], method='Nelder-Mead').fun for x in (.1,.4) for y in (0,.2))
worst_ratio = (0,None); viol_h = viol_d = 0; worst_slack = (9,None); cnt=0
for trial in range(150):
    n = int(rng.choice([37, 40, 60, 100, 200]))
    m = rng.uniform(0.25, 0.8)
    k = int(rng.integers(1, n))
    tail = rng.dirichlet(np.ones(k) * rng.choice([0.05, 0.3, 1, 5])) * (1 - m)
    if tail.max() > m: continue
    cnt+=1
    beta = np.concatenate([[m], tail, np.zeros(n - 1 - k)])
    S = 1 - m; q = math.sqrt(np.sum(tail**2)) / S
    hb, hg = h_true(beta), h_gamma(m, 1/q**2)
    p4, L4 = Phi4(beta), limit_bound4(m, q)
    if hg > hb + 1e-9: viol_h += 1
    if p4 > L4 + 1e-9: viol_d += 1
    ratio = F(n) * p4**0.25 / hb
    if ratio > worst_ratio[0]: worst_ratio = (ratio, (n, round(m,3), k, round(q,3)))
    sl = hg**4 - F(37)**4 * L4
    if sl < worst_slack[0]: worst_slack = (sl, (round(m,3), round(q,3)))
print(dict(samples=cnt, gamma_lower_violations=viol_h, dual_limit_violations=viol_d,
           max_true_ratio=worst_ratio, min_sandwich_slack=worst_slack))
# Structured adversary: beta = (m, b, k equal entries), n = 37, grid over (m, b, k)
best=(0,None)
for m in np.linspace(0.25,0.8,12):
  for frac in np.linspace(0,1,9):
    for k in (1,2,3,5,10,20,35):
      S=1-m; b=frac*S
      if b>m or (k==0): continue
      rest=(S-b)/k
      if rest>m: continue
      beta=np.array([m,b]+[rest]*k+[0]*(35-k)); beta=beta[beta>0]
      r=F(37)*Phi4(beta)**0.25/h_true(beta)
      if r>best[0]: best=(r,(round(m,3),round(b,3),k))
print("structured n=37 max ratio:",best)
