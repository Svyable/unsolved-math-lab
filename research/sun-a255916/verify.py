import numpy as np, time
N=20_000_000
t0=time.monotonic()
t=np.arange(2*int(N**.5)+2,dtype=np.int64); t=t*(t+1)//2; t=t[t<=N]
g=np.arange(-int(N**.5)-1,int(N**.5)+2,dtype=np.int64); g=g*(3*g-1)//2; g=np.sort(g[g<=N])
b=np.zeros(N+1,dtype=bool)
for a in g:
    b[a+t[:np.searchsorted(t,N-a,side='right')]]=True
remaining=np.flatnonzero(~b)
print('bound',N,'binary count',int(b.sum()),'G count',len(g),'T count',len(t),flush=True)
last=[]
for y in range(1,N+1):
    p=y*(55*y-53)//2
    if p>N or not len(remaining): break
    valid=remaining>=p
    covered=np.zeros(len(remaining),dtype=bool)
    covered[valid]=b[remaining[valid]-p]
    if covered.any(): last=(y,int(covered.sum()),remaining[covered][-10:].tolist())
    remaining=remaining[~covered]
    if y in [1,2,5,10,20,50,100] or len(remaining)<10: print('y',y,'remaining',len(remaining),'examples',remaining[:10].tolist(),flush=True)
print('last',last,'exceptions',len(remaining),'seconds',time.monotonic()-t0,flush=True)
