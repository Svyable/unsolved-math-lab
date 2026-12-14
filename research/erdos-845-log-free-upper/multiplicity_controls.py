from itertools import product
from collections import Counter
from math import prod

def require(ok, tag):
    if not ok:
        raise AssertionError(tag)

def main():
    cases=rows=comparisons=endpoints=0
    for L in range(7):
        for ms in product((1,3,5),repeat=L):
            w=[2**L]
            for m in ms:
                require(w[-1]*m%2==0,'integer mesh')
                w.append(w[-1]*m//2)
            D=min(w);Q=w[0]*prod(ms)
            c=[1]; paths=[0]; oldf=[D*prod(ms)]; oldE=w[0]*D*prod(ms)**2
            for t,m in enumerate(ms):
                nc=[sum(c[j:j+m]) for j in range(0,len(c),m) for _ in (0,1)]
                paths=[v for i in paths for v in (2*(i//m),2*(i//m)+1)]
                ref=Counter(paths)
                require(all(ref[i]==n for i,n in enumerate(nc)) and sum(nc)==2**(t+1),'explicit paths')
                comparisons+=len(nc)
                require(len(nc)<=2**(t+1) and max(paths)<2**(t+1),'support')
                s=prod(ms[t+1:]);f=[D*s*x for x in nc]
                E=w[t+1]*D*s*s*sum(x*x for x in nc)
                require(all(m*x==sum(oldf[(i//2)*m:(i//2+1)*m]) for i,x in enumerate(f)),'average')
                require(sum(f)*w[t+1]==D*Q and D*E==w[t+1]*sum(x*x for x in f),'mass and energy')
                require(E<=oldE and f[0]<=oldf[0],'monotone energy and peak')
                c=nc;oldf=f;oldE=E;rows+=1
            require(Q==2**L*w[-1],'terminal mesh')
            for n in range(len(c)+2):
                A=sum(c[:n])
                require((L+1)*(D*A)**2<=3456*(n*2**L*w[-1])**2,'terminal prefix bound')
                endpoints+=1
            cases+=1
    print(f'PASS: {cases} schedules; {rows} exact count transitions; {comparisons} cell counts versus explicit paths; {endpoints} terminal prefix bounds')

if __name__=='__main__':
    main()
