from itertools import product
from math import prod

def require(ok, tag):
    if not ok: raise AssertionError(tag)

def scan(ms,n):
    for r,m in enumerate(ms):
        if n%m: return r,n
        n=2*(n//m)
    return None

def main():
    traces=active=deadlines=0
    for L in range(6):
        for ms in product((1,3,5),repeat=L):
            widths=[2**L]
            for m in ms:
                require(widths[-1]*m%2==0,'integer mesh')
                widths.append(widths[-1]*m//2)
            D=min(widths)
            for n in range(1,31):
                N=(n*widths[0]+D-1)//D
                z=n; expected=None
                for r in range(L+1):
                    require(z*prod(ms[:r])==2**r*n,'trace alignment')
                    require(z%2**r==0,'delay divisor')
                    require(z*widths[r]==n*widths[0] and 0<z<=N,'physical position')
                    traces+=1
                    if r==L: break
                    if z%ms[r]: expected=(r,z); active+=1; break
                    z=2*(z//ms[r])
                require(scan(ms,n)==expected,'first active')
                if N<2**L:
                    require(expected is not None,'forced active'); deadlines+=1
    require(scan([1,1,3],1)==(2,4),'first active fixture')
    require(scan([2,2,2],2) is None,'even multiplier falsifier')
    print(f'PASS: {traces} inactive-prefix invariants; {active} first-active events; {deadlines} forced-active deadlines; 2 controls')
if __name__=='__main__': main()
