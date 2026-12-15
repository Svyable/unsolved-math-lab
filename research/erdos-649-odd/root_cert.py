"""Check every computed positive Pell unit is primitive by exact prime-root brackets.
Does not trust continued fraction minimality. Uses the classical positive-generator
Pell theorem and coordinate monotonicity.
"""
from pell_rank_verify import PRIMES, fundamental, req, strip
from math import isqrt
import json

def primes(n):
    s=bytearray(b'\x01')*(n+1)
    if n>=0:s[0]=0
    if n>=1:s[1]=0
    for p in range(2,isqrt(n)+1):
        if s[p]: s[p*p:n+1:p]=b'\x00'*((n-p*p)//p+1)
    return [i for i,z in enumerate(s) if z]

def V(a,n):
    # (V_m, V_{m+1}) computed by binary doubling; V_0=1,V_1=a.
    x,y=1,a
    for bit in bin(n)[2:]:
        c=2*x*x-1;d=2*x*y-a;e=2*y*y-1
        x,y=(c,d) if bit=='0' else (d,e)
    return x

def root_floor(n,k):
    lo=1<<(max(0,(n.bit_length()-1)//k))
    hi=1<<((n.bit_length()+k-1)//k)
    while lo+1<hi:
        m=(lo+hi)//2
        if pow(m,k)<=n:lo=m
        else:hi=m
    return hi if pow(hi,k)<=n else lo

def root_bracket(x,k):
    # Estimate the root, then verify both exact consecutive comparisons.
    z=max(1,root_floor(2*x,k)//2)
    while z>1 and V(z,k)>x:z-=1
    while V(z+1,k)<x:z+=1
    req(V(z,k)<x<V(z+1,k),('proper power',x,k,z))
    return z

def main():
    ps=PRIMES[:11]
    ds=[1]
    for p in ps:ds += [p*d for d in ds]
    roots=0;max_exponent=0;rows=0;min_unit=0;all_cfs=0;skipped=0
    for D in sorted(ds)[1:]:
        x,y,j=fundamental(D);all_cfs+=j
        B=x.bit_length()-1
        for k in primes(B):
            z=root_bracket(x,k)
            roots+=1;max_exponent=max(max_exponent,k)
            if z==1:min_unit+=1
        rows+=1
        skipped+=int(strip(y,ps)[0]!=1)
    print(json.dumps(dict(classes=rows,prime_root_brackets=roots,maximum_prime_exponent=max_exponent,
        below_first_root=min_unit,cf_steps=all_cfs,rejected_y=skipped)))
if __name__=='__main__':main()
