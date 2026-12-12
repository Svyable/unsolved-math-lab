"""Exact finite checks for the arbitrary-modulus bridge. No tail theorem inferred."""
from collections import Counter
from math import gcd, isqrt, prod

def require(ok, message):
    if not ok:
        raise AssertionError(message)

def primes(t):
    return [p for p in range(2, t) if all(p % d for d in range(2, isqrt(p)+1))]

def cap(p, t):
    q = p
    while q < t:
        q *= p
    return q

def setup(t):
    blocks = [(p, cap(p, t)) for p in primes(t)]
    Q = prod(b for _, b in blocks)
    crt = [(p, b, Q//b, pow(Q//b, -1, b)) for p, b in blocks]
    return Q, crt

def retract(x, a, q, Q, crt):
    value = 0
    for _, b, step, inv in crt:
        r = gcd(b, q)
        target = r*((x % b)//r) + a % r
        value += target * step * inv
    return value % Q

def threshold_count(n, t, M, z):
    return sum(gcd(n+i, M) >= z for i in range(1, t+1))

fiber_cases = 0
promotion_cases = 0
tax_cases = 0
for t in range(2, 7):
    Q, crt = setup(t)
    q_cases = sorted({1, 2, 3, 4, 5, 8, 9, 25, 27, Q, 2*Q, Q+1})
    for q in q_cases:
        for a in sorted({0, 1, q-1}):
            g = gcd(Q, q)
            period = Q//g
            direct = {(a+q*k) % Q for k in range(period)}
            coupled = [retract(x, a, q, Q, crt) for x in range(Q)]
            require(Counter(coupled) == Counter({r:g for r in direct}),
                    ("conditioning fibers", t, q, a))
            for y in sorted({2, max(2, t//2), t}):
                relevant = [(p,b) for p,b,_,_ in crt if p >= y]
                M = prod(b for _,b in relevant)
                changed = [p for p,_ in relevant if q % p == 0]
                tax = sum((t+p-1)//p for p in changed)
                for x,n2 in enumerate(coupled):
                    old = threshold_count(x,t,M,t)
                    new = threshold_count(n2,t,M,t)
                    require(abs(new-old) <= tax, ("modulus tax",t,q,a,y,x))
                    tax_cases += 1
            fiber_cases += 1
    # All endpoints, all replacement coordinates, every threshold through t+1.
    if t <= 5:
        for p,b,step,inv in crt:
            M = Q//b
            budget = (t+p-1)//p
            for n in range(Q):
                for r in range(b):
                    m = (n + ((r-n)*inv % b)*step) % Q
                    require(n % M == m % M, ("retained coordinate",t,p,n,m))
                    for z in range(1,t+2):
                        old = threshold_count(n,t,Q,z)
                        new = threshold_count(m,t,Q,z)
                        base = threshold_count(n,t,M,z)
                        old_supply = sum((n+i)%p == 0 for i in range(1,t+1))
                        new_supply = sum((m+i)%p == 0 for i in range(1,t+1))
                        require(base <= old <= base+old_supply,
                                ("old promotion",t,p,n,z))
                        require(base <= new <= base+new_supply,
                                ("new promotion",t,p,m,z))
                        require(new <= old+new_supply and old <= new+old_supply,
                                ("directional promotion",t,p,n,m,z))
                        require(abs(new-old) <= budget, ("sharp budget",t,p,n,m,z))
                        promotion_cases += 1
    print(f"t={t} Q={Q}: progression fibers and prime influence PASS")

# Actual CRT coefficient-one witness.
old = [gcd(35+i,36) for i in range(1,5)]
new = [gcd(26+i,36) for i in range(1,5)]
require(old == [36,1,2,3] and new == [9,4,1,6], "sharpness windows")
require(35%9 == 26%9 and sum(x>=4 for x in new)-sum(x>=4 for x in old)==2,
        "ceil(t/p) is attained")
# Partial powers must remain random in their unconditioned digits.
Q,crt=setup(4)
image={retract(x,0,2,Q,crt)%4 for x in range(Q)}
require(image=={0,2}, "partial p-power must not be frozen")
# Prime factors outside the period cost nothing.
require({retract(x,1,5,Q,crt) for x in range(Q)}==set(range(Q)),
        "coprime-modulus null control")
# Budget-free uniform progression convergence is false.
for t in range(3,9):
    Q,_=setup(t)
    target=t-1 if t in primes(t+1) else t
    for k in range(4):
        require(len({gcd(k*Q+i,Q) for i in range(1,t+1)})==target,
                ("full-period progression falsifier",t,k))
# Ordinary floor(t/p) is too small for a displaced short interval.
require(sum((2+i)%3==0 for i in range(1,2))==1 and 1//3==0, "floor falsifier")
print(f"PASS: {fiber_cases} exact fiber laws; {tax_cases} coupled tax checks; "
      f"{promotion_cases} exhaustive single-coordinate threshold checks; "
      "arithmetic sharpness, partial powers, null control and falsifiers")
