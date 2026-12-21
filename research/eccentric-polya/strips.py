"""Exact polynomial trial bounds on seven closed strips. Python 3.10+."""
from functools import cache
from math import comb, lcm

Q = 100000
strips = [(11,56000,56200), (13,52400,53600), (13,62200,63000),
          (17,70600,71000), (19,66100,66800), (19,73100,73400),
          (79,83272,83278)]

def certify(k, l, h, center, err):
    # Coordinates in units 1/(2Q). Integrate over outer minus a fixed disk.
    q = 2*Q
    big, small = 2*h+err, 2*l-err
    if small <= 0:
        return False
    degree = {11:6,13:7,17:9,19:10,79:30}[k]
    basis = [(max(m,0)+j,max(-m,0)+j)
             for m in range(-degree,degree+1) for j in range(3 if k==79 else 2)]
    size = len(basis)
    power = 2*max(a+b for a,b in basis)+2
    den = lcm(*range(1,power+1))
    unit = den*q**power
    @cache
    def moment(a,b,r):
        if a < b:
            return moment(b,a,r)
        if b < 0:
            return 0
        return (unit//(a+1) if a==b else 0) - q**(power-a-b-2)*sum(
            comb(a,i)*comb(b,i)*center**(a+b-2*i)*r**(2*i+2)*(den//(i+1))
            for i in range(b+1))
    def entry(a,b,c,d):
        value = (4*k*q*q*moment(a+d,b+c,big)
                 -2*(q*q-4*l*l)*(a*c+b*d)*moment(a+d-1,b+c-1,small))
        return (value << 120)//(unit*q*q)
    M = [[entry(a,b,c,d) for c,d in basis] for a,b in basis]
    for i in range(size):
        M[i][i] -= size
    # Keep a lower matrix in Loewner order. A positive pivot pays one mode.
    paid = 0
    while M:
        n = len(M)
        j = max(range(n),key=lambda i:abs(M[i][i]))
        row = M.pop(j)
        p = row.pop(j)
        if p == 0:
            return False
        paid += p > 0
        if paid > k:
            return True
        for i,R in enumerate(M):
            R.pop(j)
            v = row[i]
            for z in range(i+1):
                R[z] += (-v*row[z])//p
            R[i] -= n
        for i,R in enumerate(M):
            for z in range(i):
                M[z][i] = R[z]
    return False

def cover(k,l,h,a,b):
    if certify(k,l,h,a+b,b-a):
        return 1
    m = (a+b)//2
    if not a<m<b:
        raise ArithmeticError((k,l,h,a,b))
    return cover(k,l,h,a,m)+cover(k,l,h,m,b)

if __name__ == '__main__':
    for k,l,h in strips:
        print(k,l,h,cover(k,l,h,0,Q-l),flush=True)
