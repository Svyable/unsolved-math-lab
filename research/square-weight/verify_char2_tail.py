from itertools import product
from functools import reduce

def exponent_checks(n=100):
    count=0
    for d in range(3,n+1):
      for r in range((d+3)//4,d//2+1):
        s=d-2*r; D=2*r*(d-r)
        for a in range(r//2+1):
          for b in range(s//2+1):
            L=r*r+2*b*(r-s+b)+2*a*(s-2*b)
            sq=(2*b+r-s)**2; extra=4*a*(s-2*b)
            assert 2*L==2*r*r-(s-r)**2+sq+extra
            assert 16*L-(4*D-d*d)==(2*r-s)*(2*r+7*s)+8*sq+8*extra
            assert 2*L>=r*r and 32*L>=d*d and L>=1
            exponent=4*D-d*d+1-19*L
            assert exponent<=-2 and 32*exponent<=32-3*d*d
            count+=1
    return count

def mm(A,B):
    d=len(A)
    return tuple(reduce(int.__xor__,(B[j] for j in range(d) if (row>>j)&1),0) for row in A)

def rank(A):
    rows=list(A); r=0
    for i in range(len(rows)):
        j=next((j for j in range(r,len(rows)) if rows[j]>>i&1),None)
        if j is None:continue
        rows[r],rows[j]=rows[j],rows[r]
        for j in range(r+1,len(rows)):
            if rows[j]>>i&1:rows[j]^=rows[r]
        r+=1
    return r

def matrix_checks():
    cases=[]
    for d in range(2,5):
      zero=(0,)*d
      allsq=[(A,rank(A)) for A in product(range(1<<d),repeat=d) if mm(A,A)==zero]
      for r in range(1,d//2+1):
        s=d-2*r
        N=tuple(1<<(r+s+i) if i<r else 0 for i in range(d))
        c=sum(1 for A,k in allsq if mm(A,N)==mm(N,A))
        same=sum(1 for A,k in allsq if k==r and mm(A,N)==mm(N,A))
        L=min(r*r+2*b*(r-s+b)+2*a*(s-2*b) for a in range(r//2+1) for b in range(s//2+1))
        assert c<=16*(r//2+1)*(s//2+1)*2**(2*r*(d-r)-L)
        cases.append((d,r,c,same,L))
    return cases

if __name__=='__main__':
    count=exponent_checks()
    assert count==155361
    print('Exponent cases:',count)
    cases=matrix_checks()
    assert cases==[(2,1,2,1,1),(3,1,6,5,1),(4,1,44,25,1),(4,2,28,18,4)]
    print('d,r,all commuting square-zero,rank-r commuting,loss:',cases)
