from math import gcd, isqrt

def require(ok, label):
    if not ok:
        raise ValueError(label)

def verify(x,y,z,t):
    require(x**3+y**3==z**3+t**3,"cube")
    k=(x+y-z-t)//6
    B,C,D=x-y,z+t,z-t
    a=D*D-6*k*C-36*k*k-B*B
    require(k>0 and a>0 and a*C==6*k*(B*B+12*k*k),"frame")
    require(a*D*D-(a+36*k*k)*B*B==a*a+36*k*k*a+432*k**4,"correct Pell")
    if k>1:
        require(a*D*D-(a+36*k*k)*B*B!=a*a+36*k*k*a+432*k**3,"printed falsifier")
    g=gcd(6*k,C)
    h=6*k//g
    require(a%h==0 and (a//h)*C==g*(B*B+12*k*k),"gcd")
    return k,g

for n in range(4,1004):
    x,y,z,t=n**3+n*n+3*n,n**3-n*n+3*n,n**3+2*n*n+3,n**3-2*n*n-3
    k,g=verify(x,y,z,t)
    require(k==n and g==2*n*gcd(n*n,3),"seed gcd")
    if n%3:
        require(gcd(gcd(x,y),gcd(z,t))==1,"primitive seed")

count=0
for T in range(1,24):
    seen=set()
    G=T
    for g in range(1,G+1):
        for h in range(1,6*T//g+1):
            for b in range(1,g*T+1):
                code=(g-1,g*(h-1)+(b-1)%g,(b-1)//g)
                require(0<=code[0]<G and 0<=code[1]<6*T and 0<=code[2]<T,"box")
                require(code not in seen,"injectivity")
                seen.add(code)
                count+=1
    require(len(seen)<=6*T*T*G,"cardinal")
print(f"PASS: 1000 Euler/Binet seeds, {count} packing triples; exact integer checks only")
