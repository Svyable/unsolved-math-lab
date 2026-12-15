def w(r,n):
    v=1
    while r and n%2==0:
        v+=1;n//=2;r-=1
    return v

def budget(r,n,a):
    return sum((a+2*j)*(n>>j) for j in range(r+1))

def require(ok,tag):
    if not ok: raise AssertionError(tag)

if __name__=='__main__':
    ids=delays=0
    for r in range(13):
        s=[0]*5
        for n in range(1,1001):
            u=w(r,n)
            for b in range(5):
                s[b]+=u*u+b*u
                require(s[b]==budget(r,n,b+1),('weighted identity',r,n,b));ids+=1
            require(s[0]<=6*n,('square bound',r,n))
            for d in range(r+1):
                if n%2**d==0:
                    require(d+1<=u,('delay bound',r,n,d));delays+=1
    print(f'PASS: {ids} exact weighted floor identities; {delays} divisor-to-delay bounds')
