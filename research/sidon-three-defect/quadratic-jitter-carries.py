from fractions import Fraction as F

def clip(poly, A,B,C):
    out=[]
    for x,y in zip(poly,poly[1:]+poly[:1]):
        v=A*x[0]+B*x[1]-C
        w=A*y[0]+B*y[1]-C
        if v<=0:out.append(x)
        if (v<0<w) or (w<0<v):
            t=v/(v-w)
            out.append(tuple(a+t*(b-a) for a,b in zip(x,y)))
    return out

def area(p):
    return abs(sum(x[0]*y[1]-x[1]*y[0] for x,y in zip(p,p[1:]+p[:1])))/2 if p else F(0)

def region(alpha):
    ans=F(0); row=[]
    # Coordinates s=j/p, v=residue of j^2/p; a=4s-b.
    for b in range(4):
        part=F(0)
        for k in range(12):
            p=[(F(0),F(0)),(F(1),F(0)),(F(1),F(1)),(F(0),F(1))]
            for A,B,C in [(-4,0,-b),(4,0,b+1),(-4,-1,-1-b),
                          (-6,-4,alpha-k),(10,4,k+1+b-alpha)]:
                p=clip(p,A,B,C)
            part+=area(p)
        ans+=part;row.append(part)
    return ans,row

for d in range(25):
    assert region(F(d,24))[0]==F(1,6)
def count(p,A=1,B=0,C=0):
    f=[(A*i*i+B*i+C)%p for i in range(p)]
    U={p+f[i+1]-f[i] for i in range(p-1)}
    V={2*p+f[i+2]-f[i] for i in range(p-2)}
    assert len(U)==p-1 and len(V)==p-2
    cyc=0; linear=0
    for j in range(p):
        d=(4*A*(j+1)+2*B)%p
        i=((d-A-B)*pow(2*A,-1,p))%p
        ui,uj=f[i],f[j]
        w=(A*pow(4,-1,p))%p
        assert (f[(i+1)%p]-ui)%p==(f[(j+2)%p]-uj)%p==d
        assert (ui-4*uj-(6*A*j+(3*B)+9*w-3*(C-B*B*pow(4*A,-1,p))))%p==0
        if ui+d<p<=uj+d:
            cyc+=1
            linear+=int(i<p-1 and j<p-2)
    assert linear==len(U & V)
    assert 0<=cyc-linear<=3
    return linear
checks=0
for p in [5,7,11,13,17,19,23]:
    for A in range(1,p):
        for B in range(p):
            for C in range(0,p,3):
                count(p,A,B,C); checks+=p
print(f'{checks} exact modular owner checks; 25 exact torus area controls')
for p in [1009,1013,10007,10009,100003,100019]:
    print(p,count(p))
