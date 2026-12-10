def test(p,A,B,C,K):
    f=[(A*i*i+B*i+C)%p for i in range(p)]
    cols=[]
    for k in range(1,K+2):
        d={k*p+f[i+k]-f[i]:(i,i+k) for i in range(p-k)}
        assert len(d)==p-k
        cols.append(d)
    seen=set(); hit=set(); loads=[0]*p; res=[]
    for k in range(1,K+1):
        l=k+1; U,V=cols[k-1:k+1]; common=U.keys()&V.keys()
        assert not common&seen
        seen.update(common)
        res.append(len(common))
        for d in common:
            u,v=U[d],V[d];a=d-k*p
            assert 0<a<p
            for pair in [u,v]:
                assert pair not in hit
                hit.add(pair)
            cv=pow(4,-1,p)*A*(k**4-l**4)+(k*k-l*l)*(C-B*B*pow(4*A,-1,p))
            assert (2*k*k*f[u[0]]-2*l*l*f[v[0]]-(l*l-k*k)*a-2*cv)%p==0
            for i in set(u+v):loads[i]+=1
    assert max(loads)<=2*(K+1)
    return res
checks=0
for p in [7,11,13,17,19,23,29]:
    for A in range(1,p):
        for B in range(0,p,3):
            for C in [0,1,p-1]:
                checks+=sum(test(p,A,B,C,4))
print(f'{checks} exact carry-owner checks')
for p in [1009,10007,100003]:
    print(p,test(p,1,0,0,8))
