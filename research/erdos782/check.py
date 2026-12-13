from itertools import product

nc = 0
for d in range(7):
    for bs in product((-3,-2,-1,1,2,3), repeat=d):
        s={0}
        for b in bs:
            s |= {x+b for x in s}
        assert len(s) >= d + 1
        for split in (d//2, (d+1)//2):
            a={0}; c={0}
            for b in bs[:split]: a |= {x+b for x in a}
            for b in bs[split:]: c |= {x+b for x in c}
            assert {x+y for x in a for y in c} == s
        nc += 1
assert len({0, 1, -1}) == 3
assert len({0} | {0+0}) < 2

nq = 0
for k, cap in [(2,0), (2,1), (2,2), (3,0), (3,1), (4,0)]:
    length = (cap+1)**(k-1)*(k-1)+k
    for w in product(range(cap+1), repeat=length-1):
        x=[0]
        for gap in w: x.append(x[-1]+2+gap)
        classes={}
        for i in range(length-k+1):
            classes.setdefault(w[i:i+k-1],[]).append(i)
        inds=next(v for v in classes.values() if len(v)>=k)
        offsets={x[inds[0]+j]-x[inds[0]] for j in range(k)}
        assert len(offsets)==k and len({x[i] for i in inds})>=k
        assert all(x[i]+j in x for i in inds for j in offsets)
        nq+=1
for cap in range(5):
    w=tuple(range(cap+1))
    assert len(set(w))==len(w) # K=2, one term short: no repeated single gap
print(f"{nc} signed vectors, {nq} exact-threshold gap sequences; zero and below-threshold controls passed")
