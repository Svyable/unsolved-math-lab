"""Exact free-group identity certificates for square-relator exchange.
Words are tuples of signed generator indices. No dependencies.
"""

def inv(w):
    return tuple(-i for i in reversed(w))


def mul(*words):
    out = []
    for w in words:
        for i in w:
            if out and out[-1] == -i:
                out.pop()
            else:
                out.append(i)
    return tuple(out)


def power(w, n):
    return mul(*([w if n >= 0 else inv(w)] * abs(n)))


def psi(w):
    return tuple(-i for i in w)


def delta(w):
    return mul(inv(w), psi(w))


def test():
    d,e=(1,),(2,)
    R=power(mul(d,e),2)
    S=power(mul(d,d,e),2)
    assert power(e,-2)==mul(inv(R),inv(d),S,inv(R),d)
    assert S==mul(d,R,power(e,-2),inv(d),R)
    u,w=(1,2,-1,3),(4,-2,4)
    d=delta(u); e=mul(psi(w),inv(w))
    assert delta(inv(d))==power(d,2)
    for h,prefix in [(mul(u,w),d),(mul(inv(d),w),power(d,2)),(w,())]:
        assert mul(w,power(delta(h),2),inv(w))==power(mul(prefix,e),2)
    a,b,c,d=(1,),(2,),(3,),(4,)
    h=mul(a,b)
    j=mul(inv(delta(h)),c); h=mul(h,c)
    k=mul(inv(delta(h)),d); h=mul(h,d)
    assert h==(1,2,3,4)
    assert j==(2,1,1,2,3)
    assert k==(3,2,1,1,2,3,4)
    assert tuple(i for i in h if abs(i)<=2)==(1,2)
    assert mul(b,delta((1,2)),inv(b))==(-1,-1,-2,-2)
    print('PASS: two exact free-word identities, twisted cocycle, four-factor inflation, triangle relator')


if __name__=='__main__':
    test()
