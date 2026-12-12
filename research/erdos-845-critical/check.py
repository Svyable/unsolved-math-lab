"""Exact finite controls for the critical smooth-sum window argument."""
from math import isqrt


def require(condition, detail):
    if not condition:
        raise AssertionError(detail)


def window(p, t):
    out = []
    x = 1
    while x < p*t:
        v = x
        while v < t:
            v *= p
        out.append(v)
        x *= 2
    return out


def subset_sums(bs):
    out = [0]
    for b in bs:
        out += [x+b for x in out]
    return out


def band_controls(p, T):
    k = len(window(p, T))
    K = len(window(p, 2*T))
    q = isqrt(K)
    q += q*q != K
    H = 2*p*T*q
    old = None
    selected = []
    for t in range(T, 2*T+1):
        b = window(p, t)
        center2 = sum(b)
        if old is not None:
            require(0 <= center2-old <= 4*p*T, (p,T,t, 'jump'))
        old = center2
        if not selected or center2-selected[-1][0] >= 6*H:
            selected.append((center2, b))
    require(K == k+1, (p,T,'doubling cardinality'))
    require(16*p*q*len(selected) >= k, (p,T,'band count'))
    count = 0
    all_seen = set()
    for center2, b in selected:
        sums = subset_sums(b)
        require(len(set(sums)) == len(sums), (p,T,'sum injection'))
        close = [v for v in sums if v > 0 and abs(2*v-center2) <= 2*H]
        require(2*len(close) >= len(sums), (p,T,'concentration'))
        require(all(v <= 2*p*T*K for v in close), (p,T,'cap'))
        require(not all_seen.intersection(close), (p,T,'disjoint bands'))
        all_seen.update(close)
        count += len(close)
    require(32*q*count >= T*k, (p,T,'finite lower bound'))
    return count, len(selected)


def main():
    windows = residues = bands = 0
    for p in (3,5,7,9,11):
        for t in range(1,501):
            b = window(p,t)
            require(all(t <= v < p*t for v in b), (p,t,'range'))
            require(all(v % (2**a) == 0 and (v//(2**a))%2 == 1 for a,v in enumerate(b)), (p,t,'valuation'))
            require(set(2*v for v in b) < set(window(p,2*t)), (p,t,'doubling'))
            require(len(window(p,2*t)) == len(b)+1, (p,t,'doubling cardinality'))
            windows += 1
            if t <= 100:
                s = subset_sums(b)
                require(len(set(v % (2**len(b)) for v in s)) == len(s), (p,t,'residue bijection'))
                residues += 1
        for T in (1,2,4,8,16,32,64,128,256,512,1024):
            band_controls(p,T)
            bands += 1
    require(window(2,2) == [2,2], 'even-p valuation falsifier')
    require(len(set(v % 4 for v in subset_sums([1,3]))) < 4, 'closed-window residue falsifier')
    require(2**0*3**1 == 3 and 2**1*3**0 == 2, 'small exact control')
    print(f'PASS: {windows} windows, {residues} residue bijections, {bands} band replays; closed-window falsifier.')


if __name__ == '__main__':
    main()
