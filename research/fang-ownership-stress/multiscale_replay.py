"""Independent integer replay of the multiscale moment envelope."""
from itertools import combinations

def ladder(q, a, n):
    return sum((a+q*j)**2 for j in range(n))

def certified(q, B, hs):
    budget = q*q*sum(h*h for h in hs)
    return next((r+1 for r in range(len(hs)-1,-1,-1)
                 if budget < ladder(q,B+1,len(hs)-r)),0)

def audit():
    cases = stronger = 0
    for mask in range(256):
        A = [i+1 for i in range(8) if mask >> i & 1]
        D = {b-a for a,b in combinations(A,2)}
        certs = [(q,[h for h in range(1,20) if q*h not in D][:4])
                 for q in range(1,5)]
        fs = [[certified(q,B,hs) for B in range(12)] for q,hs in certs]
        f = [max(g[B] for g in fs) for B in range(12)]
        actual = [sum(d not in D for d in range(1,B+1)) for B in range(12)]
        assert all(a<=b for a,b in zip(f,actual))
        for H in range(1,13):
            combined = sum(f[:H])
            best_modulus = max(sum(g[:H]) for g in fs)
            best_cutoff = max(f[B]*(H-B) for B in range(H))
            true = sum(H-d for d in range(1,H+1) if d not in D)
            assert sum(actual[:H]) == true
            assert max(best_modulus,best_cutoff) <= combined <= true
            cases += 1
            stronger += combined > max(best_modulus,best_cutoff)
    assert cases==3072 and stronger>0
    D={b-a for a,b in combinations([1,2,6,8],2)}
    assert len(D)==6
    fs=[[certified(q,B,hs) for B in range(9)]
        for q,hs in [(1,[3,8,9,10]),(3,[1,3,4,5])]]
    assert all(q*h not in D for q,hs in [(1,[3,8,9,10]),(3,[1,3,4,5])] for h in hs)
    f=[max(x,y) for x,y in zip(*fs)]
    assert [sum(g) for g in fs]==[4,4]
    assert sum(f)==5 and max(f[B]*(9-B) for B in range(9))==4
    assert sum(9-d for d in range(1,10) if d not in D)==7
    print(f'{cases} multiscale checks; {stronger} strict gains over both baselines')

if __name__ == '__main__':
    audit()
