from itertools import combinations

def ladder(q, a, n):
    return sum((a + q*i)**2 for i in range(n))

def check():
    bound_checks = gap_checks = strict_improvements = 0
    for mask in range(1 << 8):
        A = [i+1 for i in range(8) if mask >> i & 1]
        D = {b-a for a,b in combinations(A,2)}
        for q in range(1,6):
            missing = [h for h in range(1,16) if q*h not in D]
            for m in range(1,6):
                hs = missing[:m]
                assert len(hs) == m
                moment = q*q*sum(h*h for h in hs)
                for B in range(11):
                    holes = sum(d not in D for d in range(1,B+1))
                    n = max(0,m-holes)
                    improved = ladder(q,B+1,n)
                    assert n*(B+1)**2 <= improved <= moment
                    bound_checks += 1
                    strict_improvements += improved > n*(B+1)**2
                    H = B+5
                    weight = sum(H-d for d in range(1,H+1) if d not in D)
                    for r in range(m+1):
                        if moment < ladder(q,B+1,m-r):
                            assert r < holes
                            assert (r+1)*(H-B) <= weight
                            gap_checks += 1
    print(f'ladder bounds: {bound_checks}; strict gains: {strict_improvements}; inverse weighted gaps: {gap_checks}')
    assert bound_checks == 70400 and gap_checks > 0 and strict_improvements > 0

if __name__ == '__main__':
    check()
