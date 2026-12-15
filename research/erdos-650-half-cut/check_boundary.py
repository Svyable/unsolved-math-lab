"""Independent integer-window controls for boundary charging.

Diagnostic evidence, not a premise of the Lean declarations.
"""
from itertools import product


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def geometry(N, k, A):
    G = {b for b in range(k + 1, k + 3 * N) if any(b % a == 0 for a in A)}
    L = {b for b in G if b < k + N}
    ML = {b for b in G if k + N <= b < k + 2 * N}
    M = {b for b in G if k + N < b <= k + 2 * N}
    R = {b for b in G if k + 2 * N < b}
    T = A - {N}
    left = {(((k + N - 1) // a) * a, ((k + N - 1) // a + 1) * a) for a in T}
    right = {(((k + 2 * N) // a) * a, ((k + 2 * N) // a + 1) * a) for a in T}
    require(len(left) == len(T) == len(right), "gap recovers the actual stride")
    require(left <= set(product(L, ML)), "shifted first cut enters its actual rectangle")
    require(right <= set(product(M, R)), "second cut enters its actual rectangle")
    if k + N in G:
        require(len(T) + len(L) <= len(L) * len(ML), "first boundary defect")
        if L:
            u0 = min(L)
            charges = [(u0, 2 * (k + N) - u) if (u, k + N) in left
                       else (u, k + N) for u in L]
            require(len(set(charges)) == len(L), "left charges are distinct")
            require(set(charges) <= set(product(L, ML)) - left, "left charges are actual holes")
    if k + 2 * N in G:
        require(len(T) + len(R) <= len(M) * len(R), "second boundary defect")
        if R:
            z0 = max(R)
            charges = [(2 * (k + 2 * N) - z, z0) if (k + 2 * N, z) in right
                       else (k + 2 * N, z) for z in R]
            require(len(set(charges)) == len(R), "right charges are distinct")
            require(set(charges) <= set(product(M, R)) - right, "right charges are actual holes")
    if N in A and k % N == 0:
        require(len(ML) == len(M), "exchange of present boundary marks")
        require(len(A) - 1 <= len(L) * (len(M) - 1), "aligned first capacity")
        require(len(A) - 1 <= (len(M) - 1) * len(R), "aligned second capacity")
    if k+N in G and L and len(R)<=len(L) and len(T)+len(L)==len(L)*len(ML):
        require(len({v for v in ML if 2*v>=2*k+3*N})<=1, 'far half at left saturation')
    if k+2*N in G and R and len(L)<=len(R) and len(T)+len(R)==len(M)*len(R):
        require(len({v for v in M if 2*v<=2*k+3*N})<=1, 'far half at right saturation')
    if len(A) <= 13 and {k + N, k + 2 * N} <= G:
        require(len(A) <= len(G), 'two-cut thirteen-point neighborhood bound')
    return G, L, ML, M, R, T


def main():
    count = 0
    for N in range(1, 11):
        for mask in range(1 << N):
            A = {a for a in range(1, N + 1) if mask & (1 << (a - 1))}
            for k in range(3 * N + 1):
                geometry(N, k, A)
                count += 1
    require(count == 57348, "exhaustive control count")
    geometry(26, 26, set(range(13, 26)))
    # Direct matching replay via augmenting paths. Include absent and unaligned cuts.
    def match(A,k,N):
        used={}
        def place(a,seen):
            for b in range(k+1,k+3*N):
                if b%a or b in seen:
                    continue
                seen.add(b)
                if b not in used or place(used[b],seen):
                    used[b]=a
                    return True
            return False
        require(all(place(a,set()) for a in sorted(A)), 'Hall matching')
        require(set(used.values())==A and all(k<b<k+3*N and b%a==0 for b,a in used.items()),
                'strict matching')
    for N in range(13,41):
        for k in range(1,3*N+1):
            A=set(range(N-12,N+1))
            geometry(N,k,A)
            match(A,k,N)
    # A maximum stride need not be aligned for both cuts to occur.
    G,*_=geometry(26, 2, set(range(14,27)))
    require(28 in G and 54 in G and 2%26!=0, 'unaligned two-cut example')
    match(set(range(14,27)),2,26)
    # A thirteen-stride residual example lacking both cuts.
    G,*_=geometry(39,1,set(range(27,40)))
    require(40 not in G and 79 not in G, 'real missing cuts')
    match(set(range(27,40)),1,39)
    G, L, ML, M, R, T = geometry(2, 2, {1, 2})
    require(len(T) == len(L)*(len(M)-1) == (len(M)-1)*len(R), 'sharp boundary control')
    require(len(T) > len(L)*(len(M)-2), 'a second universal middle subtraction is false')
    G, L, ML, M, R, T = geometry(3, 2, {2})
    require(5 not in G and len(T) + len(L) > len(L) * len(ML),
            "first missing-cut falsifier")
    G, L, ML, M, R, T = geometry(3, 1, {2})
    require(7 not in G and len(T) + len(R) > len(M) * len(R),
            "second missing-cut falsifier")
    profiles = [(s, l, m, r) for s in range(1, 14)
                for l in range(13) for m in range(1, 13) for r in range(13)
                if l + m + r + 1 < s
                and s - 1 <= l * (m - 1)
                and s - 1 <= (m - 1) * r]
    require(profiles == [(13, 2, 7, 2), (13, 3, 5, 3)], "exact relaxed profile list")
    require(not any(l + m + r + 1 < s and s <= l*(m-1) and s <= (m-1)*r
                    for s in range(1, 14) for l in range(13)
                    for m in range(1, 13) for r in range(13)), "no-maximum profile exclusion")
    require(not any(i + j == 7 and c <= 6 and 24 <= 3*i + 2*j + c
                    and 12 <= 2*(j + 2)
                    for i in range(8) for j in range(8) for c in range(7)),
            "boundary lower-half scalar elimination")
    print(f"{count} actual integer windows checked; boundary charges, strict endpoints,")
    print("empty supports, both missing-cut falsifiers, and exact relaxed profiles passed.")
    print("No full thirteen-point theorem or arithmetic realization is claimed.")


if __name__ == "__main__":
    main()
