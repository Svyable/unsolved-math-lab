def require(ok):
    if not ok:
        raise AssertionError("interior cut control failed")

checks = 0
for N in range(1, 13):
    for x in range(4*N+1):
        for mask in range(1, 1 << min(N, 6)):
            strides = [a for a in range(1, min(N, 6)+1) if mask & (1 << (a-1))]
            marks = {z for z in range(x+1, x+3*N) if any(z % a == 0 for a in strides)}
            for k in range(3):
                b, c = x+k*N, x+(k+1)*N
                for t in range(b+1, c):
                    eligible = [a for a in strides if a <= t-b and
                                (a < c-t if k == 2 else a <= c-t)]
                    left = {z for z in marks if b < z <= t}
                    right = {z for z in marks if t < z and (z < c if k == 2 else z <= c)}
                    pairs = [(t-t%a, t-t%a+a) for a in eligible]
                    require(len(set(pairs)) == len(eligible) <= len(left)*len(right))
                    require(all(l in left and r in right for l, r in pairs))
                    checks += 1
# Closed-right sharp: stride 1, cut 1, pair (1,2). The right endpoint is
# absent for the same open-right interval, so the nonstrict premise is false there.
require((1, 2) == (1 - 1 % 1, 1 - 1 % 1 + 1) and 1 < 2 <= 2 and not 1 < 2 < 2)
require(checks == 423510)
print(f"PASS: {checks} exact interior cuts plus the sharp endpoint control")
