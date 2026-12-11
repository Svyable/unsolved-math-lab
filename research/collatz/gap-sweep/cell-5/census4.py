"""Cell 5, Part 5G: how deep does the depth-8 classification actually reach?
For each live-to-depth-8 n, sum the 2-adic valuations consumed along its recursion
(a+g per plain block, a+h per collapsed g=1 block). That sum D is (an upper bound on)
the 2-adic depth the class n mod 2^D must be read at for the classification to be a
class statement. Also: for each live n, the FIRST block at which the lift test failed
(i.e. the depth where class mod 2^20 stopped deciding), from the census3 lift data.
"""
src = open("census2.py").read()
cut = src.index("tot = Counter()")
ns = {}
exec(src[:cut], ns)
classify_symbolic = ns["classify_symbolic"]
v2 = ns["v2"]; block_params = ns["block_params"]; collapse_run = ns["collapse_run"]
next_odd = ns["next_odd"]; T = ns["T"]

def consumed_depth(n, depth=8):
    """Sum of valuations consumed along the symbolic recursion; None if a certificate fires."""
    r = v2(n+1); u = (n+1) >> r
    if u % 3 == 0 or n % 9 == 4:
        return None
    a, v, g = block_params(n)
    if g >= 2:
        return None
    x = n
    D = 0
    for _ in range(depth):
        if x < n:
            return None
        a, v, g = block_params(x)
        if n <= x < 2*n+1 and g >= 2:
            return None
        if g == 1:
            h = v2(3**(a-1)*v - 1)
            w = (3**(a-1)*v - 1) >> h
            k = (h-2)//2
            m = 3**(k+1)*w
            yk = 1 + 3**(k+1)*(2**(h-1-2*k))*w
            if yk < n or (h % 2 == 1 and m < n):
                return None
            D += a + h
            x = yk
        else:
            y, a2, v2_, g2, deep = next_odd(x)
            if y < n:
                return None
            D += a + g
            x = y
    return D

from collections import Counter
live = []
for n in range(3, 2**20, 2):
    r = v2(n+1)
    if r < 2:
        continue
    u = (n+1) >> r
    if (3**r*u - 1) % 4 != 2:
        continue
    st, _ = classify_symbolic(n, depth=8)
    if st.startswith('LIVE'):
        live.append(n)
Ds = Counter()
for n in live:
    D = consumed_depth(n)
    Ds[D] += 1
print(f"live to depth 8: {len(live)}; consumed-depth distribution (sum of valuations along recursion):")
for D in sorted(Ds):
    print(f"  D={D}: {Ds[D]}")
print("median D:", sorted([consumed_depth(n) for n in live])[len(live)//2])
print("min D:", min(Ds), "max D:", max(Ds))
print("Interpretation: a depth-8 'live' verdict on n is a statement about the class")
print("n mod 2^D (D as above), not about n mod 2^20. Shallow classes do not decide it;")
print("the frontier's live classes live at 2-adic depth ~ D, and D grows with recursion depth.")
