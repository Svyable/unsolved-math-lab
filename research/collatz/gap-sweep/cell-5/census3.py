"""Cell 5, Part 5F: live-class details + lift-stability check of the depth-8 census."""
import importlib.util, sys
spec = importlib.util.spec_from_file_location("census2", "census2.py")
# census2 runs its census on import; instead re-define the needed pieces by exec of file
# up to the census loop. Simpler: import via exec with a guard -- just re-run the file's
# definitions by reading it and cutting before "tot = Counter()".
src = open("census2.py").read()
cut = src.index("tot = Counter()")
ns = {}
exec(src[:cut], ns)
classify_symbolic = ns["classify_symbolic"]
v2 = ns["v2"]

live = []
for n in range(3, 2**20, 2):
    r = v2(n+1)
    if r < 2:
        continue
    u = (n+1) >> r
    if (3**r*u - 1) % 4 != 2:
        continue
    st, prof = classify_symbolic(n, depth=8)
    if st.startswith('LIVE'):
        live.append(n)
print(f"live to depth 8: {len(live)}")
print("smallest 20 live n:", live[:20])
# live residue classes mod 1024
from collections import Counter
c1024 = Counter(n % 1024 for n in live)
print(f"live residue classes mod 1024: {len(c1024)} of 512 odd classes")
print("live mod-1024 classes:", sorted(c1024))
# live fraction per r
tot_r = Counter(); liv_r = Counter()
for n in range(3, 2**20, 2):
    r = v2(n+1)
    if r < 2:
        continue
    u = (n+1) >> r
    if (3**r*u - 1) % 4 != 2:
        continue
    tot_r[r] += 1
for n in live:
    liv_r[v2(n+1)] += 1
print("live fraction per r:")
for r in sorted(tot_r):
    print(f"  r={r:>2}: {liv_r[r]:>4}/{tot_r[r]:>6} = {liv_r[r]/tot_r[r]:.4f}")
# lift-stability: for each live n, check n + t*2^20 (same class mod 2^20) for t=1,2,3
unstable = []
for n in live:
    for t in (1, 2, 3):
        n2 = n + t*9*(2**20)
        st2, _ = classify_symbolic(n2, depth=8)
        if not st2.startswith('LIVE'):
            unstable.append((n, t, st2))
            break
print(f"lift-stability: {len(live)-len(unstable)}/{len(live)} live n keep LIVE on lifts +9*2^20, +18*2^20, +27*2^20")
print("unstable examples (first 10):", unstable[:10])
# same for a sample of dead n: do they stay dead on lifts?
import random
random.seed(1)
dead_sample = []
for n in range(3, 2**20, 2):
    r = v2(n+1)
    if r < 2:
        continue
    u = (n+1) >> r
    if (3**r*u - 1) % 4 != 2:
        continue
    st, _ = classify_symbolic(n, depth=8)
    if not st.startswith('LIVE'):
        dead_sample.append((n, st))
    if len(dead_sample) >= 300:
        break
flip = 0
for n, st in dead_sample:
    for t in (1, 2):
        st2, _ = classify_symbolic(n + t*9*(2**20), depth=8)
        if st2.startswith('LIVE') or st2 != st:
            flip += 1
            break
print(f"dead-sample lift check: {flip}/{len(dead_sample)} changed status or became LIVE on lifts")
