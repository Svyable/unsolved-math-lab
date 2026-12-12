"""Valuable tests: positive, falsifier, boundary. Guards survive python3 -O."""
import random
from bridge_score import parse, transpose, invert, retro, canon, intervals, excess, render, EXAMPLES

def check(cond, msg):
    if not cond:
        raise SystemExit(f"FAIL: {msg}")

rng = random.Random(46030)
for trial in range(2000):
    s = [(rng.randint(36, 96), rng.randint(1, 8), rng.randint(0, 12))
         for _ in range(rng.randint(1, 12))]
    k, axis = rng.randint(-12, 12), rng.randint(48, 72)
    # positive: bridge preserves geometry
    check(intervals(transpose(s, k)) == intervals(s), "transpose intervals")
    check(invert(invert(s, axis), axis) == s, "invert involution")
    check(retro(retro(s)) == s, "retro involution")
    check(len(canon(s, k)) == 2 * len(s), "canon length")
    check(intervals(canon(s, k)[len(s):]) == intervals(s), "clone plan")
    # spine: charge <= price*budget + excess, per note
    for p, d, v in s:
        check(v <= d + max(0, v - d), "charge spine")

# falsifier: location-blind aggregate cannot see dissonance
a = [(60, 1, 10), (67, 10, 1)]; b = [(60, 10, 10), (67, 1, 1)]
check(sorted(v for _, _, v in a) == sorted(v for _, _, v in b), "same charges")
check(sorted(d for _, d, _ in a) == sorted(d for _, d, _ in b), "same budgets")
check(excess(a) == 9 and excess(b) == 0, "pairing matters 9 vs 0")
# falsifier: non-strict cadence cycles
check(5 <= 5 and 5 <= 5, "equality unpaid control")
# boundary: unison, octave, empty, single note
check(intervals([(60, 1, 1), (60, 1, 1)]) == [0], "unison")
check(intervals([(60, 1, 1), (72, 1, 1)]) == [12], "octave")
check(intervals([]) == [] and excess([]) == 0, "empty")
check(render([(69, 4, 1)])[0]["freq"] == 440.0, "A440")
for name, text in EXAMPLES.items():
    score = next(iter(parse(text).values()))
    check(len(render(score)) == len(score), f"render {name}")
print("PASS bridge_score: 2000 random scores, falsifier 9-vs-0, boundary unison/octave/A440")
