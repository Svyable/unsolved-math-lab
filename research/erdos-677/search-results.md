# Erdős #677 piece B — exact checker + disjoint-collision search

`M_k(n) = lcm(n+1, ..., n+k)`. A disjoint collision is same length `k`, starts `n < m`, gap `g = m - n >= k` (disjoint intervals), `M_k(n) = M_k(m)`. Certificate format: `{"length": k, "start": n, "gap": g}` with `m = n + g`.

## Verdict

**No disjoint collision with both starts in `[0, 10,000,000)` for any `k` in [7, 8, 9, 10, 11, 12].** This is an exact bounded-search result only: it says nothing about starts `>= 10,000,000`, and a timeout/bound is neither a proof of nonexistence in general nor evidence about the unbounded question.

## Search bounds (exact)

| k | starts searched | exact-equal pairs | overlapping-equal pairs | disjoint-equal pairs | fingerprint-only groups | seconds |
|---:|---:|---:|---:|---:|---:|---:|
| 7 | 0..9,999,999 (10,000,000) | 7 | 7 | 0 | 0 | 72.403 |
| 8 | 0..9,999,999 (10,000,000) | 7 | 7 | 0 | 0 | 76.29 |
| 9 | 0..9,999,999 (10,000,000) | 11 | 11 | 0 | 0 | 91.374 |
| 10 | 0..9,999,999 (10,000,000) | 14 | 14 | 0 | 0 | 68.99 |
| 11 | 0..9,999,999 (10,000,000) | 25 | 25 | 0 | 0 | 72.499 |
| 12 | 0..9,999,999 (10,000,000) | 25 | 25 | 0 | 0 | 67.785 |

Method: for each start, exact `M_k(n)` via `math.lcm`, store fingerprint `M_k(n) mod (2^61-1)` (uint64 array), sort, and recompute exact LCMs for every multi-start fingerprint group. Equal LCMs have equal fingerprints, so no equal pair among searched starts can be missed; fingerprint collisions are discarded by exact recomputation, and any disjoint hit is cross-checked by `checker.check_pair` (direct, bulk-gcd, site-gcd both directions, and prime-power routes must agree).

All exact-equal groups found (all overlapping, i.e. gap < k, unless listed as disjoint hits):

- k=7: starts [2, 3] (M=2520); starts [4, 5] (M=27720); starts [6, 7] (M=360360); starts [13, 14] (M=1627920); starts [20, 21] (M=124324200); starts [27, 28] (M=564859680); starts [34, 35] (M=944241480)
- k=8: starts [1, 2] (M=2520); starts [3, 4] (M=27720); starts [5, 6, 7] (M=360360); starts [11, 12] (M=21162960); starts [19, 20] (M=124324200)
- k=9: starts [0, 1] (M=2520); starts [2, 3] (M=27720); starts [4, 5, 6] (M=360360); starts [8, 9] (M=12252240); starts [11, 12] (M=21162960); starts [14, 15] (M=411863760); starts [20, 21] (M=3605401800); starts [35, 36] (M=446626220040); starts [62, 63] (M=5362119322560)
- k=10: starts [1, 2] (M=27720); starts [3, 4, 5] (M=360360); starts [7, 8] (M=12252240); starts [9, 10, 12] (M=232792560); starts [13, 14] (M=411863760); starts [17, 18] (M=2362159800); starts [19, 20] (M=3605401800); starts [29, 30] (M=534026132640); starts [34, 35] (M=446626220040); starts [59, 60] (M=142813628717760)
- k=11: starts [0, 1] (M=27720); starts [2, 3, 4] (M=360360); starts [6, 7] (M=12252240); starts [8, 9, 10, 11] (M=232792560); starts [21, 22] (M=447069823200); starts [23, 24] (M=330442912800); starts [32, 33] (M=7592645740680); starts [43, 44, 45] (M=73706596563600); starts [54, 55] (M=177223661334720); starts [65, 66] (M=13229740457425800); starts [76, 77] (M=36966939657888240); starts [87, 88] (M=55462231498433760); starts [98, 99] (M=590910221462160600); starts [153, 154] (M=40635226354497334560); starts [219, 220] (M=2595035494213377415200); starts [384, 385] (M=629684624527534431175320)
- k=12: starts [1, 2, 3] (M=360360); starts [5, 6] (M=12252240); starts [7, 8, 9, 10] (M=232792560); starts [11, 12] (M=5354228880); starts [17, 18] (M=68502634200); starts [20, 21] (M=447069823200); starts [23, 24] (M=330442912800); starts [27, 28] (M=15486757846560); starts [29, 30] (M=21895071438240); starts [32, 33] (M=7592645740680); starts [43, 44] (M=73706596563600); starts [59, 60] (M=10139767638960960); starts [64, 66] (M=171986625946535400); starts [71, 72] (M=447451855347697200); starts [119, 120] (M=87944384247383664000); starts [167, 168] (M=3068245166680417323600); starts [197, 198] (M=4415046365944242428400); starts [251, 252] (M=233935095150733420604160)

## Checker controls (all must reject as disjoint collisions)

1. Overlapping equal-LCM rejected: k=7, n=2, m=3, M=2520 both, gap 1 < 7 → `EQUAL_BUT_OVERLAPPING`.
2. One-way divisibility rejected as equality: k=7, n=0, m=7 (disjoint, gap 7), M_7(0)=420 divides M_7(7)=360360, not conversely → `ONE_WAY_DIVISIBILITY`. First missing prime power in the reverse direction (smallest prime): p=2, q=8 (owner [8]) vs target exponent 2 (q=4, owner [4]); full missing list in JSON.
3. Split-owner: k=7, n=3, m=11, M_7(3)=2520 divides M_7(11)=1113840. Site x=10 has no multiple among sites 12..18, yet x divides M_7(11): its prime-power parts are owned by different sites {'2': [12, 14, 16, 18], '5': [15]}. Site-gcd route (`gcd(x, B) == x` for all sites x) handles this; a single-owner-per-site check would not.
4. Unequal-length equality rejected: M_7(0)=420 = M_2(19)=lcm(20,21), disjoint but lengths 7 != 2 → `UNEQUAL_LENGTH_EQUALITY`.

Bidirectional gcd equivalence is asserted inside `checker.check_pair` on every call: direct divisibility, `A // gcd(A,B) == 1`, site-wise `gcd(x,B) == x`, and the prime-power (missing maximal prime power) route, in both directions. `first_missing_*` is the missing maximal prime power with smallest prime; the full sorted list is returned.

## Gap-band candidate filtering (site divisor constraints)

If `M_k(n) = M_k(n+g)`, `g >= k`, each maximal prime power `q` of either interval divides its owner site and a site of the other interval, so `q` divides a difference in `{g-k+1, ..., g+k-1}` and `q <= B := g+k-1`. Hence every site `t` in the union window `[n+1, n+g+k]` (length `B+1`) satisfies `Q(t) <= B`, where `Q(t)` is the largest prime-power part of `t` — in particular neither interval contains a prime `> B`. Exact survivor counts for this necessary condition (starts `0..1,999,999`, gaps `k..64`):

| k | gap range | survivor (start, gap) pairs | survivors at smallest gap | largest survivor start (any gap in range) |
|---:|---:|---:|---:|---:|
| 7 | 7..64 | 72 | 2 | 4 |
| 8 | 8..64 | 70 | 0 | 4 |
| 9 | 9..64 | 70 | 1 | 4 |
| 10 | 10..64 | 74 | 3 | 4 |
| 11 | 11..64 | 73 | 1 | 4 |
| 12 | 12..64 | 75 | 1 | 4 |

Survivors are candidates passing a necessary condition only (bound part; the full per-pair filter in `checker.site_divisor_constraints` also requires each maximal `q` to divide some band difference). Passing is not equality: e.g. (k=7, n=0, g=7) passes the filter but is one-way divisibility, not a collision; (k=7, n=100, g=7) is rejected by the filter (maximal prime powers 107 and 113 exceed B=13). Full per-(k,gap) counts are in `search-results.json`.

## Reproduce

```
python3 search.py --n-max 10000000 --ks 7 8 9 10 11 12 --workers 3 --gap-band-n 2000000 --gap-max 64 --out-json search-results.json --out-md search-results.md
python3 checker.py controls
python3 checker.py certificate 7 2 1   # overlapping control
python3 checker.py check 7 0 19 --k2 2 # unequal-length control
```

Environment: Python 3.12.3, NumPy 1.26.4, Linux-7.0.0-56-generic-x86_64-with-glibc2.39. Wall time 161.786s. No PR opened.
