# A two-sided lower bound for inserting into a perfect cyclic Sidon core

**Written proof, with exact finite controls.** This is for linear readouts of perfect cyclic difference sets, not arbitrary near-extremal Sidon sets or a new Erdős #30 size bound. The earlier [one-budget argument](INSERTION-INTEGRATED.md) gave roughly 2.53% deletions. Keeping the two witness tails separate gives at least `(1/28−o(1))m`, uniformly in the hole and the cut.

## Finite statement

Let D be a perfect cyclic difference set of m points modulo v, read in [0,v). Let x be an integer hole, d a number of old marks deleted before inserting x, and assume the resulting *integer* set is Sidon (unordered sums including doubles are distinct). Put `t=min(x/v,1−x/v)`, `δ=d/m`, `ε=Δ/m`, where Δ is the maximum absolute interval count error of D from continuous uniform density m/v. Write `s=max(0,1−4δ−4ε)`. Then

    s²/2 + 8δs − 32δ² ≤ 4(2+|2t−1|)ε + 16δ.

For perfect cores Δ=o(m) by the Fourier discrepancy estimate in the preceding note. On any subsequence with δ→δ₀<1/28 the finite inequality implies `1/2−12δ₀−56δ₀²≤0`, which is impossible: the left side factors as `(1−28δ₀)(1+4δ₀)/2`. This proves the uniform asymptotic statement.

## Keep the two witness tails separate

For each y∈D solve u−w=x−y modulo v by the unique nonzero ordered difference. The partner map y↔u is an involution with a common witness w, and witnesses of distinct orbits are distinct (equal unordered sums modulo v identify the pair). A deleted mark can destroy one orbit as a member and one as witness, removing at most four intact vertices. Every intact orbit wraps, since otherwise x+w=y+u would be a genuine integer collision. A straddling pair cannot wrap: if y<x<u, then x+w−y−u lies strictly between −v and v. Thus all intact orbits lie entirely on one side.

Give a mark the dimensionless weight `g(y)=(x−2y)/v` on the left and `g(y)=(2y−x−v)/v` on the right. The mean within a wrapped orbit is `τ=1−w/v` on the left, and `τ=w/v` on the right. For each side separately the count of intact vertices of cost at most z is at most `2mz+2Δ`: their witnesses occupy just one end interval, and each witness pays for at most two vertices. If the side has n intact vertices, integrating `(n−2mz−2Δ)_+` over 0≤z≤1 gives a total potential at least `(n−2Δ)_+²/(4m)`.

Let a and b be the clipped counts `(n−2Δ)_+/m` for the shorter and longer sides, respectively. We have `a+b≥s` and also `a≤t`: the shorter side contains at most mt+Δ marks before clipping. The integral of g is zero, and its total variation is `2+|2t−1|`; integration by parts therefore bounds its total over D in absolute value by `(2+|2t−1|)Δ`. The potential of the at most 4d non-intact vertices is at least `−4d(1−t)`, since each g is bounded below by `−(1−t)`. Combining and using a≤t gives

    a²+b²+16δa ≤ 4(2+|2t−1|)ε + 16δ.

For u=a+b the left side equals

    2(a−u/2+4δ)² + u²/2 + 8δu − 32δ².

The part independent of a is increasing in u≥0, giving the displayed finite claim. No independence of the two side counts, no lower bound on either count, and no constraint on the non-winding collisions other than Sidonicity is needed.

## Replay and handoff

Run `node research/sidon-three-defect/insertion-two-sided.mjs`. The exact integer scan checks 4,049 holes/cuts and 526,253 surviving subsets under the weaker condition that all intact orbits wrap. Both the side-resolved inequality and its position-free corollary are checked. This is not Lean or exact-head CI evidence.

**Next for Muse:** replace the four arbitrary lost vertices per deletion by the actual joint charge (one own orbit plus one witness orbit). The first Lean target is the finite square-completion implication above, then the one-tail-per-side adapter. Do not transfer to an arbitrary linear set without a bound on missing cyclic differences and the discrepancy of its cut.
