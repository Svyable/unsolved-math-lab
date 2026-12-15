# Singer endpoint insertion has a macroscopic deletion cost

Written proof; exact finite replay; not Lean-certified or a new Erdős #30 bound. Independent continuation of CUT-GEOMETRY.md at 0db45f4f4fde9fca3cb5a8257ec6157336b5dd4e. The result concerns the same cyclic modulus and a common cut; it does not exclude constructions with a different ambient interval or non-Singer cores.

## 1. Exact finite obstruction

Let D be a perfect difference set in Z/v, with m=|D|, q=m-1 and v=m(m-1)+1. Read all marks in [0,v-1] using a fixed cut. Let x outside D, B subset D, and suppose B union {x} is integer Sidon (distinct positive differences). Write k=m-|B|, S=sum(D), c=#{y in D:y<x}, and M for the sum of the m smallest entries of the multiset D disjoint-union D (each point twice).

Then

    4 v k >= v(m-2c) - 2S + M + mx.                  (1)

The same inequality applies after reflection y -> v-1-y, with reflected D and x. Negative right sides are vacuous.

Proof. For each y in D, there is a unique ordered pair a(y), b(y) in D with b-a=y-x mod v, because y!=x. The map y -> a(y) is an involution: b-y=a-x mod v, and uniqueness gives a(a(y))=y and b(a(y))=b(y). Each value of b has at most two preimages. Indeed a+y=b+x mod v, and modular Sidon uniqueness implies any two representations of this sum have the same unordered pair, including the case of equal summands. This uniqueness follows directly from uniqueness of nonzero directed differences. Consequently sum_y a(y)=S and sum_y b(y)>=M.

Define the integer winding j(y)=(a(y)+y-b(y)-x)/v in {-1,0,1}. For j=0, b-a=y-x as integers, so the pair {a,b} and pair {x,y} have equal positive distance. They are distinct since x is outside D. At least one of y,a,b must be deleted. Each deleted mark belongs to at most four indexed triples (one as y, one as a, at most two as b); repeated positions only reduce this count. Hence if C0 counts zero-winding indices then C0<=4k.

Let Cplus and Cminus count the other winding signs. Summing the identity yields

    v(Cplus-Cminus)=2S-sum_y b(y)-mx.

A negative winding requires y<x, so Cminus<=c. Therefore

    v C0 = vm - (2S-sum_y b(y)-mx) - 2v Cminus
          >= v(m-2c)-2S+M+mx,

giving (1). This counts exact linear distance conflicts, not merely modular collisions or short arcs. The deletion charging remains valid when arbitrary additional new marks are also present.

## 2. Uniform asymptotic consequence

Every such D is macroscopically equidistributed uniformly in the cut: for every interval I in Z/v,

    | |D intersect I| - m |I|/v | = O(sqrt(q) log v) = o(m).

Self-contained proof: with e_v(t)=exp(2 pi i t/v), the squared modulus of sum_{d in D} e_v(td) equals m + sum_{r=1}^{v-1} e_v(tr)=q for t nonzero, by the unique directed differences. Fourier inversion for the interval indicator and the geometric sum bound |sum_{j=0}^{L-1} e_v(tj)| <= min(L, v/(2 min(t,v-t))) imply the discrepancy bound by the harmonic sum. No prime-power structure is needed.

In particular S/(mv)=1/2+o(1), c/m=x/v+o(1), and M/(mv)=1/4+o(1). For the last fact, duplicate each mark twice; the empirical normalized distribution is still uniform, so the sum of the lowest half of the 2m entries divided by mv tends to 1/4. Explicitly the discrepancy estimate bounds each normalized order statistic of D by its uniform quantile plus O(sqrt(q) log(v)/m+1/m), and summing the first m entries of the duplicated ordered list gives the claimed limit. All errors are uniform in the cut.

Substituting into (1) yields, with t=x/v,

    k/m >= (1/4-t)/4 - o(1).

Reflecting gives the same bound with t replaced by 1-t (the 1/v shift is absorbed in o(1)). Thus

    k/m >= max(0, 1/16 - min(t,1-t)/4) - o(1).

In particular for a new point at distance o(v) from either endpoint, k >= (1/16-o(1))m. This holds for even ONE added endpoint point, regardless of how many other points are added. No claim is made that 1/16 is sharp, or that all interior insertions cost a positive fraction.

## 3. Native seam concentration bound

A second elementary identity supplies the bridge to the two concentrated endpoint strips. For integer H in [1,v], let X_c=|D intersect {c,c+1,...,c+H-1}| cyclically. Counting all ordered pairs of marks in these intervals, each nonzero directed difference occurs once in D, so

    sum_c X_c = mH,
    sum_c X_c(X_c-1) = H(H-1),
    sum_c (X_c-mH/v)^2 = q H(1-H/v).

In the second equation, each ordered pair of distinct positions in an H-window has exactly one translate into D; this also works for H=v.

If a cyclic interval of s residues contains l marks, with s<=H<=v, at least H-s+1 starting positions of H-windows contain that entire interval. Whenever l>=mH/v, the variance identity implies

    l <= mH/v + sqrt(q H(1-H/v)/(H-s+1)).

The displayed upper bound also holds trivially when l<mH/v. If s=o(v/sqrt(m)), choose H with s=o(H) and H=o(v/sqrt(m)) (e.g. a geometric intermediate scale, rounded). Then l <= (1+o(1))sqrt(m), uniformly in the interval and difference set.

In particular the union of two width-o(v^(3/4)) endpoint strips in a linear readout is contained in ONE cyclic interval of length o(v^(3/4)); its total original core count is at most (1+o(1))sqrt(m). This does not prove the single-strip lower bound for sqrt(m)/sqrt(2) marks posed in MIDDLE-MULTISCALE.md, but it rules out simultaneous native concentration of both prescribed clusters.

## 4. Collapse the near-Singer construction lane

Assume v tends to infinity and A is integer Sidon in [0,v-1]. Suppose A has (1/sqrt(2)+o(1))v^(1/4) marks in each of two endpoint strips of width o(v^(3/4)), and write A=B union E with B=A intersect D, E=A minus D. Since m~sqrt(v), the endpoint strips together require (sqrt(2)+o(1))sqrt(m) marks. By section 3 the original D supplies at most (1+o(1))sqrt(m), so E contains a new endpoint mark. Section 2 now forces

    |D minus A| >= (1/16-o(1))|D|.

Therefore neither a native Singer readout nor any same-modulus modification deleting o(sqrt(v)) marks can realize the two-strip concentration profile. In particular O(v^(1/4)) deletions, even with arbitrary additions, cannot suffice. This obstruction is independent of short-hole filling and applies uniformly to all affine images and cuts of every cyclic perfect difference set. It does NOT prove that an arbitrary Sidon sequence cannot concentrate; macroscopic replacement, genuinely different cores, or a different embedding remain open. It also does not prove an improved #30 constant or that the required concentration is necessary for actual extremizers outside the specific smoothing-saturation model.

## 5. Reproducibility and status

Run python3 singer-endpoint-deletion-replay.py from this directory. Fixtures are verified to be perfect before use; affine images are deduplicated. The replay checks winding and multiplicity identities for every outside mark, the integer inequality (1), deletion charges, valid Sidon completions, and the exact window variance for every length. All subsets on the four smaller moduli; subsets of size 0,1,2,m-2,m-1,m on the larger two. Actual local output:

    {'cores': 1686, 'cases': 79838, 'deletion_cases': 6444216, 'valid': 3569238, 'window_cases': 92886}

Finite replay is supplementary, not proof of the asymptotic statement. No Lean/lake executable in the current runtime; no kernel build or axiom audit. No independent referee review or historical priority claim.

Background: Singer 1938, perfect cyclic difference sets; related Fourier equidistribution of extremal interval Sidon sets (https://jtnb.centre-mersenne.org/item/10.5802/jtnb.1239). The exact winding deletion inequality and its consequences above are derived here; this limited background scan is not a novelty verification. Next high-value target: determine whether the macroscopic replacement lane can still satisfy the bulk multi-scale hole budget, or prove a structural obstruction applying without a perfect core. Do not continue a local-edit-only search as if it could reach both concentrated endpoint strips.
