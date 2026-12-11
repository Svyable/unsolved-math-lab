# Four-mark pairing lemma and the defect count

DRAFT — written derivation, exact replay complete (see §7; replay re-run
firsthand, output in `local-defect-run.log`). Follows the PR #33/#38
pattern: written derivation + exact replay, NO Lean certification claimed,
no improved Erdős #30 bound asserted, no novelty claim. Source: Sven's
brief, Dec 10, 2026 (burner (f), part 2). Status per repo house rules:
proof sketch, not a formal proof.

## 0. What this is

The local defect bound (`LOCAL-DEFECT-BOUND.md`) says a saturating
replacement carries at least $(1/2-o(1))q$ doubled cyclic classes below
$H$. This note says **where that defect goes next**: a short doubled
class with four distinct realizing marks forces a *second* doubled class
by exact regrouping, and the pairing is an involution that swaps nested
(case-A) classes with interleaved (case-B/C) classes. The counting that
follows is a dichotomy, not a contradiction — it tracks the defect, and
it bottles exactly where the macroscopic charge stops being forced (§5).

Setting for the counting: the **trimmed** replacement $B$ of PR #40 §5
($|B| = q+1$, $v = q^2+q+1$, matched modulus, so $Z_B = P_B$ globally by
`CYCLIC-DEFECTS.md` §2), with the joined endpoint cluster and window
scale $H$ of `LOCAL-DEFECT-BOUND.md` §1 ($\ell = o(H)$, $H = o(q^{3/2})$).
The pairing lemma itself (§§1–3) needs no cluster hypothesis: it holds
for any linear Sidon $B \subset [0, v-1]$, $v$ odd.

## 1. The realizing pairs of a doubled class

Let $B \subset [0, v-1]$ be Sidon, $v$ odd, and $1 \le d \le (v-1)/2$
with $r_B(d) = 2$ (both $d$ and $v-d$ are positive integer differences
of $B$). By Sidon uniqueness there is exactly one pair realizing each:
write them

$$P_1 = \{x, x+d\}, \qquad P_2 = \{y, y+v-d\},$$

so $0 \le y < d$ (the seam pair straddles the cut: $y \le d-1$ and
$y+v-d \ge v-d$) and $0 \le x \le v-1-d$. Note $y < d$ and $y+v-d > v-d$
always; the seam pair's low mark is in the left strip, its high mark in
the right strip.

## 2. Lemma (four-mark pairing)

Let $d$, $P_1$, $P_2$ be as in §1, and let $w_1 < w_2 < w_3 < w_4$ be the
marks of $P_1 \cup P_2$ when the pairs are disjoint. Then exactly one of
the following holds.

**(a) Shared (sterile).** The pairs share a mark: either $x = y$ (low
share) or $x+d = y+v-d$ (high share). Sharing both is impossible
($d = v/2$, excluded as $v$ is odd); the crossed sharings $x = y+v-d$
and $x+d = y$ are impossible by size. Regrouping reproduces $d$ itself:
e.g. for $x = y$ the marks are $y < y+d < y+v-d$ and the regrouped
differences are $d$ and $v-d$. **No second class is produced.**

**(b) Case A (nested).** $y < x$ and $x+d < y+v-d$, i.e. $P_2 = \{w_1,w_4\}$
is outer and $P_1 = \{w_2,w_3\}$ is inner. Then the crossed pairs
$\{w_1,w_3\} = \{\ell,b\}$ and $\{w_2,w_4\} = \{a,r\}$ have differences
summing to $v$ exactly:

$$(b-\ell) + (r-a) = (w_3-w_1) + (w_4-w_2) = (w_4-w_1)+(w_3-w_2) = v,$$

so $d' = \min(b-\ell, r-a)$ satisfies $r_B(d') = 2$, with
$d' > d$ (both $b-\ell > b-a = d$ and $r-a > b-a = d$).

**(c) Cases B/C (interleaved).** $x < y$ (case B: then automatically
$y < x+d$ since $y - x \le y < d$), or $x > y$ with $x+d > y+v-d$
(case C). Then the other pairing $\{w_1,w_4\}$, $\{w_2,w_3\}$ has
differences summing to $v$, so $d^* = \min(w_4-w_1, w_3-w_2)$ satisfies
$r_B(d^*) = 2$, with $d^* < d$: in case B $d^* = w_3-w_2 = x+d-y < d$;
in case C $d^* = w_3-w_2 = y+v-d-x < d$. Moreover $d^*$ is realized by
the outer/inner pairs $\{w_1,w_4\}$, $\{w_2,w_3\}$ — i.e. $d^*$ is a
case-A class.

The realizing pairing is never the parallel pairing
$\{w_1,w_2\}, \{w_3,w_4\}$: if $\{y,y+v-d\} = \{w_1,w_2\}$ then
$w_2 - w_1 = v-d$ while $\{x,x+d\} = \{w_3,w_4\}$ forces
$w_3 > v-d$ and $w_3 \le v-1-d$, impossible; if
$\{x,x+d\} = \{w_1,w_2\}$ then $\{y,y+v-d\} = \{w_3,w_4\}$ forces
$w_3 = y < d$ and $w_3 > w_2 = w_1+d \ge d$, impossible.

**Involution.** The map $d \mapsto d^\sharp$ (partner via the complementary
pairing) is an involution on the set of four-mark duplicated classes,
swapping case-A with case-B/C, with the same four marks on both sides:
the partner of a case-A class is case-B/C, the partner of a case-B/C
class is case-A (and strictly smaller), and applying the map twice
returns $d$. In particular the charging map $\varphi$ (case-A $\to$
partner) and the downward map $\psi$ (case-B/C $\to$ partner) are
**injective** and mutual inverses on their images. Injectivity in full:
given the partner class $e$, Sidon uniqueness recovers its two realizing
pairs, hence the four marks as a set, hence (sorted) the original class
$d$; the only alternative — the two realizing pairs swapped between the
two classes — would require $a_1 < \ell_1$ and $\ell_1 < a_1$ at once
from the two case-A orders, a contradiction. (See §3 for the proof.)

## 3. Proof of injectivity (the crossed case)

Let $d_1 \ne d_2$ be case-A classes with $\varphi(d_1) = \varphi(d_2) = e$,
realized by $\{\ell_i, b_i\}$ (difference $e$ or $v-e$) and $\{a_i, r_i\}$
(the other), $i = 1,2$, with $\ell_i < a_i < b_i < r_i$. Sidon uniqueness
says the $e$-pair is unique and the $(v-e)$-pair is unique, so either
the pairs match uncrossed — $\{\ell_1,b_1\} = \{\ell_2,b_2\}$ and
$\{a_1,r_1\} = \{a_2,r_2\}$, giving the same four marks and hence
$d_1 = b_1 - a_1 = b_2 - a_2 = d_2$ — or crossed —
$\{\ell_1,b_1\} = \{a_2,r_2\}$ and $\{a_1,r_1\} = \{\ell_2,b_2\}$.
In the crossed case, $a_2 = \ell_1$ and $\ell_2 = a_1$ (comparing minima
of the equal pairs), so the case-A order for $d_2$,
$\ell_2 < a_2$, reads $a_1 < \ell_1$, contradicting the case-A order for
$d_1$, $\ell_1 < a_1$. The crossed case is impossible. Hence $\varphi$
is injective. The same argument with the roles reversed gives
injectivity of $\psi$; the involution (§2) makes them mutual inverses.
Note $e \ne v-e$ (as $v$ is odd) is used: the $e$-pair and the
$(v-e)$-pair are genuinely distinct pairs.

## 4. Shared classes are $o(q)$

In the saturation setting, the number $S_s$ of shared short classes
($d < H$) is $o(q)$ — they cannot absorb the local bound.

**Lemma (one $d$ per witness).** Fix $y \in B$. There is at most one $d$
with $\{y, y+d, y+v-d\} \subseteq B$ (a low-shared class with witness
$y$). Indeed, suppose $d_1 < d_2$ both work. The pairs
$\{y+d_1, y+v-d_1\}$ and $\{y+d_2, y+v-d_2\}$ are disjoint (cross
equalities would need $d_1+d_2 = v$) and sum to the same value
$2y+v$; then $\{y+d_2, y+v-d_1\}$ and $\{y+d_1, y+v-d_2\}$ are two
distinct pairs in $B$ with the same positive difference
$v-d_1-d_2$, contradicting Sidon uniqueness. The symmetric argument
with sums holds for high-shared classes: fix $z \in B$, at most one $d$
with $\{z-(v-d), z-d, z\} \subseteq B$.

Since a low-shared short class has witness $y < d < H$ and a high-shared
one has witness $z > v-H$, and $B \cap [0,H)$ and $B \cap (v-H,v)$ each
have $(1/\sqrt2+o(1))\sqrt q$ marks (the strips, plus $o(\sqrt q)$ middle
marks by PR #40 §5(iii)),

$$S_s \le |B \cap [0,H)| + |B \cap (v-H,v)| = (\sqrt2+o(1))\sqrt q = o(q).$$

## 5. Counting

Let $P_B(H) \ge (1/2-o(1))q$ be the local bound
(`LOCAL-DEFECT-BOUND.md`). Classify the short duplicated classes
($d < H$, $r_B(d) = 2$) as shared / case-A / case-B / case-C by §2, and
write $S_s$ for the shared count, $C_s$ for the case-B/C count,
$A_s$ for the case-A count, and $A_{\ge H}$ for the number of case-A
short classes whose partner is $\ge H$. The involution (§2) gives
$A_s = C_s + A_{\ge H}$ exactly (case-A classes with short partners are
in bijection with case-B/C short classes), and $P_B(H) = A_s + C_s + S_s$,
hence the exact count

$$P_B(H) = 2C_s + A_{\ge H} + S_s, \qquad S_s = o(q), \tag{†}$$

so $2C_s + A_{\ge H} \ge (1/2-o(1))q$. **Dichotomy:** either

$$A_{\ge H} \ge (1/4-o(1))q \qquad\text{or}\qquad C_s \ge (1/8-o(1))q$$

(or both). The partners counted in $A_{\ge H}$ are distinct duplicated
classes $\ge H$ (injectivity, §3), disjoint from the short range, so

$$P_B \ge P_B(H) + A_{\ge H}, \qquad Z_B = P_B$$

(globally, matched modulus). In the first horn this sharpens the global
defect count to $P_B = Z_B \ge (3/4-o(1))q$ — more missing classes than
the $(1/2-o(1))q$ of PR #38 §5, all of them long (PR #40 §5:
$Z_B(H) = o(q)$).

**Macroscopic split — bottled.** Fix $\eta \in (0, 1/2)$ and call a
partner $\eta$-macroscopic if $d' \ge \eta v$. For a case-A class,
$d' = \min(b-\ell, r-a) \ge \eta v$ iff the middle pair's interval
$[a,b]$ meets the bulk $[\eta v, (1-\eta)v]$ (up to the $H$-slack:
$[a,b] \cap [\eta v,(1-\eta)v] \ne \varnothing$ implies
$d' > \eta v - H$). Write $A_{\ge H} = A_{\mathrm{macro}} + A_{\mathrm{int}}$.
**This note does not lower-bound $A_{\mathrm{macro}}$:** an
intermediate partner ($H \le d' < \eta v$) comes from a middle pair in
the shoulders $[2H, \eta v)$ or $((1-\eta)v, v-2H]$, and the crude
counts cannot exclude shoulder pairs absorbing the charge — the strips
contain $\Theta(\sqrt q)$ marks, hence $\Theta(q)$ pairs, and a
case-B/C count of the same order is a priori possible (the strip-pair
budget is $(1/4+o(1))q$ per side). What is pinned: the dichotomy (†),
the exact involution, and the fact that the *only* escape from a
macroscopic charge is a large interleaved count $C_s \ge (1/8-o(1))q$.
Bounding $C_s$ — or the shoulder pairs — is the next lemma, not this
one. The finite data (§7) show both horns are realized at small $q$,
so the dichotomy is genuinely non-trivial: the interleaved horn is not
vacuous.

## 6. Which middle points carry the defect

The middle points $a, b$ are the carriers of case-A classes: each
case-A short class is carried by its middle pair $\{a, b\}$ with
$b - a = d < H$.

**Per-point capacity.** Let $x \in B$ be a bulk middle point, i.e.
$[x-H, x+H]$ meets neither strip. By PR #40 §5(iii), every interval of
width $O(H)$ contains $o(\sqrt q)$ points of the middle, so $x$ lies in
at most $o(\sqrt q)$ short pairs $\{x, y\}$, $|x-y| < H$ — one bulk
middle point carries at most $o(\sqrt q)$ short classes. A strip mark
carries at most $O(\sqrt q)$ (the interval $[0,2H)$ holds
$(1/\sqrt2+o(1))\sqrt q$ marks). In aggregate the capacity is ample:
$\sim q$ middle points at $o(\sqrt q)$ each is $o(q^{3/2}) \gg q$,
and $\Theta(\sqrt q)$ strip marks at $O(\sqrt q)$ each is $\Theta(q)$.
**No capacity contradiction follows:** the $(1/2-o(1))q$ short classes
spread over $\sim q$ middle points average $O(1)$ per point. The
counting of §5 is a tracking statement, not a contradiction — it says
where the defect must go (macroscopic partners and/or interleaved
short classes), not that it cannot go there. A contradiction would need
either a bound on $C_s$ (§5, open) or a per-point capacity below $O(1)$
average, which the present bounds do not give.

## 7. Replay

`local-defect-replay.mjs` §(e)–(f) (computation, run Dec 10; re-run
firsthand before commit — exit 0). Full output in `local-defect-run.log`.

- (e) Classification on Singer cores ($q=2,3,4,5,7$; control) and the
  endpoint-concentrated sets of `CYCLIC-DEFECTS.md` §8(d), at
  $H = \lfloor v/4 \rfloor$:

  | fixture | $P_B(H)$ | $S_s$ | $C_s$ | $A_s$ | $A_{\ge H}$ | $A_{\mathrm{macro}}$ | $P_B=Z_B$ |
  |---|---|---|---|---|---|---|---|
  | Singer $q=2,3,4,5,7$ | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
  | conc $q=4$ $\{0,1,5,17,20\}$ | 2 | 1 | 0 | 1 | 1 | 1 | 3 |
  | conc $q=5$ $\{0,2,7,11,29,30\}$ | 3 | 2 | 0 | 1 | 1 | 1 | 4 |
  | conc $q=7$ $\{0,2,7,25,39,52,55,56\}$ | 6 | 2 | 2 | 2 | 0 | 0 | 9 |

  The dichotomy identity $P_B(H) = 2C_s + A_{\ge H} + S_s$ holds exactly
  in every row ($2=2$, $3=3$, $6=6$), as do $A_s = C_s + A_{\ge H}$ and
  $P_B = Z_B$. Both horns occur at finite $q$: $q=4,5$ sit in the first
  horn ($A_{\ge H} = 1$), $q=7$ in the second ($C_s = 2$, $A_{\ge H}=0$).
  Caveat: at these $q$ the asymptotic regime barely exists
  ($H = \lfloor v/4 \rfloor$ vs $\ell = 4,6,9$), and shared classes are
  a large fraction ($S_s/P_B(H) = 1/2, 2/3, 1/3$) — the $o(q)$ shared
  bound is asymptotic only. The table checks the *mechanics*
  (classification, involution, counts), not the asymptotic constants.
- (e, continued) Involution, injectivity of $\varphi$ and $\psi$,
  partner-is-duplicated, realizing-pairing-never-parallel, and the
  one-$d$-per-witness shared bound: exact on all fixtures and on
  **34 random Sidon sets** ($q=3,4,5,7$; $\delta = 0,1,2$; matched and
  unmatched moduli). The dichotomy identity holds exactly on all 34.
- (f) Carrying capacity at $H = \lfloor v/4 \rfloor$: strip max short
  pairs per point $2, 2, 3$ at $q=4,5,7$; the bulk-middle interval
  $[2H, v-2H]$ is empty at this $H$, so the per-middle-point bound is
  not tested at finite $q$ — it rests on PR #40 §5(iii) (written),
  stated as a lemma in §6, not re-proved here.

Note on a corrected fixture: $[0,1,4,14,16,34,37]$ is sometimes cited
as a perfect difference set mod 57; it is **not** Sidon (differences 33
and 3 repeat). The $q=7$ Singer control used here,
$[0,9,16,20,39,49,51,52]$, was found by randomized greedy search and
verified to cover all 28 cyclic classes exactly once.

Reproduction: `node research/sidon-three-defect/local-defect-replay.mjs`
(~20 s).
