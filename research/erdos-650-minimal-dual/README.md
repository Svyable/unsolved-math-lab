# Minimal Hall circuits: exact dual linear-track bridge

Parent: exact-LRA candidate at 19eb855da8cb1714452fd85570f19b9149ed787d.
The parent reports computational UNSAT for the 21 profiles through
thirteen, not kernel-checked UNSAT. This child does not assert f3(13)=13.
Compare the saturated-half-grid and sharp-four branches. The general
dual expansion is classical finite matching structure, not a novelty
claim for Hall's theorem or transversal matroid circuits. The new
problem-specific formulation is the exact bounded linear track relation
on the actual same-window minimal obstruction.

## Exact statements

For a finite neighborhood map t and S with |N(S)|<|S|, choose a
minimal deficient subset. Then |G|+1=|S| for G=N(S).
For every nonempty U subset G, the number of rows incident to U is
at least |U|+1. Conversely this strict right-side condition plus the
exact size gap implies minimal deficiency on the original row side.
Proof: rows avoiding U form a proper subset of S, whose neighborhood
is contained in G\U. Subtract its Hall bound from |S|=|G|+1.
For the converse use U=G\N(T) for a proper T. If U is empty, the
cardinality bound is immediate; otherwise the touching rows all lie
in S\T. This is formalized in circuit_iff_dual.

Every mark is incident to at least two distinct rows. Erasing any
one row preserves the entire union exactly. Singleton tests alone
are insufficient: rows {0,1},{0,1},{2},{2} have exact defect one and
every mark degree two, but the first two marks touch only two rows.
Nonminimal deficiency also need not give two support rows at every
mark: rows {0},{0},{1}.

## Exact divisor-to-linear bridge

Let k,N be natural, a a positive stride <=N. Work in the strict
integer window (k,k+3N). The canonical crossing pair is
u_a=k+N-(k+N)%a and v_a=u_a+a. Both belong to the actual complete
multiple set of a. For any two actual multiples u<=v in the window,
v=u+j*a and j+1<=|marks(a)|: the j+1 intermediate multiples inject
into the actual neighbor set. This is span_card.

For an actual row a in S and actual union mark b in G, define
OnTrack(u,a,g,b) by existence of j with j+1<=g and
(b=u+j*a or u=b+j*a), where g=|G|. The theorem onTrack_iff_actual
proves this predicate EQUIVALENT to b being an actual multiple
inside the window. Consequently trackTouches_eq gives the exact
same-subset equality for every U subset G, and circuit_iff_linear_cuts
substitutes the bounded linear track relation into every right cut.

For a minimal thirteen-row obstruction there are twelve marks, so
j<=11. With sorted positions and selected crossing pairs, substitute
a=v-u. The disjunction over j=0,...,11 is linear in the unknown
positions. Each mark must lie on at least two DIFFERENT selected
tracks; every nonempty subset U of marks must touch at least |U|+1.
The latter is a stronger finite constraint, not a replacement for
the exact complete neighborhood, and can be generated lazily as
violated cuts. No bound on k or N is assumed.

The bounded track relation is exact on the actual union. A relaxed
geometric model satisfying the new constraints need not realize
integer divisibility. If all geometric candidates are excluded by
checked certificates, the actual obstructions are excluded. This
does not promote the prior Z3 answers to Lean theorems.

## Hall and real transport

matching_or_circuit derives an actual minimal circuit from the
absence of an injection on the original divisor set. The
real_matching_of_no_circuit theorem recovers an injective divisible
matching in the strict real window using floor x (x>=1). The integer
window is contained in the real one. No closure of either outer
endpoint, no normalization of divisibility.

## Exact remaining gate

Produce independently checked UNSAT certificates for each of the
twenty-one exact-LRA systems, or use the stronger dual-track formulation
to give direct proofs for the ten thirteen-row profiles. The finite
ordering/profile enumeration and the solver certificate import are
not included in this module. The earlier proof through twelve is
unchanged. No external historical priority, registry or merge claim.

## Pin and evidence

This independent module uses the installed Lean 4.35.0-rc2 and
Mathlib 065356127b1dc0016f66b7283ce0ce2c4055aa55, not the previous
4.33.1 parent proof environment. No parent files or global toolchain
were changed. Its mathematical interfaces are explicit and do not
import any parent result. Rebuilding against another toolchain is a
separate gate.

Run from this directory after installing the pinned cache:
    bash check.sh
Local alternative: set ERDOS650_LEAN_BIN and LEAN_PATH to the pinned
compiler and Mathlib cache. The script audits fifteen named declarations,
then checks abstract circuits exhaustively and actual integer windows.
Local source build exit 0 with warnings fatal; only standard axioms.
The local receipt is distinct from remote exact-head CI.
