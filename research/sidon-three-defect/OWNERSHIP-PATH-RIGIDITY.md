# Ownership path rigidity — certified finite support, open saturation bridge

Status: **Lean-certified supporting lemma only.** No improved Erdős #30 bound,
no solution, no Palomar submission. Owner/claim: this isolated burner on
`research/sidon-ownership-path-rigidity`, based on PR #57 at
`791642a0dad4a1f4c23c14151d443f537db1d6ec`.
Checked source commit: `38746162d68b54d9fdbdd04b7d079d8a3bc549ee`.

## Scan / spec / concentrate

Full target: https://www.erdosproblems.com/30 and
https://github.com/Svyable/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/30.lean:
for all positive epsilon, h(N) - sqrt(N) = O(N^epsilon).

The current upper-bound inverse attack is PR #57, FORCED-WINDOW-FUNCTIONAL.md
section 7, together with COMPARABLE-SCALE-OWNERSHIP.md at 4225d18.
The written saturation argument forces an escaped-ownership total
at least (1/1369-o(1))*sqrt(N), via the finite inequality
2738 E + 1369(l-r)^2 >= (l+r)^2. Only the scalar step is previously
certified; the asymptotic and combinatorial premises are not fully formalized.
The live gap is an arithmetic multiscale-rigidity obstruction for the
overlap ledger, not another pair marginal or capacity bound. PR #57's
multiscale_rigidity_SPEC has abstract propositions (including BadWindow)
and admissions, so it is not an exact certified reduction.

## Define / attack

An owner edge (a,b,x,y) has endpoint labels a in L, b in R,
bulk marks x,y in B, all four in the ambient integer Sidon set A,
x<y, and x+a+N=y+b. B is disjoint from both endpoint sets.
This is the arithmetic relation in PR #57's overlapTriples, expressed
without list implementation details. The standalone Sidon predicate
requires equality of unordered summands whenever two sums agree.
It is not a proof of the translation from the original Mathlib API.

New theorem: two composable edges x->y->z with labels (a,b),(c,d)
are uniquely determined by the two unordered label multisets {a,c}
and {b,d}, considered separately. If another two-edge path has
the same two multisets, all three marks and all four ordered labels
are equal. This is not just injectivity for a fixed label pair.

Proof: add the two edge equalities. The total difference is
2N+a+c-b-d. Sidon difference uniqueness fixes both endpoints.
The four possible permutations of the label marginals then leave:
same first left label, same first right label, or both swapped.
The first two force equality by sum uniqueness and endpoint/bulk
disjointness. The last identifies the first edge of the second path
with the second edge of the first, contradicting strict forward order.

Nonvacuity check (finite integer arithmetic, not a Lean theorem):
N=19, A={0,2,6,7,15,18}, L={0}, R={15,18}, B={2,6,7}.
The 15 positive differences are distinct; the owner path 2->6->7
has labels (0,15),(0,18). Found by a small local Python enumeration.
The theorem permits repeated labels in a marginal and rules out
distinct paths, not the existence of all two-step paths.

## Certify

File: OwnershipPathRigidity.lean
Toolchain: Lean 4.35.0-rc2, arm64-apple-darwin24.6.0,
compiler commit 11acb17ec6b07a8f9e9173e6845197929540936b.
Executed in an isolated temporary directory on the connected Mac:

```sh
lean +leanprover/lean4:v4.35.0-rc2 -DwarningAsError=true OwnershipPathRigidity.lean
```

Exit 0. No Mathlib dependency, imports, sorry, admit or custom axiom.
The initial import-Lean run was stopped under severe concurrent build
pressure; the prelude-only retry elaborated the proofs but failed
the warning policy for an implicitly used variable. Renaming it
_huv and rerunning gave exit 0. Actual output:

```
'SidonOwnershipPath.endpoints_unique' depends on axioms: [propext, Quot.sound]
'SidonOwnershipPath.same_source_left' depends on axioms: [propext, Quot.sound]
'SidonOwnershipPath.same_source_right' depends on axioms: [propext, Quot.sound]
'SidonOwnershipPath.two_step_fingerprint' depends on axioms: [propext, Quot.sound]
```

SHA-256: 4e0379d600f6d341e7cb2fc457f0afe76d5735694dacdc7103672264b502c0d0
Git blob: 84179a2c8b0c47bc5eb0189669dd25aaceb739f6.
Remote git hash-object matches the GitHub blob at the checked source commit.
The source file is standalone, so the narrow direct Lean invocation used
the same warning-as-error policy; no full lake build or independent
kernel replay was run. No certification of imported research ancestors
or of the asymptotic assembly is implied.

## Reduce / queue

No certified reduction of the full conjecture or benchmark improvement
is asserted. The new finite forbidden configuration does not by itself
close the arithmetic rigidity gate: a matching of pairwise disjoint
owner edges has no composable paths at all and evades the fingerprint.
This is precisely the abstract capacity limitation in 4225d18 section 4.

Highest-leverage next target: prove an intrinsic obstruction even for
a matching of disjoint owners, using integer equations plus the all-scale
short occupation and bulk window bounds; equivalently in the existing
saturation program, establish |P_L intersect P_R|=o(sqrt(N)) under the
same pinned saturation hypotheses, contradicting the written forced total.
First make those asymptotic hypotheses concrete (not arbitrary Props)
and connect the local Sidon predicate and owner relation to the actual
Mathlib/ledger definitions. This next implication remains open.
Do not add arbitrary axioms or infer a contradiction merely from
the number of edges or paths.

Full two-sided N^epsilon still needs both upper exponent improvement
and lower-bound control. This artifact advances one finite ingredient
in the upper-bound attack only.
