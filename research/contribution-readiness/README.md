# Contribution readiness: material results first

This is a small, local preflight for the Formal Conjectures and Formal Papers lanes.
It has **no posting, submission, issue creation, status update, scraping, or
automated approval**. Run it on an authorized checkout, not untrusted code.
Do not use it to inflate the number of items proposed upstream.

## What earns attention?

Start each dossier with three sentences: the exact claim, the closest prior result,
and the difference that matters. Pass materiality only if a reviewer can point to:
a new exact resolution, a strict strengthening of a meaningful bound or hypothesis,
an error that changes a mathematical conclusion, or a first trustworthy
formalization that unlocks something other people can use. A smaller certificate
might matter if it enables verification or transfer; a smaller example of a known
failure is not automatically a noteworthy new result. A wrapper that imports the
hard result, a literature corollary, or a finite scan without hits is not a discovery.

Use discovery in parallel but serialize handoffs: maintain at most two candidates
in proof development, and move only one packet into final human review at a time.
Stop a lane if prior work subsumes it or if the proposed measurement cannot change
the conclusion. Scale independent verification before scaling public output.

## Entry points

```sh
cd research/contribution-readiness
python3 -m unittest -v
python3 review.py candidates.json --root ../deepmind-wide-sweep
sh replay.sh
# If needed, set LEAN_BIN to the trusted Lean 4.35.0-rc2 binary.
```

The dossier records SHA-pinned comparison baselines and hashes the local certificate
inputs. Review states and notes are **recorded human judgments**, not computed facts.
The script validates their presence, prevents missing gates, checks artifact bytes, and
reports every hold. It does not fetch remote baselines or decide mathematical
correctness, novelty, license, or reviewer independence. The replay runs only the
two checked-in fixtures, compares Python output byte for byte, and matches the
expected Lean axiom snapshot. It does not certify transitive topology assumptions or
rerun the 273,192-graph discovery sweep.

For new packets, require someone other than the proposer to reconstruct the statement
and compare against the strongest close prior art, then reproduce or independently
derive the witness. Proof review and mechanical replay are separate. Report exactly
which import/axiom or unformalized bridge remains. Anything that survives still
requires human approval before external submission.

- [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/PROOFS.md):
  exact statement equivalence or implication, pinned external certificate, axiom
  audit, duplicate scan, and required registry follow-through. Don't change a remote
  status from a research packet.
- [Formal Papers](https://github.com/google-deepmind/formal-papers/blob/main/CONTRIBUTING.md):
  exact paper version, permissible license, duplicate check, theorem-by-theorem
  coverage, and explicit cLEANsheet/megatheorem dependencies. Use period repositories
  for paper work and PaperLib for genuinely shared theory.

This first run intentionally holds all three inputs. The graph is a useful test
case for transport, not a new disproof; the trisection implication is a scope note,
not a new theorem independent of the cited work; the Lin–Martelli project has not
yet delivered a paper-level formalization. Hold is a result, not a reason to rename
preparation as discovery.
