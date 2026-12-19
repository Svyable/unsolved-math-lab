# AGENTS

This repo is designed for agent-assisted mathematical research.

## Roles
- Problem curator: recovers exact statements, provenance, and references.
- Heuristic explorer: generates candidate approaches, reductions, and analogies.
- Formalizer: ports definitions and claims into Lean.
- Computation agent: runs experiments, searches examples, and stress-tests conjectures.
- Expositor: turns mature work into clean mathematical narrative and interactive content.

## Operating rules
- Never merge a heuristic claim into a proved section without explicit verification.
- Every major claim should record source and status.
- Failed ideas stay documented if they illuminate structure.
- Public-facing pages should separate theorem, proof sketch, and speculation.

## Promotion ladder
1. raw note
2. structured conjecture
3. tested heuristic
4. proof sketch
5. formal proof or audited proof
6. public exposition

## Erdős #460 immediate goals
- recover exact statement and definitions
- map the Lean thread to the original problem
- create a dependency graph of statements and variants
- draft a polished exposition page

## Svyable Lean research and verification

For Svyable research work, read the pinned [Svyable Lean playbook](https://github.com/Svyable/500/blob/217f53f642c504751ae1a35f37bd423e1f5e7505/docs/SVYABLE-LEAN-PLAYBOOK.md) at kickoff. Start from the exact target declaration; distinguish the original problem from variants. Preserve logical coverage, checkpoint costly replay inside each shard, and verify every reused receipt against the exact inputs. Require exact-head replay, a transitive axiom audit and an independently checked final declaration before claiming closure. This supplements local rules; it does not change theorem statements, attribution, approved scope, or upstream permissions.
