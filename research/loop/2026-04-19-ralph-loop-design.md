# Ralph Loop Design: Agentic Autoresearch for Erdős 260/261

## Overview

Build a Karpathy-style auto research loop without ML—pure agentic Ralph loop with self-improvement to solve Problems 260 and 261.

## Architecture

```
research/loop/
├── config.yaml              # Problem targets, iteration limits, approaches
├── state.json              # Current iteration, active problem, history
├── lamport-proof.md        # Proof standards reference
├── approaches/             # Proof/attack strategy definitions
│   ├── block_family.yaml
│   ├── tail_identity.yaml
│   ├── greedy_dynamics.yaml
│   └── near_linear.yaml
├── iterations/             # Per-iteration work products
│   ├── 001/
│   │   ├── prompt.md
│   │   ├── result.md
│   │   └── status.json
│   └── ...
└── ralph.py                # Main loop controller
```

## Core Loop Flow

Each iteration executes:

1. **Read State** — Load `state.json` for current problem, iteration count, failed approaches
2. **Select Approach** — Rotate to next untried approach from `approaches/`
3. **Generate Prompt** — Fill approach template with context from research notes
4. **Dispatch Subagent** — Launch OpenCode subagent to attempt proof/computation
5. **Record Result** — Save iteration output to `iterations/{NNN}/`
6. **Update State** — Increment iteration, log success/failure
7. **Self-Improve** — If failed, mark approach as tried; rotate to next
8. **Check Limits** — After 100 iterations, pause for human review

## Approach Definitions

Each approach in `approaches/*.yaml` contains:

```yaml
name: "block_family_irrationality"
description: "Prove irrationality for block unions with length <= c*log n"
target_problem: 260
success_criteria:
  - "Prove lemma for A = U_j [j^3, j^3 + c*log j]"
  - "Derive gap threshold condition"
context_sources:
  - "../docs/problems/erdos-260.md"
  - "lamport-proof.md"
prompt_template: |
  You are working on Problem 260: ...
  Reference: {context}
  Goal: {goal}
  Use structured proof following Lamport method.
```

## Self-Improvement Mechanism

- **Approach Rotation**: When approach N fails, try N+1
- **Failure Logging**: Each failure records:
  - Why it failed (counterexample, logical gap, computation limit)
  - What partial results were obtained
  - Suggested next steps
- **Progress Tracking**: Maintains success criteria from `research/2026-04-14-ralph-loop-theory.md`

## State Schema

```json
{
  "version": 1,
  "iteration": 42,
  "active_problem": 260,
  "total_iterations": 100,
  "approaches_tried": ["block_family", "tail_identity", "near_linear"],
  "current_approach": "greedy_dynamics",
  "history": [
    {
      "iteration": 1,
      "approach": "block_family",
      "status": "failed",
      "reason": "counterexample found",
      "notes": "L_j too large allows rational"
    }
  ]
}
```

## Iteration Output

Each `iterations/NNN/` contains:

- `prompt.md` — Input prompt sent to subagent
- `result.md` — Subagent's output
- `status.json` — `{status: "success|failed|blocked", reason?: string, evidence?: string}`

## Proof Standards (from Lamport)

All proof attempts must follow:

1. **Hierarchical Structure** — Clear statement, proof, lemma hierarchy
2. **Naming** — Every assertion named and referenced
3. **Explicit Justification** — Each step cites previous facts
4. **No Prose Proofs** — Use structured assertions

## Configuration

```yaml
problems:
  - id: 260
    target: "irrationality under a_n/n -> infinity"
    max_iterations: 100
  - id: 261
    target: "universal solvability or continuum multiplicity"
    max_iterations: 100

loop:
  max_iterations_per_problem: 100
  pause_for_review_every: 100
  min_time_between_iterations_seconds: 0
```

## Ralph Controller Interface

```bash
# Start loop for problem 260
python ralph.py start --problem 260

# Resume from last state
python ralph.py resume

# Check status
python ralph.py status

# Trigger single iteration
python ralph.py step
```

## Next Steps

1. Create `config.yaml` with problem definitions
2. Create approach YAML files for each strategy
3. Implement `ralph.py` controller
4. Add initial approaches from research notes (rank 1-4)
5. Test single iteration
6. Run full loop

## References

- Lamport proof standards: `lamport-proof.md`
- Problem context: `../docs/problems/erdos-260.md`, `../docs/problems/erdos-261.md`
- Research theory: `../2026-04-14-ralph-loop-theory.md`
