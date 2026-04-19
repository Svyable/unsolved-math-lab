# Ralph Loop Implementation Plan

> **For agentic workers:** REQUIRED: Use superpowers:subagent-driven-development (if subagents available) or superpowers:executing-plans to implement this plan. Steps use checkbox (`- [ ]`) syntax for tracking.

**Goal:** Build a Karpathy-style auto research loop (Ralph) that autonomously iterates on proof strategies for Erdős Problems 260 and 261, using subagent dispatch and approach rotation for self-improvement.

**Architecture:** Python CLI controller + OpenCode subagent dispatch + JSON state management. Each iteration: load state → select approach → dispatch subagent → record result → update state → rotate approach.

**Tech Stack:** Python 3, JSON, YAML, OpenCode Task tool for subagent dispatch

---

## File Structure

```
research/loop/
├── config.yaml              # Problem targets, iteration limits, approaches
├── state.json               # Current iteration, active problem, history
├── lamport-proof.md         # Proof standards reference (exists)
├── lamport-proof.tex        # (exists)
├── lamport-proof.pdf        # (exists)
├── approaches/              # Proof/attack strategy definitions
│   ├── __init__.py
│   ├── block_family.yaml
│   ├── tail_identity.yaml
│   ├── greedy_dynamics.yaml
│   └── near_linear.yaml
├── iterations/              # Per-iteration work products
│   └── placeholder          # Empty marker
└── ralph.py                 # Main loop controller

docs/superpowers/plans/      # This plan (exists)
```

---

## Chunk 1: Project Setup & Configuration

### Task 1: Create config.yaml

**Files:**
- Create: `research/loop/config.yaml`

- [ ] **Step 1: Write config.yaml**

```yaml
version: 1

problems:
  - id: 260
    name: "Erdos Problem 260"
    description: "Irrationality of sum a_n/2^{a_n} when a_n/n -> infinity"
    max_iterations: 100
    success_criteria:
      - "Prove new lemma beyond current super-log-gap criterion"
      - "Produce benchmark for 5+ model families"
    context_sources:
      - "../docs/problems/erdos-260.md"
      - "lamport-proof.md"

  - id: 261
    name: "Erdos Problem 261"
    description: "Binary representation n/2^n = sum a_k/2^{a_k}"
    max_iterations: 100
    success_criteria:
      - "Extend verified solvability beyond n=10^4"
      - "Derive two-tail or three-tail identity"
    context_sources:
      - "../docs/problems/erdos-261.md"
      - "lamport-proof.md"

loop:
  max_iterations_per_problem: 100
  pause_for_review_every: 100
  min_time_between_iterations_seconds: 0
  default_problem: 260

approaches_dir: "approaches"
iterations_dir: "iterations"
```

- [ ] **Step 2: Create state.json initial**

```json
{
  "version": 1,
  "iteration": 0,
  "active_problem": 260,
  "total_iterations": 100,
  "approaches_tried": [],
  "current_approach_index": 0,
  "history": [],
  "paused": false
}
```

- [ ] **Step 3: Create placeholder in iterations/**

```bash
touch research/loop/iterations/.gitkeep
```

- [ ] **Step 4: Commit**

```bash
git add research/loop/config.yaml research/loop/state.json research/loop/iterations/.gitkeep
git commit -m "feat: add Ralph loop config and initial state"
```

---

### Task 2: Create approach YAML files

**Files:**
- Create: `research/loop/approaches/block_family.yaml`
- Create: `research/loop/approaches/tail_identity.yaml`
- Create: `research/loop/approaches/greedy_dynamics.yaml`
- Create: `research/loop/approaches/near_linear.yaml`
- Create: `research/loop/approaches/__init__.py`

- [ ] **Step 1: Write block_family.yaml**

```yaml
name: "block_family_irrationality"
description: "Prove irrationality for block union sequences with controlled gap lengths"
target_problem: 260
priority: 1

success_criteria:
  - "Prove irrationality lemma for A = U_j [j^3, j^3 + floor(c*log j)]"
  - "Derive sharp threshold condition on block length"

context_sources:
  - "../docs/problems/erdos-260.md"
  - "lamport-proof.md"
  - "../260/2026-04-14-referee-enhancement.md"

prompt_template: |
  ## Task: Prove irrationality for block family

  You are working on Erdős Problem 260: determine if sum a_n/2^{a_n} is irrational
  when a_n/n → ∞.

  ### Context from Research Notes
  {context}

  ### Reference: Lamport Proof Standards
  {lamport_reference}

  ### Specific Goal
  Focus on block union families of the form:
  A = ∪_{j=1}^∞ [N_j, N_j + L_j]

  where N_j grows rapidly (e.g., N_j = j^3) and L_j is relatively small.

  The referee enhancement note shows that block unions with large gaps
  and unit gaps inside blocks are the natural adversarial model.

  ### Your Task
  1. Analyze the case L_j = floor(c * log j) for various c
  2. Try to prove irrationality for sufficiently small c
  3. If you find a counterexample (rational sum), describe it explicitly

  ### Output Format
  Follow Lamport's structured proof style:
  - State the lemma clearly
  - Prove it with hierarchical structure
  - Name each assertion
  - Cite previous results explicitly
```

- [ ] **Step 2: Write tail_identity.yaml**

```yaml
name: "multi_tail_rigidity"
description: "Extend exact tail identity to multiple non-consecutive terms"
target_problem: 261
priority: 1

success_criteria:
  - "Derive exact two-tail identity"
  - "Classify solutions for k=9,10"

context_sources:
  - "../docs/problems/erdos-261.md"
  - "lamport-proof.md"
  - "../261/2026-04-14-referee-enhancement.md"

prompt_template: |
  ## Task: Extend tail identity for Problem 261

  You are working on Erdős Problem 261: binary representations
  n/2^n = sum a_k/2^{a_k}.

  ### Context
  {context}

  ### Reference: Lamport Proof Standards
  {lamport_reference}

  ### Specific Goal
  The referee enhancement derives an exact identity when the first k-1
  terms are consecutive (a_i = n+i for 1≤i≤k-1).

  Extend this to the case where we have r trailing terms that may not
  be consecutive. Specifically, derive the exact equation when:
  - a_i = n+i for 1 ≤ i ≤ k-r (forced prefix)
  - a_{k-r+1}, ..., a_k are arbitrary with gaps

  ### Your Task
  1. Derive the generalized tail identity
  2. Use it to classify solutions for k=9, k=10
  3. Compare with Tengely-Ulas-Zygadlo's forced-prefix theorem

  ### Output Format
  Follow Lamport's structured proof style with hierarchical assertions.
```

- [ ] **Step 3: Write greedy_dynamics.yaml**

```yaml
name: "greedy_dynamics_termination"
description: "Find invariant for greedy algorithm termination"
target_problem: 261
priority: 2

success_criteria:
  - "Find monotone quantity for greedy dynamics"
  - "Prove termination for one infinite class"

context_sources:
  - "../docs/problems/erdos-261.md"
  - "lamport-proof.md"

prompt_template: |
  ## Task: Analyze greedy dynamics for Problem 261

  You are working on Erdős Problem 261, specifically the greedy algorithm
  that searches for representations n/2^n = sum a_k/2^{a_k}.

  ### Context
  {context}

  ### Reference: Lamport Proof Standards
  {lamport_reference}

  ### Specific Goal
  The Borwein-Loring algorithm uses greedy selection. We need to find
  a monotone invariant or congruence condition that proves termination
  for a nontrivial infinite class.

  ### Your Task
  1. Analyze the greedy process for small n (compute examples)
  2. Look for patterns in successful/unsuccessful cases
  3. Try to prove termination for n = 2^M - M - 1 (the known infinite family)
  4. If you find an invariant, state it as a lemma

  ### Output Format
  Structured proof with named assertions following Lamport.
```

- [ ] **Step 4: Write near_linear.yaml**

```yaml
name: "near_linear_irrationality"
description: "Prove irrationality for near-linear growth sequences"
target_problem: 260
priority: 2

success_criteria:
  - "Analyze a_n = floor(n log n)"
  - "Analyze a_n = floor(n log log n)"

context_sources:
  - "../docs/problems/erdos-260.md"
  - "lamport-proof.md"

prompt_template: |
  ## Task: Analyze near-linear families for Problem 260

  You are working on Erdős Problem 260.

  ### Context
  {context}

  ### Reference: Lamport Proof Standards
  {lamport_reference}

  ### Specific Goal
  These are the "honest frontier" families that satisfy a_n/n → ∞
  with weakest possible superlinearity.

  ### Your Task
  1. Compute growth rates: a_n = floor(n log n), floor(n log log n)
  2. Check if current theorems apply (super-log-gap criterion, Kaneko-Suzuki-Tachiya)
  3. Try to extend the current criteria to handle these cases
  4. Record what new condition would be needed

  ### Output Format
  Structured analysis with named propositions.
```

- [ ] **Step 5: Write approaches/__init__.py**

```python
"""Ralph loop approach definitions."""

from pathlib import Path

APPROACHES_DIR = Path(__file__).parent

def list_approaches(problem_id: int) -> list[dict]:
    """List all approaches for a given problem."""
    approaches = []
    for yaml_file in APPROACHES_DIR.glob("*.yaml"):
        import yaml
        with open(yaml_file) as f:
            data = yaml.safe_load(f)
            if data.get("target_problem") == problem_id:
                approaches.append(data)
    return sorted(approaches, key=lambda x: x.get("priority", 99))
```

- [ ] **Step 6: Commit**

```bash
git add research/loop/approaches/
git commit -m "feat: add approach YAML definitions"
```

---

## Chunk 2: Ralph Controller Core

### Task 3: Implement ralph.py main controller

**Files:**
- Create: `research/loop/ralph.py`

- [ ] **Step 1: Write ralph.py skeleton**

```python
#!/usr/bin/env python3
"""
Ralph Loop Controller

Karpathy-style auto research loop without ML - pure agentic Ralph loop
for solving Erdős Problems 260 and 261.
"""

import argparse
import json
import sys
from pathlib import Path

LOOP_DIR = Path(__file__).parent
CONFIG_FILE = LOOP_DIR / "config.yaml"
STATE_FILE = LOOP_DIR / "state.json"
ITERATIONS_DIR = LOOP_DIR / "iterations"

def load_config():
    """Load configuration."""
    import yaml
    with open(CONFIG_FILE) as f:
        return yaml.safe_load(f)

def load_state():
    """Load current loop state."""
    with open(STATE_FILE) as f:
        return json.load(f)

def save_state(state):
    """Save loop state."""
    with open(STATE_FILE, 'w') as f:
        json.dump(state, f, indent=2)

def get_current_approach(state, config):
    """Get the current approach based on rotation."""
    problem_id = state["active_problem"]
    from approaches import list_approaches
    approaches = list_approaches(problem_id)
    idx = state.get("current_approach_index", 0) % len(approaches)
    return approaches[idx]

def generate_prompt(approach, config):
    """Generate the prompt for a subagent."""
    # Load context from source files
    context_parts = []
    for src in approach.get("context_sources", []):
        src_path = LOOP_DIR / src
        if src_path.exists():
            with open(src_path) as f:
                content = f.read()
                # Truncate if too long
                if len(content) > 15000:
                    content = content[:15000] + "\n\n[truncated...]"
                context_parts.append(f"=== {src} ===\n{content}\n")
    
    # Load Lamport reference
    lamport_path = LOOP_DIR / "lamport-proof.md"
    with open(lamport_path) as f:
        lamport_ref = f.read()[:10000]  # First 10k chars
    
    prompt = approach["prompt_template"].format(
        context="\n\n".join(context_parts),
        lamport_reference=lamport_ref
    )
    return prompt

def format_approach_for_subagent(approach, prompt):
    """Format approach as instructions for subagent."""
    return f"""
# {approach['name']}

## Description
{approach['description']}

## Target Problem
{approach['target_problem']}

## Success Criteria
{chr(10).join('- ' + c for c in approach.get('success_criteria', []))}

---

## Your Task

{prompt}

---

## Important
- Follow Lamport's structured proof style
- Use hierarchical assertions with explicit naming
- Cite previous results explicitly
- If you find a counterexample, describe it precisely
- Output your final result in structured format
"""

# ... CLI handlers below
```

- [ ] **Step 2: Add CLI command handlers**

```python
def cmd_start(args):
    """Start a new loop run."""
    config = load_config()
    state = load_state()
    
    problem_id = args.problem or config["loop"]["default_problem"]
    state["active_problem"] = problem_id
    state["iteration"] = 0
    state["paused"] = False
    
    save_state(state)
    print(f"Started Ralph loop for problem {problem_id}")
    print(f"Run 'ralph.py step' to execute iterations")

def cmd_status(args):
    """Show current status."""
    config = load_config()
    state = load_state()
    
    print(f"Ralph Loop Status")
    print(f"=================")
    print(f"Active problem: {state['active_problem']}")
    print(f"Iteration: {state['iteration']}/{state['total_iterations']}")
    print(f"Current approach index: {state.get('current_approach_index', 0)}")
    print(f"Approaches tried: {len(state.get('history', []))}")
    print(f"Paused: {state.get('paused', False)}")
    
    # Show history summary
    history = state.get("history", [])
    if history:
        print(f"\nRecent history:")
        for h in history[-5:]:
            print(f"  [{h['iteration']}] {h.get('approach', '?')}: {h.get('status', '?')}")

def cmd_step(args):
    """Execute a single iteration."""
    config = load_config()
    state = load_state()
    
    if state.get("paused"):
        print("Loop is paused. Use 'resume' to continue.")
        return
    
    # Get current approach
    approach = get_current_approach(state, config)
    print(f"Using approach: {approach['name']}")
    
    # Generate prompt
    prompt = generate_prompt(approach, config)
    
    # Save iteration prompt
    iter_num = state["iteration"] + 1
    iter_dir = ITERATIONS_DIR / f"{iter_num:03d}"
    iter_dir.mkdir(exist_ok=True)
    
    with open(iter_dir / "prompt.md", "w") as f:
        f.write(prompt)
    
    # Return prompt for subagent execution
    print(f"\nIteration {iter_num} prompt saved to {iter_dir}/prompt.md")
    print(f"\n{'='*60}")
    print("SUBAGENT PROMPT:")
    print(f"{'='*60}")
    print(format_approach_for_subagent(approach, prompt))
    
    # Note: Actual subagent dispatch would happen here in integrated version
    # For now, output is saved for manual/rpc execution

def cmd_resume(args):
    """Resume from paused state."""
    state = load_state()
    state["paused"] = False
    save_state(state)
    print("Loop resumed")

def main():
    parser = argparse.ArgumentParser(description="Ralph Loop Controller")
    subparsers = parser.add_subparsers()
    
    subparsers.add_parser("start", help="Start a new run")
    subparsers.add_parser("status", help="Show status")
    subparsers.add_parser("step", help="Execute single iteration")
    subparsers.add_parser("resume", help="Resume paused loop")
    subparsers.add_parser("pause", help="Pause loop")
    
    subparsers.add_parser("run", help="Run loop continuously (not implemented)")
    
    args = parser.parse_args()
    
    if hasattr(args, 'func'):
        args.func(args)
    else:
        parser.print_help()

if __name__ == "__main__":
    main()
```

- [ ] **Step 3: Test the controller**

```bash
cd research/loop
python ralph.py status
python ralph.py start --problem 260
python ralph.py status
python ralph.py step
```

Expected: Status shows initial state, start sets problem 260, step generates prompt

- [ ] **Step 4: Commit**

```bash
git add research/loop/ralph.py
git commit -m "feat: add Ralph loop controller"
```

---

### Task 4: Add subagent integration

**Files:**
- Modify: `research/loop/ralph.py`

- [ ] **Step 1: Add subagent dispatch function**

```python
def dispatch_subagent(approach, prompt, result_path):
    """Dispatch a subagent to execute the approach.
    
    Uses OpenCode Task tool via subprocess or API.
    """
    formatted = format_approach_for_subagent(approach, prompt)
    
    # Save the full prompt for subagent
    with open(result_path / "prompt_for_agent.md", "w") as f:
        f.write(formatted)
    
    # In integrated version, this would call OpenCode Task tool
    # For now, we write a shell script that can be executed
    script = f"""#!/bin/bash
# This script dispatches to OpenCode subagent for iteration {iteration}
# Execute with: opencode task --prompt "$(cat prompt_for_agent.md)"
echo "Subagent dispatch not implemented - copy prompt_for_agent.md to execute manually"
"""
    with open(result_path / "dispatch.sh", "w") as f:
        f.write(script)
    
    return result_path / "prompt_for_agent.md"
```

- [ ] **Step 2: Add iteration recording**

```python
def record_iteration_result(state, approach, result_text, status, reason=None):
    """Record the result of an iteration."""
    iter_num = state["iteration"] + 1
    
    state["iteration"] = iter_num
    
    history_entry = {
        "iteration": iter_num,
        "approach": approach["name"],
        "status": status,
        "reason": reason,
        "summary": result_text[:500] if result_text else None
    }
    
    state.setdefault("history", []).append(history_entry)
    
    # Update approach index for rotation
    config = load_config()
    from approaches import list_approaches
    approaches = list_approaches(state["active_problem"])
    state["current_approach_index"] = (state.get("current_approach_index", 0) + 1) % len(approaches)
    
    # Check if we should pause
    if iter_num >= state["total_iterations"]:
        state["paused"] = True
    
    save_state(state)
    return history_entry
```

- [ ] **Step 3: Commit**

```bash
git add research/loop/ralph.py
git commit -m "feat: add subagent integration and result recording"
```

---

## Chunk 3: Testing & Refinement

### Task 5: Run first iteration test

**Files:**
- Execute: `research/loop/ralph.py`

- [ ] **Step 1: Test full flow**

```bash
cd research/loop
python ralph.py start --problem 260
python ralph.py status
python ralph.py step
# Check iterations/001/ for output
ls -la iterations/001/
cat iterations/001/prompt.md | head -50
```

- [ ] **Step 2: Verify prompt quality**

The generated prompt should include:
- Problem 260 context
- Reference to Lamport proof standards
- Specific goal for block family approach
- Clear success criteria

- [ ] **Step 3: Test problem 261**

```bash
python ralph.py start --problem 261
python ralph.py step
ls iterations/002/
```

- [ ] **Step 4: Commit test results**

```bash
git add research/loop/iterations/
git commit -m "test: first iteration prompts generated"
```

---

## Summary

**Total Tasks:** 5 tasks across 3 chunks

**Files Created:**
- `config.yaml` - Loop configuration
- `state.json` - Initial state
- `approaches/block_family.yaml` - Block family approach
- `approaches/tail_identity.yaml` - Multi-tail rigidity
- `approaches/greedy_dynamics.yaml` - Greedy dynamics
- `approaches/near_linear.yaml` - Near-linear analysis
- `approaches/__init__.py` - Approach loader
- `ralph.py` - Main controller

**Testing:**
- `ralph.py status` - Show state
- `ralph.py start --problem N` - Initialize
- `ralph.py step` - Execute iteration

**Next:**
- Add actual subagent dispatch integration
- Run full 100-iteration loops
- Add human review checkpoints
