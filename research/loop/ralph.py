#!/usr/bin/env python3
"""
Ralph Loop Controller

Karpathy-style auto research loop without ML - pure agentic Ralph loop
for solving Erdős Problems 260 and 261.
"""

import argparse
import json
import sys
import string
from pathlib import Path

SCRIPT_DIR = Path(__file__).parent
CONFIG_FILE = SCRIPT_DIR / "config.yaml"
STATE_FILE = SCRIPT_DIR / "state.json"
ITERATIONS_DIR = SCRIPT_DIR / "iterations"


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
    if not approaches:
        raise ValueError(f"No approaches defined for problem {problem_id}")
    idx = state.get("current_approach_index", 0) % len(approaches)
    return approaches[idx]


def generate_prompt(approach):
    """Generate the prompt for a subagent."""
    context_parts = []
    for src in approach.get("context_sources", []):
        src_path = SCRIPT_DIR / src
        if src_path.exists():
            with open(src_path) as f:
                content = f.read()
                if len(content) > 15000:
                    content = content[:15000] + "\n\n[truncated...]"
                context_parts.append(f"=== {src} ===\n{content}\n")

    lamport_path = SCRIPT_DIR / "lamport-proof.md"
    with open(lamport_path) as f:
        lamport_ref = f.read()[:10000]

    context = "\n\n".join(context_parts)
    template = approach["prompt_template"]
    
    # Use safe substitution with $ for variables
    template = template.replace("${{context}}", context)
    template = template.replace("${{lamport_reference}}", lamport_ref)
    
    return template


def format_approach_for_subagent(approach, prompt):
    """Format approach as instructions for subagent."""
    criteria = '\n'.join('- ' + c for c in approach.get('success_criteria', []))
    return f"""# {approach['name']}

## Description
{approach['description']}

## Target Problem
{approach['target_problem']}

## Success Criteria
{criteria}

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
    print(f"Run 'python ralph.py step' to execute iterations")


def cmd_status(args):
    """Show current status."""
    config = load_config()
    state = load_state()

    print(f"Ralph Loop Status")
    print(f"=================")
    print(f"Active problem: {state['active_problem']}")
    print(f"Iteration: {state['iteration']}/{state['total_iterations']}")
    print(f"Current approach index: {state.get('current_approach_index', 0)}")
    print(f"Paused: {state.get('paused', False)}")

    history = state.get("history", [])
    if history:
        print(f"\nApproaches tried: {len(history)}")
        print(f"Recent history:")
        for h in history[-5:]:
            print(f"  [{h['iteration']}] {h.get('approach', '?')}: {h.get('status', '?')}")
    else:
        print(f"\nNo iterations yet")


def cmd_step(args):
    """Execute a single iteration."""
    config = load_config()
    state = load_state()

    if state.get("paused"):
        print("Loop is paused. Use 'resume' to continue.")
        return

    current_approach = get_current_approach(state, config)
    print(f"Using approach: {current_approach['name']}")

    prompt = generate_prompt(current_approach)

    iter_num = state["iteration"] + 1
    iter_dir = ITERATIONS_DIR / f"{iter_num:03d}"
    iter_dir.mkdir(exist_ok=True)

    prompt_file = iter_dir / "prompt.md"
    with open(prompt_file, "w") as f:
        f.write(prompt)

    full_prompt = format_approach_for_subagent(current_approach, prompt)
    with open(iter_dir / "prompt_for_agent.md", "w") as f:
        f.write(full_prompt)

    print(f"\nIteration {iter_num} prompt saved to {iter_dir}/")
    print(f"\n{'='*60}")
    print("SUBAGENT PROMPT (first 2000 chars):")
    print(f"{'='*60}")
    print(full_prompt[:2000])
    print(f"\n[truncated - full prompt in {iter_dir}/prompt_for_agent.md]")

    state["iteration"] = iter_num
    
    from approaches import list_approaches
    approaches = list_approaches(state["active_problem"])
    state["current_approach_index"] = (state.get("current_approach_index", 0) + 1) % len(approaches)
    
    if iter_num >= state["total_iterations"]:
        state["paused"] = True
        print(f"\nReached max iterations ({state['total_iterations']}) - paused for review")
    
    save_state(state)


def cmd_resume(args):
    """Resume from paused state."""
    state = load_state()
    state["paused"] = False
    save_state(state)
    print("Loop resumed")


def cmd_pause(args):
    """Pause the loop."""
    state = load_state()
    state["paused"] = True
    save_state(state)
    print("Loop paused")


def cmd_result(args):
    """Record result from an iteration."""
    state = load_state()
    iter_num = args.iteration or state["iteration"]
    iter_dir = ITERATIONS_DIR / f"{iter_num:03d}"
    
    if not iter_dir.exists():
        print(f"No iteration {iter_num} found")
        return
    
    if args.file:
        with open(args.file) as f:
            result_text = f.read()
    else:
        result_file = iter_dir / "result.md"
        if result_file.exists():
            with open(result_file) as f:
                result_text = f.read()
        else:
            print(f"No result file in {iter_dir}")
            return
    
    status = args.status
    reason = args.reason
    
    history_entry = {
        "iteration": iter_num,
        "approach": args.approach or get_current_approach(state, load_config())["name"],
        "status": status,
        "reason": reason,
        "summary": result_text[:500] if result_text else None
    }
    
    state.setdefault("history", []).append(history_entry)
    save_state(state)
    
    result_status_file = iter_dir / "status.json"
    with open(result_status_file, 'w') as f:
        json.dump({
            "status": status,
            "reason": reason,
            "summary": result_text[:500] if result_text else None
        }, f, indent=2)
    
    print(f"Recorded result for iteration {iter_num}: {status}")
    if reason:
        print(f"Reason: {reason}")


def main():
    parser = argparse.ArgumentParser(description="Ralph Loop Controller")
    subparsers = parser.add_subparsers()

    subparsers.add_parser("start", help="Start a new run").add_argument("--problem", type=int, help="Problem ID (260 or 261)")
    subparsers.add_parser("status", help="Show status")
    subparsers.add_parser("step", help="Execute single iteration")
    subparsers.add_parser("resume", help="Resume paused loop")
    subparsers.add_parser("pause", help="Pause loop")
    
    parser_result = subparsers.add_parser("result", help="Record iteration result")
    parser_result.add_argument("--status", required=True, choices=["success", "failed", "blocked"])
    parser_result.add_argument("--reason", help="Reason for failure/block")
    parser_result.add_argument("--iteration", type=int, help="Iteration number")
    parser_result.add_argument("--approach", help="Approach name")
    parser_result.add_argument("--file", help="Result file path")

    args = parser.parse_args()

    command_map = {
        "start": cmd_start,
        "status": cmd_status,
        "step": cmd_step,
        "resume": cmd_resume,
        "pause": cmd_pause,
        "result": cmd_result,
    }
    
    command = sys.argv[1] if len(sys.argv) > 1 else None
    if command in command_map:
        command_map[command](args)
    else:
        parser.print_help()


if __name__ == "__main__":
    main()