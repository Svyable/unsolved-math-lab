"""Ralph loop approach definitions."""

from pathlib import Path
import yaml

APPROACHES_DIR = Path(__file__).parent


def list_approaches(problem_id: int) -> list[dict]:
    """List all approaches for a given problem, sorted by priority."""
    approaches = []
    for yaml_file in APPROACHES_DIR.glob("*.yaml"):
        if yaml_file.name == "__init__.py":
            continue
        with open(yaml_file) as f:
            data = yaml.safe_load(f)
            if data and data.get("target_problem") == problem_id:
                approaches.append(data)
    return sorted(approaches, key=lambda x: x.get("priority", 99))


def get_approach_by_name(name: str) -> dict:
    """Get a specific approach by name."""
    for yaml_file in APPROACHES_DIR.glob("*.yaml"):
        if yaml_file.name == "__init__.py":
            continue
        with open(yaml_file) as f:
            data = yaml.safe_load(f)
            if data and data.get("name") == name:
                return data
    raise ValueError(f"Approach not found: {name}")