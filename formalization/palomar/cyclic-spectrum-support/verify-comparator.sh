#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
prefix=$(lean --print-prefix)
for tool in lake leanexport leanchecker nanoda_bin con-ron; do
  test -x "$prefix/bin/$tool" || { echo "Missing bundled tool: $tool"; exit 1; }
done
command -v bwrap >/dev/null
config=$(mktemp)
trap 'rm -f "$config"' EXIT
python3 - comparator.json "$config" "$prefix" <<'PY'
import json, pathlib, sys
source, destination, prefix = sys.argv[1:]
cfg = json.loads(pathlib.Path(source).read_text())
assert "external_kernels" not in cfg
cfg.pop("enable_nanoda", None)
cfg["external_kernels"] = {
    "nanoda": [f"{prefix}/bin/nanoda_bin"],
    "con-ron": [f"{prefix}/bin/con-ron"],
}
pathlib.Path(destination).write_text(json.dumps(cfg, indent=2) + "\n")
PY
lake comparator --config "$config"
