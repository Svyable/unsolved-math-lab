#!/usr/bin/env bash
set -euo pipefail
packet="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
fc="$(cd "${1:?usage: bash replay.sh /path/to/formal-conjectures}" && pwd)"
cd "$fc"
lake env lean -DwarningAsError=true "$packet/OrderedAttachment.lean"
lake env lean -DwarningAsError=true "$packet/CocomparabilityTarget.lean"
