#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
modules=(TemporalFiber)
for src in TemporalFiber/*.lean; do
  name="TemporalFiber.${src##*/}"
  modules+=("${name%.lean}")
done
lake env lean --run scripts/Audit.lean TemporalFiber "${modules[@]}"
for mod in "${modules[@]}"; do
  lake env lean --run scripts/Replay.lean "$mod"
done
