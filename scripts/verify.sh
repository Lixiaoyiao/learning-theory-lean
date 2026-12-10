#!/usr/bin/env sh
set -eu

script_dir=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
for interpreter in python3 python; do
  if command -v "$interpreter" >/dev/null 2>&1 &&
      "$interpreter" -c 'import sys; raise SystemExit(sys.version_info < (3, 10))' >/dev/null 2>&1; then
    exec "$interpreter" "$script_dir/verify.py" "$@"
  fi
done
printf '%s\n' 'Python 3.10 or newer is required.' >&2
exit 1
