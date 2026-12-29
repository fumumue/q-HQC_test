#!/usr/bin/env bash
set -euo pipefail

usage() {
  cat <<'EOF'
Usage:
  ./run.sh -p PRIME -k DEGREE -m MESSAGE_LENGTH -w RANDOM_ERROR_WEIGHT [--] [plaintext]

Example:
  ./run.sh -p 20023 -k 512 -m 64 -w 64 "Hello, Niederreiter!"

Meaning:
  -p  prime modulus N
  -k  Goppa polynomial degree K (decoding limit T=K/2)
  -m  plaintext length in bytes (PT_LEN)
  -w  additional random error weight (RND_LEN)

The total injected error weight is m+w. The existing decoder requires
m+w <= K/2. The source also requires a prime p and p > 256.
EOF
}

P=20023
K=512
M=64
W=64

while (($#)); do
  case "$1" in
    -p) [[ $# -ge 2 ]] || { usage >&2; exit 2; }; P=$2; shift 2 ;;
    -k) [[ $# -ge 2 ]] || { usage >&2; exit 2; }; K=$2; shift 2 ;;
    -m) [[ $# -ge 2 ]] || { usage >&2; exit 2; }; M=$2; shift 2 ;;
    -w) [[ $# -ge 2 ]] || { usage >&2; exit 2; }; W=$2; shift 2 ;;
    -h|--help) usage; exit 0 ;;
    --) shift; break ;;
    -*) echo "Unknown option: $1" >&2; usage >&2; exit 2 ;;
    *) break ;;
  esac
done

MSG="${1:-Hello, Niederreiter PKE!}"

for x in "$P" "$K" "$M" "$W"; do
  [[ "$x" =~ ^[0-9]+$ ]] || { echo "Parameters must be non-negative integers." >&2; exit 2; }
done
(( P > 256 )) || { echo "Error: p must be > 256 because plaintext bytes are encoded as byte+1." >&2; exit 2; }
(( K >= 2 && K % 2 == 0 )) || { echo "Error: K must be an even integer >= 2." >&2; exit 2; }
(( M >= 1 && W >= 0 )) || { echo "Error: message length must be >= 1 and weight >= 0." >&2; exit 2; }
(( M + W <= K / 2 )) || { echo "Error: m+w must be <= K/2 (decoder limit)." >&2; exit 2; }
(( M < P / 2 )) || { echo "Error: message length must be smaller than p/2 for the current position layout." >&2; exit 2; }

# A simple deterministic primality test for the supported integer range.
is_prime() {
  local n=$1 d
  (( n >= 2 )) || return 1
  (( n % 2 == 0 )) && { (( n == 2 )); return; }
  for ((d=3; d*d<=n; d+=2)); do
    (( n % d != 0 )) || return 1
  done
  return 0
}
is_prime "$P" || { echo "Error: p must be prime." >&2; exit 2; }

ROOT="$(cd "$(dirname "$0")" && pwd)"
BUILD_DIR="${TMPDIR:-/tmp}/fujiyama-pke-build"
mkdir -p "$BUILD_DIR"
BIN="$BUILD_DIR/fujiyama_pke_${P}_${K}_${M}_${W}"

CC="${CC:-cc}"
CFLAGS="${CFLAGS:--O2 -std=gnu11 -Wall -Wextra}"

# chash-p.c is included by the source, so it must be beside fujiyama_pke.c.
"$CC" $CFLAGS \
  -DN="$P" -DK="$K" -DPT_LEN="$M" -DRND_LEN="$W" \
  "$ROOT/fujiyama_pke.c" -lm -o "$BIN"

exec "$BIN" "$MSG"
