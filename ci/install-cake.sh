#!/usr/bin/env bash
# Build the published CakeML checker in a temporary directory, from pinned files.
set -euo pipefail
out="${1:?usage: bash ci/install-cake.sh empty-output-directory}"
mkdir -p "$out"
cd "$out"
hash=2f20b1486c7c22d9e78417c6e956004b3f0bf1f2
case "$(uname -m)" in
  x86_64) asm=cake_lpr.S
          sha=d20ceae0d8fe973a03a1ba8db623b2594161721ab9091305ae60cd581dcc78f7 ;;
  aarch64|arm64) asm=cake_lpr_arm8.S
                  sha=50b63e18facbf1e6a814ab4bd5c9c9175d59ba3eb271286ffaabff5499c4852b ;;
  *) echo 'cake_lpr requires x86_64 or ARMv8' >&2; exit 1 ;;
esac
for f in basis_ffi.c "$asm"; do
  curl -fsSL --retry 4 --max-time 120 \
    "https://raw.githubusercontent.com/tanyongkiam/cake_lpr/$hash/$f" -o "$f"
done
printf '%s  %s\n' bd498883fdc0577d734a771fe8197c5ff571f2abdd769b8dc95d46818db5cbbc basis_ffi.c "$sha" "$asm" > checksums.txt
if command -v sha256sum >/dev/null; then
  sha256sum --check checksums.txt
else
  shasum -a 256 -c checksums.txt
fi
"${CC:-cc}" -O2 -DCML_HEAP_SIZE=768 -DCML_STACK_SIZE=64 basis_ffi.c "$asm" -o cake_lpr
echo "cake_lpr $hash ($asm)"
