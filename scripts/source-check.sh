#!/usr/bin/env bash
# Run on the Aurora host to detect drift since the model review.
set -euo pipefail
cd "$(dirname "$0")/.."
sources() {
  sha256sum /usr/local/bin/apple-mtp-3f-invert /etc/systemd/system/apple-mtp-3f-invert.service
  cd "$HOME/.local/share/kwin"
  find scripts/{fullscreen-spaces,slide-gesture-fix,three-finger-overview} effects/threefingeroverview \
    -type f ! -name LICENSE -print0 | LC_ALL=C sort -z | xargs -0 sha256sum
}
diff -u sources.sha256 <(sources)
