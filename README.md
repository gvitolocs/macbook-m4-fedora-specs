# MacBook Air M4 (Aurora Fedora 45) — Formal Verification with TLA++ (Rust)

Formal **TLA+ specifications** and **safety/liveness properties** verified with [**TLA++ (`tlaplusplus`)**](https://github.com/zoratu/tlaplusplus) — the Rust TLA+ model checker — running on parallel **16 GB RAM GitHub Actions VMs** on every branch.

Each specification models a real concurrency / state-machine bug discovered and fixed on the MacBook Air 13" M4 (Aurora Fedora 45, KDE Plasma 6.8 Wayland), paired with:
1. **Fixed model (`*.cfg`)** — verified to hold **zero violations** across the entire reachable state space.
2. **Bug-reproduction model (`*_Buggy.cfg`)** — verified to **produce a counterexample (`violation=true`)**, proving the invariants and temporal properties are non-vacuous and catch the exact bugs seen in production.

## Specifications & Properties

| Specification | Real Component | Verified Properties | Bug Caught by `*_Buggy.cfg` |
|---|---|---|---|
| [`specs/ThreeFingerXMirror.tla`](specs/ThreeFingerXMirror.tla) | `/usr/local/bin/apple-mtp-3f-invert` | `NoTouchJump`, `NoClampingWall`, `NoStaggeredLiftReversal`, `OneFingerVerbatim`, `CleanIdleReset` | Clamping wall on staggered right-half swipes, `ABS_X` handoff jump, and `3→2` lift direction reversal |
| [`specs/FullscreenSpaces.tla`](specs/FullscreenSpaces.tla) | `fullscreen-spaces` KWin script + `dodgewindows` panels | `AlwaysAtLeastOneDesktop`, `OverlayNeverCreatesSpace`, `MaximizedSpaceAllowsHover`, `NoPermanentOrphanDesktop` (liveness) | 8s creation grace-period timer drop leaving permanent empty desktops, and `fullScreen=true` blocking panel hover |
| [`specs/SlideOverviewPreemption.tla`](specs/SlideOverviewPreemption.tla) | `threefingeroverview` SceneEffect + `SlideEffect` preemption | `SingleFullScreenEffect`, `SlideEventuallyReloaded` (liveness), `UpSwipeOpensOverview` (liveness) | Rapid `KWin reconfigure` making declarative `slide-gesture-fix` stale and blocking Overview after horizontal swipes |

## How Branch Verification Works

Every push to any branch triggers [`.github/workflows/verify-tla.yml`](.github/workflows/verify-tla.yml), which:
1. Builds `tlaplusplus` (Rust, release mode) with Cargo caching.
2. Fans out a parallel matrix of **16 GB RAM Linux VMs** (`ubuntu-latest`), one per specification.
3. Runs `tlaplusplus run-tla` with `--queue-memory-ceiling-pct 80` on both the fixed `.cfg` (asserting `violation=false`) and the buggy `.cfg` (asserting `violation=true`).
