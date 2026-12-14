# MacBook Air M4 · Aurora / KWin model checks

Run the four TLA+ modules with the pinned Rust [TLA++ checker](https://github.com/zoratu/tlaplusplus).
Each job checks a proposed or intended behavior and a separate regression configuration.
The pointer regression describes the installed service at review time. A green run
requires that configuration to **fail OneFingerDirection**. Deploying a fix is separate.

## Model boundaries

| Model | Input files and behavior |
| --- | --- |
| PointerDirection | apple-mtp-3f-invert, process_frame. Each report samples 0–4 contacts, a possibly lingering tripletap bit and signed horizontal motion. The proposed policy remembers a swipe through a one-contact bounce but applies mirroring only with two or more contacts. A full lift resets history. Fresh two-finger scroll passes through. |
| ThreeFingerXMirror | Same proxy, coordinate layer. Three slots, uniform unit steps, physical −2…2, padded −8…8, rounded 1.35× displacement. Checks primary-slot agreement, clamping, staggered lifts and idle cleanup through one mirror segment and its single-contact release. Absolute offsets can persist for continuity. Re-entry is checked for direction only in PointerDirection. |
| FullscreenSpaces | fullscreen-spaces/contents/code/main.js. Eligible primary windows, explicit fullscreen versus maximize, excluded overlays, desktop changes, grace expiry and prune retry. Assumes fair timers, abstracts desktop fallback to the primary and treats manual creation plus selection as atomic. Hover eligibility is represented by the fullscreen flag. |
| SlideOverviewPreemption | slide-gesture-fix and threefingeroverview contents/ui/main.qml. Models a stale helper, Slide tail, committed up swipe, preemption, successful open and reload, including safety reload racing the open. Assumes successful D-Bus calls and fair progress. Retry exhaustion, rendering and exact timing are outside the model. |

Run **bash scripts/source-check.sh** on the Mac to compare the service, proxy, scripts,
effect, metadata, configuration and QML files against [the reviewed hashes](sources.sha256).
The legacy three-finger-overview script was disabled. Its files are tracked for drift.
Supporting UI files do not each have a separate behavioral model. Hashes detect edits,
not semantic equivalence. No device input or user configuration is uploaded.

## Reproduce

From the repository root run **bash scripts/verify.sh PointerDirection /path/to/tlaplusplus**.
Substitute any module in the table. The workflow runs each on a separate Ubuntu runner.
The positive run must finish with an empty queue and no violation. Each negative
run must yield a counterexample. A combined negative configuration can stop at its
first failing property. These are finite model checks, not proofs of the installed
Python, JavaScript, QML, kernel events, or arbitrary hardware input.
