---------------------- MODULE SlideOverviewPreemption ----------------------
EXTENDS Integers

(*
  Formal model of KWin's full-screen effect slot contention between:
  - SlideEffect (horizontal 3-finger desktop switch, ~850ms spring tail)
  - threefingeroverview SceneEffect (vertical 3-finger UP Overview)
  - Declarative slide-gesture-fix KWin script (can become stale after rapid KWin reconfigure)

  Committed gestures only. Successful D-Bus calls and eventual slot access assumed.
  The safety reload may race the pending open.
  Models:
  - Fixed model (SelfHealingInOverview = TRUE): threefingeroverview itself invokes
    unloadEffect("slide") when effect.start() is blocked by SlideEffect, opens Overview,
    and reloads SlideEffect 80ms after release (or via 1500ms safety timer).
  - Buggy model (SelfHealingInOverview = FALSE): relies only on declarative slide-gesture-fix,
    which breaks after rapid KWin reconfigure -> UP swipe during SlideEffect tail is lost!
*)

CONSTANTS
    SelfHealingInOverview  \* fixed: TRUE, buggy: FALSE

VARIABLES
    fsSlot,          \* "none" | "slide" | "overview" (KWin single full-screen effect slot)
    slideLoaded,     \* BOOLEAN: whether SlideEffect is currently loaded
    scriptStale,     \* BOOLEAN: declarative slide-gesture-fix broken by KWin reconfigure
    upPending,       \* BOOLEAN: user performed a committed 3-finger UP swipe
    preempted,       \* BOOLEAN: unloadSlide was called and needs reload
    overviewOpened   \* BOOLEAN: Overview successfully opened for the pending UP swipe

vars == <<fsSlot, slideLoaded, scriptStale, upPending, preempted, overviewOpened>>

Init ==
    /\ fsSlot = "none"
    /\ slideLoaded = TRUE
    /\ scriptStale = FALSE
    /\ upPending = FALSE
    /\ preempted = FALSE
    /\ overviewOpened = FALSE

\* User performs a 3-finger horizontal swipe -> SlideEffect claims the full-screen slot
HorizontalSwipe ==
    /\ fsSlot = "none"
    /\ slideLoaded
    /\ ~upPending
    /\ fsSlot' = "slide"
    /\ UNCHANGED <<slideLoaded, scriptStale, upPending, preempted, overviewOpened>>

\* SlideEffect's 850ms spring tail finishes naturally
SlideTailFinishes ==
    /\ fsSlot = "slide"
    /\ fsSlot' = "none"
    /\ UNCHANGED <<slideLoaded, scriptStale, upPending, preempted, overviewOpened>>

\* Rapid KWin reconfigure can leave declarative slide-gesture-fix stale
KWinReconfigure ==
    /\ ~scriptStale
    /\ scriptStale' = TRUE
    /\ UNCHANGED <<fsSlot, slideLoaded, upPending, preempted, overviewOpened>>

\* User performs a committed 3-finger UP swipe during SlideEffect's tail (half-second bug!)
UpSwipeDuringSlide ==
    /\ fsSlot = "slide"
    /\ ~upPending
    /\ upPending' = TRUE
    /\ overviewOpened' = FALSE
    /\ IF (~scriptStale \/ SelfHealingInOverview) THEN
           \* Either healthy slide-gesture-fix OR self-healing threefingeroverview unloads slide!
           /\ slideLoaded' = FALSE
           /\ fsSlot' = "none"
           /\ preempted' = TRUE
       ELSE
           \* Buggy path: slide-gesture-fix is stale and Overview has no self-healing -> blocked!
           /\ UNCHANGED <<slideLoaded, fsSlot, preempted>>
    /\ UNCHANGED scriptStale

\* threefingeroverview claims the now-free slot and opens Overview
OverviewStarts ==
    /\ upPending
    /\ fsSlot = "none"
    /\ fsSlot' = "overview"
    /\ upPending' = FALSE
    /\ overviewOpened' = TRUE
    /\ UNCHANGED <<slideLoaded, scriptStale, preempted>>

\* User closes Overview (3-finger DOWN or Esc)
OverviewCloses ==
    /\ fsSlot = "overview"
    /\ fsSlot' = "none"
    /\ UNCHANGED <<slideLoaded, scriptStale, upPending, preempted, overviewOpened>>

\* reloadSlideAfterReleaseTimer (80ms) or safetyReloadTimer (1500ms) reloads SlideEffect
ReloadSlide ==
    /\ preempted
    /\ ~slideLoaded
    /\ slideLoaded' = TRUE
    /\ preempted' = FALSE
    /\ UNCHANGED <<fsSlot, scriptStale, upPending, overviewOpened>>

Next ==
    \/ HorizontalSwipe
    \/ SlideTailFinishes
    \/ KWinReconfigure
    \/ UpSwipeDuringSlide
    \/ OverviewStarts
    \/ OverviewCloses
    \/ ReloadSlide

Fairness ==
    /\ WF_vars(OverviewStarts)
    /\ WF_vars(ReloadSlide)

Spec == Init /\ [][Next]_vars
LiveSpec == Spec /\ Fairness

\* ---- Safety Invariants ----

TypeOK ==
    /\ fsSlot \in {"none", "slide", "overview"}
    /\ slideLoaded \in BOOLEAN
    /\ scriptStale \in BOOLEAN
    /\ upPending \in BOOLEAN
    /\ preempted = (~slideLoaded)
    /\ preempted \in BOOLEAN
    /\ overviewOpened \in BOOLEAN

\* Mutual exclusion: SlideEffect cannot occupy the slot while unloaded
SingleFullScreenEffect ==
    (fsSlot = "slide") => slideLoaded

\* A committed 3-finger UP swipe is never left blocked behind SlideEffect
NoBlockedUpSwipe ==
    ~(upPending /\ fsSlot = "slide")

\* ---- Liveness Properties ----

\* SlideEffect is never permanently left unloaded after preemption
SlideEventuallyReloaded ==
    [](~slideLoaded => <>slideLoaded)

\* Every committed 3-finger UP swipe during SlideEffect's tail eventually opens Overview
\* (even after KWin reconfigure made the declarative script stale!)
UpSwipeOpensOverview ==
    [](upPending => <>(fsSlot = "overview"))

=============================================================================
