-------------------------- MODULE FullscreenSpaces --------------------------
EXTENDS Integers, FiniteSets

(*
  Formal model of ~/.local/share/kwin/scripts/fullscreen-spaces/contents/code/main.js
  combined with KWin's Edge::checkBlocking() and dodgewindows top/bottom panels.

  Captures:
  - Primary desktop (d1) + dynamic Space desktops (d2, d3)
  - Regular app windows (w1, w2) + overlay snipping app (wOverlay = freeze-snip)
  - Maximize-to-Space, Unmaximize, explicit F11 Fullscreen, Close, Desktop Switch
  - 8-second creation grace period (grace = TRUE -> expires to FALSE)
  - Prune timer scheduling:
      * Fixed model (RearmOnGrace = TRUE):  re-arms pruneTimer when an empty desktop is
        deferred by grace, and prunes on currentDesktopChanged.
      * Buggy model (RearmOnGrace = FALSE): skips empty desktop in grace without re-arming,
        leaving permanent orphan empty desktops!
      * Fixed model (KeepMaximizedForHover = TRUE): maximize-to-Space keeps fullScreen = FALSE
        so KWin allows top-bar & bottom-dock screen-edge hover reveal.
      * Buggy model (KeepMaximizedForHover = FALSE): converts maximize to fullScreen = TRUE,
        causing KWin::Edge::checkBlocking() to block top-bar hover!
*)

CONSTANTS
    Desktops,              \* e.g. {"d1", "d2", "d3"}
    Primary,               \* "d1"
    Windows,               \* e.g. {"w1", "w2", "wOverlay"}
    OverlayWin,            \* "wOverlay"
    RearmOnGrace,          \* fixed: TRUE, buggy: FALSE
    KeepMaximizedForHover  \* fixed: TRUE, buggy: FALSE

VARIABLES
    existing,      \* SUBSET Desktops currently alive (Primary always in existing)
    current,       \* current active desktop \in existing
    grace,         \* SUBSET Desktops currently inside 8s creation grace period
    winDesk,       \* [Windows -> Desktops \cup {"closed"}]
    winMax,        \* [Windows -> BOOLEAN] maximized state
    winFS,         \* [Windows -> BOOLEAN] KWin fullScreen state
    winSpaceMax,   \* [Windows -> BOOLEAN] window is on a maximize-created Space
    prunePending   \* BOOLEAN: pruneTimer is armed

vars == <<existing, current, grace, winDesk, winMax, winFS, winSpaceMax, prunePending>>

Occupied(d) == \E w \in Windows : w # OverlayWin /\ winDesk[w] = d

EmptyNonPrimary == {d \in existing : d # Primary /\ ~Occupied(d)}

Init ==
    /\ existing = {Primary}
    /\ current = Primary
    /\ grace = {}
    /\ winDesk = [w \in Windows |-> Primary]
    /\ winMax = [w \in Windows |-> FALSE]
    /\ winFS = [w \in Windows |-> FALSE]
    /\ winSpaceMax = [w \in Windows |-> FALSE]
    /\ prunePending = FALSE

\* User maximizes a window on Primary -> creates a Space desktop unless it is an overlay app
EnterSpace(w, explicitFS) ==
    /\ w \in Windows
    /\ winDesk[w] = Primary
    /\ ~winMax[w]
    /\ ~winFS[w]
    /\ IF w = OverlayWin THEN
           \* Overlay app (freeze-snip/spectacle) must NEVER create a Space
           /\ winMax' = [winMax EXCEPT ![w] = TRUE]
           /\ UNCHANGED <<existing, current, grace, winDesk, winFS, winSpaceMax, prunePending>>
       ELSE
           \E d \in (Desktops \ existing) :
               /\ existing' = existing \cup {d}
               /\ current' = d
               /\ grace' = {d}
               /\ winDesk' = [winDesk EXCEPT ![w] = d]
               /\ winMax' = [winMax EXCEPT ![w] = ~explicitFS]
               /\ winFS' = [winFS EXCEPT ![w] = explicitFS \/ ~KeepMaximizedForHover]
               /\ winSpaceMax' = [winSpaceMax EXCEPT ![w] = ~explicitFS]
               /\ prunePending' = TRUE

\* User opens a new empty desktop manually in Overview (starts in 8s grace period)
CreateEmptyInOverview ==
    \E d \in (Desktops \ existing) :
        /\ existing' = existing \cup {d}
        /\ current' = d
        /\ grace' = grace \cup {d}
        /\ prunePending' = IF RearmOnGrace THEN TRUE ELSE prunePending
        /\ UNCHANGED <<winDesk, winMax, winFS, winSpaceMax>>

\* User unmaximizes a Space window -> returns to Primary and arms prune
UnmaximizeSpaceWindow(w) ==
    /\ w \in Windows
    /\ (winSpaceMax[w] \/ winFS[w])
    /\ winDesk[w] \in (existing \ {Primary})
    /\ LET sp == winDesk[w]
       IN /\ winDesk' = [winDesk EXCEPT ![w] = Primary]
          /\ winMax' = [winMax EXCEPT ![w] = FALSE]
          /\ winFS' = [winFS EXCEPT ![w] = FALSE]
          /\ winSpaceMax' = [winSpaceMax EXCEPT ![w] = FALSE]
          /\ current' = IF current = sp THEN Primary ELSE current
          /\ prunePending' = TRUE
          /\ grace' = {}
          /\ UNCHANGED existing

\* User closes a window -> arms prune
CloseWindow(w) ==
    /\ w \in Windows
    /\ winDesk[w] # "closed"
    /\ LET d == winDesk[w]
       IN /\ winDesk' = [winDesk EXCEPT ![w] = "closed"]
          /\ winMax' = [winMax EXCEPT ![w] = FALSE]
          /\ winFS' = [winFS EXCEPT ![w] = FALSE]
          /\ winSpaceMax' = [winSpaceMax EXCEPT ![w] = FALSE]
          /\ prunePending' = TRUE
          /\ grace' = grace \ {d}
          /\ UNCHANGED <<existing, current>>

\* User switches virtual desktop (in fixed model, triggers prune check)
SwitchDesktop(d) ==
    /\ d \in existing
    /\ d # current
    /\ current' = d
    /\ prunePending' = IF RearmOnGrace THEN TRUE ELSE prunePending
    /\ UNCHANGED <<existing, grace, winDesk, winMax, winFS, winSpaceMax>>

\* 8-second creation grace period expires for desktop d
GraceExpires(d) ==
    /\ d \in grace
    /\ grace' = grace \ {d}
    /\ UNCHANGED <<existing, current, winDesk, winMax, winFS, winSpaceMax, prunePending>>

\* pruneEmptyDesktops() timer fires
RunPrune ==
    /\ prunePending
    /\ LET toRemove == {d \in existing : d # Primary /\ ~Occupied(d) /\ d \notin grace}
           deferred == {d \in existing : d # Primary /\ ~Occupied(d) /\ d \in grace}
           newExisting == existing \ toRemove
       IN /\ existing' = newExisting
          /\ current' = IF current \in toRemove THEN Primary ELSE current
          /\ grace' = grace \ toRemove
          /\ prunePending' = IF RearmOnGrace /\ (deferred # {}) THEN TRUE ELSE FALSE
          /\ UNCHANGED <<winDesk, winMax, winFS, winSpaceMax>>

Next ==
    \/ \E w \in Windows : \E f \in BOOLEAN : EnterSpace(w, f)
    \/ CreateEmptyInOverview
    \/ \E w \in Windows : UnmaximizeSpaceWindow(w)
    \/ \E w \in Windows : CloseWindow(w)
    \/ \E d \in Desktops : SwitchDesktop(d)
    \/ \E d \in Desktops : GraceExpires(d)
    \/ RunPrune

\* Fairness: grace timers eventually expire and armed prune timers eventually fire
Fairness ==
    /\ \A d \in Desktops : WF_vars(GraceExpires(d))
    /\ WF_vars(RunPrune)

Spec == Init /\ [][Next]_vars
LiveSpec == Spec /\ Fairness

\* ---- Safety Invariants ----

TypeOK ==
    /\ \A w \in Windows : winDesk[w] \in (existing \cup {"closed"})
    /\ existing \subseteq Desktops
    /\ current \in existing
    /\ grace \subseteq existing
    /\ prunePending \in BOOLEAN

AlwaysAtLeastOneDesktop ==
    Primary \in existing /\ Cardinality(existing) >= 1

OverlayNeverCreatesSpace ==
    winDesk[OverlayWin] \in {Primary, "closed"} /\ ~winSpaceMax[OverlayWin]

\* KWin's Edge::checkBlocking() blocks panel hover whenever fullScreen = TRUE;
\* maximize-to-Space windows must remain fullScreen = FALSE so hover works!
MaximizedSpaceAllowsHover ==
    \A w \in Windows : winSpaceMax[w] => ~winFS[w]

\* ---- Liveness Property ----

\* Every empty non-primary desktop is eventually pruned (no permanent orphans!)
NoPermanentOrphanDesktop ==
    \A d \in Desktops \ {Primary} :
        []((d \in existing /\ ~Occupied(d)) => <>(d \notin existing \/ Occupied(d)))

=============================================================================
