------------------------ MODULE ThreeFingerXMirror ------------------------
EXTENDS Integers, FiniteSets

(* Bounded coordinate model for one mirrored segment and its release.
   PointerDirection covers repeated re-entry and arbitrary contact-count changes.
   Normalize the pad to -2..2. Rounded 1.35x displacement for |dx|=0..4
   is 0,1,3,4,5. Positions after release retain a continuity offset. *)

CONSTANTS
    Slots,          \* e.g. {0, 1, 2}
    PhysMin,        \* e.g. -2
    PhysMax,        \* e.g. 2
    VirtMin,        \* padded: -8, buggy: -2
    VirtMax,        \* padded: 8,  buggy: 2
    LatchOnLift,    \* fixed: TRUE, buggy: FALSE
    CleanAbsX       \* fixed: TRUE, buggy: FALSE

VARIABLES
    released,       \* post-swipe single-contact phase
    active,         \* SUBSET Slots currently touching
    rawX,           \* [Slots -> Int] raw physical X when active
    emitX,          \* [Slots -> Int] emitted virtual X when active
    anchorRaw,      \* [Slots -> Int] raw X at 3F entry
    anchorOut,      \* [Slots -> Int] emitted X at 3F entry
    inThree,        \* BOOLEAN: mirror mode active
    absX,           \* Int: emitted single-touch ABS_X
    clamped,        \* BOOLEAN: true if any 3F emitted X hit VirtMin/VirtMax clamp
    reversedOnLift, \* BOOLEAN: true if a 3->2 lift moved opposite to active 3F swipe
    jumpDetected,   \* BOOLEAN: true if any active slot or ABS_X jumped > 2 units
    lastDir         \* -1 (left), 0 (none), 1 (right) raw swipe direction in 3F

vars == <<released, active, rawX, emitX, anchorRaw, anchorOut, inThree, absX,
          clamped, reversedOnLift, jumpDetected, lastDir>>

Clamp(v, lo, hi) == IF v < lo THEN lo ELSE IF v > hi THEN hi ELSE v
Abs(v) == IF v < 0 THEN -v ELSE v

MinSlot(S) == CHOOSE s \in S : \A t \in S : s <= t

ZeroMap == [s \in Slots |-> 0]

Gain(d) ==
    LET a == Abs(d)
        g == IF a <= 1 THEN a ELSE a + 1
    IN IF d < 0 THEN -g ELSE g

Init ==
    /\ released = FALSE
    /\ active = {}
    /\ rawX = ZeroMap
    /\ emitX = ZeroMap
    /\ anchorRaw = ZeroMap
    /\ anchorOut = ZeroMap
    /\ inThree = FALSE
    /\ absX = 0
    /\ clamped = FALSE
    /\ reversedOnLift = FALSE
    /\ jumpDetected = FALSE
    /\ lastDir = 0

\* A finger lands on an inactive slot at any valid physical X coordinate
FingerLand(s, x) ==
    /\ ~released
    /\ UNCHANGED released
    /\ s \notin active
    /\ x \in PhysMin..PhysMax
    /\ LET newActive == active \cup {s}
           enterThree == (~inThree) /\ (Cardinality(newActive) = 3)
           newInThree == inThree \/ enterThree
           newRaw == [rawX EXCEPT ![s] = x]
           \* Emit newly landed slot at x (deferred anchoring guarantees zero jump)
           newEmit == [emitX EXCEPT ![s] = x]
           newAnchorRaw == IF enterThree THEN newRaw ELSE IF inThree THEN [anchorRaw EXCEPT ![s] = x] ELSE anchorRaw
           newAnchorOut == IF enterThree THEN newEmit ELSE IF inThree THEN [anchorOut EXCEPT ![s] = x] ELSE anchorOut
           newAbsX == IF newActive = {s} THEN x
                      ELSE IF CleanAbsX THEN newEmit[MinSlot(newActive)]
                      ELSE absX
       IN /\ active' = newActive
          /\ rawX' = newRaw
          /\ emitX' = newEmit
          /\ anchorRaw' = newAnchorRaw
          /\ anchorOut' = newAnchorOut
          /\ inThree' = newInThree
          /\ absX' = newAbsX
          /\ UNCHANGED <<clamped, reversedOnLift, jumpDetected, lastDir>>

\* All currently active fingers move together by dx \in {-1, 1} (within physical pad)
MoveAll(dx) ==
    /\ UNCHANGED released
    /\ active # {}
    /\ dx \in {-1, 1}
    /\ \A s \in active : (rawX[s] + dx) \in PhysMin..PhysMax
    /\ LET newRaw == [s \in Slots |-> IF s \in active THEN rawX[s] + dx ELSE rawX[s]]
           candEmit == [s \in Slots |->
               IF s \notin active THEN emitX[s]
               ELSE IF inThree THEN anchorOut[s] - Gain(newRaw[s] - anchorRaw[s])
               ELSE emitX[s] + dx]
           newEmit == [s \in Slots |->
               IF s \notin active THEN emitX[s]
               ELSE Clamp(candEmit[s], VirtMin, VirtMax)]
           hitClamp == inThree /\ \E s \in active : (candEmit[s] < VirtMin \/ candEmit[s] > VirtMax)
           \* Reversal check: if we were swiping in 3F (lastDir # 0), have 2 fingers still down
           \* continuing in the same physical direction dx = lastDir, and mirror turned OFF,
           \* emitted X moves opposite to mirrored direction!
           didReverse == (~inThree) /\ (lastDir # 0) /\ (dx = lastDir) /\ (Cardinality(active) = 2)
           newAbsX == IF CleanAbsX THEN newEmit[MinSlot(active)]
                      ELSE IF inThree THEN newEmit[MinSlot(active)]
                      ELSE newRaw[MinSlot(active)]
           badJump == (\E s \in active : Abs(newEmit[s] - emitX[s]) > 2)
                      \/ (Abs(newAbsX - absX) > 2)
       IN /\ rawX' = newRaw
          /\ emitX' = newEmit
          /\ absX' = newAbsX
          /\ clamped' = (clamped \/ hitClamp)
          /\ reversedOnLift' = (reversedOnLift \/ didReverse)
          /\ jumpDetected' = (jumpDetected \/ badJump)
          /\ lastDir' = IF inThree THEN dx ELSE lastDir
          /\ UNCHANGED <<active, anchorRaw, anchorOut, inThree>>

\* One active finger lifts off the trackpad
FingerLift(s) ==
    /\ s \in active
    /\ LET newActive == active \ {s}
           stayThree == IF LatchOnLift
                        THEN inThree /\ (Cardinality(newActive) >= 2)
                        ELSE inThree /\ (Cardinality(newActive) = 3)
           newAbsX == IF newActive = {} THEN 0
                      ELSE IF CleanAbsX THEN emitX[MinSlot(newActive)]
                      ELSE rawX[MinSlot(newActive)]
           \* A real ABS_X jump occurs when ABS_X diverges from the remaining primary MT slot's
           \* emitted coordinate (causing libinput MT-vs-ST mismatch / touch-jump discard).
           liftJump == (newActive # {}) /\ (Abs(newAbsX - emitX[MinSlot(newActive)]) > 0)
       IN /\ released' = IF newActive = {} THEN FALSE ELSE (released \/ (inThree /\ Cardinality(newActive) = 1))
          /\ active' = newActive
          /\ inThree' = stayThree
          /\ absX' = newAbsX
          /\ jumpDetected' = (jumpDetected \/ liftJump)
          /\ IF newActive = {} THEN
                /\ rawX' = ZeroMap
                /\ emitX' = ZeroMap
                /\ anchorRaw' = ZeroMap
                /\ anchorOut' = ZeroMap
                /\ lastDir' = 0
             ELSE
                /\ rawX' = [rawX EXCEPT ![s] = 0]
                /\ emitX' = [emitX EXCEPT ![s] = 0]
                /\ anchorRaw' = IF stayThree THEN [anchorRaw EXCEPT ![s] = 0] ELSE ZeroMap
                /\ anchorOut' = IF stayThree THEN [anchorOut EXCEPT ![s] = 0] ELSE ZeroMap
                /\ lastDir' = IF Cardinality(newActive) <= 1 THEN 0 ELSE lastDir
          /\ UNCHANGED <<clamped, reversedOnLift>>

Next ==
    \/ \E s \in Slots, x \in PhysMin..PhysMax : FingerLand(s, x)
    \/ \E dx \in {-1, 1} : MoveAll(dx)
    \/ \E s \in Slots : FingerLift(s)

Spec == Init /\ [][Next]_vars

\* ---- Invariants ----

TypeOK ==
    /\ released \in BOOLEAN
    /\ active \subseteq Slots
    /\ inThree \in BOOLEAN
    /\ clamped \in BOOLEAN
    /\ reversedOnLift \in BOOLEAN
    /\ jumpDetected \in BOOLEAN
    /\ lastDir \in {-1, 0, 1}

\* 1. Bound modeled steps and check primary-slot agreement (>2 units in a single frame)
NoTouchJump == ~jumpDetected /\ (active # {} => absX = emitX[MinSlot(active)])

\* 2. Never slams into the virtual X clamp wall during 3-finger swipes
NoClampingWall == ~clamped

\* 3. Uneven 3->2 finger lifts never reverse horizontal swipe direction mid-gesture
NoStaggeredLiftReversal == ~reversedOnLift

\* 4. 1-finger cursor movement is NEVER inverted, even right after a 3-finger swipe!
OneFingerNeverInverted ==
    (Cardinality(active) = 1) => ~inThree

\* 5. Pure 1-finger cursor movement (when not coming off a 3F swipe) is 100% verbatim
OneFingerVerbatim ==
    (Cardinality(active) = 1 /\ ~released) =>
        \A s \in active : emitX[s] = rawX[s] /\ absX = rawX[s]

\* 5. Idle trackpad cleanly resets all 3-finger state
CleanIdleReset ==
    (active = {}) => (~inThree /\ ~released /\ lastDir = 0 /\ absX = 0)

=============================================================================
