---------------- MODULE PointerDirection ----------------
EXTENDS Integers
\* One transition per SYN_REPORT. Count abstracts effective active slots
\* after all landings and lifts. Tripletap can be stale for one frame.
CONSTANT MirrorSingle
VARIABLES count, latched, mirrored, dx, output, seenThree
vars == <<count, latched, mirrored, dx, output, seenThree>>
Init ==
    /\ count = 0 /\ latched = FALSE /\ mirrored = FALSE /\ seenThree = FALSE
    /\ dx = 0 /\ output = 0

Frame(n, tripletap, delta) ==
    LET touch == n > 0
        start == n = 3 \/ (tripletap /\ (MirrorSingle \/ n >= 2))
        keep == IF latched THEN touch ELSE start
        flip == keep /\ (MirrorSingle \/ n >= 2)
    IN /\ count' = n
       /\ latched' = keep
       /\ mirrored' = flip
       /\ seenThree' = (touch /\ (seenThree \/ n = 3))
       /\ dx' = delta
       /\ output' = IF flip THEN -delta ELSE delta

Next ==
    \E n \in 0..4, t \in BOOLEAN, d \in {-1,0,1} :
        /\ (t => (n = 3 \/ count = 3))
        /\ (n = 0 => d = 0)
        /\ Frame(n,t,d)

Spec == Init /\ [][Next]_vars
OneFingerDirection == count = 1 => output = dx
TwoFingerScroll == (count = 2 /\ ~seenThree) => output = dx
SwipeAndBounce == (count >= 2 /\ seenThree) => output = -dx
IdleReset == count = 0 => (latched = FALSE /\ mirrored = FALSE /\ seenThree = FALSE)
=============================================================================
