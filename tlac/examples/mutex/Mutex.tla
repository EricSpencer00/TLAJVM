---- MODULE Mutex ----
(* A lock with a waiting room, written to exercise parameters, bounded
   quantifiers, model values and an invariant that is not inductive alone. *)
EXTENDS Naturals
CONSTANTS a, b, Nobody, Procs
VARIABLES owner, last, pcA, pcB, entries

vars == <<owner, last, pcA, pcB, entries>>
Pc(p) == IF p = a THEN pcA ELSE pcB

Init == /\ owner = Nobody
        /\ last \in Procs
        /\ pcA = "idle" /\ pcB = "idle"
        /\ entries = 0

SetPc(p, v) == /\ pcA' = IF p = a THEN v ELSE pcA
               /\ pcB' = IF p = b THEN v ELSE pcB

Try(p) == /\ Pc(p) = "idle"
          /\ SetPc(p, "wait")
          /\ UNCHANGED <<owner, last, entries>>

Enter(p) == /\ Pc(p) = "wait"
            /\ owner = Nobody
            /\ owner' = p
            /\ SetPc(p, "crit")
            /\ entries' = (entries + 1) % 4
            /\ UNCHANGED last

Leave(p) == /\ Pc(p) = "crit"
            /\ owner' = Nobody
            /\ last' = p
            /\ SetPc(p, "idle")
            /\ UNCHANGED entries

Next == \/ \E p \in Procs : Try(p)
        \/ \E p \in Procs : Enter(p) \/ Leave(p)

Spec == Init /\ [][Next]_vars

MutualExclusion == ~(pcA = "crit" /\ pcB = "crit")
\* MutualExclusion is not inductive; this is the missing fact.
OwnerIsInside == \A p \in Procs : Pc(p) = "crit" <=> owner = p
====
