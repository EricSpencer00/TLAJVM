---- MODULE Oven ----
EXTENDS Naturals, TLC

(* -- MODULE DESCRIPTION --
This TLA+ specification models a walk-in oven system.
*)

VARIABLES temp, door, inside

(* Constants *)
CONSTANTS TargetTemp, MaxTemp, MinTemp
\* TargetTemp, MaxTemp, MinTemp are expected to be natural numbers (set in the config)

(* Initial state *)
Init ==
    /\ temp \in MinTemp..MaxTemp
    /\ door = "closed"
    /\ inside = FALSE

(* Heating the oven *)
Heat ==
    /\ temp < TargetTemp
    /\ door = "closed"
    /\ inside = FALSE
    /\ temp' = temp + 1
    /\ UNCHANGED <<door, inside>>

(* Cooling the oven *)
Cool ==
    /\ temp > TargetTemp
    /\ temp' = temp - 1
    /\ UNCHANGED <<door, inside>>

(* Door opened *)
OpenDoor ==
    /\ door = "closed"
    /\ door' = "open"
    /\ UNCHANGED <<temp, inside>>

(* Door closed *)
CloseDoor ==
    /\ door = "open"
    /\ door' = "closed"
    /\ UNCHANGED <<temp, inside>>

(* Person enters the oven area; entry only allowed when door is open and temperature is at MinTemp *)
Enter ==
    /\ door = "open"
    /\ inside = FALSE
    /\ temp = MinTemp
    /\ inside' = TRUE
    /\ UNCHANGED <<temp, door>>

(* Person exits the oven area *)
Exit ==
    /\ door = "open"
    /\ inside = TRUE
    /\ inside' = FALSE
    /\ UNCHANGED <<temp, door>>

(* Next-state relation *)
Next ==
    \/ Heat
    \/ Cool
    \/ OpenDoor
    \/ CloseDoor
    \/ Enter
    \/ Exit

(* Specification *)
Spec ==
    Init /\ [][Next]_<<temp, door, inside>>

(* Invariants *)
Inv1 == temp \in MinTemp..MaxTemp
Inv2 == door \in {"open", "closed"}
Inv3 == inside \in BOOLEAN
Inv4 == inside => temp = MinTemp

(* Properties *)
Safety == Spec => []Inv1 /\ []Inv2 /\ []Inv3 /\ []Inv4

==== 