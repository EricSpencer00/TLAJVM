---- MODULE functions ----
EXTENDS Integers
VARIABLES x, y
Init == x = [i \in 1..3 |-> 0] /\ y = 0
Next == x' = x /\ y' = y
====
