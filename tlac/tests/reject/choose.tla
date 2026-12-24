---- MODULE choose ----
EXTENDS Integers
VARIABLES x, y
Init == x = 1 /\ y = 1
Next == x' = (CHOOSE z \in 1..2 : TRUE) /\ y' = y
====
