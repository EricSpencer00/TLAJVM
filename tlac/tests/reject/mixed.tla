---- MODULE mixed ----
EXTENDS Integers
VARIABLES x, y
Init == x = 0 /\ y = 0
Next == x' = 1 /\ y' = 2 \/ x' = 3 /\ y' = 4
====
