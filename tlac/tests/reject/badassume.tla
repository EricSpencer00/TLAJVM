---- MODULE badassume ----
EXTENDS Integers
VARIABLES x, y
ASSUME 1 > 2
Init == x = 1 /\ y = 1
Next == x' = x /\ y' = y
====
