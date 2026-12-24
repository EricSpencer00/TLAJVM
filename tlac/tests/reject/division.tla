---- MODULE division ----
EXTENDS Integers
VARIABLES x, y
Init == x = 1 /\ y = 1
Next == x' = x % y /\ y' = y
====
