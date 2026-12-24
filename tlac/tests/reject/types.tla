---- MODULE types ----
EXTENDS Integers
VARIABLES x, y
Init == x = 0 /\ y = "a"
Next == x' = y /\ y' = y
====
