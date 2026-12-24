---- MODULE modconflict ----
EXTENDS Integers
VARIABLES x
Init == x = 0
Next == x' = x + 1 % 5
====
