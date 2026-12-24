---- MODULE bigint ----
EXTENDS Integers
VARIABLES x, y
Init == x = 9223372036854775808 /\ y = 1
Next == x' = x /\ y' = y
====
