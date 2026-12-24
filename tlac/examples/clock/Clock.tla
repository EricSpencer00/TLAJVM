---- MODULE Clock ----
\* Exercises arithmetic: floor division and modulus of negative numbers,
\* products, nested IF, nondeterministic assignment, LET, Boolean variables.
EXTENDS Integers
CONSTANT Step
ASSUME Step > 0 /\ Step < 5
VARIABLES hr, off, q, pm

Init == hr \in 1..12 /\ off = -7 /\ q = (-7) \div 2 /\ pm \in BOOLEAN

Advance ==
  LET next == IF hr = 12 THEN 1 ELSE hr + 1
  IN  /\ hr' = next
      /\ pm' = IF next = 12 THEN ~pm ELSE pm
      /\ UNCHANGED <<off, q>>

Adjust ==
  /\ \/ off < 7 /\ off' = off + Step
     \/ off > -7 /\ off' \in {-7, 0}
  /\ q' = off' \div 2
  /\ UNCHANGED <<hr, pm>>

Reset == pm' \in BOOLEAN /\ hr' = 1 + ((off * off) % 12) /\ UNCHANGED <<off, q>>

Next == Advance \/ Adjust \/ Reset

HourOK == hr \in 1..12
OffOK == off \in -7..9 /\ off \notin {10, 11}
QuotOK == 2 * q <= off /\ off < 2 * q + 2
====
