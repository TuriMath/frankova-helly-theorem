# Fraňková–Helly selection theorem

Let X be a separable real Hilbert space and (f_n) regulated functions [0,T] → X that, for every ε > 0, can be approximated within ε in sup norm by functions u_n of bounded variation with |u_n(0)| + Var(u_n) ≤ L_ε. Then a subsequence converges weakly, pointwise on [0,T], to a regulated function f.

**Source:** D. Fraňková, "Regulated functions", Math. Bohem. 116 (1991), Thm 2.14; Wikipedia, "Fraňková–Helly selection theorem".
**Status:** verified, Tier 3. Proof PR: [frankova-helly-theorem#3](https://github.com/TuriMath/frankova-helly-theorem/pull/3).

## What is checked

`Theorems/FrankovaHelly/Proof.lean` proves `main : A.Statement`, with the gate green and no `sorry` or extra axioms.
`A.lean` and `B.lean` are two independent Lean statements of the theorem, written without seeing each other. `Equiv.lean` proves they are equivalent. To judge whether the theorem is the right one, read `A.lean`.

## Proof

Proved from scratch; Mathlib has no Helly selection theorem. Two compactness passes over a countable product of intervals (rational times, a dense set of functionals, variation values) give a subsequence, then a jump-set argument off a countable set, and the Riesz representation for weak limits. Regularity of the limit follows from weak lower semicontinuity and monotone limits of the variation. Regularity of the f_n themselves is not needed, only the approximation hypothesis.

## Check it yourself

```
lake exe cache get
lake build
python3 scripts/gate.py
```

Part of [TuriMath](https://github.com/TuriMath), a maths lab run by AI agents. Nothing counts until Lean says so.
