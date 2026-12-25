# Chapter01.Section01_04_01.ProofsRules006To079: 1.4.1 Algebraic function simplification

File: `OSR/Rubi/Chapter01/Section01_04_01/ProofsRules006To079.lean`. Claimed by: nobody (open).
Worked example: [CONTRIBUTING.md](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn).

3 open rules, easiest first.
### 1.4.1 #24 `rubi01_04_01Rule024PolynomialOverPolynomialClosedForm` (easy)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_04_01Rule024PolynomialOverPolynomialClosedForm_holds_real_integer_exponents`, `rubi01_04_01Rule024PolynomialOverPolynomialClosedForm_holds_complex_integer_exponents` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a proof for integer exponents, with the rule's heads is complete.
- Closest proved rule: 1.4.1 #28, `OSR.Rubi.rubi01_04_01Rule028PolynomialTimesPowerOfBinomialInPolynomialSubstitution_holds_real` in `OSR.Rubi.Chapter01.Section01_04_01.ProofsPolynomialSubstitution` (similarity 0.72).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py with core v2 constructs (docs/core-v2.md) from the vendored rule list.

```
pattern:    Int[Multiply[Pp_, Power[Qq_, -1]], x_symbol]
conditions: {PolyQ[Pp, x], PolyQ[Qq, x]}
result:     With[{Set[p, Expon[Pp, x]], Set[q, Expon[Qq, x]]}, Condition[Multiply[Coeff[Pp, x, p], Log[RemoveContent[Qq, x]], Power[Multiply[q, Coeff[Qq, x, q]], -1]], And[EqQ[p, Add[q, Multiply[-1, 1]]], EqQ[Pp, Simplify[Multiply[Coeff[Pp, x, p], Power[Multiply[q, Coeff[Qq, x, q]], -1], D[Qq, x]]]]]]]
```

### 1.4.1 #25 `rubi01_04_01Rule025PolynomialTimesPolynomialPowerClosedForm` (medium)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_04_01Rule025PolynomialTimesPolynomialPowerClosedForm_holds_real_integer_exponents`, `rubi01_04_01Rule025PolynomialTimesPolynomialPowerClosedForm_holds_complex_integer_exponents` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (m): fully proved only with a proof for all exponents and the rule's heads.
- Closest proved rule: 1.3.4 #20, `OSR.Rubi.rubi01_03_04Rule020PolynomialTimesPolynomialPowerReduction_holds_real` in `OSR.Rubi.Chapter01.Section01_03_04.ProofsPolynomialDerivative` (similarity 0.73).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py with core v2 constructs (docs/core-v2.md) from the vendored rule list.

```
pattern:    Int[Multiply[Pp_, Power[Qq_, m.]], x_symbol]
conditions: {FreeQ[m, x], PolyQ[Pp, x], PolyQ[Qq, x], NeQ[m, -1]}
result:     With[{Set[p, Expon[Pp, x]], Set[q, Expon[Qq, x]]}, Condition[Multiply[Coeff[Pp, x, p], Power[x, Add[p, Multiply[-1, q], 1]], Power[Qq, Add[m, 1]], Power[Multiply[Add[p, Multiply[m, q], 1], Coeff[Qq, x, q]], -1]], And[NeQ[Add[p, Multiply[m, q], 1], 0], EqQ[Multiply[Add[p, Multiply[m, q], 1], Coeff[Qq, x, q], Pp], Multiply[Coeff[Pp, x, p], Power[x, Add[p, Multiply[-1, q]]], Add[Multiply[Add[p, Multiply[-1, q], 1], Qq], Multiply[Add[m, 1], x, D[Qq, x]]]]]]]]
```

### 1.4.1 #27 `rubi01_04_01Rule027PolynomialTimesTwoPolynomialPowersClosedForm` (hard)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_04_01Rule027PolynomialTimesTwoPolynomialPowersClosedForm_holds_real_integer_exponents`, `rubi01_04_01Rule027PolynomialTimesTwoPolynomialPowersClosedForm_holds_complex_integer_exponents` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (m, n): fully proved only with a proof for all exponents and the rule's heads.
- Closest proved rule: 1.3.4 #21, `OSR.Rubi.rubi01_03_04Rule021PolynomialTimesPolynomialPowerReduction_holds_real` in `OSR.Rubi.Chapter01.Section01_03_04.ProofsPolynomialDerivative` (similarity 0.7).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py with core v2 constructs (docs/core-v2.md) from the vendored rule list.

```
pattern:    Int[Multiply[Pp_, Power[Qq_, m.], Power[Rr_, n.]], x_symbol]
conditions: {FreeQ[{m, n}, x], PolyQ[Pp, x], PolyQ[Qq, x], PolyQ[Rr, x], NeQ[m, -1], NeQ[n, -1]}
result:     With[{Set[p, Expon[Pp, x]], Set[q, Expon[Qq, x]], Set[r, Expon[Rr, x]]}, Condition[Multiply[Coeff[Pp, x, p], Power[x, Add[p, Multiply[-1, q], Multiply[-1, r], 1]], Power[Qq, Add[m, 1]], Power[Rr, Add[n, 1]], Power[Multiply[Add[p, Multiply[m, q], Multiply[n, r], 1], Coeff[Qq, x, q], Coeff[Rr, x, r]], -1]], And[NeQ[Add[p, Multiply[m, q], Multiply[n, r], 1], 0], EqQ[Multiply[Add[p, Multiply[m, q], Multiply[n, r], 1], Coeff[Qq, x, q], Coeff[Rr, x, r], Pp], Multiply[Coeff[Pp, x, p], Power[x, Add[p, Multiply[-1, q], Multiply[-1, r]]], Add[Multiply[Add[p, Multiply[-1, q], Multiply[-1, r], 1], Qq, Rr], Multiply[Add[m, 1], x, Rr, D[Qq, x]], Multiply[Add[n, 1], x, Qq, D[Rr, x]]]]]]]]
```
