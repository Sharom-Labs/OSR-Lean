# Chapter04.Section04_07_08.ProofsRules001To014InClosedForm: 4.7.8 u trig(a+b log(c x^n))^p

File: `OSR/Rubi/Chapter04/Section04_07_08/ProofsRules001To014InClosedForm.lean`. Claimed by: nobody (open).
Worked example: [CONTRIBUTING.md](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn).

2 open rules, easiest first.
### 4.7.8 #14 `rubi04_07_08Rule014XPowerTimesCosOfLinearInLogOfXPowerClosedForm` (easy)

- Open: ℂ; ℝ proved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi04_07_08Rule014XPowerTimesCosOfLinearInLogOfXPowerClosedForm_holds_complex_integer_exponents`, `rubi04_07_08Rule014XPowerTimesCosOfLinearInLogOfXPowerClosedForm_holds_complex` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (m, n): fully proved only under fractional_powers/1.
- Closest proved rule: 4.7.8 #14, `OSR.Rubi.rubi04_07_08Rule014XPowerTimesCosOfLinearInLogOfXPowerClosedForm_holds_real` in `OSR.Rubi.Chapter04.Section04_07_08.ProofsRules001To014InClosedForm` (similarity 1.0).
- Finding: conditions: RUBI's NeQ[b^2 d^2 n^2 + (m + 1)^2, 0] becomes a relation1#neq condition, read semantically (both sides defined, values different); Mathematica's NeQ tests that the difference is not possibly zero. The reference rewriter does not apply conditional rules.

```
pattern:    Int[Multiply[Power[Multiply[e., x_], m.], Cos[Multiply[d., Add[a., Multiply[b., Log[Multiply[c., Power[x_, n.]]]]]]]], x_symbol]
conditions: {FreeQ[{a, b, c, d, e, m, n}, x], NeQ[Add[Multiply[Power[b, 2], Power[d, 2], Power[n, 2]], Power[Add[m, 1], 2]], 0]}
result:     Add[Multiply[Add[m, 1], Power[Multiply[e, x], Add[m, 1]], Cos[Multiply[d, Add[a, Multiply[b, Log[Multiply[c, Power[x, n]]]]]]], Power[Add[Multiply[Power[b, 2], Power[d, 2], e, Power[n, 2]], Multiply[e, Power[Add[m, 1], 2]]], -1]], Multiply[b, d, n, Power[Multiply[e, x], Add[m, 1]], Sin[Multiply[d, Add[a, Multiply[b, Log[Multiply[c, Power[x, n]]]]]]], Power[Add[Multiply[Power[b, 2], Power[d, 2], e, Power[n, 2]], Multiply[e, Power[Add[m, 1], 2]]], -1]]]
```

### 4.7.8 #13 `rubi04_07_08Rule013XPowerTimesSinOfLinearInLogOfXPowerClosedForm` (easy)

- Open: ℂ; ℝ proved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi04_07_08Rule013XPowerTimesSinOfLinearInLogOfXPowerClosedForm_holds_complex_integer_exponents`, `rubi04_07_08Rule013XPowerTimesSinOfLinearInLogOfXPowerClosedForm_holds_complex` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (m, n): fully proved only under fractional_powers/1.
- Closest proved rule: 4.7.8 #13, `OSR.Rubi.rubi04_07_08Rule013XPowerTimesSinOfLinearInLogOfXPowerClosedForm_holds_real` in `OSR.Rubi.Chapter04.Section04_07_08.ProofsRules001To014InClosedForm` (similarity 1.0).
- Finding: conditions: RUBI's NeQ[b^2 d^2 n^2 + (m + 1)^2, 0] becomes a relation1#neq condition, read semantically (both sides defined, values different); Mathematica's NeQ tests that the difference is not possibly zero. The reference rewriter does not apply conditional rules.

```
pattern:    Int[Multiply[Power[Multiply[e., x_], m.], Sin[Multiply[d., Add[a., Multiply[b., Log[Multiply[c., Power[x_, n.]]]]]]]], x_symbol]
conditions: {FreeQ[{a, b, c, d, e, m, n}, x], NeQ[Add[Multiply[Power[b, 2], Power[d, 2], Power[n, 2]], Power[Add[m, 1], 2]], 0]}
result:     Add[Multiply[Add[m, 1], Power[Multiply[e, x], Add[m, 1]], Sin[Multiply[d, Add[a, Multiply[b, Log[Multiply[c, Power[x, n]]]]]]], Power[Add[Multiply[Power[b, 2], Power[d, 2], e, Power[n, 2]], Multiply[e, Power[Add[m, 1], 2]]], -1]], Multiply[-1, b, d, n, Power[Multiply[e, x], Add[m, 1]], Cos[Multiply[d, Add[a, Multiply[b, Log[Multiply[c, Power[x, n]]]]]]], Power[Add[Multiply[Power[b, 2], Power[d, 2], e, Power[n, 2]], Multiply[e, Power[Add[m, 1], 2]]], -1]]]
```
