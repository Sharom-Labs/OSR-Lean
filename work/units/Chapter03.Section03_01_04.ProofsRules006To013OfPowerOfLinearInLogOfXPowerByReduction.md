# Chapter03.Section03_01_04.ProofsRules006To013OfPowerOfLinearInLogOfXPowerByReduction: 3.1.4 (f x)^m (d+e x^r)^q (a+b log(c x^n))^p

File: `OSR/Rubi/Chapter03/Section03_01_04/ProofsRules006To013OfPowerOfLinearInLogOfXPowerByReduction.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

2 open tasks, easiest first.
### 3.1.4 #13 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi03_01_04Rule013PowerOfLinearInLogOfXPowerOverProductOfXAndBinomialReduction`. Current proof: `OSR.Rubi.rubi03_01_04Rule013PowerOfLinearInLogOfXPowerOverProductOfXAndBinomialReduction_holds_complex`.
- Review: `NeQ[c, 0]`; `NeQ[n, 0]`; `NeQ[d, 0]`; `NeQ[e, 0]`; `NeQ[r, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 3.1.4 #22, `OSR.Rubi.rubi03_01_04Rule022LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansion_holds_complex` in `OSR.Rubi.Chapter03.Section03_01_04.ProofsRule022LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansion` (similarity 0.72).
  Reason: The formula holds for all parameters. If a power with an integer exponent also has its usual value at base 0, the rule needs more; integration.rubi03_01_04Rule022LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate states that with RUBI's own condition q > 0.

```
pattern:    Int[Multiply[Power[Add[a., Multiply[b., Log[Multiply[c., Power[x_, n.]]]]], p.], Power[Multiply[x_, Add[d_, Multiply[e., Power[x_, r.]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, n, r}, x], IGtQ[p, 0]}
result:     Add[Multiply[-1, Log[Add[1, Multiply[d, Power[Multiply[e, Power[x, r]], -1]]]], Power[Add[a, Multiply[b, Log[Multiply[c, Power[x, n]]]]], p], Power[Multiply[d, r], -1]], Star[Multiply[b, n, p, Power[Multiply[d, r], -1]], Int[Multiply[Log[Add[1, Multiply[d, Power[Multiply[e, Power[x, r]], -1]]]], Power[Add[a, Multiply[b, Log[Multiply[c, Power[x, n]]]]], Add[p, Multiply[-1, 1]]], Power[x, -1]], x]]]
```

### 3.1.4 #6 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReduction`. Current proof: `OSR.Rubi.rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReduction_holds_complex`.
- Review: `EqQ[m, Add[r, Multiply[-1, 1]]]`; `Or[IntegerQ[m], GtQ[f, 0]]`; `NeQ[c, 0]`; `NeQ[n, 0]`; `NeQ[d, 0]`; `NeQ[e, 0]`; `NeQ[r, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 3.1.4 #22, `OSR.Rubi.rubi03_01_04Rule022LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansion_holds_complex` in `OSR.Rubi.Chapter03.Section03_01_04.ProofsRule022LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansion` (similarity 0.7).
  Reason: The formula holds for all parameters. If a power with an integer exponent also has its usual value at base 0, the rule needs more; integration.rubi03_01_04Rule022LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate states that with RUBI's own condition q > 0.

```
pattern:    Int[Multiply[Power[Multiply[f., x_], m.], Power[Add[a., Multiply[b., Log[Multiply[c., Power[x_, n.]]]]], p.], Power[Add[d_, Multiply[e., Power[x_, r_]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, m, n, r}, x], EqQ[m, Add[r, Multiply[-1, 1]]], IGtQ[p, 0], Or[IntegerQ[m], GtQ[f, 0]], NeQ[r, n]}
result:     Add[Multiply[Power[f, m], Log[Add[1, Multiply[e, Power[x, r], Power[d, -1]]]], Power[Add[a, Multiply[b, Log[Multiply[c, Power[x, n]]]]], p], Power[Multiply[e, r], -1]], Multiply[-1, Star[Multiply[b, Power[f, m], n, p, Power[Multiply[e, r], -1]], Int[Multiply[Log[Add[1, Multiply[e, Power[x, r], Power[d, -1]]]], Power[Add[a, Multiply[b, Log[Multiply[c, Power[x, n]]]]], Add[p, Multiply[-1, 1]]], Power[x, -1]], x]]]]
```
