# Chapter02.Section02_03.ProofsPrincipalLogSquareCrossTerms: 2.3 Miscellaneous exponentials

File: `OSR/Rubi/Chapter02/Section02_03/ProofsPrincipalLogSquareCrossTerms.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

2 open tasks, easiest first.
### 2.3 #90 (release), real — make the condition exact (medium)

- Rule: `integration.rubi02_03Rule090LinearPowerTimesExpOfSquareOfLinearInLogOfLinearPowerRewriting`. Current proof: `OSR.Rubi.rubi02_03Rule090LinearPowerTimesExpOfSquareOfLinearInLogOfLinearPowerRewriting_holds_real`.
- Review: `NeQ[c, 0]`; `NeQ[e, 0]`; `NeQ[n, 0]`; `Or[IntegerQ[m], GtQ[Multiply[h, Power[e, -1]], 0]]`; `Defined[Power[h, m]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: RUBI's test that 2 a b f Log[F] is an integer is only known to be sufficient.
- Closest exact range: 2.3 #85, `OSR.Rubi.rubi02_03Rule085LinearPowerTimesExpOfQuadraticBinomialInLogOfLinearPowerSubstitution_holds_real` in `OSR.Rubi.Chapter02.Section02_03.ProofsRules017To109BySubstitution` (similarity 0.79).

```
pattern:    Int[Multiply[Power[Add[g., Multiply[h., x_]], m.], Power[F_, Multiply[f., Power[Add[a., Multiply[b., Log[Multiply[c., Power[Add[d., Multiply[e., x_]], n.]]]]], 2]]]], x_symbol]
Rubi tests: {FreeQ[{F, a, b, c, d, e, f, g, h, m, n}, x], EqQ[Add[Multiply[e, g], Multiply[-1, d, h]], 0], IntegerQ[Multiply[2, a, b, f, Log[F]]], Or[IntegerQ[m], EqQ[h, e]]}
result:     Star[Multiply[Power[h, m], Power[c, Multiply[2, a, b, f, Log[F]]], Power[Power[e, m], -1]], Int[Multiply[Power[Add[d, Multiply[e, x]], Add[m, Multiply[2, a, b, f, n, Log[F]]]], Power[F, Add[Multiply[Power[a, 2], f], Multiply[Power[b, 2], f, Power[Log[Multiply[c, Power[Add[d, Multiply[e, x]], n]]], 2]]]]], x]]
```

### 2.3 #90 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi02_03Rule090LinearPowerTimesExpOfSquareOfLinearInLogOfLinearPowerRewriting`. Current proof: `OSR.Rubi.rubi02_03Rule090LinearPowerTimesExpOfSquareOfLinearInLogOfLinearPowerRewriting_holds_complex`.
- Review: `NeQ[c, 0]`; `NeQ[e, 0]`; `NeQ[n, 0]`; `Or[IntegerQ[m], GtQ[Multiply[h, Power[e, -1]], 0]]`; `Defined[Power[h, m]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: RUBI's test that 2 a b f Log[F] is an integer is only known to be sufficient.
- Closest exact range: 2.3 #85, `OSR.Rubi.rubi02_03Rule085LinearPowerTimesExpOfQuadraticBinomialInLogOfLinearPowerSubstitution_holds_complex` in `OSR.Rubi.Chapter02.Section02_03.ProofsRules017To109BySubstitution` (similarity 0.79).

```
pattern:    Int[Multiply[Power[Add[g., Multiply[h., x_]], m.], Power[F_, Multiply[f., Power[Add[a., Multiply[b., Log[Multiply[c., Power[Add[d., Multiply[e., x_]], n.]]]]], 2]]]], x_symbol]
Rubi tests: {FreeQ[{F, a, b, c, d, e, f, g, h, m, n}, x], EqQ[Add[Multiply[e, g], Multiply[-1, d, h]], 0], IntegerQ[Multiply[2, a, b, f, Log[F]]], Or[IntegerQ[m], EqQ[h, e]]}
result:     Star[Multiply[Power[h, m], Power[c, Multiply[2, a, b, f, Log[F]]], Power[Power[e, m], -1]], Int[Multiply[Power[Add[d, Multiply[e, x]], Add[m, Multiply[2, a, b, f, n, Log[F]]]], Power[F, Add[Multiply[Power[a, 2], f], Multiply[Power[b, 2], f, Power[Log[Multiply[c, Power[Add[d, Multiply[e, x]], n]]], 2]]]]], x]]
```
