# Chapter06.Section06_07_07.ProofsLocallyConstantFactor: 6.7.7 F^(c (a+b x)) hyper(d+e x)^n

File: `OSR/Rubi/Chapter06/Section06_07_07/ProofsLocallyConstantFactor.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

5 open tasks, easiest first.
### 6.7.7 #29 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi06_07_07Rule029ExpTimesPowerOfLinearInCoshRewriting`. Current proof: `OSR.Rubi.rubi06_07_07Rule029ExpTimesPowerOfLinearInCoshRewriting_holds_complex`.
- Review: `EqQ[Add[f, Multiply[-1, g]], 0]`; `NeQ[c, 0]`; `NeQ[b, 0]`; `NeQ[f, 0]`; `NeQ[e, 0]`; `NeQ[F, 1]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 6.7.7 #34, `OSR.Rubi.rubi06_07_07Rule034ExpTimesLinearInCoshOverLinearInSinhExpansion_holds_complex` in `OSR.Rubi.Chapter06.Section06_07_07.ProofsRules032To040OfExp` (similarity 0.57).
  Reason: The formula holds for all parameters.

```
pattern:    Int[Multiply[Power[F_, Multiply[c., Add[a., Multiply[b., x_]]]], Power[Add[f_, Multiply[g., Cosh[Add[d., Multiply[e., x_]]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{F, a, b, c, d, e, f, g, n}, x], EqQ[Add[f, Multiply[-1, g]], 0], Not[IntegerQ[n]]}
result:     Star[Multiply[Power[Add[f, Multiply[g, Cosh[Add[d, Multiply[e, x]]]]], n], Power[Power[Cosh[Add[Multiply[d, Power[2, -1]], Multiply[e, x, Power[2, -1]]]], Multiply[2, n]], -1]], Int[Multiply[Power[F, Multiply[c, Add[a, Multiply[b, x]]]], Power[Cosh[Add[Multiply[d, Power[2, -1]], Multiply[e, x, Power[2, -1]]]], Multiply[2, n]]], x]]
```

### 6.7.7 #10 (release), complex — make the condition exact (hard)

- Rule: `integration.rubi06_07_07Rule010ExpTimesCoshPowerRewriting`. Current proof: `OSR.Rubi.rubi06_07_07Rule010ExpTimesCoshPowerRewriting_holds_complex`.
- Review: `NeQ[c, 0]`; `NeQ[b, 0]`; `NeQ[e, 0]`; `NeQ[F, 1]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 6.7.7 #34, `OSR.Rubi.rubi06_07_07Rule034ExpTimesLinearInCoshOverLinearInSinhExpansion_holds_complex` in `OSR.Rubi.Chapter06.Section06_07_07.ProofsRules032To040OfExp` (similarity 0.54).
  Reason: The formula holds for all parameters.

```
pattern:    Int[Multiply[Power[F_, Multiply[c., Add[a., Multiply[b., x_]]]], Power[Cosh[Add[d., Multiply[e., x_]]], n_]], x_symbol]
Rubi tests: {FreeQ[{F, a, b, c, d, e, n}, x], Not[IntegerQ[n]]}
result:     Star[Multiply[Power[E, Multiply[n, Add[d, Multiply[e, x]]]], Power[Cosh[Add[d, Multiply[e, x]]], n], Power[Power[Add[1, Power[E, Multiply[2, Add[d, Multiply[e, x]]]]], n], -1]], Int[Multiply[Power[F, Multiply[c, Add[a, Multiply[b, x]]]], Power[Add[1, Power[E, Multiply[2, Add[d, Multiply[e, x]]]]], n], Power[Power[E, Multiply[n, Add[d, Multiply[e, x]]]], -1]], x]]
```

### 6.7.7 #9 (release), complex — make the condition exact (hard)

- Rule: `integration.rubi06_07_07Rule009ExpTimesSinhPowerRewriting`. Current proof: `OSR.Rubi.rubi06_07_07Rule009ExpTimesSinhPowerRewriting_holds_complex`.
- Review: `NeQ[c, 0]`; `NeQ[b, 0]`; `NeQ[e, 0]`; `NeQ[F, 1]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 6.7.7 #34, `OSR.Rubi.rubi06_07_07Rule034ExpTimesLinearInCoshOverLinearInSinhExpansion_holds_complex` in `OSR.Rubi.Chapter06.Section06_07_07.ProofsRules032To040OfExp` (similarity 0.54).
  Reason: The formula holds for all parameters.

```
pattern:    Int[Multiply[Power[F_, Multiply[c., Add[a., Multiply[b., x_]]]], Power[Sinh[Add[d., Multiply[e., x_]]], n_]], x_symbol]
Rubi tests: {FreeQ[{F, a, b, c, d, e, n}, x], Not[IntegerQ[n]]}
result:     Star[Multiply[Power[E, Multiply[n, Add[d, Multiply[e, x]]]], Power[Sinh[Add[d, Multiply[e, x]]], n], Power[Power[Add[-1, Power[E, Multiply[2, Add[d, Multiply[e, x]]]]], n], -1]], Int[Multiply[Power[F, Multiply[c, Add[a, Multiply[b, x]]]], Power[Add[-1, Power[E, Multiply[2, Add[d, Multiply[e, x]]]]], n], Power[Power[E, Multiply[n, Add[d, Multiply[e, x]]]], -1]], x]]
```

### 6.7.7 #24 (release), complex — make the condition exact (hard)

- Rule: `integration.rubi06_07_07Rule024ExpTimesCschPowerRewriting`. Current proof: `OSR.Rubi.rubi06_07_07Rule024ExpTimesCschPowerRewriting_holds_complex`.
- Review: `NeQ[c, 0]`; `NeQ[b, 0]`; `NeQ[e, 0]`; `NeQ[F, 1]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 6.7.7 #34, `OSR.Rubi.rubi06_07_07Rule034ExpTimesLinearInCoshOverLinearInSinhExpansion_holds_complex` in `OSR.Rubi.Chapter06.Section06_07_07.ProofsRules032To040OfExp` (similarity 0.5).
  Reason: The formula holds for all parameters.

```
pattern:    Int[Multiply[Power[F_, Multiply[c., Add[a., Multiply[b., x_]]]], Power[Csch[Add[d., Multiply[e., x_]]], n.]], x_symbol]
Rubi tests: {FreeQ[{F, a, b, c, d, e}, x], Not[IntegerQ[n]]}
result:     Star[Multiply[Power[Add[1, Multiply[-1, Power[E, Multiply[-2, Add[d, Multiply[e, x]]]]]], n], Power[Csch[Add[d, Multiply[e, x]]], n], Power[Power[E, Multiply[-1, n, Add[d, Multiply[e, x]]]], -1]], Int[SimplifyIntegrand[Multiply[Power[F, Multiply[c, Add[a, Multiply[b, x]]]], Power[E, Multiply[-1, n, Add[d, Multiply[e, x]]]], Power[Power[Add[1, Multiply[-1, Power[E, Multiply[-2, Add[d, Multiply[e, x]]]]]], n], -1]], x], x]]
```

### 6.7.7 #23 (release), complex — make the condition exact (hard)

- Rule: `integration.rubi06_07_07Rule023ExpTimesSechPowerRewriting`. Current proof: `OSR.Rubi.rubi06_07_07Rule023ExpTimesSechPowerRewriting_holds_complex`.
- Review: `NeQ[c, 0]`; `NeQ[b, 0]`; `NeQ[e, 0]`; `NeQ[F, 1]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 6.7.7 #34, `OSR.Rubi.rubi06_07_07Rule034ExpTimesLinearInCoshOverLinearInSinhExpansion_holds_complex` in `OSR.Rubi.Chapter06.Section06_07_07.ProofsRules032To040OfExp` (similarity 0.49).
  Reason: The formula holds for all parameters.

```
pattern:    Int[Multiply[Power[F_, Multiply[c., Add[a., Multiply[b., x_]]]], Power[Sech[Add[d., Multiply[e., x_]]], n.]], x_symbol]
Rubi tests: {FreeQ[{F, a, b, c, d, e}, x], Not[IntegerQ[n]]}
result:     Star[Multiply[Power[Add[1, Power[E, Multiply[2, Add[d, Multiply[e, x]]]]], n], Power[Sech[Add[d, Multiply[e, x]]], n], Power[Power[E, Multiply[n, Add[d, Multiply[e, x]]]], -1]], Int[SimplifyIntegrand[Multiply[Power[F, Multiply[c, Add[a, Multiply[b, x]]]], Power[E, Multiply[n, Add[d, Multiply[e, x]]]], Power[Power[Add[1, Power[E, Multiply[2, Add[d, Multiply[e, x]]]]], n], -1]], x], x]]
```
