# Chapter03.Section03_04.ProofsRules017To033OfPowerOfLinearInLogOfBinomialPowerAndXPower: 3.4 u (a+b log(c (d+e x^m)^n))^p

File: `OSR/Rubi/Chapter03/Section03_04/ProofsRules017To033OfPowerOfLinearInLogOfBinomialPowerAndXPower.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

1 open tasks, easiest first.
### 3.4 #17 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi03_04Rule017LinearInLogOfBinomialPowerOverLinearReduction`. Current proof: `OSR.Rubi.rubi03_04Rule017LinearInLogOfBinomialPowerOverLinearReduction_holds_complex`.
- Review: `NeQ[e, 0]`; `NeQ[n, 0]`; `NeQ[p, 0]`; `NeQ[g, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 2.3 #84, `OSR.Rubi.rubi02_03Rule084ExpOfQuadraticBinomialInLogOfLinearPowerSubstitution_holds_complex` in `OSR.Rubi.Chapter02.Section02_03.ProofsRules017To109BySubstitution` (similarity 0.84).

```
pattern:    Int[Multiply[Add[a., Multiply[b., Log[Multiply[c., Power[Add[d_, Multiply[e., Power[x_, n_]]], p.]]]]], Power[Add[f., Multiply[g., x_]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g, n, p}, x], RationalQ[n]}
result:     Add[Multiply[Log[Add[f, Multiply[g, x]]], Add[a, Multiply[b, Log[Multiply[c, Power[Add[d, Multiply[e, Power[x, n]]], p]]]]], Power[g, -1]], Multiply[-1, Star[Multiply[b, e, n, p, Power[g, -1]], Int[Multiply[Power[x, Add[n, Multiply[-1, 1]]], Log[Add[f, Multiply[g, x]]], Power[Add[d, Multiply[e, Power[x, n]]], -1]], x]]]]
```
