# Chapter05.Section05_03_02.ProofsRules017To018OfXPowerBySubstitution: 5.3.2 (d x)^m (a+b arctan(c x^n))^p

File: `OSR/Rubi/Chapter05/Section05_03_02/ProofsRules017To018OfXPowerBySubstitution.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

4 open tasks, easiest first.
### 5.3.2 #17 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_03_02Rule017XPowerTimesPowerOfLinearInArctanOfXPowerSubstitution`. Current proof: `OSR.Rubi.rubi05_03_02Rule017XPowerTimesPowerOfLinearInArctanOfXPowerSubstitution_holds_complex`.
- Review: `Lean statement's conditions: [.rat (.var "n"), .nint (.var "n")]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: For an integer n the denominator is 1, and the rule would return the same integral.
- Closest exact range: 5.3.2 #1, `OSR.Rubi.rubi05_03_02Rule001LinearInArctanOverXReduction_holds_complex` in `OSR.Rubi.Chapter05.Section05_03_02.ProofsRules001To012` (similarity 0.6).

```
pattern:    Int[Multiply[Power[x_, m.], Power[Add[a., Multiply[b., Atan[Multiply[c., Power[x_, n_]]]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c}, x], IGtQ[p, 1], FractionQ[n]}
result:     With[{Set[k, Denominator[n]]}, Star[k, Subst[Int[Multiply[Power[x, Add[Multiply[k, Add[m, 1]], Multiply[-1, 1]]], Power[Add[a, Multiply[b, Atan[Multiply[c, Power[x, Multiply[k, n]]]]]], p]], x], x, Power[x, Multiply[1, Power[k, -1]]]]]]
```

### 5.3.2 #17 (release), real — make the condition exact (medium)

- Rule: `integration.rubi05_03_02Rule017XPowerTimesPowerOfLinearInArctanOfXPowerSubstitution`. Current proof: `OSR.Rubi.rubi05_03_02Rule017XPowerTimesPowerOfLinearInArctanOfXPowerSubstitution_holds_real`.
- Review: `Lean statement's conditions: [.rat (.var "n"), .nint (.var "n")]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: For an integer n the denominator is 1, and the rule would return the same integral.
- Closest exact range: 5.3.2 #16, `OSR.Rubi.rubi05_03_02Rule016XPowerTimesPowerOfLinearInArccotOfXPowerRewriting_holds_real` in `OSR.Rubi.Chapter05.Section05_03_02.ProofsRules007To016OfXPowerAndPowerOfLinearInArccotOfXPowerByReduction` (similarity 0.59).

```
pattern:    Int[Multiply[Power[x_, m.], Power[Add[a., Multiply[b., Atan[Multiply[c., Power[x_, n_]]]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c}, x], IGtQ[p, 1], FractionQ[n]}
result:     With[{Set[k, Denominator[n]]}, Star[k, Subst[Int[Multiply[Power[x, Add[Multiply[k, Add[m, 1]], Multiply[-1, 1]]], Power[Add[a, Multiply[b, Atan[Multiply[c, Power[x, Multiply[k, n]]]]]], p]], x], x, Power[x, Multiply[1, Power[k, -1]]]]]]
```

### 5.3.2 #18 (release), real — make the condition exact (medium)

- Rule: `integration.rubi05_03_02Rule018XPowerTimesPowerOfLinearInArccotOfXPowerSubstitution`. Current proof: `OSR.Rubi.rubi05_03_02Rule018XPowerTimesPowerOfLinearInArccotOfXPowerSubstitution_holds_real`.
- Review: `Lean statement's conditions: [.rat (.var "n"), .nint (.var "n")]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: For an integer n the denominator is 1, and the rule would return the same integral.
- Closest exact range: 5.3.2 #16, `OSR.Rubi.rubi05_03_02Rule016XPowerTimesPowerOfLinearInArccotOfXPowerRewriting_holds_real` in `OSR.Rubi.Chapter05.Section05_03_02.ProofsRules007To016OfXPowerAndPowerOfLinearInArccotOfXPowerByReduction` (similarity 0.59).

```
pattern:    Int[Multiply[Power[x_, m.], Power[Add[a., Multiply[b., Acot[Multiply[c., Power[x_, n_]]]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c}, x], IGtQ[p, 1], FractionQ[n]}
result:     With[{Set[k, Denominator[n]]}, Star[k, Subst[Int[Multiply[Power[x, Add[Multiply[k, Add[m, 1]], Multiply[-1, 1]]], Power[Add[a, Multiply[b, Acot[Multiply[c, Power[x, Multiply[k, n]]]]]], p]], x], x, Power[x, Multiply[1, Power[k, -1]]]]]]
```

### 5.3.2 #18 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_03_02Rule018XPowerTimesPowerOfLinearInArccotOfXPowerSubstitution`. Current proof: `OSR.Rubi.rubi05_03_02Rule018XPowerTimesPowerOfLinearInArccotOfXPowerSubstitution_holds_complex`.
- Review: `Lean statement's conditions: [.rat (.var "n"), .nint (.var "n")]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: For an integer n the denominator is 1, and the rule would return the same integral.
- Closest exact range: 5.3.2 #16, `OSR.Rubi.rubi05_03_02Rule016XPowerTimesPowerOfLinearInArccotOfXPowerRewriting_holds_complex` in `OSR.Rubi.Chapter05.Section05_03_02.ProofsRules007To016OfXPowerAndPowerOfLinearInArccotOfXPowerByReduction` (similarity 0.59).

```
pattern:    Int[Multiply[Power[x_, m.], Power[Add[a., Multiply[b., Acot[Multiply[c., Power[x_, n_]]]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c}, x], IGtQ[p, 1], FractionQ[n]}
result:     With[{Set[k, Denominator[n]]}, Star[k, Subst[Int[Multiply[Power[x, Add[Multiply[k, Add[m, 1]], Multiply[-1, 1]]], Power[Add[a, Multiply[b, Acot[Multiply[c, Power[x, Multiply[k, n]]]]]], p]], x], x, Power[x, Multiply[1, Power[k, -1]]]]]]
```
