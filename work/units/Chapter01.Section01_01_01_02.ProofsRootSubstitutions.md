# Chapter01.Section01_01_01_02.ProofsRootSubstitutions: 1.1.1.2 (a+b x)^m (c+d x)^n

File: `OSR/Rubi/Chapter01/Section01_01_01_02/ProofsRootSubstitutions.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

1 open tasks, easiest first.
### 1.1.1.2 #10 (release), complex — make the condition exact (easy)

- Rule: `integration.rubi01_01_01_02Rule010OneOverTwoSqrtsOfLinearSubstitution`. Current proof: `OSR.Rubi.rubi01_01_01_02Rule010OneOverTwoSqrtsOfLinearSubstitution_holds_complex`.
- Review: `EqQ[Add[Multiply[b, c], Multiply[a, d]], 0]`; `GtQ[c, 0]`; `NeQ[b, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: For all other parameters the result has no value.
- Closest exact range: 1.1.1.2 #11, `OSR.Rubi.rubi01_01_01_02Rule011OneOverTwoSqrtsOfLinearSubstitution_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_01_02.ProofsSubstitutions` (same family).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[1, Power[Multiply[Sqrt[Add[a_, Multiply[b., x_]]], Sqrt[Add[c_, Multiply[d., x_]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d}, x], EqQ[Add[Multiply[b, c], Multiply[a, d]], 0], GtQ[c, 0]}
result:     Star[Multiply[2, Power[Multiply[b, Sqrt[c]], -1]], Subst[Int[Multiply[1, Power[Sqrt[Add[2, Multiply[-1, Power[x, 2], Power[a, -1]]]], -1]], x], x, Sqrt[Add[a, Multiply[b, x]]]]]
```
