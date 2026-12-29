# Chapter04.Section04_07_05.ProofsRules069To083AndUnreleasedRule072OfFunctionOfTanBySubstitution: 4.7.5 Inert trig functions

File: `OSR/Rubi/Chapter04/Section04_07_05/ProofsRules069To083AndUnreleasedRule072OfFunctionOfTanBySubstitution.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

1 open tasks, easiest first.
### 4.7.5 #69 (release), real — make the condition exact (medium)

- Rule: `integration.rubi04_07_05Rule069FunctionTimesPowerOfFunctionOfLinearRewriting`. Current proof: `OSR.Rubi.rubi04_07_05Rule069FunctionTimesPowerOfFunctionOfLinearRewriting_holds_real`.
- Review: `Or[IntegerQ[n], Or[IntegerQ[Multiply[n, p, Power[2, -1]]], Or[Not[IntegerQ[p]], IntegerQ[Multiply[Add[p, 1], Power[2, -1]]]]]]`; `Or[IntegerQ[n], Or[IntegerQ[Multiply[n, p]], Or[Not[IntegerQ[p]], GtQ[a, 0]]]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: Over ℝ Lean proves both directions (theorem `rule69_range`): the unchanged printed formula holds for all functions exactly for these parameters. This assumes that d is not 0 (RUBI's pattern implies that) and that the integrand has a value for at least one choice of the functions; otherwise the rule says nothing. The SignedMagnitude variant covers the remaining parameters without an integer-part function.
- Closest exact range: 1.2.1.2 #54, `OSR.Rubi.rubi01_02_01_02Rule054SqrtLinearOverQuadraticSubstitution_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_02.ProofsSubstitutions` (similarity 0.57).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[u., Power[Multiply[a., Power[Multiply[b., F_[Add[c., Multiply[d., x_]]]], p_]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, n, p}, x], InertTrigQ[F], Not[IntegerQ[n]], Not[IntegerQ[p]]}
result:     With[{Set[v, ActivateTrig[F[Add[c, Multiply[d, x]]]]]}, Star[Multiply[Power[a, IntPart[n]], Power[Multiply[a, Power[Multiply[b, v], p]], FracPart[n]], Power[Power[Multiply[b, v], Multiply[p, FracPart[n]]], -1]], Int[Multiply[ActivateTrig[u], Power[Multiply[b, v], Multiply[n, p]]], x]]]
```
