# Chapter04.Section04_07_05.ProofsRules061To085ByRewriting: 4.7.5 Inert trig functions

File: `OSR/Rubi/Chapter04/Section04_07_05/ProofsRules061To085ByRewriting.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

2 open tasks, easiest first.
### 4.7.5 #81 (release), real — make the condition exact (hard)

- Rule: `integration.rubi04_07_05Rule081FunctionTimesPowerOfTwoFunctionPowersRewritingNondegenerate`. Current proof: `OSR.Rubi.rubi04_07_05Rule081FunctionTimesPowerOfTwoFunctionPowersRewritingNondegenerate_holds_real`.
- Review: `Or[IntegerQ[p], Or[Not[IntegerQ[Multiply[m, Power[2, -1]]]], IntegerQ[Multiply[m, p, Power[2, -1]]]]]`; `Or[IntegerQ[p], Or[Not[IntegerQ[Multiply[n, Power[2, -1]]]], IntegerQ[Multiply[n, p, Power[2, -1]]]]]`; `Or[IntegerQ[p], Or[Not[IntegerQ[Multiply[Add[m, 1], Power[2, -1]]]], Or[Not[IntegerQ[Multiply[Add[n, 1], Power[2, -1]]]], IntegerQ[Multiply[m, p]]]]]`; `Or[IntegerQ[p], Or[Not[IntegerQ[Multiply[Add[m, 1], Power[2, -1]]]], Or[Not[IntegerQ[Multiply[Add[n, 1], Power[2, -1]]]], IntegerQ[Multiply[n, p]]]]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: Over ℝ Lean proves both directions (theorem `rule81_nondegenerate_range`): the unchanged printed formula holds for all functions exactly for these parameters. The conditions are necessary because u, v, and w can be any functions: for each condition that fails, the proof gives constant functions, or functions with a jump, with the values 1 and -1 for which the result has no value or the factor of the integral changes its value. For special functions, such as v > 0 and w > 0 everywhere, the formula can hold for more parameters. The SignedMagnitude variant covers the remaining parameters without an integer-part function.
- Closest exact range: 1.1.3.2 #40, `OSR.Rubi.rubi01_01_03_02Rule040XSquaredOverQuarticBinomialExpansion_holds_real` in `OSR.Rubi.Chapter01.Section01_01_03_02.ProofsRules039To046ByExpansion` (similarity 0.52).

```
pattern:    Int[Multiply[u., Power[Multiply[Power[v_, m.], Power[w_, n.]], p_]], x_symbol]
Rubi tests: {FreeQ[{m, n, p}, x], Not[IntegerQ[p]], Or[Not[InertTrigFreeQ[v]], Not[InertTrigFreeQ[w]]]}
result:     With[{Set[uu, ActivateTrig[u]], Set[vv, ActivateTrig[v]], Set[ww, ActivateTrig[w]]}, Star[Multiply[Power[Multiply[Power[vv, m], Power[ww, n]], FracPart[p]], Power[Multiply[Power[vv, Multiply[m, FracPart[p]]], Power[ww, Multiply[n, FracPart[p]]]], -1]], Int[Multiply[uu, Power[vv, Multiply[m, p]], Power[ww, Multiply[n, p]]], x]]]
```

### 4.7.5 #79 (release), real — make the condition exact (hard)

- Rule: `integration.rubi04_07_05Rule079FunctionTimesFunctionPowerRewritingNondegenerate`. Current proof: `OSR.Rubi.rubi04_07_05Rule079FunctionTimesFunctionPowerRewritingNondegenerate_holds_real`.
- Review: `Or[IntegerQ[p], GtQ[a, 0]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: Over ℝ Lean proves both directions (theorem `rule79_nondegenerate_range`): the unchanged printed formula holds for all functions exactly for these parameters. The conditions are necessary because u and v can be any functions: for a < 0 and a p that is not an integer, take u = 1 and v = -1; then (a v)^p has a value and v^p has none. For special functions, such as a v that is positive everywhere, the formula can hold for more parameters. This assumes that the integrand has a value for at least one choice of the functions; otherwise the rule says nothing. The SignedMagnitude variant covers the remaining parameters without an integer-part function.
- Closest exact range: 1.4.1 #68, `OSR.Rubi.rubi01_04_01Rule068BinomialPowerSubstitution_holds_real` in `OSR.Rubi.Chapter01.Section01_04_01.ProofsSymbolicExponents` (similarity 0.47).

```
pattern:    Int[Multiply[u., Power[Multiply[a_, v_], p_]], x_symbol]
Rubi tests: {FreeQ[{a, p}, x], Not[IntegerQ[p]], Not[InertTrigFreeQ[v]]}
result:     With[{Set[uu, ActivateTrig[u]], Set[vv, ActivateTrig[v]]}, Star[Multiply[Power[a, IntPart[p]], Power[Multiply[a, vv], FracPart[p]], Power[Power[vv, FracPart[p]], -1]], Int[Multiply[uu, Power[vv, p]], x]]]
```
