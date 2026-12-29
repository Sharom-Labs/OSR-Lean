# Chapter01.Section01_03_03.ProofsPolynomialCuts: 1.3.3 P(x)^p

File: `OSR/Rubi/Chapter01/Section01_03_03/ProofsPolynomialCuts.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

1 open tasks, easiest first.
### 1.3.3 #20 (release), complex — make the condition exact (hard)

- Rule: `integration.rubi01_03_03Rule020PowerOfProductOfXPowerAndPolynomialTimesFunctionRewriting`. Current proof: `OSR.Rubi.rubi01_03_03Rule020PowerOfProductOfXPowerAndPolynomialTimesFunctionRewriting_holds_complex`.
- Review: `NeQ[Expon[Px, x], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.3.8 #14, `OSR.Rubi.rubi01_01_03_08Rule014XPowerTimesPolynomialInXPowerTimesBinomialPowerSubstitution_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_03_08.ProofsSymbolicExponents` (similarity 0.5).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[Power[Px_, p_], Fx.], x_symbol]
Rubi tests: {FreeQ[p, x], PolyQ[Px, x], Not[IntegerQ[p]], Not[MonomialQ[Px, x]], Not[PolyQ[Fx, x]]}
result:     With[{Set[r, Expon[Px, x, Min]]}, Condition[Star[Multiply[Power[Px, FracPart[p]], Power[Multiply[Power[x, Multiply[r, FracPart[p]]], Power[ExpandToSum[Multiply[Px, Power[Power[x, r], -1]], x], FracPart[p]]], -1]], Int[Multiply[Power[x, Multiply[p, r]], Power[ExpandToSum[Multiply[Px, Power[Power[x, r], -1]], x], p], Fx], x]], IGtQ[r, 0]]]
```
