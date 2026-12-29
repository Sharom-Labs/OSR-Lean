# Chapter03.Section03_02_01.ProofsRules008To011OfLinearByReduction: 3.2.1 (f+g x)^m (A+B log(e ((a+b x) over (c+d x))^n))^p

File: `OSR/Rubi/Chapter03/Section03_02_01/ProofsRules008To011OfLinearByReduction.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

4 open tasks, easiest first.
### 3.2.1 #10 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi03_02_01Rule010LinearInLogOfPowerOfQuotientOfLinearByLinearOverLinearReduction`. Current proof: `OSR.Rubi.rubi03_02_01Rule010LinearInLogOfPowerOfQuotientOfLinearByLinearOverLinearReduction_holds_complex`.
- Review: `NeQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0]`; `EqQ[Add[Multiply[d, f], Multiply[-1, c, g]], 0]`; `NeQ[b, 0]`; `NeQ[d, 0]`; `NeQ[n, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 2.3 #40, `OSR.Rubi.rubi02_03Rule040ExpOfLinearInLinearOverTwoLinearsSubstitution_holds_complex` in `OSR.Rubi.Chapter02.Section02_03.ProofsRules017To109BySubstitution` (similarity 0.75).

```
pattern:    Int[Multiply[Add[A., Multiply[B., Log[Multiply[e., Power[Multiply[Add[a., Multiply[b., x_]], Power[Add[c., Multiply[d., x_]], -1]], n.]]]]], Power[Add[f., Multiply[g., x_]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g, A, B, n}, x], NeQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0], EqQ[Add[Multiply[d, f], Multiply[-1, c, g]], 0]}
result:     Add[Multiply[-1, Log[Multiply[Add[Multiply[b, c], Multiply[-1, a, d]], Power[Multiply[b, Add[c, Multiply[d, x]]], -1]]], Add[A, Multiply[B, Log[Multiply[e, Power[Multiply[Add[a, Multiply[b, x]], Power[Add[c, Multiply[d, x]], -1]], n]]]]], Power[g, -1]], Star[Multiply[B, n, Add[Multiply[b, c], Multiply[-1, a, d]], Power[g, -1]], Int[Multiply[Log[Multiply[Add[Multiply[b, c], Multiply[-1, a, d]], Power[Multiply[b, Add[c, Multiply[d, x]]], -1]]], Power[Multiply[Add[a, Multiply[b, x]], Add[c, Multiply[d, x]]], -1]], x]]]
```

### 3.2.1 #8 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi03_02_01Rule008LinearInLogOfPowerOfQuotientOfLinearByLinearOverLinearReduction`. Current proof: `OSR.Rubi.rubi03_02_01Rule008LinearInLogOfPowerOfQuotientOfLinearByLinearOverLinearReduction_holds_complex`.
- Review: `NeQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0]`; `EqQ[Add[Multiply[b, f], Multiply[-1, a, g]], 0]`; `NeQ[b, 0]`; `NeQ[d, 0]`; `NeQ[n, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 2.3 #40, `OSR.Rubi.rubi02_03Rule040ExpOfLinearInLinearOverTwoLinearsSubstitution_holds_complex` in `OSR.Rubi.Chapter02.Section02_03.ProofsRules017To109BySubstitution` (similarity 0.75).

```
pattern:    Int[Multiply[Add[A., Multiply[B., Log[Multiply[e., Power[Multiply[Add[a., Multiply[b., x_]], Power[Add[c., Multiply[d., x_]], -1]], n.]]]]], Power[Add[f., Multiply[g., x_]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g, A, B, n}, x], NeQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0], EqQ[Add[Multiply[b, f], Multiply[-1, a, g]], 0]}
result:     Add[Multiply[-1, Log[Multiply[-1, Add[Multiply[b, c], Multiply[-1, a, d]], Power[Multiply[d, Add[a, Multiply[b, x]]], -1]]], Add[A, Multiply[B, Log[Multiply[e, Power[Multiply[Add[a, Multiply[b, x]], Power[Add[c, Multiply[d, x]], -1]], n]]]]], Power[g, -1]], Star[Multiply[B, n, Add[Multiply[b, c], Multiply[-1, a, d]], Power[g, -1]], Int[Multiply[Log[Multiply[-1, Add[Multiply[b, c], Multiply[-1, a, d]], Power[Multiply[d, Add[a, Multiply[b, x]]], -1]]], Power[Multiply[Add[a, Multiply[b, x]], Add[c, Multiply[d, x]]], -1]], x]]]
```

### 3.2.1 #11 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi03_02_01Rule011LinearInLogOfTwoLinearPowersOverLinearReduction`. Current proof: `OSR.Rubi.rubi03_02_01Rule011LinearInLogOfTwoLinearPowersOverLinearReduction_holds_complex`.
- Review: `EqQ[Add[n, mn], 0]`; `NeQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0]`; `EqQ[Add[Multiply[d, f], Multiply[-1, c, g]], 0]`; `NeQ[b, 0]`; `NeQ[d, 0]`; `NeQ[n, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 2.3 #40, `OSR.Rubi.rubi02_03Rule040ExpOfLinearInLinearOverTwoLinearsSubstitution_holds_complex` in `OSR.Rubi.Chapter02.Section02_03.ProofsRules017To109BySubstitution` (similarity 0.71).

```
pattern:    Int[Multiply[Add[A., Multiply[B., Log[Multiply[e., Power[Add[a., Multiply[b., x_]], n.], Power[Add[c., Multiply[d., x_]], mn_]]]]], Power[Add[f., Multiply[g., x_]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g, A, B, n}, x], EqQ[Add[n, mn], 0], NeQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0], EqQ[Add[Multiply[d, f], Multiply[-1, c, g]], 0]}
result:     Add[Multiply[-1, Log[Multiply[Add[Multiply[b, c], Multiply[-1, a, d]], Power[Multiply[b, Add[c, Multiply[d, x]]], -1]]], Add[A, Multiply[B, Log[Multiply[e, Power[Add[a, Multiply[b, x]], n], Power[Power[Add[c, Multiply[d, x]], n], -1]]]]], Power[g, -1]], Star[Multiply[B, n, Add[Multiply[b, c], Multiply[-1, a, d]], Power[g, -1]], Int[Multiply[Log[Multiply[Add[Multiply[b, c], Multiply[-1, a, d]], Power[Multiply[b, Add[c, Multiply[d, x]]], -1]]], Power[Multiply[Add[a, Multiply[b, x]], Add[c, Multiply[d, x]]], -1]], x]]]
```

### 3.2.1 #9 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi03_02_01Rule009LinearInLogOfTwoLinearPowersOverLinearReduction`. Current proof: `OSR.Rubi.rubi03_02_01Rule009LinearInLogOfTwoLinearPowersOverLinearReduction_holds_complex`.
- Review: `EqQ[Add[n, mn], 0]`; `NeQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0]`; `EqQ[Add[Multiply[b, f], Multiply[-1, a, g]], 0]`; `NeQ[b, 0]`; `NeQ[d, 0]`; `NeQ[n, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 2.3 #40, `OSR.Rubi.rubi02_03Rule040ExpOfLinearInLinearOverTwoLinearsSubstitution_holds_complex` in `OSR.Rubi.Chapter02.Section02_03.ProofsRules017To109BySubstitution` (similarity 0.71).

```
pattern:    Int[Multiply[Add[A., Multiply[B., Log[Multiply[e., Power[Add[a., Multiply[b., x_]], n.], Power[Add[c., Multiply[d., x_]], mn_]]]]], Power[Add[f., Multiply[g., x_]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g, A, B, n}, x], EqQ[Add[n, mn], 0], NeQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0], EqQ[Add[Multiply[b, f], Multiply[-1, a, g]], 0]}
result:     Add[Multiply[-1, Log[Multiply[-1, Add[Multiply[b, c], Multiply[-1, a, d]], Power[Multiply[d, Add[a, Multiply[b, x]]], -1]]], Add[A, Multiply[B, Log[Multiply[e, Power[Add[a, Multiply[b, x]], n], Power[Power[Add[c, Multiply[d, x]], n], -1]]]]], Power[g, -1]], Star[Multiply[B, n, Add[Multiply[b, c], Multiply[-1, a, d]], Power[g, -1]], Int[Multiply[Log[Multiply[-1, Add[Multiply[b, c], Multiply[-1, a, d]], Power[Multiply[d, Add[a, Multiply[b, x]]], -1]]], Power[Multiply[Add[a, Multiply[b, x]], Add[c, Multiply[d, x]]], -1]], x]]]
```
