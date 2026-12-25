# Chapter01.Section01_02_02_01.ProofsRules002To028ByRewriting: 1.2.2.1 (a+b x^2+c x^4)^p

File: `OSR/Rubi/Chapter01/Section01_02_02_01/ProofsRules002To028ByRewriting.lean`. Claimed by: nobody (open).
Worked example: [CONTRIBUTING.md](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn).

2 open rules, easiest first.
### 1.2.2.1 #22 `rubi01_02_02_01Rule022SqrtQuarticClosedForm` (easy)

- Open: ℂ; ℝ proved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_02_02_01Rule022SqrtQuarticClosedForm_holds_complex_integer_exponents`, `rubi01_02_02_01Rule022SqrtQuarticClosedForm_holds_complex` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a v1 proof is complete.
- Closest proved rule: 1.2.2.1 #22, `OSR.Rubi.rubi01_02_02_01Rule022SqrtQuarticClosedFormNondegenerate_holds_real` in `OSR.Rubi.Chapter01.Section01_02_02_01.ProofsRules010To022` (similarity 1.0).
- Finding: scope: A real square root is supported in the input. The output instead uses the fractional exponent 3/2. Lean evaluates the source powers with integer exponents.

```
pattern:    Int[Sqrt[Add[Multiply[b., Power[x_, 2]], Multiply[c., Power[x_, 4]]]], x_symbol]
conditions: {FreeQ[{b, c}, x]}
result:     Multiply[Power[Add[Multiply[b, Power[x, 2]], Multiply[c, Power[x, 4]]], Multiply[3, Power[2, -1]]], Power[Multiply[3, c, Power[x, 3]], -1]]
```

### 1.2.2.1 #24 `rubi01_02_02_01Rule024OneOverSqrtQuarticSubstitution` (easy)

- Open: ℂ; ℝ proved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_02_02_01Rule024OneOverSqrtQuarticSubstitution_holds_complex_integer_exponents`, `rubi01_02_02_01Rule024OneOverSqrtQuarticSubstitution_holds_complex` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a v1 proof is complete.
- Result has 1 residual integral(s).
- Closest proved rule: 1.2.2.1 #24, `OSR.Rubi.rubi01_02_02_01Rule024OneOverSqrtQuarticSubstitution_holds_real_integer_exponents` in `OSR.Rubi.Chapter01.Section01_02_02_01.ProofsRules002To028ByRewriting` (similarity 1.0).
- Finding: independence: The source explicitly requires b, c free of x.

```
pattern:    Int[Multiply[1, Power[Sqrt[Add[Multiply[b., Power[x_, 2]], Multiply[c., Power[x_, 4]]]], -1]], x_symbol]
conditions: {FreeQ[{b, c}, x]}
result:     Multiply[-1, Subst[Int[Multiply[1, Power[Add[1, Multiply[-1, b, Power[x, 2]]], -1]], x], x, Multiply[x, Power[Sqrt[Add[Multiply[b, Power[x, 2]], Multiply[c, Power[x, 4]]]], -1]]]]
```
