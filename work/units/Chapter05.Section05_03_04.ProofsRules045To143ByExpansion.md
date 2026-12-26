# Chapter05.Section05_03_04.ProofsRules045To143ByExpansion: 5.3.4 u (a+b arctan(c x))^p

File: `OSR/Rubi/Chapter05/Section05_03_04/ProofsRules045To143ByExpansion.lean`. Claimed by: nobody (open).
Worked example: [CONTRIBUTING.md](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn).

2 open rules, easiest first.
### 5.3.4 #142 `rubi05_03_04Rule142LogOfXPowerTimesArctanOfXPowerOverXExpansion` (medium)

- Open: ℝ; ℝ unproved, ℂ proved. Task: prove or refute.
- Theorems to add: `rubi05_03_04Rule142LogOfXPowerTimesArctanOfXPowerOverXExpansion_holds_real_integer_exponents`, `rubi05_03_04Rule142LogOfXPowerTimesArctanOfXPowerOverXExpansion_holds_real` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (m, n): fully proved only with a proof for all exponents and the rule's heads.
- Result has 2 residual integral(s).
- Closest proved rule: 5.3.4 #142, `OSR.Rubi.rubi05_03_04Rule142LogOfXPowerTimesArctanOfXPowerOverXExpansion_holds_complex` in `OSR.Rubi.Chapter05.Section05_03_04.ProofsRules045To143ByExpansion` (similarity 1.0).
- Finding: branch cut over C: stated where 1 + (-1) i() (c x^n) is not 0 or a negative real number; the rule claims nothing at the other points, and a proof over ℂ also shows that they contain no open region.

```
pattern:    Int[Multiply[Log[Multiply[d., Power[x_, m.]]], Atan[Multiply[c., Power[x_, n.]]], Power[x_, -1]], x_symbol]
conditions: {FreeQ[{c, d, m, n}, x]}
result:     Add[Star[Multiply[ImaginaryI, Power[2, -1]], Int[Multiply[Log[Multiply[d, Power[x, m]]], Log[Add[1, Multiply[-1, ImaginaryI, c, Power[x, n]]]], Power[x, -1]], x]], Multiply[-1, Star[Multiply[ImaginaryI, Power[2, -1]], Int[Multiply[Log[Multiply[d, Power[x, m]]], Log[Add[1, Multiply[ImaginaryI, c, Power[x, n]]]], Power[x, -1]], x]]]]
```

### 5.3.4 #143 `rubi05_03_04Rule143LogOfXPowerTimesArccotOfXPowerOverXExpansion` (medium)

- Open: ℝ; ℝ unproved, ℂ proved. Task: prove or refute.
- Theorems to add: `rubi05_03_04Rule143LogOfXPowerTimesArccotOfXPowerOverXExpansion_holds_real_integer_exponents`, `rubi05_03_04Rule143LogOfXPowerTimesArccotOfXPowerOverXExpansion_holds_real` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (m, n): fully proved only with a proof for all exponents and the rule's heads.
- Result has 2 residual integral(s).
- Closest proved rule: 5.3.4 #143, `OSR.Rubi.rubi05_03_04Rule143LogOfXPowerTimesArccotOfXPowerOverXExpansion_holds_complex` in `OSR.Rubi.Chapter05.Section05_03_04.ProofsRules045To143ByExpansion` (similarity 1.0).
- Finding: branch cut over C: stated where 1 + (-1) i() (c x^n)^(-1) is not 0 or a negative real number; the rule claims nothing at the other points, and a proof over ℂ also shows that they contain no open region.

```
pattern:    Int[Multiply[Log[Multiply[d., Power[x_, m.]]], Acot[Multiply[c., Power[x_, n.]]], Power[x_, -1]], x_symbol]
conditions: {FreeQ[{c, d, m, n}, x]}
result:     Add[Star[Multiply[ImaginaryI, Power[2, -1]], Int[Multiply[Log[Multiply[d, Power[x, m]]], Log[Add[1, Multiply[-1, ImaginaryI, Power[Multiply[c, Power[x, n]], -1]]]], Power[x, -1]], x]], Multiply[-1, Star[Multiply[ImaginaryI, Power[2, -1]], Int[Multiply[Log[Multiply[d, Power[x, m]]], Log[Add[1, Multiply[ImaginaryI, Power[Multiply[c, Power[x, n]], -1]]]], Power[x, -1]], x]]]]
```
