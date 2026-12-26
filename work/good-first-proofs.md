# Good first proofs

Easy rules over ℝ in unclaimed units, each with a close proved rule to copy from. Claim the unit (the whole file) first; at most two picks per unit.

## [Chapter05.Section05_03_01.ProofsRules003To004ByRewriting](units/Chapter05.Section05_03_01.ProofsRules003To004ByRewriting.md)

### 5.3.1 #3 `rubi05_03_01Rule003PowerOfLinearInArctanOfXPowerRewriting` (easy)

- Open: ℝ; ℝ unproved, ℂ proved. Task: prove or refute.
- Theorems to add: `rubi05_03_01Rule003PowerOfLinearInArctanOfXPowerRewriting_holds_real_integer_exponents`, `rubi05_03_01Rule003PowerOfLinearInArctanOfXPowerRewriting_holds_real` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: integer exponents only: a proof for integer exponents, with the rule's heads is complete.
- Result has 1 residual integral(s).
- Closest proved rule: 5.3.1 #3, `OSR.Rubi.rubi05_03_01Rule003PowerOfLinearInArctanOfXPowerRewriting_holds_complex` in `OSR.Rubi.Chapter05.Section05_03_01.ProofsRules003To004ByRewriting` (similarity 1.0).
- Finding: branch cut over C: stated where 1 + (-1) i() (c x^n) is not 0 or a negative real number; the rule claims nothing at the other points, and a proof over ℂ also shows that they contain no open region.

```
pattern:    Int[Power[Add[a., Multiply[b., Atan[Multiply[c., Power[x_, n_]]]]], p_], x_symbol]
conditions: {FreeQ[{a, b, c}, x], IGtQ[p, 1], IGtQ[n, 0]}
result:     Int[ExpandIntegrand[Power[Add[a, Multiply[ImaginaryI, b, Log[Add[1, Multiply[-1, ImaginaryI, c, Power[x, n]]]], Power[2, -1]], Multiply[-1, ImaginaryI, b, Log[Add[1, Multiply[ImaginaryI, c, Power[x, n]]]], Power[2, -1]]], p], x], x]
```

## [Chapter05.Section05_03_02.ProofsRules001To012](units/Chapter05.Section05_03_02.ProofsRules001To012.md)

### 5.3.2 #11 `rubi05_03_02Rule011XPowerTimesPowerOfLinearInArctanOfXPowerRewriting` (easy)

- Open: ℝ; ℝ unproved, ℂ proved. Task: prove or refute.
- Theorems to add: `rubi05_03_02Rule011XPowerTimesPowerOfLinearInArctanOfXPowerRewriting_holds_real_integer_exponents`, `rubi05_03_02Rule011XPowerTimesPowerOfLinearInArctanOfXPowerRewriting_holds_real` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: integer exponents only: a proof for integer exponents, with the rule's heads is complete.
- Result has 1 residual integral(s).
- Closest proved rule: 5.3.2 #11, `OSR.Rubi.rubi05_03_02Rule011XPowerTimesPowerOfLinearInArctanOfXPowerRewriting_holds_complex` in `OSR.Rubi.Chapter05.Section05_03_02.ProofsRules001To012` (similarity 1.0).
- Finding: branch cut over C: stated where 1 + (-1) i() (c x^n) is not 0 or a negative real number; the rule claims nothing at the other points, and a proof over ℂ also shows that they contain no open region.

```
pattern:    Int[Multiply[Power[x_, m.], Power[Add[a., Multiply[b., Atan[Multiply[c., Power[x_, n_]]]]], p_]], x_symbol]
conditions: {FreeQ[{a, b, c}, x], IGtQ[p, 1], IGtQ[n, 0], IntegerQ[m]}
result:     Int[ExpandIntegrand[Multiply[Power[x, m], Power[Add[a, Multiply[ImaginaryI, b, Log[Add[1, Multiply[-1, ImaginaryI, c, Power[x, n]]]], Power[2, -1]], Multiply[-1, ImaginaryI, b, Log[Add[1, Multiply[ImaginaryI, c, Power[x, n]]]], Power[2, -1]]], p]], x], x]
```

## [Chapter05.Section05_03_01.ProofsRules003To004ByRewriting](units/Chapter05.Section05_03_01.ProofsRules003To004ByRewriting.md)

### 5.3.1 #4 `rubi05_03_01Rule004PowerOfLinearInArccotOfXPowerRewriting` (easy)

- Open: ℝ; ℝ unproved, ℂ proved. Task: prove or refute.
- Theorems to add: `rubi05_03_01Rule004PowerOfLinearInArccotOfXPowerRewriting_holds_real_integer_exponents`, `rubi05_03_01Rule004PowerOfLinearInArccotOfXPowerRewriting_holds_real` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: integer exponents only: a proof for integer exponents, with the rule's heads is complete.
- Result has 1 residual integral(s).
- Closest proved rule: 5.3.1 #4, `OSR.Rubi.rubi05_03_01Rule004PowerOfLinearInArccotOfXPowerRewriting_holds_complex` in `OSR.Rubi.Chapter05.Section05_03_01.ProofsRules003To004ByRewriting` (similarity 1.0).
- Finding: branch cut over C: stated where 1 + (-1) i() (c x^n)^(-1) is not 0 or a negative real number; the rule claims nothing at the other points, and a proof over ℂ also shows that they contain no open region.

```
pattern:    Int[Power[Add[a., Multiply[b., Acot[Multiply[c., Power[x_, n_]]]]], p_], x_symbol]
conditions: {FreeQ[{a, b, c}, x], IGtQ[p, 1], IGtQ[n, 0]}
result:     Int[ExpandIntegrand[Power[Add[a, Multiply[ImaginaryI, b, Log[Add[1, Multiply[-1, ImaginaryI, Power[x, Multiply[-1, n]], Power[c, -1]]]], Power[2, -1]], Multiply[-1, ImaginaryI, b, Log[Add[1, Multiply[ImaginaryI, Power[x, Multiply[-1, n]], Power[c, -1]]]], Power[2, -1]]], p], x], x]
```

## [Chapter05.Section05_03_02.ProofsRules001To012](units/Chapter05.Section05_03_02.ProofsRules001To012.md)

### 5.3.2 #12 `rubi05_03_02Rule012XPowerTimesPowerOfLinearInArccotOfXPowerRewriting` (easy)

- Open: ℝ; ℝ unproved, ℂ proved. Task: prove or refute.
- Theorems to add: `rubi05_03_02Rule012XPowerTimesPowerOfLinearInArccotOfXPowerRewriting_holds_real_integer_exponents`, `rubi05_03_02Rule012XPowerTimesPowerOfLinearInArccotOfXPowerRewriting_holds_real` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: integer exponents only: a proof for integer exponents, with the rule's heads is complete.
- Result has 1 residual integral(s).
- Closest proved rule: 5.3.2 #12, `OSR.Rubi.rubi05_03_02Rule012XPowerTimesPowerOfLinearInArccotOfXPowerRewriting_holds_complex` in `OSR.Rubi.Chapter05.Section05_03_02.ProofsRules001To012` (similarity 1.0).
- Finding: branch cut over C: stated where 1 + (-1) i() (c x^n)^(-1) is not 0 or a negative real number; the rule claims nothing at the other points, and a proof over ℂ also shows that they contain no open region.

```
pattern:    Int[Multiply[Power[x_, m.], Power[Add[a., Multiply[b., Acot[Multiply[c., Power[x_, n_]]]]], p_]], x_symbol]
conditions: {FreeQ[{a, b, c}, x], IGtQ[p, 1], IGtQ[n, 0], IntegerQ[m]}
result:     Int[ExpandIntegrand[Multiply[Power[x, m], Power[Add[a, Multiply[ImaginaryI, b, Log[Add[1, Multiply[-1, ImaginaryI, Power[x, Multiply[-1, n]], Power[c, -1]]]], Power[2, -1]], Multiply[-1, ImaginaryI, b, Log[Add[1, Multiply[ImaginaryI, Power[x, Multiply[-1, n]], Power[c, -1]]]], Power[2, -1]]], p]], x], x]
```
