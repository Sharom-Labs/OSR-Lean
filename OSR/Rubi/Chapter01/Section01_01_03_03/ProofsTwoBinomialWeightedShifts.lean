module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_03.StatedRules004To067
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Weighted shifts of two binomial powers -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The order and integrality tests select recurrences but do not enter differentiation. -/
def rubi01_01_03_03Rule047TwoBinomialPowersReductionDenominatorConditions : CalculusRule := { rubi01_01_03_03Rule047TwoBinomialPowersReduction with
  id := "integration.rubi01_01_03_03Rule047TwoBinomialPowersReductionDenominatorConditions"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q:34"
  conditions := [.ne (.var "a") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.app2 .add (.var "p") (.int 1)) (.int 0)] }

theorem rubi01_01_03_03Rule047TwoBinomialPowersReductionDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_03Rule047TwoBinomialPowersReductionDenominatorConditions.conditions rubi01_01_03_03Rule047TwoBinomialPowersReductionDenominatorConditions.body rubi01_01_03_03Rule047TwoBinomialPowersReductionDenominatorConditions.result rubi01_01_03_03Rule047TwoBinomialPowersReductionDenominatorConditions.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_03_03Rule047TwoBinomialPowersReductionDenominatorConditions) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_03Rule047TwoBinomialPowersReductionDenominatorConditions, rubi01_01_03_03Rule047TwoBinomialPowersReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "p" = p, env "c" = c, env "d" = d,
      env "q" = q at *
  obtain ⟨H2, H4, hn1⟩ := hc
  obtain ⟨⟨H8, H9⟩, H10, H11⟩ := hF
  have hp1 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2]
  have hp2 := L.shift (v := a + b * P.pow x n) (e := p + 1) (r := P.pow (a + b * P.pow x n) p
      * (a + b * P.pow x n)) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := a + b * P.pow x n) (e := p + 1 + -1) (r := P.pow (a + b
      * P.pow x n) p) 1 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := c + d * P.pow x n) (e := q + -1) (r := P.pow (c + d * P.pow x n) q
      * (c + d * P.pow x n)⁻¹) 1 (-1) H11 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift (v := c + d * P.pow x n) (e := q + -1 * 1) (r := P.pow (c + d
      * P.pow x n) q * (c + d * P.pow x n)⁻¹) 1 (-1) H11 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp2.2, hp3.2, hp4.2, hp5.2]
  have hn2 : a * n * (p + 1) ≠ 0 := by
    rw [show a * n * (p + 1) = a * n * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H2) (H4)) (hn1)
  refine ⟨⟨⟨⟨H8, hp2.1⟩, H8, hp5.1⟩, H8⟩, ⟨⟨⟨⟨H8, hp2.1⟩, H8, H11⟩, hn2⟩, hn2⟩, ?_⟩
  have hx1 : x ≠ 0 := (L.pow.ne_zero _ _ H8)
  have hx2 : c + d * P.pow x n ≠ 0 := (L.pow.ne_zero _ _ H11)
  have hn3 : p + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow x n = X1 at *
  generalize P.pow (a + b * X1) p = X2 at *
  generalize P.pow (c + d * X1) q = X3 at *
  generalize eD1 : c + d * X1 = D1 at *
  generalize eD2 : p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_01_03_03Rule047TwoBinomialPowersReductionDenominatorConditions_holds_real : rubi01_01_03_03Rule047TwoBinomialPowersReductionDenominatorConditions.HoldsForAllExponents .real :=
  rubi01_01_03_03Rule047TwoBinomialPowersReductionDenominatorConditions_holds_of_laws InterpretationLaws.real

theorem rubi01_01_03_03Rule047TwoBinomialPowersReductionDenominatorConditions_holds_complex : rubi01_01_03_03Rule047TwoBinomialPowersReductionDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_03_03Rule047TwoBinomialPowersReductionDenominatorConditions_holds_of_laws InterpretationLaws.complex


/-- The order and integrality tests select recurrences but do not enter differentiation. -/
def rubi01_01_03_03Rule048TwoBinomialPowersReductionDenominatorConditions : CalculusRule := { rubi01_01_03_03Rule048TwoBinomialPowersReduction with
  id := "integration.rubi01_01_03_03Rule048TwoBinomialPowersReductionDenominatorConditions"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q:35"
  conditions := [.ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.app2 .add (.var "p") (.int 1)) (.int 0)] }

theorem rubi01_01_03_03Rule048TwoBinomialPowersReductionDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_03Rule048TwoBinomialPowersReductionDenominatorConditions.conditions rubi01_01_03_03Rule048TwoBinomialPowersReductionDenominatorConditions.body rubi01_01_03_03Rule048TwoBinomialPowersReductionDenominatorConditions.result rubi01_01_03_03Rule048TwoBinomialPowersReductionDenominatorConditions.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_03_03Rule048TwoBinomialPowersReductionDenominatorConditions) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_03Rule048TwoBinomialPowersReductionDenominatorConditions, rubi01_01_03_03Rule048TwoBinomialPowersReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "p" = p, env "c" = c, env "d" = d,
      env "q" = q at *
  obtain ⟨H2, H3, H4, hn1⟩ := hc
  obtain ⟨⟨H7, H8⟩, H9, H10⟩ := hF
  have hp1 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2]
  have hp2 := L.shift (v := a + b * P.pow x n) (e := p + 1) (r := P.pow (a + b * P.pow x n) p
      * (a + b * P.pow x n)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := c + d * P.pow x n) (e := q + -1 * 1) (r := P.pow (c + d
      * P.pow x n) q * (c + d * P.pow x n)⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := a + b * P.pow x n) (e := p + 1 + -1) (r := P.pow (a + b
      * P.pow x n) p) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.shift (v := c + d * P.pow x n) (e := q + -1 * 1 + -1) (r := P.pow (c + d
      * P.pow x n) q * ((c + d * P.pow x n) ^ 2)⁻¹) 1 (-2) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.shift (v := c + d * P.pow x n) (e := q + -1 * 2) (r := P.pow (c + d
      * P.pow x n) q * ((c + d * P.pow x n) ^ 2)⁻¹) 1 (-2) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp2.2, hp3.2, hp4.2, hp5.2, hp6.2]
  have hn2 : a * b * n * (p + 1) ≠ 0 := by
    rw [show a * b * n * (p + 1) = a * b * n * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H2) (H3)) (H4)) (hn1)
  refine ⟨⟨⟨⟨H7, hp2.1⟩, H7, hp6.1⟩, H7⟩, ⟨⟨⟨⟨H7, hp2.1⟩, H7, hp3.1⟩, hn2⟩, hn2⟩, ?_⟩
  have hx1 : x ≠ 0 := (L.pow.ne_zero _ _ H7)
  have hx2 : c + d * P.pow x n ≠ 0 := (L.pow.ne_zero _ _ H10)
  have hn3 : p + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow x n = X1 at *
  generalize P.pow (a + b * X1) p = X2 at *
  generalize P.pow (c + d * X1) q = X3 at *
  generalize eD1 : c + d * X1 = D1 at *
  generalize eD2 : p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_01_03_03Rule048TwoBinomialPowersReductionDenominatorConditions_holds_real : rubi01_01_03_03Rule048TwoBinomialPowersReductionDenominatorConditions.HoldsForAllExponents .real :=
  rubi01_01_03_03Rule048TwoBinomialPowersReductionDenominatorConditions_holds_of_laws InterpretationLaws.real

theorem rubi01_01_03_03Rule048TwoBinomialPowersReductionDenominatorConditions_holds_complex : rubi01_01_03_03Rule048TwoBinomialPowersReductionDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_03_03Rule048TwoBinomialPowersReductionDenominatorConditions_holds_of_laws InterpretationLaws.complex


/-- The order and integrality tests select recurrences but do not enter differentiation. -/
def rubi01_01_03_03Rule049TwoBinomialPowersReductionDenominatorConditions : CalculusRule := { rubi01_01_03_03Rule049TwoBinomialPowersReduction with
  id := "integration.rubi01_01_03_03Rule049TwoBinomialPowersReductionDenominatorConditions"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q:36"
  conditions := [.ne (.var "a") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.app2 .add (.var "p") (.int 1)) (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)] }

theorem rubi01_01_03_03Rule049TwoBinomialPowersReductionDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_03Rule049TwoBinomialPowersReductionDenominatorConditions.conditions rubi01_01_03_03Rule049TwoBinomialPowersReductionDenominatorConditions.body rubi01_01_03_03Rule049TwoBinomialPowersReductionDenominatorConditions.result rubi01_01_03_03Rule049TwoBinomialPowersReductionDenominatorConditions.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_03_03Rule049TwoBinomialPowersReductionDenominatorConditions) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_03Rule049TwoBinomialPowersReductionDenominatorConditions, rubi01_01_03_03Rule049TwoBinomialPowersReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "p" = p, env "c" = c, env "d" = d,
      env "q" = q at *
  obtain ⟨H2, H4, hn2, H1⟩ := hc
  obtain ⟨⟨H8, H9⟩, H10, H11⟩ := hF
  have hp1 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2]
  have hp2 := L.shift (v := a + b * P.pow x n) (e := p + 1) (r := P.pow (a + b * P.pow x n) p
      * (a + b * P.pow x n)) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := c + d * P.pow x n) (e := q + 1) (r := P.pow (c + d * P.pow x n) q
      * (c + d * P.pow x n)) 1 1 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp4 := L.shift (v := a + b * P.pow x n) (e := p + 1 + -1) (r := P.pow (a + b
      * P.pow x n) p) 1 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.shift (v := c + d * P.pow x n) (e := q + 1 + -1) (r := P.pow (c + d
      * P.pow x n) q) 1 0 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp2.2, hp3.2, hp4.2, hp5.2]
  have hn1 : a * d - b * c ≠ 0 := fun h => H1 (by linear_combination -1 * h)
  have hn3 : a * n * (p + 1) * (b * c + -1 * a * d) ≠ 0 := by
    rw [show a * n * (p + 1) * (b * c + -1 * a * d) = (-1) * (a * d - b * c) * a * n
        * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (H2)) (H4)) (hn2)
  refine ⟨⟨⟨⟨H8, hp2.1⟩, H8, H11⟩, H8⟩, ⟨⟨⟨⟨H8, hp2.1⟩, H8, hp3.1⟩, hn3⟩, hn3⟩, ?_⟩
  have hx1 : x ≠ 0 := (L.pow.ne_zero _ _ H8)
  have hn4 : p + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize P.pow x n = X1 at *
  generalize P.pow (a + b * X1) p = X2 at *
  generalize P.pow (c + d * X1) q = X3 at *
  generalize eD1 : p + 1 = D1 at *
  generalize eD2 : b * c + -1 * a * d = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_01_03_03Rule049TwoBinomialPowersReductionDenominatorConditions_holds_real : rubi01_01_03_03Rule049TwoBinomialPowersReductionDenominatorConditions.HoldsForAllExponents .real :=
  rubi01_01_03_03Rule049TwoBinomialPowersReductionDenominatorConditions_holds_of_laws InterpretationLaws.real

theorem rubi01_01_03_03Rule049TwoBinomialPowersReductionDenominatorConditions_holds_complex : rubi01_01_03_03Rule049TwoBinomialPowersReductionDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_03_03Rule049TwoBinomialPowersReductionDenominatorConditions_holds_of_laws InterpretationLaws.complex

end OSR.Rubi
