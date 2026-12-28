module
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_04.ProofsRules027To028OfXPowerAndBinomialByReduction
public import OSR.Rubi.Chapter01.Section01_02_03_04.StatedRules027To038OfXPowerTimesBinomialTimesPower
public import OSR.Toolkit.ReductionFormula
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LinearCombination

@[expose] public section

/-! # Weighted power reductions with unrestricted outer orders -/

noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The recurrence without the original restrictions on the outer orders. -/
def rubi01_02_03_04Rule027XPowerTimesBinomialTimesTrinomialPowerReductionWithWrittenDivisors : CalculusRule :=
  { rubi01_02_03_04Rule027XPowerTimesBinomialTimesTrinomialPowerReduction with
    id := "integration.rubi01_02_03_04Rule027XPowerTimesBinomialTimesTrinomialPowerReductionWithWrittenDivisors"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:29"
    conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .int (.var "n"),
    .ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)))) (.int 1)) (.int 0),
    .ne (.app2 .add (.var "m") (.int 1)) (.int 0)] }

private theorem rubi01_02_03_04Rule027XPowerTimesBinomialTimesTrinomialPowerReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_04Rule027XPowerTimesBinomialTimesTrinomialPowerReductionWithWrittenDivisors.conditions rubi01_02_03_04Rule027XPowerTimesBinomialTimesTrinomialPowerReductionWithWrittenDivisors.body rubi01_02_03_04Rule027XPowerTimesBinomialTimesTrinomialPowerReductionWithWrittenDivisors.result rubi01_02_03_04Rule027XPowerTimesBinomialTimesTrinomialPowerReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_03_04Rule027XPowerTimesBinomialTimesTrinomialPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_03_04Rule027XPowerTimesBinomialTimesTrinomialPowerReductionWithWrittenDivisors, rubi01_02_03_04Rule027XPowerTimesBinomialTimesTrinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm, rubi01_02_03_04Rule027XPowerTimesBinomialTimesTrinomialPowerReduction] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "n" = n, env "a" = a,
      env "b" = b, env "c" = c, env "n2" = n2, env "p" = p at *
  obtain ⟨rfl, ⟨k1, rfl⟩, H2, hm⟩ := hc
  obtain ⟨⟨H9, H10⟩, ⟨H11, H12⟩, H13⟩ := hF
  have H3 := left_ne_zero_of_mul (L.pow.ne_zero _ _ H9)
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H11)
      (by ring) (rfl)
  have hz1 : x ^ (2 * k1) = (x ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H10) 2 0
      (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp2 := L.pow_eq_of_zpow_eq (v := x) (e := 2 * (k1 : 𝕜)) (r := (x ^ k1) ^ 2) (2
      * k1) (L.pow.ne_zero _ _ H12)
      (by push_cast; ring) (hz1)
  have hp3 := L.shift (v := f * x) (e := m + 1) (r := P.pow (f * x) m * (f * x)) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := f) (e := (k1 : 𝕜)) (r := f ^ k1) k1 (H3)
      (by ring) (rfl)
  have hp5 := L.shift (v := f * x) (e := m + 1 + -1) (r := P.pow (f * x) m) 1 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz2 : x ^ (k1 - 1) = x ^ k1
      * x⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H10) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜) + -1) (r := x ^ k1
      * x⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H10))
      (by push_cast; ring) (hz2)
  have hz3 : x ^ (2 * k1 - 1) = (x ^ k1) ^ 2
      * x⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H10) 2 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp7 := L.pow_eq_of_zpow_eq (v := x) (e := 2 * (k1 : 𝕜) + -1) (r := (x ^ k1) ^ 2 * x⁻¹) (2
      * k1 - 1) ((L.pow.ne_zero _ _ H10))
      (by push_cast; ring) (hz3)
  have hb1 : (f * x) ^ k1 = f ^ k1 * x ^ k1 := by
    rw [show f * x = f * x by ring, mul_zpow]
  have hp8 := L.shift (v := f * x) (e := m + (k1 : 𝕜)) (r := P.pow (f * x) m * (f ^ k1
      * x ^ k1)) 1 k1 H9 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2] at H13 ⊢
  generalize hQ : a + b * x ^ k1 + c * (x ^ k1) ^ 2 = Q at H13 ⊢
  have hQ0 := L.pow.ne_zero _ _ H13
  have hp10 := L.shift (v := Q) (e := p + -1) (r := P.pow Q p * Q⁻¹) 1 (-1) H13 rfl
    (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp11 := L.shift (v := Q) (e := p + -1 * 1) (r := P.pow Q p * Q⁻¹) 1 (-1) H13 rfl
    (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp10.2, hp11.2]
  have hn2 : m + 1 ≠ 0 := hm
  have hn3 : m + 2 * (k1 : 𝕜) * p + (k1 : 𝕜) + 1 ≠ 0 := fun h => H2 (by linear_combination h)
  have hn4 : f * (m + 1) * (m + (k1 : 𝕜) * (2 * p + 1) + 1) ≠ 0 := by
    rw [show f * (m + 1) * (m + (k1 : 𝕜) * (2 * p + 1) + 1) = f * (m + 1) * (m + 2
        * (k1 : 𝕜) * p + (k1 : 𝕜) + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H3) (hn2)) (hn3)
  have hn5 : f ^ k1 * (m + 1) * (m + (k1 : 𝕜) * (2 * p + 1) + 1) ≠ 0 := by
    rw [show f ^ k1 * (m + 1) * (m + (k1 : 𝕜) * (2 * p + 1) + 1) = f ^ k1 * (m + 1)
        * (m + 2 * (k1 : 𝕜) * p + (k1 : 𝕜) + 1) by ring]
    exact mul_ne_zero (mul_ne_zero ((zpow_ne_zero k1 H3)) (hn2)) (hn3)
  refine ⟨⟨⟨hp8.1, ⟨hp1.1, hp2.1⟩, hp11.1⟩, hp1.1⟩, ⟨⟨⟨⟨hp3.1, ⟨hp1.1, hp2.1⟩, H13⟩, hp1.1⟩,
      hn4⟩, hp4.1, hn5⟩, ?_⟩
  have hx1 : f ^ k1 ≠ 0 := (zpow_ne_zero k1 H3)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H10)
  have hn7 : m + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize P.pow (f * x) m = X1 at *
  generalize x ^ k1 = X2 at *
  generalize f ^ k1 = X3 at *
  generalize P.pow Q p = X4 at *
  generalize eD2 : m + 1 = D2 at *
  generalize eD3 : m + (k1 : 𝕜) * (2 * p + 1) + 1 = D3 at *
  field_simp
  subst eD2 eD3 Q
  ring

theorem rubi01_02_03_04Rule027XPowerTimesBinomialTimesTrinomialPowerReductionWithWrittenDivisors_holds_real :
    rubi01_02_03_04Rule027XPowerTimesBinomialTimesTrinomialPowerReductionWithWrittenDivisors.HoldsForAllExponents .real := rubi01_02_03_04Rule027XPowerTimesBinomialTimesTrinomialPowerReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.real

theorem rubi01_02_03_04Rule027XPowerTimesBinomialTimesTrinomialPowerReductionWithWrittenDivisors_holds_complex :
    rubi01_02_03_04Rule027XPowerTimesBinomialTimesTrinomialPowerReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_03_04Rule027XPowerTimesBinomialTimesTrinomialPowerReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex

/-- The recurrence applies with m = n = p = 0. -/
example :
    let env : String → ℝ := fun key => if key = "n" ∨ key = "n2" ∨ key = "m" ∨ key = "p" then 0 else 1
    AllConditionsHold .real .real env rubi01_02_03_04Rule027XPowerTimesBinomialTimesTrinomialPowerReductionWithWrittenDivisors.conditions ∧
      TermIsDefined .real .real env rubi01_02_03_04Rule027XPowerTimesBinomialTimesTrinomialPowerReductionWithWrittenDivisors.body ∧
      ¬ AllConditionsHold .real .real env rubi01_02_03_04Rule027XPowerTimesBinomialTimesTrinomialPowerReduction.conditions := by
  norm_num [rubi01_02_03_04Rule027XPowerTimesBinomialTimesTrinomialPowerReductionWithWrittenDivisors, rubi01_02_03_04Rule027XPowerTimesBinomialTimesTrinomialPowerReduction, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue,
    FieldInterpretation.real, PowerExtension.real, Real.rpow_natCast, String.reduceEq]
  all_goals exact ⟨0, by norm_num⟩

/-- The recurrence without the original restrictions on the outer orders. -/
def rubi01_02_03_04Rule028XPowerTimesBinomialTimesBinomialPowerReductionWithWrittenDivisors : CalculusRule :=
  { rubi01_02_03_04Rule028XPowerTimesBinomialTimesBinomialPowerReduction with
    id := "integration.rubi01_02_03_04Rule028XPowerTimesBinomialTimesBinomialPowerReductionWithWrittenDivisors"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:30"
    conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .int (.var "n"),
    .ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)))) (.int 1)) (.int 0),
    .ne (.app2 .add (.var "m") (.int 1)) (.int 0)] }

private theorem rubi01_02_03_04Rule028XPowerTimesBinomialTimesBinomialPowerReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_04Rule028XPowerTimesBinomialTimesBinomialPowerReductionWithWrittenDivisors.conditions rubi01_02_03_04Rule028XPowerTimesBinomialTimesBinomialPowerReductionWithWrittenDivisors.body rubi01_02_03_04Rule028XPowerTimesBinomialTimesBinomialPowerReductionWithWrittenDivisors.result rubi01_02_03_04Rule028XPowerTimesBinomialTimesBinomialPowerReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_03_04Rule028XPowerTimesBinomialTimesBinomialPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_03_04Rule028XPowerTimesBinomialTimesBinomialPowerReductionWithWrittenDivisors, rubi01_02_03_04Rule028XPowerTimesBinomialTimesBinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsDifferentiableTerm, rubi01_02_03_04Rule028XPowerTimesBinomialTimesBinomialPowerReduction] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "n" = n, env "a" = a,
      env "c" = c, env "n2" = n2, env "p" = p at *
  obtain ⟨rfl, ⟨k1, rfl⟩, H1, hm⟩ := hc
  obtain ⟨⟨H7, H8⟩, H9, H10⟩ := hF
  have H2 := left_ne_zero_of_mul (L.pow.ne_zero _ _ H7)
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H8)
      (by ring) (rfl)
  have hz1 : x ^ (2 * k1) = (x ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H8) 2 0
      (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp2 := L.pow_eq_of_zpow_eq (v := x) (e := 2 * (k1 : 𝕜)) (r := (x ^ k1) ^ 2) (2
      * k1) (L.pow.ne_zero _ _ H9)
      (by push_cast; ring) (hz1)
  have hp3 := L.shift (v := f * x) (e := m + 1) (r := P.pow (f * x) m * (f * x)) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := f) (e := (k1 : 𝕜)) (r := f ^ k1) k1 (H2)
      (by ring) (rfl)
  have hp5 := L.shift (v := f * x) (e := m + 1 + -1) (r := P.pow (f * x) m) 1 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz2 : x ^ (2 * k1 - 1) = (x ^ k1) ^ 2
      * x⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H8) 2 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.pow_eq_of_zpow_eq (v := x) (e := 2 * (k1 : 𝕜) + -1) (r := (x ^ k1) ^ 2 * x⁻¹) (2
      * k1 - 1) ((L.pow.ne_zero _ _ H8))
      (by push_cast; ring) (hz2)
  have hz3 : x ^ (k1 - 1) = x ^ k1
      * x⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H8) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp7 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜) + -1) (r := x ^ k1
      * x⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H8))
      (by push_cast; ring) (hz3)
  have hb1 : (f * x) ^ k1 = f ^ k1 * x ^ k1 := by
    rw [show f * x = f * x by ring, mul_zpow]
  have hp8 := L.shift (v := f * x) (e := m + (k1 : 𝕜)) (r := P.pow (f * x) m * (f ^ k1
      * x ^ k1)) 1 k1 H7 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2] at H10 ⊢
  generalize hQ : a + c * (x ^ k1) ^ 2 = Q at H10 ⊢
  have hQ0 := L.pow.ne_zero _ _ H10
  have hp10 := L.shift (v := Q) (e := p + -1) (r := P.pow Q p * Q⁻¹) 1 (-1) H10 rfl
    (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp11 := L.shift (v := Q) (e := p + -1 * 1) (r := P.pow Q p * Q⁻¹) 1 (-1) H10 rfl
    (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp10.2, hp11.2]
  have hn2 : m + 1 ≠ 0 := hm
  have hn3 : m + 2 * (k1 : 𝕜) * p + (k1 : 𝕜) + 1 ≠ 0 := fun h => H1 (by linear_combination h)
  have hn4 : f * (m + 1) * (m + (k1 : 𝕜) * (2 * p + 1) + 1) ≠ 0 := by
    rw [show f * (m + 1) * (m + (k1 : 𝕜) * (2 * p + 1) + 1) = f * (m + 1) * (m + 2
        * (k1 : 𝕜) * p + (k1 : 𝕜) + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H2) (hn2)) (hn3)
  have hn5 : f ^ k1 * (m + 1) * (m + (k1 : 𝕜) * (2 * p + 1) + 1) ≠ 0 := by
    rw [show f ^ k1 * (m + 1) * (m + (k1 : 𝕜) * (2 * p + 1) + 1) = f ^ k1 * (m + 1)
        * (m + 2 * (k1 : 𝕜) * p + (k1 : 𝕜) + 1) by ring]
    exact mul_ne_zero (mul_ne_zero ((zpow_ne_zero k1 H2)) (hn2)) (hn3)
  refine ⟨⟨⟨hp8.1, hp2.1, hp11.1⟩, hp1.1⟩, ⟨⟨⟨⟨hp3.1, hp2.1, H10⟩, hp1.1⟩, hn4⟩, hp4.1, hn5⟩, ?_⟩
  have hx1 : f ^ k1 ≠ 0 := (zpow_ne_zero k1 H2)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H8)
  have hn7 : m + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize P.pow (f * x) m = X1 at *
  generalize x ^ k1 = X2 at *
  generalize f ^ k1 = X3 at *
  generalize P.pow Q p = X4 at *
  generalize eD2 : m + 1 = D2 at *
  generalize eD3 : m + (k1 : 𝕜) * (2 * p + 1) + 1 = D3 at *
  field_simp
  subst eD2 eD3 Q
  ring

theorem rubi01_02_03_04Rule028XPowerTimesBinomialTimesBinomialPowerReductionWithWrittenDivisors_holds_real :
    rubi01_02_03_04Rule028XPowerTimesBinomialTimesBinomialPowerReductionWithWrittenDivisors.HoldsForAllExponents .real := rubi01_02_03_04Rule028XPowerTimesBinomialTimesBinomialPowerReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.real

theorem rubi01_02_03_04Rule028XPowerTimesBinomialTimesBinomialPowerReductionWithWrittenDivisors_holds_complex :
    rubi01_02_03_04Rule028XPowerTimesBinomialTimesBinomialPowerReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_03_04Rule028XPowerTimesBinomialTimesBinomialPowerReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex

/-- The recurrence applies with m = n = p = 0. -/
example :
    let env : String → ℝ := fun key => if key = "n" ∨ key = "n2" ∨ key = "m" ∨ key = "p" then 0 else 1
    AllConditionsHold .real .real env rubi01_02_03_04Rule028XPowerTimesBinomialTimesBinomialPowerReductionWithWrittenDivisors.conditions ∧
      TermIsDefined .real .real env rubi01_02_03_04Rule028XPowerTimesBinomialTimesBinomialPowerReductionWithWrittenDivisors.body ∧
      ¬ AllConditionsHold .real .real env rubi01_02_03_04Rule028XPowerTimesBinomialTimesBinomialPowerReduction.conditions := by
  norm_num [rubi01_02_03_04Rule028XPowerTimesBinomialTimesBinomialPowerReductionWithWrittenDivisors, rubi01_02_03_04Rule028XPowerTimesBinomialTimesBinomialPowerReduction, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue,
    FieldInterpretation.real, PowerExtension.real, Real.rpow_natCast, String.reduceEq]
  all_goals exact ⟨0, by norm_num⟩

end OSR.Rubi
