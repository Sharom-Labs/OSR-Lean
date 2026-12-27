module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_07.StatedRules017To037WithPowersOfLinearAndQuadraticBinomial
public import OSR.Rubi.Chapter01.Section01_01_02_07.StatedRules038To067WithPowersOfLinear
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Shift powers at balanced total order -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- Shift the powers without the order tests used to select this recurrence. -/
def rubi01_01_02_07Rule037LinearPowerTimesQuadraticBinomialPowerReductionWithShiftConditions : CalculusRule :=
  { rubi01_01_02_07Rule037LinearPowerTimesQuadraticBinomialPowerReduction with
    id := "integration.rubi01_01_02_07Rule037LinearPowerTimesQuadraticBinomialPowerReductionWithShiftConditions"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p.m:37"
    conditions := [.eq (.app2 .add (.app2 .add (.var "n") (.app2 .mul (.int 2) (.var "p"))) (.int 2)) (.int 0),
      .ne (.var "a") (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.app2 .add (.var "p") (.int 1)) (.int 0)] }

theorem rubi01_01_02_07Rule037LinearPowerTimesQuadraticBinomialPowerReductionWithShiftConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_07Rule037LinearPowerTimesQuadraticBinomialPowerReductionWithShiftConditions.conditions rubi01_01_02_07Rule037LinearPowerTimesQuadraticBinomialPowerReductionWithShiftConditions.body rubi01_01_02_07Rule037LinearPowerTimesQuadraticBinomialPowerReductionWithShiftConditions.result rubi01_01_02_07Rule037LinearPowerTimesQuadraticBinomialPowerReductionWithShiftConditions.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_07Rule037LinearPowerTimesQuadraticBinomialPowerReductionWithShiftConditions) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_07Rule037LinearPowerTimesQuadraticBinomialPowerReductionWithShiftConditions, rubi01_01_02_07Rule037LinearPowerTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "n" = n, env "a" = a, env "b" = b, env "p" = p at *
  obtain ⟨hq1, H4, H5, hn1⟩ := hc
  obtain rfl : n = (-1) * 2 * (p + 1) := by linear_combination hq1
  obtain ⟨H6, H7⟩ := hF
  have hp1 := L.shift (v := c + d * x) (e := ((-1) * 2 * (p + 1)) + -1 * 1) (r := P.pow (c + d
      * x) ((-1) * 2 * (p + 1)) * (c + d * x)⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * x ^ 2) (e := p + 1) (r := P.pow (a + b * x ^ 2) p * (a + b
      * x ^ 2)) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := c + d * x) (e := ((-1) * 2 * (p + 1)) + -1
      * 1 + -1) (r := P.pow (c + d * x) ((-1) * 2 * (p + 1)) * ((c + d * x) ^ 2)⁻¹) 1 (-2) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := a + b * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + b
      * x ^ 2) p) 1 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.shift (v := c + d * x) (e := ((-1) * 2 * (p + 1)) + -1 * 2) (r := P.pow (c + d
      * x) ((-1) * 2 * (p + 1)) * ((c + d * x) ^ 2)⁻¹) 1 (-2) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2]
  have hn2 : 2 * a * b * (p + 1) ≠ 0 := by
    rw [show 2 * a * b * (p + 1) = 2 * a * b * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (H5)) (hn1)
  refine ⟨⟨hp5.1, hp2.1⟩, ⟨⟨⟨hp1.1, hp2.1⟩, hn2⟩, hn2⟩, ?_⟩
  have hx1 : c + d * x ≠ 0 := (L.pow.ne_zero _ _ H6)
  have hn3 : p + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (a + b * x ^ 2) p = X1 at *
  generalize P.pow (c + d * x) ((-1) * 2 * (p + 1)) = X2 at *
  generalize eD1 : c + d * x = D1 at *
  generalize eD2 : p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_01_02_07Rule037LinearPowerTimesQuadraticBinomialPowerReductionWithShiftConditions_holds_real :
    rubi01_01_02_07Rule037LinearPowerTimesQuadraticBinomialPowerReductionWithShiftConditions.HoldsForAllExponents .real :=
  rubi01_01_02_07Rule037LinearPowerTimesQuadraticBinomialPowerReductionWithShiftConditions_holds_of_laws InterpretationLaws.real

example :
    let env : String → ℝ := fun k =>
      if k = "n" then 2/3 else if k = "p" then -4/3 else if k = "x" then 2 else 1
    AllConditionsHold .real .real env rubi01_01_02_07Rule037LinearPowerTimesQuadraticBinomialPowerReductionWithShiftConditions.conditions ∧
    TermIsDefined .real .real env rubi01_01_02_07Rule037LinearPowerTimesQuadraticBinomialPowerReductionWithShiftConditions.body := by
  norm_num [rubi01_01_02_07Rule037LinearPowerTimesQuadraticBinomialPowerReductionWithShiftConditions, rubi01_01_02_07Rule037LinearPowerTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue,
    Expr.closed, FieldInterpretation.real, PowerExtension.real, Complex.mem_slitPlane_iff]

theorem rubi01_01_02_07Rule037LinearPowerTimesQuadraticBinomialPowerReductionWithShiftConditions_holds_complex :
    rubi01_01_02_07Rule037LinearPowerTimesQuadraticBinomialPowerReductionWithShiftConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_02_07Rule037LinearPowerTimesQuadraticBinomialPowerReductionWithShiftConditions_holds_of_laws InterpretationLaws.complex

example :
    let env : String → ℂ := fun k =>
      if k = "n" then 2/3 else if k = "p" then -4/3 else if k = "x" then 2 else 1
    AllConditionsHold .complex .complex env rubi01_01_02_07Rule037LinearPowerTimesQuadraticBinomialPowerReductionWithShiftConditions.conditions ∧
    TermIsDefined .complex .complex env rubi01_01_02_07Rule037LinearPowerTimesQuadraticBinomialPowerReductionWithShiftConditions.body := by
  norm_num [rubi01_01_02_07Rule037LinearPowerTimesQuadraticBinomialPowerReductionWithShiftConditions, rubi01_01_02_07Rule037LinearPowerTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue,
    Expr.closed, FieldInterpretation.complex, PowerExtension.complex, Complex.mem_slitPlane_iff]

/-- Shift the powers without the order tests used to select this recurrence. -/
def rubi01_01_02_07Rule040LinearPowerTimesQuadraticBinomialPowerReductionWithShiftConditions : CalculusRule :=
  { rubi01_01_02_07Rule040LinearPowerTimesQuadraticBinomialPowerReduction with
    id := "integration.rubi01_01_02_07Rule040LinearPowerTimesQuadraticBinomialPowerReductionWithShiftConditions"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p:49"
    conditions := [.eq (.app2 .add (.app2 .add (.var "n") (.app2 .mul (.int 2) (.var "p"))) (.int 3)) (.int 0),
      .ne (.var "a") (.int 0),
      .ne (.app2 .add (.var "p") (.int 1)) (.int 0)] }

theorem rubi01_01_02_07Rule040LinearPowerTimesQuadraticBinomialPowerReductionWithShiftConditions_holds_of_laws [CharZero 𝕜] (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_07Rule040LinearPowerTimesQuadraticBinomialPowerReductionWithShiftConditions.conditions
      rubi01_01_02_07Rule040LinearPowerTimesQuadraticBinomialPowerReductionWithShiftConditions.body
        rubi01_01_02_07Rule040LinearPowerTimesQuadraticBinomialPowerReductionWithShiftConditions.result
      rubi01_01_02_07Rule040LinearPowerTimesQuadraticBinomialPowerReductionWithShiftConditions.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_07Rule040LinearPowerTimesQuadraticBinomialPowerReductionWithShiftConditions, rubi01_01_02_07Rule040LinearPowerTimesQuadraticBinomialPowerReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨he1, hn1, hg1⟩ := hcs
  have htwo : (2 : 𝕜) ≠ 0 := by norm_num
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (n + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((hasDerivAt_id' t).fun_mul (K.hasDerivAt_comp_div (f := fun v => c + d * v)
    hba.self_of_nhds (((hasDerivAt_id' t).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * v ^ 2) hd2.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).mul_const _).fun_neg).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2) (p + 1) = P.pow (a + b * t ^ 2) p * (a + b * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (c + d * t) (n + (-1)) = P.pow (c + d * t) n / (c + d * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * t ^ 2) (p + 1) = W1 at *
  generalize P.pow (c + d * t) (n + (-1)) = W2 at *
  generalize P.pow (a + b * t ^ 2) p = W3 at *
  generalize P.pow (c + d * t) n = W4 at *
  generalize hz1 : c + d * t = z1 at *
  generalize hz2 : a + b * t ^ 2 = z2 at *
  generalize hw1 : p + 1 = w1 at *
  field_simp
  subst hw1 hz1 hz2
  obtain rfl : n = -2*p-3 := by linear_combination he1
  ring

theorem rubi01_01_02_07Rule040LinearPowerTimesQuadraticBinomialPowerReductionWithShiftConditions_holds_real :
    rubi01_01_02_07Rule040LinearPowerTimesQuadraticBinomialPowerReductionWithShiftConditions.HoldsForAllExponents .real :=
  rubi01_01_02_07Rule040LinearPowerTimesQuadraticBinomialPowerReductionWithShiftConditions_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

example :
    let env : String → ℝ := fun k =>
      if k = "n" then -1/3 else if k = "p" then -4/3 else if k = "x" then 2 else 1
    AllConditionsHold .real .real env rubi01_01_02_07Rule040LinearPowerTimesQuadraticBinomialPowerReductionWithShiftConditions.conditions ∧
    TermIsDefined .real .real env rubi01_01_02_07Rule040LinearPowerTimesQuadraticBinomialPowerReductionWithShiftConditions.body := by
  norm_num [rubi01_01_02_07Rule040LinearPowerTimesQuadraticBinomialPowerReductionWithShiftConditions, rubi01_01_02_07Rule040LinearPowerTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue,
    Expr.closed, FieldInterpretation.real, PowerExtension.real, Complex.mem_slitPlane_iff]

theorem rubi01_01_02_07Rule040LinearPowerTimesQuadraticBinomialPowerReductionWithShiftConditions_holds_complex :
    rubi01_01_02_07Rule040LinearPowerTimesQuadraticBinomialPowerReductionWithShiftConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_02_07Rule040LinearPowerTimesQuadraticBinomialPowerReductionWithShiftConditions_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

example :
    let env : String → ℂ := fun k =>
      if k = "n" then -1/3 else if k = "p" then -4/3 else if k = "x" then 2 else 1
    AllConditionsHold .complex .complex env rubi01_01_02_07Rule040LinearPowerTimesQuadraticBinomialPowerReductionWithShiftConditions.conditions ∧
    TermIsDefined .complex .complex env rubi01_01_02_07Rule040LinearPowerTimesQuadraticBinomialPowerReductionWithShiftConditions.body := by
  norm_num [rubi01_01_02_07Rule040LinearPowerTimesQuadraticBinomialPowerReductionWithShiftConditions, rubi01_01_02_07Rule040LinearPowerTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue,
    Expr.closed, FieldInterpretation.complex, PowerExtension.complex, Complex.mem_slitPlane_iff]

end OSR.Rubi
