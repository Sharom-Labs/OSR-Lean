module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_08.StatedRules062To085WithPowersOfLinearAndXAndQuadraticBinomial
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Shift powers in the quadratics weighted by `x` -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The lowering step introduces only an inverse of the already defined base. -/
private theorem x_weight_lower_power [CharZero 𝕜] (L : InterpretationLaws I P) {v n : 𝕜}
    (h : P.powDefined v n) :
    P.powDefined v (n + -1) ∧ P.pow v (n + -1) = P.pow v n * v⁻¹ :=
  L.shift 1 (-1) h rfl (by push_cast; ring) (by simp)

/-- Raising an order and differentiating the raised power uses the same branch. -/
private theorem x_weight_raise_power [CharZero 𝕜] (L : InterpretationLaws I P) {v p : 𝕜}
    (h : P.powDefined v p) :
    (P.powDefined v (p + 1) ∧ P.pow v (p + 1) = P.pow v p * v) ∧
    P.pow v (p + 1 + -1) = P.pow v p := by
  exact ⟨L.shift 1 1 h rfl (by push_cast; ring) (by simp), by ring_nf⟩

/-- Shift the powers using only the nonzero factors of the displayed denominators. -/
def rubi01_01_02_08Rule080XTimesLinearPowerTimesQuadraticBinomialPowerReductionWithDenominatorConditions : CalculusRule :=
  { rubi01_01_02_08Rule080XTimesLinearPowerTimesQuadraticBinomialPowerReduction with
    id := "integration.rubi01_01_02_08Rule080XTimesLinearPowerTimesQuadraticBinomialPowerReductionWithDenominatorConditions"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.8 (e x)^m (c+d x)^n (a+b x^2)^p.m:80"
    conditions := [.ne (.var "b") (.int 0),
      .ne (.app2 .add (.var "p") (.int 1)) (.int 0)] }

theorem rubi01_01_02_08Rule080XTimesLinearPowerTimesQuadraticBinomialPowerReductionWithDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule080XTimesLinearPowerTimesQuadraticBinomialPowerReductionWithDenominatorConditions.conditions rubi01_01_02_08Rule080XTimesLinearPowerTimesQuadraticBinomialPowerReductionWithDenominatorConditions.body rubi01_01_02_08Rule080XTimesLinearPowerTimesQuadraticBinomialPowerReductionWithDenominatorConditions.result rubi01_01_02_08Rule080XTimesLinearPowerTimesQuadraticBinomialPowerReductionWithDenominatorConditions.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_08Rule080XTimesLinearPowerTimesQuadraticBinomialPowerReductionWithDenominatorConditions) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_08Rule080XTimesLinearPowerTimesQuadraticBinomialPowerReductionWithDenominatorConditions, rubi01_01_02_08Rule080XTimesLinearPowerTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "n" = n, env "a" = a, env "b" = b, env "p" = p at *
  obtain ⟨H4, hn1⟩ := hc
  obtain ⟨H5, H6⟩ := hF
  obtain ⟨hp1, hp3⟩ := x_weight_raise_power L H6
  have hp4 := x_weight_lower_power L H5
  simp only [mul_one] at *
  simp only [hp1.2, hp3, hp4.2]
  have hn2 : 2 * b * (p + 1) ≠ 0 := by
    rw [show 2 * b * (p + 1) = 2 * b * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (hn1)
  refine ⟨⟨hp4.1, hp1.1⟩, ⟨⟨⟨H5, hp1.1⟩, hn2⟩, hn2⟩, ?_⟩
  have hx1 : c + d * x ≠ 0 := (L.pow.ne_zero _ _ H5)
  have hn3 : p + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (c + d * x) n = X1 at *
  generalize P.pow (a + b * x ^ 2) p = X2 at *
  generalize eD1 : c + d * x = D1 at *
  generalize eD2 : p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_01_02_08Rule080XTimesLinearPowerTimesQuadraticBinomialPowerReductionWithDenominatorConditions_holds_real :
    rubi01_01_02_08Rule080XTimesLinearPowerTimesQuadraticBinomialPowerReductionWithDenominatorConditions.HoldsForAllExponents .real :=
  rubi01_01_02_08Rule080XTimesLinearPowerTimesQuadraticBinomialPowerReductionWithDenominatorConditions_holds_of_laws InterpretationLaws.real

example :
    let env : String → ℝ := fun k => if k = "n" then -1/4 else if k = "p" then -4/3 else 1
    AllConditionsHold .real .real env rubi01_01_02_08Rule080XTimesLinearPowerTimesQuadraticBinomialPowerReductionWithDenominatorConditions.conditions ∧
    TermIsDefined .real .real env rubi01_01_02_08Rule080XTimesLinearPowerTimesQuadraticBinomialPowerReductionWithDenominatorConditions.body := by
  norm_num [rubi01_01_02_08Rule080XTimesLinearPowerTimesQuadraticBinomialPowerReductionWithDenominatorConditions, rubi01_01_02_08Rule080XTimesLinearPowerTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue,
    Expr.closed, FieldInterpretation.real, PowerExtension.real, Complex.mem_slitPlane_iff]

theorem rubi01_01_02_08Rule080XTimesLinearPowerTimesQuadraticBinomialPowerReductionWithDenominatorConditions_holds_complex :
    rubi01_01_02_08Rule080XTimesLinearPowerTimesQuadraticBinomialPowerReductionWithDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_02_08Rule080XTimesLinearPowerTimesQuadraticBinomialPowerReductionWithDenominatorConditions_holds_of_laws InterpretationLaws.complex

example :
    let env : String → ℂ := fun k => if k = "n" then -1/4 else if k = "p" then -4/3 else 1
    AllConditionsHold .complex .complex env rubi01_01_02_08Rule080XTimesLinearPowerTimesQuadraticBinomialPowerReductionWithDenominatorConditions.conditions ∧
    TermIsDefined .complex .complex env rubi01_01_02_08Rule080XTimesLinearPowerTimesQuadraticBinomialPowerReductionWithDenominatorConditions.body := by
  norm_num [rubi01_01_02_08Rule080XTimesLinearPowerTimesQuadraticBinomialPowerReductionWithDenominatorConditions, rubi01_01_02_08Rule080XTimesLinearPowerTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue,
    Expr.closed, FieldInterpretation.complex, PowerExtension.complex, Complex.mem_slitPlane_iff]

/-- Shift the powers using only the nonzero factors of the displayed denominators. -/
def rubi01_01_02_08Rule081XTimesLinearPowerTimesQuadraticBinomialPowerReductionWithDenominatorConditions : CalculusRule :=
  { rubi01_01_02_08Rule081XTimesLinearPowerTimesQuadraticBinomialPowerReduction with
    id := "integration.rubi01_01_02_08Rule081XTimesLinearPowerTimesQuadraticBinomialPowerReductionWithDenominatorConditions"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.8 (e x)^m (c+d x)^n (a+b x^2)^p:143"
    conditions := [.ne (.app2 .add (.var "p") (.int 1)) (.int 0),
      .ne (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "d") (.int 2)))) (.int 0)] }

theorem rubi01_01_02_08Rule081XTimesLinearPowerTimesQuadraticBinomialPowerReductionWithDenominatorConditions_holds_of_laws [CharZero 𝕜] (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule081XTimesLinearPowerTimesQuadraticBinomialPowerReductionWithDenominatorConditions.conditions
      rubi01_01_02_08Rule081XTimesLinearPowerTimesQuadraticBinomialPowerReductionWithDenominatorConditions.body rubi01_01_02_08Rule081XTimesLinearPowerTimesQuadraticBinomialPowerReductionWithDenominatorConditions.result
      rubi01_01_02_08Rule081XTimesLinearPowerTimesQuadraticBinomialPowerReductionWithDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_08Rule081XTimesLinearPowerTimesQuadraticBinomialPowerReductionWithDenominatorConditions, rubi01_01_02_08Rule081XTimesLinearPowerTimesQuadraticBinomialPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hg1, hn1⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (n + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have htwo : (2 : 𝕜) ≠ 0 := by norm_num
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => c + d * v) hd2.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    ((((hasDerivAt_id' t).const_mul _).fun_neg).const_add _)).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * v ^ 2) hd1.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2) (p + 1) = P.pow (a + b * t ^ 2) p * (a + b * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (c + d * t) (n + 1) = P.pow (c + d * t) n * (c + d * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * t ^ 2) (p + 1) = W1 at *
  generalize P.pow (c + d * t) (n + 1) = W2 at *
  generalize P.pow (a + b * t ^ 2) p = W3 at *
  generalize P.pow (c + d * t) n = W4 at *
  generalize hz1 : c + d * t = z1 at *
  generalize hz2 : a + b * t ^ 2 = z2 at *
  generalize hw1 : b * c ^ 2 + a * d ^ 2 = w1 at *
  generalize hw2 : p + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz1 hz2
  ring

theorem rubi01_01_02_08Rule081XTimesLinearPowerTimesQuadraticBinomialPowerReductionWithDenominatorConditions_holds_real :
    rubi01_01_02_08Rule081XTimesLinearPowerTimesQuadraticBinomialPowerReductionWithDenominatorConditions.HoldsForAllExponents .real :=
  rubi01_01_02_08Rule081XTimesLinearPowerTimesQuadraticBinomialPowerReductionWithDenominatorConditions_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

example :
    let env : String → ℝ := fun k => if k = "n" then -1/4 else if k = "p" then -4/3 else 1
    AllConditionsHold .real .real env rubi01_01_02_08Rule081XTimesLinearPowerTimesQuadraticBinomialPowerReductionWithDenominatorConditions.conditions ∧
    TermIsDefined .real .real env rubi01_01_02_08Rule081XTimesLinearPowerTimesQuadraticBinomialPowerReductionWithDenominatorConditions.body := by
  norm_num [rubi01_01_02_08Rule081XTimesLinearPowerTimesQuadraticBinomialPowerReductionWithDenominatorConditions, rubi01_01_02_08Rule081XTimesLinearPowerTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue,
    Expr.closed, FieldInterpretation.real, PowerExtension.real, Complex.mem_slitPlane_iff]

theorem rubi01_01_02_08Rule081XTimesLinearPowerTimesQuadraticBinomialPowerReductionWithDenominatorConditions_holds_complex :
    rubi01_01_02_08Rule081XTimesLinearPowerTimesQuadraticBinomialPowerReductionWithDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_02_08Rule081XTimesLinearPowerTimesQuadraticBinomialPowerReductionWithDenominatorConditions_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

example :
    let env : String → ℂ := fun k => if k = "n" then -1/4 else if k = "p" then -4/3 else 1
    AllConditionsHold .complex .complex env rubi01_01_02_08Rule081XTimesLinearPowerTimesQuadraticBinomialPowerReductionWithDenominatorConditions.conditions ∧
    TermIsDefined .complex .complex env rubi01_01_02_08Rule081XTimesLinearPowerTimesQuadraticBinomialPowerReductionWithDenominatorConditions.body := by
  norm_num [rubi01_01_02_08Rule081XTimesLinearPowerTimesQuadraticBinomialPowerReductionWithDenominatorConditions, rubi01_01_02_08Rule081XTimesLinearPowerTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue,
    Expr.closed, FieldInterpretation.complex, PowerExtension.complex, Complex.mem_slitPlane_iff]

/-- Shift the powers using only the nonzero factors of the displayed denominators. -/
def rubi01_01_02_08Rule082XTimesLinearPowerTimesQuadraticBinomialPowerReductionWithDenominatorConditions : CalculusRule :=
  { rubi01_01_02_08Rule082XTimesLinearPowerTimesQuadraticBinomialPowerReduction with
    id := "integration.rubi01_01_02_08Rule082XTimesLinearPowerTimesQuadraticBinomialPowerReductionWithDenominatorConditions"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.8 (e x)^m (c+d x)^n (a+b x^2)^p:144"
    conditions := [.ne (.app2 .add (.var "n") (.int 1)) (.int 0),
      .ne (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "d") (.int 2)))) (.int 0)] }

theorem rubi01_01_02_08Rule082XTimesLinearPowerTimesQuadraticBinomialPowerReductionWithDenominatorConditions_holds_of_laws [CharZero 𝕜] (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule082XTimesLinearPowerTimesQuadraticBinomialPowerReductionWithDenominatorConditions.conditions
      rubi01_01_02_08Rule082XTimesLinearPowerTimesQuadraticBinomialPowerReductionWithDenominatorConditions.body rubi01_01_02_08Rule082XTimesLinearPowerTimesQuadraticBinomialPowerReductionWithDenominatorConditions.result
      rubi01_01_02_08Rule082XTimesLinearPowerTimesQuadraticBinomialPowerReductionWithDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_08Rule082XTimesLinearPowerTimesQuadraticBinomialPowerReductionWithDenominatorConditions, rubi01_01_02_08Rule082XTimesLinearPowerTimesQuadraticBinomialPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hg1, hn1⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (n + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have htwo : (2 : 𝕜) ≠ 0 := by norm_num
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp_div (f := fun v => c + d * v) hd1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * v ^ 2) hd2.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).mul_const _).fun_neg).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2) (p + 1) = P.pow (a + b * t ^ 2) p * (a + b * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (c + d * t) (n + 1) = P.pow (c + d * t) n * (c + d * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * t ^ 2) (p + 1) = W1 at *
  generalize P.pow (c + d * t) (n + 1) = W2 at *
  generalize P.pow (a + b * t ^ 2) p = W3 at *
  generalize P.pow (c + d * t) n = W4 at *
  generalize hz1 : c + d * t = z1 at *
  generalize hz2 : a + b * t ^ 2 = z2 at *
  generalize hw1 : b * c ^ 2 + a * d ^ 2 = w1 at *
  generalize hw2 : n + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz1 hz2
  ring

theorem rubi01_01_02_08Rule082XTimesLinearPowerTimesQuadraticBinomialPowerReductionWithDenominatorConditions_holds_real :
    rubi01_01_02_08Rule082XTimesLinearPowerTimesQuadraticBinomialPowerReductionWithDenominatorConditions.HoldsForAllExponents .real :=
  rubi01_01_02_08Rule082XTimesLinearPowerTimesQuadraticBinomialPowerReductionWithDenominatorConditions_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

example :
    let env : String → ℝ := fun k => if k = "n" then -4/3 else if k = "p" then -1/4 else 1
    AllConditionsHold .real .real env rubi01_01_02_08Rule082XTimesLinearPowerTimesQuadraticBinomialPowerReductionWithDenominatorConditions.conditions ∧
    TermIsDefined .real .real env rubi01_01_02_08Rule082XTimesLinearPowerTimesQuadraticBinomialPowerReductionWithDenominatorConditions.body := by
  norm_num [rubi01_01_02_08Rule082XTimesLinearPowerTimesQuadraticBinomialPowerReductionWithDenominatorConditions, rubi01_01_02_08Rule082XTimesLinearPowerTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue,
    Expr.closed, FieldInterpretation.real, PowerExtension.real, Complex.mem_slitPlane_iff]

theorem rubi01_01_02_08Rule082XTimesLinearPowerTimesQuadraticBinomialPowerReductionWithDenominatorConditions_holds_complex :
    rubi01_01_02_08Rule082XTimesLinearPowerTimesQuadraticBinomialPowerReductionWithDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_02_08Rule082XTimesLinearPowerTimesQuadraticBinomialPowerReductionWithDenominatorConditions_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

example :
    let env : String → ℂ := fun k => if k = "n" then -4/3 else if k = "p" then -1/4 else 1
    AllConditionsHold .complex .complex env rubi01_01_02_08Rule082XTimesLinearPowerTimesQuadraticBinomialPowerReductionWithDenominatorConditions.conditions ∧
    TermIsDefined .complex .complex env rubi01_01_02_08Rule082XTimesLinearPowerTimesQuadraticBinomialPowerReductionWithDenominatorConditions.body := by
  norm_num [rubi01_01_02_08Rule082XTimesLinearPowerTimesQuadraticBinomialPowerReductionWithDenominatorConditions, rubi01_01_02_08Rule082XTimesLinearPowerTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue,
    Expr.closed, FieldInterpretation.complex, PowerExtension.complex, Complex.mem_slitPlane_iff]

/-- Shift the powers using only the nonzero factors of the displayed denominators. -/
def rubi01_01_02_08Rule083XTimesLinearPowerOverQuadraticBinomialReductionWithDenominatorConditions : CalculusRule :=
  { rubi01_01_02_08Rule083XTimesLinearPowerOverQuadraticBinomialReduction with
    id := "integration.rubi01_01_02_08Rule083XTimesLinearPowerOverQuadraticBinomialReductionWithDenominatorConditions"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.8 (e x)^m (c+d x)^n (a+b x^2)^p.m:83"
    conditions := [.ne (.var "b") (.int 0),
      .ne (.var "n") (.int 0)] }

theorem rubi01_01_02_08Rule083XTimesLinearPowerOverQuadraticBinomialReductionWithDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule083XTimesLinearPowerOverQuadraticBinomialReductionWithDenominatorConditions.conditions rubi01_01_02_08Rule083XTimesLinearPowerOverQuadraticBinomialReductionWithDenominatorConditions.body rubi01_01_02_08Rule083XTimesLinearPowerOverQuadraticBinomialReductionWithDenominatorConditions.result rubi01_01_02_08Rule083XTimesLinearPowerOverQuadraticBinomialReductionWithDenominatorConditions.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_08Rule083XTimesLinearPowerOverQuadraticBinomialReductionWithDenominatorConditions) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_08Rule083XTimesLinearPowerOverQuadraticBinomialReductionWithDenominatorConditions, rubi01_01_02_08Rule083XTimesLinearPowerOverQuadraticBinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "n" = n, env "a" = a, env "b" = b at *
  obtain ⟨H4, hx1⟩ := hc
  obtain ⟨H5, H6⟩ := hF
  have hp2 := x_weight_lower_power L H5
  simp only [mul_one, hp2.2]
  refine ⟨⟨hp2.1, H6⟩, ⟨⟨H5, mul_ne_zero H4 hx1⟩, H4⟩, ?_⟩
  have hx2 : c + d * x ≠ 0 := (L.pow.ne_zero _ _ H5)
  generalize P.pow (c + d * x) n = X1 at *
  generalize eD1 : c + d * x = D1 at *
  generalize eD2 : a + b * x ^ 2 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_01_02_08Rule083XTimesLinearPowerOverQuadraticBinomialReductionWithDenominatorConditions_holds_real :
    rubi01_01_02_08Rule083XTimesLinearPowerOverQuadraticBinomialReductionWithDenominatorConditions.HoldsForAllExponents .real :=
  rubi01_01_02_08Rule083XTimesLinearPowerOverQuadraticBinomialReductionWithDenominatorConditions_holds_of_laws InterpretationLaws.real

example :
    let env : String → ℝ := fun k => if k = "n" then -1/4 else 1
    AllConditionsHold .real .real env rubi01_01_02_08Rule083XTimesLinearPowerOverQuadraticBinomialReductionWithDenominatorConditions.conditions ∧
    TermIsDefined .real .real env rubi01_01_02_08Rule083XTimesLinearPowerOverQuadraticBinomialReductionWithDenominatorConditions.body := by
  norm_num [rubi01_01_02_08Rule083XTimesLinearPowerOverQuadraticBinomialReductionWithDenominatorConditions, rubi01_01_02_08Rule083XTimesLinearPowerOverQuadraticBinomialReduction, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue,
    Expr.closed, FieldInterpretation.real, PowerExtension.real, Complex.mem_slitPlane_iff]

theorem rubi01_01_02_08Rule083XTimesLinearPowerOverQuadraticBinomialReductionWithDenominatorConditions_holds_complex :
    rubi01_01_02_08Rule083XTimesLinearPowerOverQuadraticBinomialReductionWithDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_02_08Rule083XTimesLinearPowerOverQuadraticBinomialReductionWithDenominatorConditions_holds_of_laws InterpretationLaws.complex

example :
    let env : String → ℂ := fun k => if k = "n" then -1/4 else 1
    AllConditionsHold .complex .complex env rubi01_01_02_08Rule083XTimesLinearPowerOverQuadraticBinomialReductionWithDenominatorConditions.conditions ∧
    TermIsDefined .complex .complex env rubi01_01_02_08Rule083XTimesLinearPowerOverQuadraticBinomialReductionWithDenominatorConditions.body := by
  norm_num [rubi01_01_02_08Rule083XTimesLinearPowerOverQuadraticBinomialReductionWithDenominatorConditions, rubi01_01_02_08Rule083XTimesLinearPowerOverQuadraticBinomialReduction, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue,
    Expr.closed, FieldInterpretation.complex, PowerExtension.complex, Complex.mem_slitPlane_iff]

/-- Shift the powers using only the nonzero factors of the displayed denominators. -/
def rubi01_01_02_08Rule084XTimesLinearPowerTimesQuadraticBinomialPowerReductionWithDenominatorConditions : CalculusRule :=
  { rubi01_01_02_08Rule084XTimesLinearPowerTimesQuadraticBinomialPowerReduction with
    id := "integration.rubi01_01_02_08Rule084XTimesLinearPowerTimesQuadraticBinomialPowerReductionWithDenominatorConditions"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.8 (e x)^m (c+d x)^n (a+b x^2)^p.m:84"
    conditions := [.ne (.var "b") (.int 0),
      .ne (.app2 .add (.app2 .add (.var "n") (.app2 .mul (.int 2) (.var "p"))) (.int 2)) (.int 0)] }

theorem rubi01_01_02_08Rule084XTimesLinearPowerTimesQuadraticBinomialPowerReductionWithDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule084XTimesLinearPowerTimesQuadraticBinomialPowerReductionWithDenominatorConditions.conditions rubi01_01_02_08Rule084XTimesLinearPowerTimesQuadraticBinomialPowerReductionWithDenominatorConditions.body rubi01_01_02_08Rule084XTimesLinearPowerTimesQuadraticBinomialPowerReductionWithDenominatorConditions.result rubi01_01_02_08Rule084XTimesLinearPowerTimesQuadraticBinomialPowerReductionWithDenominatorConditions.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_08Rule084XTimesLinearPowerTimesQuadraticBinomialPowerReductionWithDenominatorConditions) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_08Rule084XTimesLinearPowerTimesQuadraticBinomialPowerReductionWithDenominatorConditions, rubi01_01_02_08Rule084XTimesLinearPowerTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "n" = n, env "a" = a, env "b" = b, env "p" = p at *
  obtain ⟨H5, H1⟩ := hc
  obtain ⟨H7, H8⟩ := hF
  obtain ⟨hp1, hp3⟩ := x_weight_raise_power L H8
  have hp4 := x_weight_lower_power L H7
  simp only [mul_one] at *
  simp only [hp1.2, hp3, hp4.2]
  refine ⟨⟨hp4.1, H8⟩, ⟨⟨⟨H7, hp1.1⟩, mul_ne_zero (H5) (H1)⟩, mul_ne_zero (H5) (H1)⟩, ?_⟩
  have hx1 : c + d * x ≠ 0 := (L.pow.ne_zero _ _ H7)
  generalize P.pow (c + d * x) n = X1 at *
  generalize P.pow (a + b * x ^ 2) p = X2 at *
  generalize eD1 : c + d * x = D1 at *
  generalize eD2 : n + 2 * p + 2 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_01_02_08Rule084XTimesLinearPowerTimesQuadraticBinomialPowerReductionWithDenominatorConditions_holds_real :
    rubi01_01_02_08Rule084XTimesLinearPowerTimesQuadraticBinomialPowerReductionWithDenominatorConditions.HoldsForAllExponents .real :=
  rubi01_01_02_08Rule084XTimesLinearPowerTimesQuadraticBinomialPowerReductionWithDenominatorConditions_holds_of_laws InterpretationLaws.real

example :
    let env : String → ℝ := fun k => if k = "n" then -1/4 else if k = "p" then -4/3 else 1
    AllConditionsHold .real .real env rubi01_01_02_08Rule084XTimesLinearPowerTimesQuadraticBinomialPowerReductionWithDenominatorConditions.conditions ∧
    TermIsDefined .real .real env rubi01_01_02_08Rule084XTimesLinearPowerTimesQuadraticBinomialPowerReductionWithDenominatorConditions.body := by
  norm_num [rubi01_01_02_08Rule084XTimesLinearPowerTimesQuadraticBinomialPowerReductionWithDenominatorConditions, rubi01_01_02_08Rule084XTimesLinearPowerTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue,
    Expr.closed, FieldInterpretation.real, PowerExtension.real, Complex.mem_slitPlane_iff]

theorem rubi01_01_02_08Rule084XTimesLinearPowerTimesQuadraticBinomialPowerReductionWithDenominatorConditions_holds_complex :
    rubi01_01_02_08Rule084XTimesLinearPowerTimesQuadraticBinomialPowerReductionWithDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_02_08Rule084XTimesLinearPowerTimesQuadraticBinomialPowerReductionWithDenominatorConditions_holds_of_laws InterpretationLaws.complex

example :
    let env : String → ℂ := fun k => if k = "n" then -1/4 else if k = "p" then -4/3 else 1
    AllConditionsHold .complex .complex env rubi01_01_02_08Rule084XTimesLinearPowerTimesQuadraticBinomialPowerReductionWithDenominatorConditions.conditions ∧
    TermIsDefined .complex .complex env rubi01_01_02_08Rule084XTimesLinearPowerTimesQuadraticBinomialPowerReductionWithDenominatorConditions.body := by
  norm_num [rubi01_01_02_08Rule084XTimesLinearPowerTimesQuadraticBinomialPowerReductionWithDenominatorConditions, rubi01_01_02_08Rule084XTimesLinearPowerTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue,
    Expr.closed, FieldInterpretation.complex, PowerExtension.complex, Complex.mem_slitPlane_iff]

end OSR.Rubi
