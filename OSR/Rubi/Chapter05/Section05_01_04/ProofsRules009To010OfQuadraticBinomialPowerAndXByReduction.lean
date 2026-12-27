module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_01_04.StatedRules001To023WithPowersOfLinearInArccosOrArcsin
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter05.Section05_01_04.RuleLemmas
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.ReductionScale

@[expose] public section
noncomputable section

/-! # Rubi section 5.1.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_zero
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

/-- counterexample over ℝ: the witness is in the proof (no finding was recorded for it before core v2). -/
theorem rubi05_01_04Rule009QuadraticBinomialPowerTimesLinearInArcsinOverXReduction_not_holds_real_integer_exponents : ¬ rubi05_01_04Rule009QuadraticBinomialPowerTimesLinearInArcsinOverXReduction.Holds .real := by
  change ¬ ReductionHolds FieldInterpretation.real "x" rubi05_01_04Rule009QuadraticBinomialPowerTimesLinearInArcsinOverXReduction.conditions rubi05_01_04Rule009QuadraticBinomialPowerTimesLinearInArcsinOverXReduction.body rubi05_01_04Rule009QuadraticBinomialPowerTimesLinearInArcsinOverXReduction.result rubi05_01_04Rule009QuadraticBinomialPowerTimesLinearInArcsinOverXReduction.integrals
  apply not_reductionHolds_of_residual_integrand_undefined (I:=FieldInterpretation.real) (_root_.OSR.Toolkit.sampleWithMNegativeTwo false false) (1/2) Toolkit.arcsin_over_x_reduction_applies_near_half.1 Toolkit.arcsin_over_x_reduction_applies_near_half.2.1
  exact ⟨rubi05_01_04Rule009QuadraticBinomialPowerTimesLinearInArcsinOverXReduction.integrals[0]!, by simp [rubi05_01_04Rule009QuadraticBinomialPowerTimesLinearInArcsinOverXReduction],Toolkit.false_of_arcsin_log_weight_residual_defined _ Toolkit.arcsin_over_x_reduction_applies_near_half.1 (1/2)⟩

/-- counterexample over ℝ: the witness is in the proof (no finding was recorded for it before core v2). -/
theorem rubi05_01_04Rule010QuadraticBinomialPowerTimesLinearInArccosOverXReduction_not_holds_real_integer_exponents : ¬ rubi05_01_04Rule010QuadraticBinomialPowerTimesLinearInArccosOverXReduction.Holds .real := by
  change ¬ ReductionHolds FieldInterpretation.real "x" rubi05_01_04Rule010QuadraticBinomialPowerTimesLinearInArccosOverXReduction.conditions rubi05_01_04Rule010QuadraticBinomialPowerTimesLinearInArccosOverXReduction.body rubi05_01_04Rule010QuadraticBinomialPowerTimesLinearInArccosOverXReduction.result rubi05_01_04Rule010QuadraticBinomialPowerTimesLinearInArccosOverXReduction.integrals
  apply not_reductionHolds_of_residual_integrand_undefined (I:=FieldInterpretation.real) (_root_.OSR.Toolkit.sampleWithMNegativeTwo false false) (1/2) Toolkit.arccos_over_x_reduction_applies_near_half.1 Toolkit.arccos_over_x_reduction_applies_near_half.2.1
  exact ⟨rubi05_01_04Rule010QuadraticBinomialPowerTimesLinearInArccosOverXReduction.integrals[0]!, by simp [rubi05_01_04Rule010QuadraticBinomialPowerTimesLinearInArccosOverXReduction],Toolkit.false_of_arccos_log_weight_residual_defined _ Toolkit.arccos_over_x_reduction_applies_near_half.1 (1/2)⟩

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

namespace OSR.Rubi
section
section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi05_01_04Rule009QuadraticBinomialPowerTimesLinearInArcsinOverXReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_04Rule009QuadraticBinomialPowerTimesLinearInArcsinOverXReduction.conditions rubi05_01_04Rule009QuadraticBinomialPowerTimesLinearInArcsinOverXReduction.body rubi05_01_04Rule009QuadraticBinomialPowerTimesLinearInArcsinOverXReduction.result rubi05_01_04Rule009QuadraticBinomialPowerTimesLinearInArcsinOverXReduction.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi05_01_04Rule009QuadraticBinomialPowerTimesLinearInArcsinOverXReduction) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi05_01_04Rule009QuadraticBinomialPowerTimesLinearInArcsinOverXReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF hN ⊢
  generalize env "d" = d, env "e" = e, env "p" = p, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨hq1, ⟨k1, rfl⟩, Hg1, H1, H2, H3, H4⟩ := hc
  obtain rfl : e = -(c ^ 2 * d) := by linear_combination hq1
  obtain ⟨⟨H5, H6⟩, H7⟩ := hF
  simp only [show (1 + -(c * x) ^ 2 : 𝕜) = 1 + -1 * c ^ 2 * x ^ 2 from by ring]
  have hn1 : c * x - 1 ≠ 0 := fun h => (L.pow.ne_zero _ _ H5) (by linear_combination -(d * (c * x + 1)) * h)
  have hn2 : c * x + 1 ≠ 0 := fun h => (L.pow.ne_zero _ _ H5) (by linear_combination -(d * (c * x - 1)) * h)
  have hp1 := L.pow_eq_of_zpow_eq (v := d + (-(c ^ 2 * d)) * x ^ 2) (e := (k1 : 𝕜)) (r := (-1 : 𝕜) ^ k1 * d ^ k1 * (c * x - 1) ^ k1 * (c * x + 1) ^ k1) k1 (L.pow.ne_zero _ _ H5)
      (by push_cast; ring) (by
      rw [show d + (-(c ^ 2 * d)) * x ^ 2 = (-1 : 𝕜) * d * (c * x - 1) * (c * x + 1) by ring, mul_zpow, mul_zpow, mul_zpow])
  have hp2 := L.pow_eq_of_zpow_eq (v := d) (e := (k1 : 𝕜)) (r := d ^ k1) k1 (H1)
      (by push_cast; ring) (rfl)
  have hz1 : (-1 : 𝕜) ^ (k1 - 1) = (-1 : 𝕜) ^ k1 * (-1 : 𝕜)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (by norm_num) 1 (-1) (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz2 : d ^ (k1 - 1) = d ^ k1 * d⁻¹ := zpow_eq_of_exponent_shift (n := k1) H1 1 (-1) (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz3 : (c * x - 1) ^ (k1 - 1) = (c * x - 1) ^ k1 * (c * x - 1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) hn1 1 (-1) (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz4 : (c * x + 1) ^ (k1 - 1) = (c * x + 1) ^ k1 * (c * x + 1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) hn2 1 (-1) (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.pow_eq_of_zpow_eq (v := d + (-(c ^ 2 * d)) * x ^ 2) (e := (k1 : 𝕜) + -1) (r := (-1 : 𝕜) ^ k1 * (-1 : 𝕜)⁻¹ * (d ^ k1 * d⁻¹) * ((c * x - 1) ^ k1 * (c * x - 1)⁻¹) * ((c * x + 1) ^ k1 * (c * x + 1)⁻¹)) (k1 - 1) ((L.pow.ne_zero _ _ H5))
      (by push_cast; ring) (by
      rw [show d + (-(c ^ 2 * d)) * x ^ 2 = (-1 : 𝕜) * d * (c * x - 1) * (c * x + 1) by ring, mul_zpow, mul_zpow, mul_zpow, hz1, hz2, hz3, hz4])
  have hn3 : 1 + -1 * c ^ 2 * x ^ 2 ≠ 0 := by
    rw [show 1 + -1 * c ^ 2 * x ^ 2 = (-1) * (c * x - 1) * (c * x + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (hn2)
  have hb1 : (1 + -1 * c ^ 2 * x ^ 2) ^ (k1 - 1) = (-1 : 𝕜) ^ k1 * (-1 : 𝕜)⁻¹ * ((c * x - 1) ^ k1 * (c * x - 1)⁻¹) * ((c * x + 1) ^ k1 * (c * x + 1)⁻¹) := by
    rw [show 1 + -1 * c ^ 2 * x ^ 2 = (-1 : 𝕜) * (c * x - 1) * (c * x + 1) by ring, mul_zpow, mul_zpow, hz1, hz3, hz4]
  have hp4 := L.pow_eq_of_half_integer_exponent (v := 1 + -1 * c ^ 2 * x ^ 2) (e := (k1 : 𝕜) + -1 * 1 * 2⁻¹) (r := I.root (1 + -1 * c ^ 2 * x ^ 2) 2 * ((-1 : 𝕜) ^ k1 * (-1 : 𝕜)⁻¹ * ((c * x - 1) ^ k1 * (c * x - 1)⁻¹) * ((c * x + 1) ^ k1 * (c * x + 1)⁻¹))) (k1 - 1) (L.root_pow _ _ ((Eq.mp (congrArg (I.rootDefined · 2) (by ring)) (ic.arcsin_root _ H6))) hn3)
      (by push_cast; ring) (by rw [hb1] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp5 := L.pow_eq_of_zpow_eq (v := d + (-(c ^ 2 * d)) * x ^ 2) (e := (k1 : 𝕜) + -1 * 1) (r := (-1 : 𝕜) ^ k1 * (-1 : 𝕜)⁻¹ * (d ^ k1 * d⁻¹) * ((c * x - 1) ^ k1 * (c * x - 1)⁻¹) * ((c * x + 1) ^ k1 * (c * x + 1)⁻¹)) (k1 - 1) ((L.pow.ne_zero _ _ H5))
      (by push_cast; ring) (by
      rw [show d + (-(c ^ 2 * d)) * x ^ 2 = (-1 : 𝕜) * d * (c * x - 1) * (c * x + 1) by ring, mul_zpow, mul_zpow, mul_zpow, hz1, hz2, hz3, hz4])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, and_true]
  have hn4 : 1 - (c * x) ^ 2 ≠ 0 := one_sub_sq_ne_zero_of_arcsin_linear ic (a := 0) (b := c) (x := x)
      (hN.mono fun v hv => Eq.mp (congrArg (I.fnDefined .arcsin) (by ring)) hv.1.2) H4 (by ring)
  refine ⟨⟨hp4.1, ⟨hp5.1, H6⟩, H7⟩, ⟨⟨⟨⟨hp1.1, H6⟩, mul_ne_zero (by norm_num) ((L.root_of_pos _ Hg1).2)⟩, hp2.1, mul_ne_zero (by norm_num) ((L.root_of_pos _ Hg1).2)⟩, fun _ => FunctionHasDerivativeAt.arcsin ic H6 hn4 rfl⟩, ?_⟩
  have hs1 := L.root_sq (1 + -1 * c ^ 2 * x ^ 2) ((Eq.mp (congrArg (I.rootDefined · 2) (by ring)) (ic.arcsin_root _ H6)))
  refine eq_of_eq_add_mul_sub (((-1 : 𝕜) ^ k1 * (c * x + 1) ^ k1 * (c * x - 1) ^ k1 * d ^ k1 * b * c) / (2 * (k1 : 𝕜) * I.root (1 + -1 * c ^ 2 * x ^ 2) 2 * (c * x - 1) * (c * x + 1))) hs1 ?_
  have hx1 : (k1 : 𝕜) ≠ 0 := (L.root_of_pos _ Hg1).2
  have hx2 : I.root (1 + -1 * c ^ 2 * x ^ 2) 2 ≠ 0 := (L.root_ne_zero (Eq.mp (congrArg (I.rootDefined · 2) (by ring)) (ic.arcsin_root _ H6)) hn3)
  have hn5 : c * x - 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  have hn6 : c * x + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize (-1 : 𝕜) ^ k1 = X1 at *
  generalize d ^ k1 = X2 at *
  generalize (c * x - 1) ^ k1 = X3 at *
  generalize (c * x + 1) ^ k1 = X4 at *
  generalize I.root (1 + -1 * c ^ 2 * x ^ 2) 2 = X5 at *
  generalize I.fn .arcsin (c * x) = X6 at *
  generalize eD1 : c * x - 1 = D1 at *
  generalize eD2 : c * x + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi05_01_04Rule009QuadraticBinomialPowerTimesLinearInArcsinOverXReduction_holds_real : rubi05_01_04Rule009QuadraticBinomialPowerTimesLinearInArcsinOverXReduction.HoldsForAllExponents .real := rubi05_01_04Rule009QuadraticBinomialPowerTimesLinearInArcsinOverXReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi05_01_04Rule009QuadraticBinomialPowerTimesLinearInArcsinOverXReduction_holds_complex : rubi05_01_04Rule009QuadraticBinomialPowerTimesLinearInArcsinOverXReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi05_01_04Rule009QuadraticBinomialPowerTimesLinearInArcsinOverXReduction_holds_of_laws InterpretationLaws.complex .complex

end

end

end OSR.Rubi

namespace OSR.Rubi
section
section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi05_01_04Rule010QuadraticBinomialPowerTimesLinearInArccosOverXReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_04Rule010QuadraticBinomialPowerTimesLinearInArccosOverXReduction.conditions rubi05_01_04Rule010QuadraticBinomialPowerTimesLinearInArccosOverXReduction.body rubi05_01_04Rule010QuadraticBinomialPowerTimesLinearInArccosOverXReduction.result rubi05_01_04Rule010QuadraticBinomialPowerTimesLinearInArccosOverXReduction.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi05_01_04Rule010QuadraticBinomialPowerTimesLinearInArccosOverXReduction) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi05_01_04Rule010QuadraticBinomialPowerTimesLinearInArccosOverXReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF hN ⊢
  generalize env "d" = d, env "e" = e, env "p" = p, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨hq1, ⟨k1, rfl⟩, Hg1, H1, H2, H3, H4⟩ := hc
  obtain rfl : e = -(c ^ 2 * d) := by linear_combination hq1
  obtain ⟨⟨H5, H6⟩, H7⟩ := hF
  simp only [show (1 + -(c * x) ^ 2 : 𝕜) = 1 + -1 * c ^ 2 * x ^ 2 from by ring]
  have hn1 : c * x - 1 ≠ 0 := fun h => (L.pow.ne_zero _ _ H5) (by linear_combination -(d * (c * x + 1)) * h)
  have hn2 : c * x + 1 ≠ 0 := fun h => (L.pow.ne_zero _ _ H5) (by linear_combination -(d * (c * x - 1)) * h)
  have hp1 := L.pow_eq_of_zpow_eq (v := d + (-(c ^ 2 * d)) * x ^ 2) (e := (k1 : 𝕜)) (r := (-1 : 𝕜) ^ k1 * d ^ k1 * (c * x - 1) ^ k1 * (c * x + 1) ^ k1) k1 (L.pow.ne_zero _ _ H5)
      (by push_cast; ring) (by
      rw [show d + (-(c ^ 2 * d)) * x ^ 2 = (-1 : 𝕜) * d * (c * x - 1) * (c * x + 1) by ring, mul_zpow, mul_zpow, mul_zpow])
  have hp2 := L.pow_eq_of_zpow_eq (v := d) (e := (k1 : 𝕜)) (r := d ^ k1) k1 (H1)
      (by push_cast; ring) (rfl)
  have hz1 : (-1 : 𝕜) ^ (k1 - 1) = (-1 : 𝕜) ^ k1 * (-1 : 𝕜)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (by norm_num) 1 (-1) (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz2 : d ^ (k1 - 1) = d ^ k1 * d⁻¹ := zpow_eq_of_exponent_shift (n := k1) H1 1 (-1) (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz3 : (c * x - 1) ^ (k1 - 1) = (c * x - 1) ^ k1 * (c * x - 1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) hn1 1 (-1) (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz4 : (c * x + 1) ^ (k1 - 1) = (c * x + 1) ^ k1 * (c * x + 1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) hn2 1 (-1) (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.pow_eq_of_zpow_eq (v := d + (-(c ^ 2 * d)) * x ^ 2) (e := (k1 : 𝕜) + -1) (r := (-1 : 𝕜) ^ k1 * (-1 : 𝕜)⁻¹ * (d ^ k1 * d⁻¹) * ((c * x - 1) ^ k1 * (c * x - 1)⁻¹) * ((c * x + 1) ^ k1 * (c * x + 1)⁻¹)) (k1 - 1) ((L.pow.ne_zero _ _ H5))
      (by push_cast; ring) (by
      rw [show d + (-(c ^ 2 * d)) * x ^ 2 = (-1 : 𝕜) * d * (c * x - 1) * (c * x + 1) by ring, mul_zpow, mul_zpow, mul_zpow, hz1, hz2, hz3, hz4])
  have hn3 : 1 + -1 * c ^ 2 * x ^ 2 ≠ 0 := by
    rw [show 1 + -1 * c ^ 2 * x ^ 2 = (-1) * (c * x - 1) * (c * x + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (hn2)
  have hb1 : (1 + -1 * c ^ 2 * x ^ 2) ^ (k1 - 1) = (-1 : 𝕜) ^ k1 * (-1 : 𝕜)⁻¹ * ((c * x - 1) ^ k1 * (c * x - 1)⁻¹) * ((c * x + 1) ^ k1 * (c * x + 1)⁻¹) := by
    rw [show 1 + -1 * c ^ 2 * x ^ 2 = (-1 : 𝕜) * (c * x - 1) * (c * x + 1) by ring, mul_zpow, mul_zpow, hz1, hz3, hz4]
  have hp4 := L.pow_eq_of_half_integer_exponent (v := 1 + -1 * c ^ 2 * x ^ 2) (e := (k1 : 𝕜) + -1 * 1 * 2⁻¹) (r := I.root (1 + -1 * c ^ 2 * x ^ 2) 2 * ((-1 : 𝕜) ^ k1 * (-1 : 𝕜)⁻¹ * ((c * x - 1) ^ k1 * (c * x - 1)⁻¹) * ((c * x + 1) ^ k1 * (c * x + 1)⁻¹))) (k1 - 1) (L.root_pow _ _ ((Eq.mp (congrArg (I.rootDefined · 2) (by ring)) (ic.arcsin_root _ ((ic.arccos_iff _).1 H6)))) hn3)
      (by push_cast; ring) (by rw [hb1] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp5 := L.pow_eq_of_zpow_eq (v := d + (-(c ^ 2 * d)) * x ^ 2) (e := (k1 : 𝕜) + -1 * 1) (r := (-1 : 𝕜) ^ k1 * (-1 : 𝕜)⁻¹ * (d ^ k1 * d⁻¹) * ((c * x - 1) ^ k1 * (c * x - 1)⁻¹) * ((c * x + 1) ^ k1 * (c * x + 1)⁻¹)) (k1 - 1) ((L.pow.ne_zero _ _ H5))
      (by push_cast; ring) (by
      rw [show d + (-(c ^ 2 * d)) * x ^ 2 = (-1 : 𝕜) * d * (c * x - 1) * (c * x + 1) by ring, mul_zpow, mul_zpow, mul_zpow, hz1, hz2, hz3, hz4])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, and_true]
  have hn4 : 1 - (c * x) ^ 2 ≠ 0 := one_sub_sq_ne_zero_of_arccos_linear ic (a := 0) (b := c) (x := x)
      (hN.mono fun v hv => Eq.mp (congrArg (I.fnDefined .arccos) (by ring)) hv.1.2) H4 (by ring)
  refine ⟨⟨hp4.1, ⟨hp5.1, H6⟩, H7⟩, ⟨⟨⟨⟨hp1.1, H6⟩, mul_ne_zero (by norm_num) ((L.root_of_pos _ Hg1).2)⟩, hp2.1, mul_ne_zero (by norm_num) ((L.root_of_pos _ Hg1).2)⟩, fun _ => FunctionHasDerivativeAt.arccos ic H6 hn4 rfl⟩, ?_⟩
  have hs1 := L.root_sq (1 + -1 * c ^ 2 * x ^ 2) ((Eq.mp (congrArg (I.rootDefined · 2) (by ring)) (ic.arcsin_root _ ((ic.arccos_iff _).1 H6))))
  refine eq_of_eq_add_mul_sub ((-((-1 : 𝕜) ^ k1 * (c * x + 1) ^ k1 * (c * x - 1) ^ k1 * d ^ k1 * b * c)) / (2 * (k1 : 𝕜) * I.root (1 + -1 * c ^ 2 * x ^ 2) 2 * (c * x - 1) * (c * x + 1))) hs1 ?_
  have hx1 : (k1 : 𝕜) ≠ 0 := (L.root_of_pos _ Hg1).2
  have hx2 : I.root (1 + -1 * c ^ 2 * x ^ 2) 2 ≠ 0 := (L.root_ne_zero (Eq.mp (congrArg (I.rootDefined · 2) (by ring)) (ic.arcsin_root _ ((ic.arccos_iff _).1 H6))) hn3)
  have hn5 : c * x - 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  have hn6 : c * x + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize (-1 : 𝕜) ^ k1 = X1 at *
  generalize d ^ k1 = X2 at *
  generalize (c * x - 1) ^ k1 = X3 at *
  generalize (c * x + 1) ^ k1 = X4 at *
  generalize I.root (1 + -1 * c ^ 2 * x ^ 2) 2 = X5 at *
  generalize I.fn .arccos (c * x) = X6 at *
  generalize eD1 : c * x - 1 = D1 at *
  generalize eD2 : c * x + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi05_01_04Rule010QuadraticBinomialPowerTimesLinearInArccosOverXReduction_holds_real : rubi05_01_04Rule010QuadraticBinomialPowerTimesLinearInArccosOverXReduction.HoldsForAllExponents .real := rubi05_01_04Rule010QuadraticBinomialPowerTimesLinearInArccosOverXReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi05_01_04Rule010QuadraticBinomialPowerTimesLinearInArccosOverXReduction_holds_complex : rubi05_01_04Rule010QuadraticBinomialPowerTimesLinearInArccosOverXReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi05_01_04Rule010QuadraticBinomialPowerTimesLinearInArccosOverXReduction_holds_of_laws InterpretationLaws.complex .complex

end

end

end OSR.Rubi
