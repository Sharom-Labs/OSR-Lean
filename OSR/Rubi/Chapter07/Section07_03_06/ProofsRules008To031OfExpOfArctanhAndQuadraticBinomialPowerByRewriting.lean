module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_03_06.StatedRules008To031
public import OSR.Toolkit.LinearCombinationFunctions
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.6: proofs of the rules with wider conditions -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi07_03_06Rule008FunctionTimesLinearPowerTimesExpOfArctanhRewritingAnyCoefficients_holds_of_laws [CharZero 𝕜] (L : InverseFunctionLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_06Rule008FunctionTimesLinearPowerTimesExpOfArctanhRewritingAnyCoefficients.conditions rubi07_03_06Rule008FunctionTimesLinearPowerTimesExpOfArctanhRewritingAnyCoefficients.body rubi07_03_06Rule008FunctionTimesLinearPowerTimesExpOfArctanhRewritingAnyCoefficients.result rubi07_03_06Rule008FunctionTimesLinearPowerTimesExpOfArctanhRewritingAnyCoefficients.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi07_03_06Rule008FunctionTimesLinearPowerTimesExpOfArctanhRewritingAnyCoefficients, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "u" = u, env "c" = c, env "d" = d, env "p" = p, env "n" = n, env "a" = a at *
  obtain ⟨h1, h2⟩ := hF
  obtain ⟨d1, d2, d3, h3⟩ := L.exp_mul_arctanh n h2
  rw [show -1 * a * x = -(a * x) by ring, h3]
  exact ⟨⟨⟨h1, d1⟩, d2, d3⟩, by ring⟩

theorem rubi07_03_06Rule008FunctionTimesLinearPowerTimesExpOfArctanhRewritingAnyCoefficients_holds_real : rubi07_03_06Rule008FunctionTimesLinearPowerTimesExpOfArctanhRewritingAnyCoefficients.HoldsForAllExponents .real := rubi07_03_06Rule008FunctionTimesLinearPowerTimesExpOfArctanhRewritingAnyCoefficients_holds_of_laws InverseFunctionLawsNearPoint.real

theorem rubi07_03_06Rule008FunctionTimesLinearPowerTimesExpOfArctanhRewritingAnyCoefficients_holds_off_all_cuts : rubi07_03_06Rule008FunctionTimesLinearPowerTimesExpOfArctanhRewritingAnyCoefficients.HoldsOffAllCuts .complex := rubi07_03_06Rule008FunctionTimesLinearPowerTimesExpOfArctanhRewritingAnyCoefficients_holds_of_laws InverseFunctionLawsNearPoint.complex

theorem rubi07_03_06Rule008FunctionTimesLinearPowerTimesExpOfArctanhRewritingAnyCoefficients_holds_complex : rubi07_03_06Rule008FunctionTimesLinearPowerTimesExpOfArctanhRewritingAnyCoefficients.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi07_03_06Rule008FunctionTimesLinearPowerTimesExpOfArctanhRewritingAnyCoefficients_holds_off_all_cuts

theorem rubi07_03_06Rule019QuadraticBinomialPowerTimesExpOfArctanhRewritingAnyCoefficients_holds_of_laws [CharZero 𝕜] (L : InverseFunctionLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_06Rule019QuadraticBinomialPowerTimesExpOfArctanhRewritingAnyCoefficients.conditions rubi07_03_06Rule019QuadraticBinomialPowerTimesExpOfArctanhRewritingAnyCoefficients.body rubi07_03_06Rule019QuadraticBinomialPowerTimesExpOfArctanhRewritingAnyCoefficients.result rubi07_03_06Rule019QuadraticBinomialPowerTimesExpOfArctanhRewritingAnyCoefficients.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi07_03_06Rule019QuadraticBinomialPowerTimesExpOfArctanhRewritingAnyCoefficients, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
    OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "p" = p, env "n" = n, env "a" = a at *
  obtain ⟨hq, -, ⟨k, hk⟩, -⟩ := hc
  obtain ⟨h1, h2⟩ := hF
  obtain rfl : n = 2 * (k : 𝕜) := by linear_combination 2 * hk
  obtain ⟨h3, h4, h5⟩ := L.exp_arctanh k h2
  have h6 : c + d * x ^ 2 = c * ((1 + a * x) * (1 + -(a * x))) := by
    linear_combination x ^ 2 * hq
  have hv := L.pow.ne_zero _ _ h1
  have hc0 : c ≠ 0 := fun h => hv (by rw [h6, h, zero_mul])
  have p1 := L.shift (e := p + -1 * (2 * (k : 𝕜)) * 2⁻¹) 1 (-k) h1 rfl (by push_cast; ring) rfl
  have p2 := L.pow_eq_of_zpow_eq (e := 2 * (k : 𝕜) * 2⁻¹) k hc0 (by ring) rfl
  have p3 := L.pow_eq_of_zpow_eq (e := 2 * (k : 𝕜)) (k + k) h3 (by push_cast; ring) rfl
  rw [h5, p1.2, p2.2, p3.2]
  refine ⟨⟨p1.1, p3.1⟩, p2.1, ?_⟩
  have h7 : c ^ k ≠ 0 := zpow_ne_zero k hc0
  have h8 : (1 + a * x) ^ k ≠ 0 := zpow_ne_zero k h3
  have h9 : (1 + -(a * x)) ^ k ≠ 0 := zpow_ne_zero k h4
  rw [zpow_neg, h6, mul_zpow, mul_zpow, mul_zpow, inv_zpow, zpow_add₀ h3, zpow_one]
  field_simp

theorem rubi07_03_06Rule019QuadraticBinomialPowerTimesExpOfArctanhRewritingAnyCoefficients_holds_real : rubi07_03_06Rule019QuadraticBinomialPowerTimesExpOfArctanhRewritingAnyCoefficients.HoldsForAllExponents .real := rubi07_03_06Rule019QuadraticBinomialPowerTimesExpOfArctanhRewritingAnyCoefficients_holds_of_laws InverseFunctionLawsNearPoint.real

theorem rubi07_03_06Rule019QuadraticBinomialPowerTimesExpOfArctanhRewritingAnyCoefficients_holds_complex : rubi07_03_06Rule019QuadraticBinomialPowerTimesExpOfArctanhRewritingAnyCoefficients.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi07_03_06Rule019QuadraticBinomialPowerTimesExpOfArctanhRewritingAnyCoefficients_holds_of_laws InverseFunctionLawsNearPoint.complex

theorem rubi07_03_06Rule020QuadraticBinomialPowerTimesExpOfArctanhRewritingAnyCoefficients_holds_of_laws [CharZero 𝕜] (L : InverseFunctionLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_06Rule020QuadraticBinomialPowerTimesExpOfArctanhRewritingAnyCoefficients.conditions rubi07_03_06Rule020QuadraticBinomialPowerTimesExpOfArctanhRewritingAnyCoefficients.body rubi07_03_06Rule020QuadraticBinomialPowerTimesExpOfArctanhRewritingAnyCoefficients.result rubi07_03_06Rule020QuadraticBinomialPowerTimesExpOfArctanhRewritingAnyCoefficients.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi07_03_06Rule020QuadraticBinomialPowerTimesExpOfArctanhRewritingAnyCoefficients, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
    OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "p" = p, env "n" = n, env "a" = a at *
  obtain ⟨hq, -, ⟨k, hk⟩, -⟩ := hc
  obtain ⟨h1, h2⟩ := hF
  obtain rfl : n = 2 * (k : 𝕜) := by linear_combination 2 * hk
  obtain ⟨h3, h4, h5⟩ := L.exp_arctanh k h2
  have h6 : c + d * x ^ 2 = c * ((1 + a * x) * (1 + -(a * x))) := by
    linear_combination x ^ 2 * hq
  have hv := L.pow.ne_zero _ _ h1
  have hc0 : c ≠ 0 := fun h => hv (by rw [h6, h, zero_mul])
  have p1 := L.shift (e := p + 2 * (k : 𝕜) * 2⁻¹) 1 k h1 rfl (by push_cast; ring) rfl
  have p2 := L.pow_eq_of_zpow_eq (e := 2 * (k : 𝕜) * 2⁻¹) k hc0 (by ring) rfl
  have p3 := L.pow_eq_of_zpow_eq (e := 2 * (k : 𝕜)) (k + k) h4 (by push_cast; ring) rfl
  have h7 : c ^ k ≠ 0 := zpow_ne_zero k hc0
  have h8 : (1 + a * x) ^ k ≠ 0 := zpow_ne_zero k h3
  have h9 : (1 + -(a * x)) ^ k ≠ 0 := zpow_ne_zero k h4
  rw [show 1 + -1 * a * x = 1 + -(a * x) by ring, h5, p1.2, p2.2, p3.2]
  refine ⟨⟨p1.1, p3.1, zpow_ne_zero _ h4⟩, ⟨p2.1, h7⟩, ?_⟩
  rw [h6, mul_zpow, mul_zpow, mul_zpow, inv_zpow, zpow_add₀ h4, zpow_one]
  field_simp

theorem rubi07_03_06Rule020QuadraticBinomialPowerTimesExpOfArctanhRewritingAnyCoefficients_holds_real : rubi07_03_06Rule020QuadraticBinomialPowerTimesExpOfArctanhRewritingAnyCoefficients.HoldsForAllExponents .real := rubi07_03_06Rule020QuadraticBinomialPowerTimesExpOfArctanhRewritingAnyCoefficients_holds_of_laws InverseFunctionLawsNearPoint.real

theorem rubi07_03_06Rule020QuadraticBinomialPowerTimesExpOfArctanhRewritingAnyCoefficients_holds_complex : rubi07_03_06Rule020QuadraticBinomialPowerTimesExpOfArctanhRewritingAnyCoefficients.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi07_03_06Rule020QuadraticBinomialPowerTimesExpOfArctanhRewritingAnyCoefficients_holds_of_laws InverseFunctionLawsNearPoint.complex

theorem rubi07_03_06Rule030XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewritingAnyCoefficients_holds_of_laws [CharZero 𝕜] (L : InverseFunctionLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_06Rule030XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewritingAnyCoefficients.conditions rubi07_03_06Rule030XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewritingAnyCoefficients.body rubi07_03_06Rule030XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewritingAnyCoefficients.result rubi07_03_06Rule030XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewritingAnyCoefficients.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi07_03_06Rule030XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewritingAnyCoefficients, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "m" = m, env "c" = c, env "d" = d, env "p" = p, env "n" = n, env "a" = a at *
  obtain ⟨hq, -, ⟨k, hk⟩, -⟩ := hc
  obtain ⟨⟨h0, h1⟩, h2⟩ := hF
  obtain rfl : n = 2 * (k : 𝕜) := by linear_combination 2 * hk
  obtain ⟨h3, h4, h5⟩ := L.exp_arctanh k h2
  have h6 : c + d * x ^ 2 = c * ((1 + a * x) * (1 + -(a * x))) := by
    linear_combination x ^ 2 * hq
  have hv := L.pow.ne_zero _ _ h1
  have hc0 : c ≠ 0 := fun h => hv (by rw [h6, h, zero_mul])
  have p1 := L.shift (e := p + -1 * (2 * (k : 𝕜)) * 2⁻¹) 1 (-k) h1 rfl (by push_cast; ring) rfl
  have p2 := L.pow_eq_of_zpow_eq (e := 2 * (k : 𝕜) * 2⁻¹) k hc0 (by ring) rfl
  have p3 := L.pow_eq_of_zpow_eq (e := 2 * (k : 𝕜)) (k + k) h3 (by push_cast; ring) rfl
  rw [h5, p1.2, p2.2, p3.2]
  refine ⟨⟨⟨h0, p1.1⟩, p3.1⟩, p2.1, ?_⟩
  have h7 : c ^ k ≠ 0 := zpow_ne_zero k hc0
  have h8 : (1 + a * x) ^ k ≠ 0 := zpow_ne_zero k h3
  have h9 : (1 + -(a * x)) ^ k ≠ 0 := zpow_ne_zero k h4
  rw [zpow_neg, h6, mul_zpow, mul_zpow, mul_zpow, inv_zpow, zpow_add₀ h3, zpow_one]
  field_simp

theorem rubi07_03_06Rule030XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewritingAnyCoefficients_holds_real : rubi07_03_06Rule030XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewritingAnyCoefficients.HoldsForAllExponents .real := rubi07_03_06Rule030XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewritingAnyCoefficients_holds_of_laws InverseFunctionLawsNearPoint.real

theorem rubi07_03_06Rule030XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewritingAnyCoefficients_holds_complex : rubi07_03_06Rule030XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewritingAnyCoefficients.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi07_03_06Rule030XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewritingAnyCoefficients_holds_of_laws InverseFunctionLawsNearPoint.complex

theorem rubi07_03_06Rule031XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewritingAnyCoefficients_holds_of_laws [CharZero 𝕜] (L : InverseFunctionLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_06Rule031XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewritingAnyCoefficients.conditions rubi07_03_06Rule031XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewritingAnyCoefficients.body rubi07_03_06Rule031XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewritingAnyCoefficients.result rubi07_03_06Rule031XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewritingAnyCoefficients.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi07_03_06Rule031XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewritingAnyCoefficients, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "m" = m, env "c" = c, env "d" = d, env "p" = p, env "n" = n, env "a" = a at *
  obtain ⟨hq, -, ⟨k, hk⟩, -⟩ := hc
  obtain ⟨⟨h0, h1⟩, h2⟩ := hF
  obtain rfl : n = 2 * (k : 𝕜) := by linear_combination 2 * hk
  obtain ⟨h3, h4, h5⟩ := L.exp_arctanh k h2
  have h6 : c + d * x ^ 2 = c * ((1 + a * x) * (1 + -(a * x))) := by
    linear_combination x ^ 2 * hq
  have hv := L.pow.ne_zero _ _ h1
  have hc0 : c ≠ 0 := fun h => hv (by rw [h6, h, zero_mul])
  have p1 := L.shift (e := p + 2 * (k : 𝕜) * 2⁻¹) 1 k h1 rfl (by push_cast; ring) rfl
  have p2 := L.pow_eq_of_zpow_eq (e := 2 * (k : 𝕜) * 2⁻¹) k hc0 (by ring) rfl
  have p3 := L.pow_eq_of_zpow_eq (e := 2 * (k : 𝕜)) (k + k) h4 (by push_cast; ring) rfl
  have h7 : c ^ k ≠ 0 := zpow_ne_zero k hc0
  have h8 : (1 + a * x) ^ k ≠ 0 := zpow_ne_zero k h3
  have h9 : (1 + -(a * x)) ^ k ≠ 0 := zpow_ne_zero k h4
  rw [show 1 + -1 * a * x = 1 + -(a * x) by ring, h5, p1.2, p2.2, p3.2]
  refine ⟨⟨⟨h0, p1.1⟩, p3.1, zpow_ne_zero _ h4⟩, ⟨p2.1, h7⟩, ?_⟩
  rw [h6, mul_zpow, mul_zpow, mul_zpow, inv_zpow, zpow_add₀ h4, zpow_one]
  field_simp

theorem rubi07_03_06Rule031XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewritingAnyCoefficients_holds_real : rubi07_03_06Rule031XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewritingAnyCoefficients.HoldsForAllExponents .real := rubi07_03_06Rule031XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewritingAnyCoefficients_holds_of_laws InverseFunctionLawsNearPoint.real

theorem rubi07_03_06Rule031XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewritingAnyCoefficients_holds_complex : rubi07_03_06Rule031XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewritingAnyCoefficients.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi07_03_06Rule031XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewritingAnyCoefficients_holds_of_laws InverseFunctionLawsNearPoint.complex

end OSR.Rubi
