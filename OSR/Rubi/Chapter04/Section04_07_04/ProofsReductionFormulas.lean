module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_07_04.StatedReductionFormulas
public import OSR.Rubi.Chapter04.Section04_07_04.StatedRules034To053OfThreePowersOfSinOrCos
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.IntegerPowerShift
import OSR.Toolkit.TrigReduction

@[expose] public section

/-! # Rubi section 4.7.4: reduction formulas with powers of a sine of twice the angle -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi04_07_04Rule034CosPowerTimesTwoSinPowersClosedFormCorrected_holds_of_laws {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_04Rule034CosPowerTimesTwoSinPowersClosedFormCorrected.conditions rubi04_07_04Rule034CosPowerTimesTwoSinPowersClosedFormCorrected.body rubi04_07_04Rule034CosPowerTimesTwoSinPowersClosedFormCorrected.result rubi04_07_04Rule034CosPowerTimesTwoSinPowersClosedFormCorrected.integrals := by
  refine L.reduction_holds (derivative% rubi04_07_04Rule034CosPowerTimesTwoSinPowersClosedFormCorrected) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_04Rule034CosPowerTimesTwoSinPowersClosedFormCorrected, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨h1, ⟨b0, h2⟩, n1, h3⟩ := hc
  have hd : d = 2 * b := by field_simp at h2; linear_combination h2
  have hcd : c + d * x = 2 * (a + b * x) := by
    refine mul_left_cancel₀ b0 ?_
    linear_combination h1 + (a + b * x) * hd
  obtain ⟨⟨H1, H2⟩, H3⟩ := hF
  have s0 : P.powDefined (e * I.cos (a + b * x)) (m + -1 * 1) ∧ P.pow (e * I.cos (a + b * x)) (m + -1 * 1) = P.pow (e * I.cos (a + b * x)) (m) * (e * I.cos (a + b * x))⁻¹ := by
    have := L.pow_shift_int H1 (-1) (q := m + -1 * 1) (by push_cast; ring)
    simpa using this
  have s1 : P.powDefined (e * I.cos (a + b * x)) (m + -1 * 1 + -1) ∧ P.pow (e * I.cos (a + b * x)) (m + -1 * 1 + -1) = P.pow (e * I.cos (a + b * x)) (m) * (e * I.cos (a + b * x)) ^ (-2 : ℤ) := by
    have := L.pow_shift_int H1 (-2) (q := m + -1 * 1 + -1) (by push_cast; ring)
    simpa using this
  have t0 : P.powDefined (f * I.sin (a + b * x)) (n + 1) ∧ P.pow (f * I.sin (a + b * x)) (n + 1) = P.pow (f * I.sin (a + b * x)) (n) * (f * I.sin (a + b * x)) := by
    have := L.pow_shift_int H2 (1) (q := n + 1) (by push_cast; ring)
    simpa using this
  have r0 : P.powDefined (g * I.sin (c + d * x)) (p + -1) ∧ P.pow (g * I.sin (c + d * x)) (p + -1) = P.pow (g * I.sin (c + d * x)) (p) * (g * I.sin (c + d * x))⁻¹ := by
    have := L.pow_shift_int H3 (-1) (q := p + -1) (by push_cast; ring)
    simpa using this
  have a0 := L.pow.ne_zero _ _ H1; have a1 := L.pow.ne_zero _ _ H2; have a2 := L.pow.ne_zero _ _ H3
  have w0 : (n + 1 + -1 : 𝕜) = n := by ring
  simp only [w0, s0.1, s0.2, s1.1, s1.2, t0.1, t0.2, r0.1, r0.2, H1, H2, H3, true_and]
  obtain ⟨e0, u0⟩ := mul_ne_zero_iff.1 a0; obtain ⟨f0, v0⟩ := mul_ne_zero_iff.1 a1; obtain ⟨g0, y0⟩ := mul_ne_zero_iff.1 a2
  have sq := L.fn.sq (a + b * x)
  have hs : I.sin (c + d * x) = 2 * I.sin (a + b * x) * I.cos (a + b * x) := by rw [hcd, L.fn.sin_two]
  have hc2 : I.cos (c + d * x) = 1 - 2 * I.sin (a + b * x) ^ 2 := by rw [hcd, L.fn.cos_two]
  generalize P.pow (e * I.cos (a + b * x)) m = X0
  generalize P.pow (f * I.sin (a + b * x)) n = X1
  generalize P.pow (g * I.sin (c + d * x)) p = X2
  rw [hs] at y0 ⊢
  rw [hc2]
  generalize I.sin (a + b * x) = S at *
  generalize I.cos (a + b * x) = C at *
  obtain rfl : p = 1 - m := by linear_combination h3
  subst hd
  refine ⟨by simp only [ne_eq, mul_eq_zero, not_or, OfNat.ofNat_ne_zero, not_false_eq_true, true_and]; tauto, ?_⟩
  field_simp
  grind

theorem rubi04_07_04Rule034CosPowerTimesTwoSinPowersClosedFormCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_04Rule034CosPowerTimesTwoSinPowersClosedFormCorrected.heads rubi04_07_04Rule034CosPowerTimesTwoSinPowersClosedFormCorrected .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_04Rule034CosPowerTimesTwoSinPowersClosedFormCorrected.heads], fun E _ => (rubi04_07_04Rule034CosPowerTimesTwoSinPowersClosedFormCorrected_holds_of_laws (InterpretationLaws.realWithHeads E)).antiderivative_holds_of_no_integrals⟩

theorem rubi04_07_04Rule034CosPowerTimesTwoSinPowersClosedFormCorrected_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_04Rule034CosPowerTimesTwoSinPowersClosedFormCorrected.heads rubi04_07_04Rule034CosPowerTimesTwoSinPowersClosedFormCorrected .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_04Rule034CosPowerTimesTwoSinPowersClosedFormCorrected.heads], fun E _ => (rubi04_07_04Rule034CosPowerTimesTwoSinPowersClosedFormCorrected_holds_of_laws (InterpretationLaws.complexWithHeads E)).antiderivative_holds_of_no_integrals⟩

theorem rubi04_07_04Rule035TwoSinPowersTimesCosPowerClosedFormCorrected_holds_of_laws {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_04Rule035TwoSinPowersTimesCosPowerClosedFormCorrected.conditions rubi04_07_04Rule035TwoSinPowersTimesCosPowerClosedFormCorrected.body rubi04_07_04Rule035TwoSinPowersTimesCosPowerClosedFormCorrected.result rubi04_07_04Rule035TwoSinPowersTimesCosPowerClosedFormCorrected.integrals := by
  refine L.reduction_holds (derivative% rubi04_07_04Rule035TwoSinPowersTimesCosPowerClosedFormCorrected) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_04Rule035TwoSinPowersTimesCosPowerClosedFormCorrected, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨h1, ⟨b0, h2⟩, n1, h3⟩ := hc
  have hd : d = 2 * b := by field_simp at h2; linear_combination h2
  have hcd : c + d * x = 2 * (a + b * x) := by
    refine mul_left_cancel₀ b0 ?_
    linear_combination h1 + (a + b * x) * hd
  obtain ⟨⟨H1, H2⟩, H3⟩ := hF
  have s0 : P.powDefined (e * I.sin (a + b * x)) (m + -1 * 1) ∧ P.pow (e * I.sin (a + b * x)) (m + -1 * 1) = P.pow (e * I.sin (a + b * x)) (m) * (e * I.sin (a + b * x))⁻¹ := by
    have := L.pow_shift_int H1 (-1) (q := m + -1 * 1) (by push_cast; ring)
    simpa using this
  have s1 : P.powDefined (e * I.sin (a + b * x)) (m + -1 * 1 + -1) ∧ P.pow (e * I.sin (a + b * x)) (m + -1 * 1 + -1) = P.pow (e * I.sin (a + b * x)) (m) * (e * I.sin (a + b * x)) ^ (-2 : ℤ) := by
    have := L.pow_shift_int H1 (-2) (q := m + -1 * 1 + -1) (by push_cast; ring)
    simpa using this
  have t0 : P.powDefined (f * I.cos (a + b * x)) (n + 1) ∧ P.pow (f * I.cos (a + b * x)) (n + 1) = P.pow (f * I.cos (a + b * x)) (n) * (f * I.cos (a + b * x)) := by
    have := L.pow_shift_int H2 (1) (q := n + 1) (by push_cast; ring)
    simpa using this
  have r0 : P.powDefined (g * I.sin (c + d * x)) (p + -1) ∧ P.pow (g * I.sin (c + d * x)) (p + -1) = P.pow (g * I.sin (c + d * x)) (p) * (g * I.sin (c + d * x))⁻¹ := by
    have := L.pow_shift_int H3 (-1) (q := p + -1) (by push_cast; ring)
    simpa using this
  have a0 := L.pow.ne_zero _ _ H1; have a1 := L.pow.ne_zero _ _ H2; have a2 := L.pow.ne_zero _ _ H3
  have w0 : (n + 1 + -1 : 𝕜) = n := by ring
  simp only [w0, s0.1, s0.2, s1.1, s1.2, t0.1, t0.2, r0.1, r0.2, H1, H2, H3, true_and]
  obtain ⟨e0, u0⟩ := mul_ne_zero_iff.1 a0; obtain ⟨f0, v0⟩ := mul_ne_zero_iff.1 a1; obtain ⟨g0, y0⟩ := mul_ne_zero_iff.1 a2
  have sq := L.fn.sq (a + b * x)
  have hs : I.sin (c + d * x) = 2 * I.sin (a + b * x) * I.cos (a + b * x) := by rw [hcd, L.fn.sin_two]
  have hc2 : I.cos (c + d * x) = 1 - 2 * I.sin (a + b * x) ^ 2 := by rw [hcd, L.fn.cos_two]
  generalize P.pow (e * I.sin (a + b * x)) m = X0
  generalize P.pow (f * I.cos (a + b * x)) n = X1
  generalize P.pow (g * I.sin (c + d * x)) p = X2
  rw [hs] at y0 ⊢
  rw [hc2]
  generalize I.sin (a + b * x) = S at *
  generalize I.cos (a + b * x) = C at *
  obtain rfl : p = 1 - m := by linear_combination h3
  subst hd
  refine ⟨by simp only [ne_eq, mul_eq_zero, not_or, OfNat.ofNat_ne_zero, not_false_eq_true, true_and]; tauto, ?_⟩
  field_simp
  grind

theorem rubi04_07_04Rule035TwoSinPowersTimesCosPowerClosedFormCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_04Rule035TwoSinPowersTimesCosPowerClosedFormCorrected.heads rubi04_07_04Rule035TwoSinPowersTimesCosPowerClosedFormCorrected .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_04Rule035TwoSinPowersTimesCosPowerClosedFormCorrected.heads], fun E _ => (rubi04_07_04Rule035TwoSinPowersTimesCosPowerClosedFormCorrected_holds_of_laws (InterpretationLaws.realWithHeads E)).antiderivative_holds_of_no_integrals⟩

theorem rubi04_07_04Rule035TwoSinPowersTimesCosPowerClosedFormCorrected_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_04Rule035TwoSinPowersTimesCosPowerClosedFormCorrected.heads rubi04_07_04Rule035TwoSinPowersTimesCosPowerClosedFormCorrected .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_04Rule035TwoSinPowersTimesCosPowerClosedFormCorrected.heads], fun E _ => (rubi04_07_04Rule035TwoSinPowersTimesCosPowerClosedFormCorrected_holds_of_laws (InterpretationLaws.complexWithHeads E)).antiderivative_holds_of_no_integrals⟩

theorem rubi04_07_04Rule047CosPowerTimesTwoSinPowersReduction_holds_of_laws {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_04Rule047CosPowerTimesTwoSinPowersReduction.conditions rubi04_07_04Rule047CosPowerTimesTwoSinPowersReduction.body rubi04_07_04Rule047CosPowerTimesTwoSinPowersReduction.result rubi04_07_04Rule047CosPowerTimesTwoSinPowersReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_07_04Rule047CosPowerTimesTwoSinPowersReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_04Rule047CosPowerTimesTwoSinPowersReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨h1, ⟨b0, h2⟩, n1⟩ := hc
  have hd : d = 2 * b := by field_simp at h2; linear_combination h2
  have hcd : c + d * x = 2 * (a + b * x) := by
    refine mul_left_cancel₀ b0 ?_
    linear_combination h1 + (a + b * x) * hd
  obtain ⟨⟨H1, H2⟩, H3⟩ := hF
  have s0 : P.powDefined (e * I.cos (a + b * x)) (m + 1) ∧ P.pow (e * I.cos (a + b * x)) (m + 1) = P.pow (e * I.cos (a + b * x)) (m) * (e * I.cos (a + b * x)) := by
    have := L.pow_shift_int H1 (1) (q := m + 1) (by push_cast; ring)
    simpa using this
  have t0 : P.powDefined (f * I.sin (a + b * x)) (n + 1) ∧ P.pow (f * I.sin (a + b * x)) (n + 1) = P.pow (f * I.sin (a + b * x)) (n) * (f * I.sin (a + b * x)) := by
    have := L.pow_shift_int H2 (1) (q := n + 1) (by push_cast; ring)
    simpa using this
  have t1 : P.powDefined (f * I.sin (a + b * x)) (n + -1 * 1) ∧ P.pow (f * I.sin (a + b * x)) (n + -1 * 1) = P.pow (f * I.sin (a + b * x)) (n) * (f * I.sin (a + b * x))⁻¹ := by
    have := L.pow_shift_int H2 (-1) (q := n + -1 * 1) (by push_cast; ring)
    simpa using this
  have r0 : P.powDefined (g * I.sin (c + d * x)) (p + 1) ∧ P.pow (g * I.sin (c + d * x)) (p + 1) = P.pow (g * I.sin (c + d * x)) (p) * (g * I.sin (c + d * x)) := by
    have := L.pow_shift_int H3 (1) (q := p + 1) (by push_cast; ring)
    simpa using this
  have r1 : P.powDefined (g * I.sin (c + d * x)) (p + -1) ∧ P.pow (g * I.sin (c + d * x)) (p + -1) = P.pow (g * I.sin (c + d * x)) (p) * (g * I.sin (c + d * x))⁻¹ := by
    have := L.pow_shift_int H3 (-1) (q := p + -1) (by push_cast; ring)
    simpa using this
  have a0 := L.pow.ne_zero _ _ H1; have a1 := L.pow.ne_zero _ _ H2; have a2 := L.pow.ne_zero _ _ H3
  have w0 : (n + 1 + -1 : 𝕜) = n := by ring
  have w1 : (m + 1 + -1 : 𝕜) = m := by ring
  simp only [w0, w1, s0.1, s0.2, t0.1, t0.2, t1.1, t1.2, r0.1, r0.2, r1.1, r1.2, H1, H2, H3, true_and]
  obtain ⟨e0, u0⟩ := mul_ne_zero_iff.1 a0; obtain ⟨f0, v0⟩ := mul_ne_zero_iff.1 a1; obtain ⟨g0, y0⟩ := mul_ne_zero_iff.1 a2
  have sq := L.fn.sq (a + b * x)
  have hs : I.sin (c + d * x) = 2 * I.sin (a + b * x) * I.cos (a + b * x) := by rw [hcd, L.fn.sin_two]
  have hc2 : I.cos (c + d * x) = 1 - 2 * I.sin (a + b * x) ^ 2 := by rw [hcd, L.fn.cos_two]
  generalize P.pow (e * I.cos (a + b * x)) m = X0
  generalize P.pow (f * I.sin (a + b * x)) n = X1
  generalize P.pow (g * I.sin (c + d * x)) p = X2
  rw [hs] at y0 ⊢
  rw [hc2]
  generalize I.sin (a + b * x) = S at *
  generalize I.cos (a + b * x) = C at *
  subst hd
  refine ⟨by simp only [ne_eq, mul_eq_zero, not_or, OfNat.ofNat_ne_zero, not_false_eq_true, true_and]; tauto, ?_⟩
  field_simp
  grind

theorem rubi04_07_04Rule047CosPowerTimesTwoSinPowersReduction_holds_real : rubi04_07_04Rule047CosPowerTimesTwoSinPowersReduction.HoldsForAllExponents .real := rubi04_07_04Rule047CosPowerTimesTwoSinPowersReduction_holds_of_laws InterpretationLaws.real

theorem rubi04_07_04Rule047CosPowerTimesTwoSinPowersReduction_holds_complex : rubi04_07_04Rule047CosPowerTimesTwoSinPowersReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_07_04Rule047CosPowerTimesTwoSinPowersReduction_holds_of_laws InterpretationLaws.complex

theorem rubi04_07_04Rule048TwoSinPowersTimesCosPowerReduction_holds_of_laws {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_04Rule048TwoSinPowersTimesCosPowerReduction.conditions rubi04_07_04Rule048TwoSinPowersTimesCosPowerReduction.body rubi04_07_04Rule048TwoSinPowersTimesCosPowerReduction.result rubi04_07_04Rule048TwoSinPowersTimesCosPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_07_04Rule048TwoSinPowersTimesCosPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_04Rule048TwoSinPowersTimesCosPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨h1, ⟨b0, h2⟩, n1⟩ := hc
  have hd : d = 2 * b := by field_simp at h2; linear_combination h2
  have hcd : c + d * x = 2 * (a + b * x) := by
    refine mul_left_cancel₀ b0 ?_
    linear_combination h1 + (a + b * x) * hd
  obtain ⟨⟨H1, H2⟩, H3⟩ := hF
  have s0 : P.powDefined (e * I.sin (a + b * x)) (m + 1) ∧ P.pow (e * I.sin (a + b * x)) (m + 1) = P.pow (e * I.sin (a + b * x)) (m) * (e * I.sin (a + b * x)) := by
    have := L.pow_shift_int H1 (1) (q := m + 1) (by push_cast; ring)
    simpa using this
  have t0 : P.powDefined (f * I.cos (a + b * x)) (n + 1) ∧ P.pow (f * I.cos (a + b * x)) (n + 1) = P.pow (f * I.cos (a + b * x)) (n) * (f * I.cos (a + b * x)) := by
    have := L.pow_shift_int H2 (1) (q := n + 1) (by push_cast; ring)
    simpa using this
  have t1 : P.powDefined (f * I.cos (a + b * x)) (n + -1 * 1) ∧ P.pow (f * I.cos (a + b * x)) (n + -1 * 1) = P.pow (f * I.cos (a + b * x)) (n) * (f * I.cos (a + b * x))⁻¹ := by
    have := L.pow_shift_int H2 (-1) (q := n + -1 * 1) (by push_cast; ring)
    simpa using this
  have r0 : P.powDefined (g * I.sin (c + d * x)) (p + 1) ∧ P.pow (g * I.sin (c + d * x)) (p + 1) = P.pow (g * I.sin (c + d * x)) (p) * (g * I.sin (c + d * x)) := by
    have := L.pow_shift_int H3 (1) (q := p + 1) (by push_cast; ring)
    simpa using this
  have r1 : P.powDefined (g * I.sin (c + d * x)) (p + -1) ∧ P.pow (g * I.sin (c + d * x)) (p + -1) = P.pow (g * I.sin (c + d * x)) (p) * (g * I.sin (c + d * x))⁻¹ := by
    have := L.pow_shift_int H3 (-1) (q := p + -1) (by push_cast; ring)
    simpa using this
  have a0 := L.pow.ne_zero _ _ H1; have a1 := L.pow.ne_zero _ _ H2; have a2 := L.pow.ne_zero _ _ H3
  have w0 : (n + 1 + -1 : 𝕜) = n := by ring
  have w1 : (m + 1 + -1 : 𝕜) = m := by ring
  simp only [w0, w1, s0.1, s0.2, t0.1, t0.2, t1.1, t1.2, r0.1, r0.2, r1.1, r1.2, H1, H2, H3, true_and]
  obtain ⟨e0, u0⟩ := mul_ne_zero_iff.1 a0; obtain ⟨f0, v0⟩ := mul_ne_zero_iff.1 a1; obtain ⟨g0, y0⟩ := mul_ne_zero_iff.1 a2
  have sq := L.fn.sq (a + b * x)
  have hs : I.sin (c + d * x) = 2 * I.sin (a + b * x) * I.cos (a + b * x) := by rw [hcd, L.fn.sin_two]
  have hc2 : I.cos (c + d * x) = 1 - 2 * I.sin (a + b * x) ^ 2 := by rw [hcd, L.fn.cos_two]
  generalize P.pow (e * I.sin (a + b * x)) m = X0
  generalize P.pow (f * I.cos (a + b * x)) n = X1
  generalize P.pow (g * I.sin (c + d * x)) p = X2
  rw [hs] at y0 ⊢
  rw [hc2]
  generalize I.sin (a + b * x) = S at *
  generalize I.cos (a + b * x) = C at *
  subst hd
  refine ⟨by simp only [ne_eq, mul_eq_zero, not_or, OfNat.ofNat_ne_zero, not_false_eq_true, true_and]; tauto, ?_⟩
  field_simp
  grind

theorem rubi04_07_04Rule048TwoSinPowersTimesCosPowerReduction_holds_real : rubi04_07_04Rule048TwoSinPowersTimesCosPowerReduction.HoldsForAllExponents .real := rubi04_07_04Rule048TwoSinPowersTimesCosPowerReduction_holds_of_laws InterpretationLaws.real

theorem rubi04_07_04Rule048TwoSinPowersTimesCosPowerReduction_holds_complex : rubi04_07_04Rule048TwoSinPowersTimesCosPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_07_04Rule048TwoSinPowersTimesCosPowerReduction_holds_of_laws InterpretationLaws.complex

end OSR.Rubi
