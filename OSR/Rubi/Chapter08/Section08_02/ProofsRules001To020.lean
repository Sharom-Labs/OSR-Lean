module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter08.Section08_02.StatedRules001To018OfPowersOfFresnelSAndFresnelC
public import OSR.Rubi.Chapter08.Section08_02.StatedRules019To034OfExpSinOrCosTimesPowersOfFresnelSAndFresnelC
public import OSR.Toolkit.ErrorIntegrals
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Rubi.Stated.Common
import OSR.Toolkit.ElementaryDerivatives
import OSR.Toolkit.HypergeometricIntegrals
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 8.2: proofs (core v2 layout, docs/core-v2.md)

`FresnelS` and `FresnelC` of `a + b x`: the functions themselves, their squares, and the products with a
power of `x`; over ℂ also their form in `Erf`. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- RUBI 8.2 #1, in any interpretation with these laws. -/
theorem rubi08_02Rule001FresnelSClosedForm_holds_of_laws (K : PowerDerivativeLaws I P) (C : TrigAndExpLaws I)
    (S : SignSymmetryLaws I) {G : 𝕜 → 𝕜} (hS : FresnelSHeadHasItsMeaning I G) :
    AntiderivativeHoldsForAllExponents I P "x" rubi08_02Rule001FresnelSClosedForm.conditions rubi08_02Rule001FresnelSClosedForm.body rubi08_02Rule001FresnelSClosedForm.result := by
  intro env hcs t hF
  simp [rubi08_02Rule001FresnelSClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hS.head, hS.dom, I.toInt?_eq,
    K.pow_neg_one, K.pow_two, pow_four_of_powerDerivativeLaws K, S.rootPi, S.rootPi_ne, S.pi_ne, C.exp_ne, two_ne_zero_of_trigAndExpLaws]
    at hcs hF ⊢
  generalize env "a" = a, env "b" = b at *
  have hb : b ≠ 0 := ‹_›
  have hu := hasDerivAt_const_add_const_mul (a := a) (b := b) (t := t)
  have hg := hS.comp hu
  have hw := (hu.fun_pow 2).const_mul (I.pi * 2⁻¹)
  have hc := cos_comp C hw
  refine ⟨by from_hyps, ?_⟩
  deriv_sum
  have hπ := S.pi_ne
  field_simp
  ring

/-- RUBI 8.2 #1, over ℝ. -/
theorem rubi08_02Rule001FresnelSClosedForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_02Rule001FresnelSClosedForm.heads rubi08_02Rule001FresnelSClosedForm .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_02Rule001FresnelSClosedForm.heads, Heads.fresnelS], fun E hE => rubi08_02Rule001FresnelSClosedForm_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E) (SignSymmetryLaws.real E)
    (FresnelSHeadHasItsMeaning.real (by simp [rubi08_02Rule001FresnelSClosedForm.heads]) hE)⟩

/-- RUBI 8.2 #1, over ℂ. -/
theorem rubi08_02Rule001FresnelSClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_02Rule001FresnelSClosedForm.heads rubi08_02Rule001FresnelSClosedForm .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_02Rule001FresnelSClosedForm.heads, Heads.fresnelS], fun E hE => rubi08_02Rule001FresnelSClosedForm_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E) (SignSymmetryLaws.complex E)
    (FresnelSHeadHasItsMeaning.complex (by simp [rubi08_02Rule001FresnelSClosedForm.heads]) hE)⟩

/-- RUBI 8.2 #2, in any interpretation with these laws. -/
theorem rubi08_02Rule002FresnelCClosedForm_holds_of_laws (K : PowerDerivativeLaws I P) (C : TrigAndExpLaws I)
    (S : SignSymmetryLaws I) {G : 𝕜 → 𝕜} (hC : FresnelCHeadHasItsMeaning I G) :
    AntiderivativeHoldsForAllExponents I P "x" rubi08_02Rule002FresnelCClosedForm.conditions rubi08_02Rule002FresnelCClosedForm.body rubi08_02Rule002FresnelCClosedForm.result := by
  intro env hcs t hF
  simp [rubi08_02Rule002FresnelCClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hC.head, hC.dom, I.toInt?_eq,
    K.pow_neg_one, K.pow_two, pow_four_of_powerDerivativeLaws K, S.rootPi, S.rootPi_ne, S.pi_ne, C.exp_ne, two_ne_zero_of_trigAndExpLaws]
    at hcs hF ⊢
  generalize env "a" = a, env "b" = b at *
  have hb : b ≠ 0 := ‹_›
  have hu := hasDerivAt_const_add_const_mul (a := a) (b := b) (t := t)
  have hg := hC.comp hu
  have hw := (hu.fun_pow 2).const_mul (I.pi * 2⁻¹)
  have hs := sin_comp C hw
  refine ⟨by from_hyps, ?_⟩
  deriv_sum
  have hπ := S.pi_ne
  field_simp
  ring

/-- RUBI 8.2 #2, over ℝ. -/
theorem rubi08_02Rule002FresnelCClosedForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_02Rule002FresnelCClosedForm.heads rubi08_02Rule002FresnelCClosedForm .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_02Rule002FresnelCClosedForm.heads, Heads.fresnelC], fun E hE => rubi08_02Rule002FresnelCClosedForm_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E) (SignSymmetryLaws.real E)
    (FresnelCHeadHasItsMeaning.real (by simp [rubi08_02Rule002FresnelCClosedForm.heads]) hE)⟩

/-- RUBI 8.2 #2, over ℂ. -/
theorem rubi08_02Rule002FresnelCClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_02Rule002FresnelCClosedForm.heads rubi08_02Rule002FresnelCClosedForm .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_02Rule002FresnelCClosedForm.heads, Heads.fresnelC], fun E hE => rubi08_02Rule002FresnelCClosedForm_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E) (SignSymmetryLaws.complex E)
    (FresnelCHeadHasItsMeaning.complex (by simp [rubi08_02Rule002FresnelCClosedForm.heads]) hE)⟩

/-- RUBI 8.2 #3, in any interpretation with these laws. -/
theorem rubi08_02Rule003FresnelSSquaredReduction_holds_of_laws (K : PowerDerivativeLaws I P) {G : 𝕜 → 𝕜} (hS : FresnelSHeadHasItsMeaning I G) :
    ReductionHoldsForAllExponents I P "x" rubi08_02Rule003FresnelSSquaredReduction.conditions rubi08_02Rule003FresnelSSquaredReduction.body rubi08_02Rule003FresnelSSquaredReduction.result rubi08_02Rule003FresnelSSquaredReduction.integrals := by
  intro env hcs t hF
  simp [rubi08_02Rule003FresnelSSquaredReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, hS.head, hS.dom, I.toInt?_eq,
    K.pow_neg_one, K.pow_two, pow_four_of_powerDerivativeLaws K, two_ne_zero_of_trigAndExpLaws]
    at hcs hF ⊢
  generalize env "a" = a, env "b" = b at *
  have hb : b ≠ 0 := ‹_›
  have hu := hasDerivAt_const_add_const_mul (a := a) (b := b) (t := t)
  have hg := hS.comp hu
  intro Φ H1
  refine ⟨by from_hyps, ?_⟩
  deriv_sum
  field_simp
  ring

/-- RUBI 8.2 #3, over ℝ. -/
theorem rubi08_02Rule003FresnelSSquaredReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_02Rule003FresnelSSquaredReduction.heads rubi08_02Rule003FresnelSSquaredReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_02Rule003FresnelSSquaredReduction.heads, Heads.fresnelS], fun E hE => rubi08_02Rule003FresnelSSquaredReduction_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (FresnelSHeadHasItsMeaning.real (by simp [rubi08_02Rule003FresnelSSquaredReduction.heads]) hE)⟩

/-- RUBI 8.2 #3, over ℂ. -/
theorem rubi08_02Rule003FresnelSSquaredReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_02Rule003FresnelSSquaredReduction.heads rubi08_02Rule003FresnelSSquaredReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_02Rule003FresnelSSquaredReduction.heads, Heads.fresnelS], fun E hE => rubi08_02Rule003FresnelSSquaredReduction_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (FresnelSHeadHasItsMeaning.complex (by simp [rubi08_02Rule003FresnelSSquaredReduction.heads]) hE)⟩

/-- RUBI 8.2 #4, in any interpretation with these laws. -/
theorem rubi08_02Rule004FresnelCSquaredReduction_holds_of_laws (K : PowerDerivativeLaws I P) {G : 𝕜 → 𝕜} (hC : FresnelCHeadHasItsMeaning I G) :
    ReductionHoldsForAllExponents I P "x" rubi08_02Rule004FresnelCSquaredReduction.conditions rubi08_02Rule004FresnelCSquaredReduction.body rubi08_02Rule004FresnelCSquaredReduction.result rubi08_02Rule004FresnelCSquaredReduction.integrals := by
  intro env hcs t hF
  simp [rubi08_02Rule004FresnelCSquaredReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, hC.head, hC.dom, I.toInt?_eq,
    K.pow_neg_one, K.pow_two, pow_four_of_powerDerivativeLaws K, two_ne_zero_of_trigAndExpLaws]
    at hcs hF ⊢
  generalize env "a" = a, env "b" = b at *
  have hb : b ≠ 0 := ‹_›
  have hu := hasDerivAt_const_add_const_mul (a := a) (b := b) (t := t)
  have hg := hC.comp hu
  intro Φ H1
  refine ⟨by from_hyps, ?_⟩
  deriv_sum
  field_simp
  ring

/-- RUBI 8.2 #4, over ℝ. -/
theorem rubi08_02Rule004FresnelCSquaredReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_02Rule004FresnelCSquaredReduction.heads rubi08_02Rule004FresnelCSquaredReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_02Rule004FresnelCSquaredReduction.heads, Heads.fresnelC], fun E hE => rubi08_02Rule004FresnelCSquaredReduction_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (FresnelCHeadHasItsMeaning.real (by simp [rubi08_02Rule004FresnelCSquaredReduction.heads]) hE)⟩

/-- RUBI 8.2 #4, over ℂ. -/
theorem rubi08_02Rule004FresnelCSquaredReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_02Rule004FresnelCSquaredReduction.heads rubi08_02Rule004FresnelCSquaredReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_02Rule004FresnelCSquaredReduction.heads, Heads.fresnelC], fun E hE => rubi08_02Rule004FresnelCSquaredReduction_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (FresnelCHeadHasItsMeaning.complex (by simp [rubi08_02Rule004FresnelCSquaredReduction.heads]) hE)⟩

/-- RUBI 8.2 #7, in any interpretation with these laws. -/
theorem rubi08_02Rule007FresnelSOverXExpansion_holds_of_laws (K : PowerDerivativeLaws I P)
    (S : SignSymmetryLaws I) {G0 G1 : 𝕜 → 𝕜} (hE : ErfHeadHasItsMeaning I G0) (hS : FresnelSHeadHasItsMeaning I G1) {ι : 𝕜}
    (hi : I.ext.head ⟨"nums1", "i"⟩ [] = ι) (hid : I.ext.headDefined ⟨"nums1", "i"⟩ [])
    (hconv : ∀ z, G1 z = (1 + ι) * 4⁻¹ * G0 (I.root I.pi 2 * 2⁻¹ * (1 + ι) * z) +
      (1 + -ι) * 4⁻¹ * G0 (I.root I.pi 2 * 2⁻¹ * (1 + -ι) * z)) :
    ReductionHoldsForAllExponents I P "x" rubi08_02Rule007FresnelSOverXExpansion.conditions rubi08_02Rule007FresnelSOverXExpansion.body rubi08_02Rule007FresnelSOverXExpansion.result rubi08_02Rule007FresnelSOverXExpansion.integrals := by
  intro env hcs t hF
  simp [rubi08_02Rule007FresnelSOverXExpansion, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, hE.head, hE.dom, hS.head, hS.dom, hi, hid, I.toInt?_eq,
    K.pow_neg_one, K.pow_two, pow_four_of_powerDerivativeLaws K, S.rootPi, S.rootPi_ne, S.pi_ne, two_ne_zero_of_trigAndExpLaws]
    at hcs hF ⊢
  generalize env "b" = b at *
  refine ⟨hF, fun Φ H1 H2 => ?_⟩
  deriv_sum
  rw [hconv, show I.root I.pi 2 * 2⁻¹ * (1 + ι) * (b * t) = I.root I.pi 2 * 2⁻¹ * (1 + ι) * b * t by ring,
    show I.root I.pi 2 * 2⁻¹ * (1 + -ι) * (b * t) =
      I.root I.pi 2 * 2⁻¹ * (1 + -ι) * b * t by ring]
  ring

/-- RUBI 8.2 #7, over ℂ. -/
theorem rubi08_02Rule007FresnelSOverXExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_02Rule007FresnelSOverXExpansion.heads rubi08_02Rule007FresnelSOverXExpansion .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_02Rule007FresnelSOverXExpansion.heads, Heads.imaginaryUnit, Heads.erf, Heads.fresnelS], fun E hE => rubi08_02Rule007FresnelSOverXExpansion_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (SignSymmetryLaws.complex E)
    (ErfHeadHasItsMeaning.complex (by simp [rubi08_02Rule007FresnelSOverXExpansion.heads]) hE) (FresnelSHeadHasItsMeaning.complex (by simp [rubi08_02Rule007FresnelSOverXExpansion.heads]) hE) (imaginaryUnit_complex (by simp [rubi08_02Rule007FresnelSOverXExpansion.heads]) hE).1 (imaginaryUnit_complex (by simp [rubi08_02Rule007FresnelSOverXExpansion.heads]) hE).2 (complexFresnelS_erf _)⟩

/-- RUBI 8.2 #8, in any interpretation with these laws. -/
theorem rubi08_02Rule008FresnelCOverXExpansion_holds_of_laws (K : PowerDerivativeLaws I P)
    (S : SignSymmetryLaws I) {G0 G1 : 𝕜 → 𝕜} (hE : ErfHeadHasItsMeaning I G0) (hC : FresnelCHeadHasItsMeaning I G1) {ι : 𝕜}
    (hi : I.ext.head ⟨"nums1", "i"⟩ [] = ι) (hid : I.ext.headDefined ⟨"nums1", "i"⟩ [])
    (hconv : ∀ z, G1 z = (1 + -ι) * 4⁻¹ * G0 (I.root I.pi 2 * 2⁻¹ * (1 + ι) * z) +
      (1 + ι) * 4⁻¹ * G0 (I.root I.pi 2 * 2⁻¹ * (1 + -ι) * z)) :
    ReductionHoldsForAllExponents I P "x" rubi08_02Rule008FresnelCOverXExpansion.conditions rubi08_02Rule008FresnelCOverXExpansion.body rubi08_02Rule008FresnelCOverXExpansion.result rubi08_02Rule008FresnelCOverXExpansion.integrals := by
  intro env hcs t hF
  simp [rubi08_02Rule008FresnelCOverXExpansion, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, hE.head, hE.dom, hC.head, hC.dom, hi, hid, I.toInt?_eq,
    K.pow_neg_one, K.pow_two, pow_four_of_powerDerivativeLaws K, S.rootPi, S.rootPi_ne, S.pi_ne, two_ne_zero_of_trigAndExpLaws]
    at hcs hF ⊢
  generalize env "b" = b at *
  refine ⟨hF, fun Φ H1 H2 => ?_⟩
  deriv_sum
  rw [hconv, show I.root I.pi 2 * 2⁻¹ * (1 + ι) * (b * t) = I.root I.pi 2 * 2⁻¹ * (1 + ι) * b * t by ring,
    show I.root I.pi 2 * 2⁻¹ * (1 + -ι) * (b * t) =
      I.root I.pi 2 * 2⁻¹ * (1 + -ι) * b * t by ring]
  ring

/-- RUBI 8.2 #8, over ℂ. -/
theorem rubi08_02Rule008FresnelCOverXExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_02Rule008FresnelCOverXExpansion.heads rubi08_02Rule008FresnelCOverXExpansion .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_02Rule008FresnelCOverXExpansion.heads, Heads.imaginaryUnit, Heads.erf, Heads.fresnelC], fun E hE => rubi08_02Rule008FresnelCOverXExpansion_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (SignSymmetryLaws.complex E)
    (ErfHeadHasItsMeaning.complex (by simp [rubi08_02Rule008FresnelCOverXExpansion.heads]) hE) (FresnelCHeadHasItsMeaning.complex (by simp [rubi08_02Rule008FresnelCOverXExpansion.heads]) hE) (imaginaryUnit_complex (by simp [rubi08_02Rule008FresnelCOverXExpansion.heads]) hE).1 (imaginaryUnit_complex (by simp [rubi08_02Rule008FresnelCOverXExpansion.heads]) hE).2 (complexFresnelC_erf _)⟩

/-- RUBI 8.2 #9, in any interpretation with these laws. -/
theorem rubi08_02Rule009XPowerTimesFresnelSReduction_holds_of_laws (K : PowerDerivativeLaws I P) {G : 𝕜 → 𝕜} (hS : FresnelSHeadHasItsMeaning I G) :
    ReductionHoldsForAllExponents I P "x" rubi08_02Rule009XPowerTimesFresnelSReduction.conditions rubi08_02Rule009XPowerTimesFresnelSReduction.body rubi08_02Rule009XPowerTimesFresnelSReduction.result rubi08_02Rule009XPowerTimesFresnelSReduction.integrals := by
  intro env hcs t hF
  simp [rubi08_02Rule009XPowerTimesFresnelSReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, hS.head, hS.dom, I.toInt?_eq,
    K.pow_neg_one, K.pow_two, pow_four_of_powerDerivativeLaws K, two_ne_zero_of_trigAndExpLaws]
    at hcs hF ⊢
  generalize env "d" = d, env "m" = m, env "b" = b at *
  casesm* _ ∧ _
  have hm : m + 1 ≠ 0 := fun e => ‹¬m = -1› (eq_neg_of_add_eq_zero_left e)
  have h1 := eventually_pow_defined_of_int_shift K 1 hF (show m + 1 = m + ((1 : ℤ) : 𝕜) by push_cast; rfl)
  have hp := K.hasDerivAt_const_mul_pow_sub_one h1.self_of_nhds
  rw [add_sub_cancel_right] at hp
  have hg := hS.comp (hasDerivAt_const_mul_self (b := b) (t := t))
  beta_reduce at hg
  rw [show I.pi * 2⁻¹ * (b * t) ^ 2 = I.pi * 2⁻¹ * b ^ 2 * t ^ 2 by ring] at hg
  refine ⟨h1, fun Φ H1 => ⟨by from_hyps, ?_⟩⟩
  deriv_sum
  field_simp
  ring

/-- RUBI 8.2 #9, over ℝ. -/
theorem rubi08_02Rule009XPowerTimesFresnelSReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_02Rule009XPowerTimesFresnelSReduction.heads rubi08_02Rule009XPowerTimesFresnelSReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_02Rule009XPowerTimesFresnelSReduction.heads, Heads.fresnelS], fun E hE => rubi08_02Rule009XPowerTimesFresnelSReduction_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (FresnelSHeadHasItsMeaning.real (by simp [rubi08_02Rule009XPowerTimesFresnelSReduction.heads]) hE)⟩

/-- RUBI 8.2 #9, over ℂ. -/
theorem rubi08_02Rule009XPowerTimesFresnelSReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_02Rule009XPowerTimesFresnelSReduction.heads rubi08_02Rule009XPowerTimesFresnelSReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_02Rule009XPowerTimesFresnelSReduction.heads, Heads.fresnelS], fun E hE => rubi08_02Rule009XPowerTimesFresnelSReduction_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (FresnelSHeadHasItsMeaning.complex (by simp [rubi08_02Rule009XPowerTimesFresnelSReduction.heads]) hE)⟩

/-- RUBI 8.2 #10, in any interpretation with these laws. -/
theorem rubi08_02Rule010XPowerTimesFresnelCReduction_holds_of_laws (K : PowerDerivativeLaws I P) {G : 𝕜 → 𝕜} (hC : FresnelCHeadHasItsMeaning I G) :
    ReductionHoldsForAllExponents I P "x" rubi08_02Rule010XPowerTimesFresnelCReduction.conditions rubi08_02Rule010XPowerTimesFresnelCReduction.body rubi08_02Rule010XPowerTimesFresnelCReduction.result rubi08_02Rule010XPowerTimesFresnelCReduction.integrals := by
  intro env hcs t hF
  simp [rubi08_02Rule010XPowerTimesFresnelCReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, hC.head, hC.dom, I.toInt?_eq,
    K.pow_neg_one, K.pow_two, pow_four_of_powerDerivativeLaws K, two_ne_zero_of_trigAndExpLaws]
    at hcs hF ⊢
  generalize env "d" = d, env "m" = m, env "b" = b at *
  casesm* _ ∧ _
  have hm : m + 1 ≠ 0 := fun e => ‹¬m = -1› (eq_neg_of_add_eq_zero_left e)
  have h1 := eventually_pow_defined_of_int_shift K 1 hF (show m + 1 = m + ((1 : ℤ) : 𝕜) by push_cast; rfl)
  have hp := K.hasDerivAt_const_mul_pow_sub_one h1.self_of_nhds
  rw [add_sub_cancel_right] at hp
  have hg := hC.comp (hasDerivAt_const_mul_self (b := b) (t := t))
  beta_reduce at hg
  rw [show I.pi * 2⁻¹ * (b * t) ^ 2 = I.pi * 2⁻¹ * b ^ 2 * t ^ 2 by ring] at hg
  refine ⟨h1, fun Φ H1 => ⟨by from_hyps, ?_⟩⟩
  deriv_sum
  field_simp
  ring

/-- RUBI 8.2 #10, over ℝ. -/
theorem rubi08_02Rule010XPowerTimesFresnelCReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_02Rule010XPowerTimesFresnelCReduction.heads rubi08_02Rule010XPowerTimesFresnelCReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_02Rule010XPowerTimesFresnelCReduction.heads, Heads.fresnelC], fun E hE => rubi08_02Rule010XPowerTimesFresnelCReduction_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (FresnelCHeadHasItsMeaning.real (by simp [rubi08_02Rule010XPowerTimesFresnelCReduction.heads]) hE)⟩

/-- RUBI 8.2 #10, over ℂ. -/
theorem rubi08_02Rule010XPowerTimesFresnelCReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_02Rule010XPowerTimesFresnelCReduction.heads rubi08_02Rule010XPowerTimesFresnelCReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_02Rule010XPowerTimesFresnelCReduction.heads, Heads.fresnelC], fun E hE => rubi08_02Rule010XPowerTimesFresnelCReduction_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (FresnelCHeadHasItsMeaning.complex (by simp [rubi08_02Rule010XPowerTimesFresnelCReduction.heads]) hE)⟩

/-- RUBI 8.2 #11, in any interpretation with these laws. -/
theorem rubi08_02Rule011LinearPowerTimesFresnelSReduction_holds_of_laws (K : PowerDerivativeLaws I P)
    (S : SignSymmetryLaws I) {G : 𝕜 → 𝕜} (hS : FresnelSHeadHasItsMeaning I G) :
    ReductionHoldsForAllExponents I P "x" rubi08_02Rule011LinearPowerTimesFresnelSReduction.conditions rubi08_02Rule011LinearPowerTimesFresnelSReduction.body rubi08_02Rule011LinearPowerTimesFresnelSReduction.result rubi08_02Rule011LinearPowerTimesFresnelSReduction.integrals := by
  intro env hcs t hF
  simp [rubi08_02Rule011LinearPowerTimesFresnelSReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, hS.head, hS.dom, I.toInt?_eq,
    K.pow_neg_one, K.pow_two, pow_four_of_powerDerivativeLaws K, S.rootPi, S.rootPi_ne, S.pi_ne, two_ne_zero_of_trigAndExpLaws]
    at hcs hF ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "a" = a, env "b" = b at *
  casesm* _ ∧ _
  have hm : m + 1 ≠ 0 := S.add_one_ne_zero_of_pos_or_lt_neg_one (.inl ‹_›)
  have h1 := eventually_pow_defined_of_int_shift K 1 hF (show m + 1 = m + ((1 : ℤ) : 𝕜) by push_cast; rfl)
  have hp := K.hasDerivAt_affine_pow_sub_one h1.self_of_nhds
  rw [add_sub_cancel_right] at hp
  have hg := hS.comp (hasDerivAt_const_add_const_mul (a := a) (b := b) (t := t))
  refine ⟨h1, fun Φ H1 => ⟨by from_hyps, ?_⟩⟩
  deriv_sum
  field_simp
  ring

/-- RUBI 8.2 #11, over ℝ. -/
theorem rubi08_02Rule011LinearPowerTimesFresnelSReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_02Rule011LinearPowerTimesFresnelSReduction.heads rubi08_02Rule011LinearPowerTimesFresnelSReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_02Rule011LinearPowerTimesFresnelSReduction.heads, Heads.fresnelS], fun E hE => rubi08_02Rule011LinearPowerTimesFresnelSReduction_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (SignSymmetryLaws.real E)
    (FresnelSHeadHasItsMeaning.real (by simp [rubi08_02Rule011LinearPowerTimesFresnelSReduction.heads]) hE)⟩

/-- RUBI 8.2 #11, over ℂ. -/
theorem rubi08_02Rule011LinearPowerTimesFresnelSReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_02Rule011LinearPowerTimesFresnelSReduction.heads rubi08_02Rule011LinearPowerTimesFresnelSReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_02Rule011LinearPowerTimesFresnelSReduction.heads, Heads.fresnelS], fun E hE => rubi08_02Rule011LinearPowerTimesFresnelSReduction_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (SignSymmetryLaws.complex E)
    (FresnelSHeadHasItsMeaning.complex (by simp [rubi08_02Rule011LinearPowerTimesFresnelSReduction.heads]) hE)⟩

/-- RUBI 8.2 #12, in any interpretation with these laws. -/
theorem rubi08_02Rule012LinearPowerTimesFresnelCReduction_holds_of_laws (K : PowerDerivativeLaws I P)
    (S : SignSymmetryLaws I) {G : 𝕜 → 𝕜} (hC : FresnelCHeadHasItsMeaning I G) :
    ReductionHoldsForAllExponents I P "x" rubi08_02Rule012LinearPowerTimesFresnelCReduction.conditions rubi08_02Rule012LinearPowerTimesFresnelCReduction.body rubi08_02Rule012LinearPowerTimesFresnelCReduction.result rubi08_02Rule012LinearPowerTimesFresnelCReduction.integrals := by
  intro env hcs t hF
  simp [rubi08_02Rule012LinearPowerTimesFresnelCReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, hC.head, hC.dom, I.toInt?_eq,
    K.pow_neg_one, K.pow_two, pow_four_of_powerDerivativeLaws K, S.rootPi, S.rootPi_ne, S.pi_ne, two_ne_zero_of_trigAndExpLaws]
    at hcs hF ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "a" = a, env "b" = b at *
  casesm* _ ∧ _
  have hm : m + 1 ≠ 0 := S.add_one_ne_zero_of_pos_or_lt_neg_one (.inl ‹_›)
  have h1 := eventually_pow_defined_of_int_shift K 1 hF (show m + 1 = m + ((1 : ℤ) : 𝕜) by push_cast; rfl)
  have hp := K.hasDerivAt_affine_pow_sub_one h1.self_of_nhds
  rw [add_sub_cancel_right] at hp
  have hg := hC.comp (hasDerivAt_const_add_const_mul (a := a) (b := b) (t := t))
  refine ⟨h1, fun Φ H1 => ⟨by from_hyps, ?_⟩⟩
  deriv_sum
  field_simp
  ring

/-- RUBI 8.2 #12, over ℝ. -/
theorem rubi08_02Rule012LinearPowerTimesFresnelCReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_02Rule012LinearPowerTimesFresnelCReduction.heads rubi08_02Rule012LinearPowerTimesFresnelCReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_02Rule012LinearPowerTimesFresnelCReduction.heads, Heads.fresnelC], fun E hE => rubi08_02Rule012LinearPowerTimesFresnelCReduction_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (SignSymmetryLaws.real E)
    (FresnelCHeadHasItsMeaning.real (by simp [rubi08_02Rule012LinearPowerTimesFresnelCReduction.heads]) hE)⟩

/-- RUBI 8.2 #12, over ℂ. -/
theorem rubi08_02Rule012LinearPowerTimesFresnelCReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_02Rule012LinearPowerTimesFresnelCReduction.heads rubi08_02Rule012LinearPowerTimesFresnelCReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_02Rule012LinearPowerTimesFresnelCReduction.heads, Heads.fresnelC], fun E hE => rubi08_02Rule012LinearPowerTimesFresnelCReduction_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (SignSymmetryLaws.complex E)
    (FresnelCHeadHasItsMeaning.complex (by simp [rubi08_02Rule012LinearPowerTimesFresnelCReduction.heads]) hE)⟩

/-- RUBI 8.2 #13, in any interpretation with these laws. -/
theorem rubi08_02Rule013XPowerTimesFresnelSSquaredReduction_holds_of_laws (K : PowerDerivativeLaws I P) {G : 𝕜 → 𝕜} (hS : FresnelSHeadHasItsMeaning I G) :
    ReductionHoldsForAllExponents I P "x" rubi08_02Rule013XPowerTimesFresnelSSquaredReduction.conditions rubi08_02Rule013XPowerTimesFresnelSSquaredReduction.body rubi08_02Rule013XPowerTimesFresnelSSquaredReduction.result rubi08_02Rule013XPowerTimesFresnelSSquaredReduction.integrals := by
  intro env hcs t hF
  simp [rubi08_02Rule013XPowerTimesFresnelSSquaredReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, hS.head, hS.dom, I.toInt?_eq,
    K.pow_neg_one, K.pow_two, pow_four_of_powerDerivativeLaws K, two_ne_zero_of_trigAndExpLaws]
    at hcs hF ⊢
  generalize env "m" = m, env "b" = b at *
  casesm* _ ∧ _
  have hm : m + 1 ≠ 0 := fun e => ‹¬m = -1› (eq_neg_of_add_eq_zero_left e)
  have h1 := eventually_pow_defined_of_int_shift K 1 hF (show m + 1 = m + ((1 : ℤ) : 𝕜) by push_cast; rfl)
  have hp := K.hasDerivAt_pow_sub_one h1.self_of_nhds
  rw [add_sub_cancel_right] at hp
  have hg := hS.comp (hasDerivAt_const_mul_self (b := b) (t := t))
  beta_reduce at hg
  rw [show I.pi * 2⁻¹ * (b * t) ^ 2 = I.pi * 2⁻¹ * b ^ 2 * t ^ 2 by ring] at hg
  refine ⟨h1, fun Φ H1 => ⟨by from_hyps, ?_⟩⟩
  deriv_sum
  field_simp
  ring

/-- RUBI 8.2 #13, over ℝ. -/
theorem rubi08_02Rule013XPowerTimesFresnelSSquaredReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_02Rule013XPowerTimesFresnelSSquaredReduction.heads rubi08_02Rule013XPowerTimesFresnelSSquaredReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_02Rule013XPowerTimesFresnelSSquaredReduction.heads, Heads.fresnelS], fun E hE => rubi08_02Rule013XPowerTimesFresnelSSquaredReduction_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (FresnelSHeadHasItsMeaning.real (by simp [rubi08_02Rule013XPowerTimesFresnelSSquaredReduction.heads]) hE)⟩

/-- RUBI 8.2 #13, over ℂ. -/
theorem rubi08_02Rule013XPowerTimesFresnelSSquaredReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_02Rule013XPowerTimesFresnelSSquaredReduction.heads rubi08_02Rule013XPowerTimesFresnelSSquaredReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_02Rule013XPowerTimesFresnelSSquaredReduction.heads, Heads.fresnelS], fun E hE => rubi08_02Rule013XPowerTimesFresnelSSquaredReduction_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (FresnelSHeadHasItsMeaning.complex (by simp [rubi08_02Rule013XPowerTimesFresnelSSquaredReduction.heads]) hE)⟩

/-- RUBI 8.2 #14, in any interpretation with these laws. -/
theorem rubi08_02Rule014XPowerTimesFresnelCSquaredReduction_holds_of_laws (K : PowerDerivativeLaws I P) {G : 𝕜 → 𝕜} (hC : FresnelCHeadHasItsMeaning I G) :
    ReductionHoldsForAllExponents I P "x" rubi08_02Rule014XPowerTimesFresnelCSquaredReduction.conditions rubi08_02Rule014XPowerTimesFresnelCSquaredReduction.body rubi08_02Rule014XPowerTimesFresnelCSquaredReduction.result rubi08_02Rule014XPowerTimesFresnelCSquaredReduction.integrals := by
  intro env hcs t hF
  simp [rubi08_02Rule014XPowerTimesFresnelCSquaredReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, hC.head, hC.dom, I.toInt?_eq,
    K.pow_neg_one, K.pow_two, pow_four_of_powerDerivativeLaws K, two_ne_zero_of_trigAndExpLaws]
    at hcs hF ⊢
  generalize env "m" = m, env "b" = b at *
  casesm* _ ∧ _
  have hm : m + 1 ≠ 0 := fun e => ‹¬m = -1› (eq_neg_of_add_eq_zero_left e)
  have h1 := eventually_pow_defined_of_int_shift K 1 hF (show m + 1 = m + ((1 : ℤ) : 𝕜) by push_cast; rfl)
  have hp := K.hasDerivAt_pow_sub_one h1.self_of_nhds
  rw [add_sub_cancel_right] at hp
  have hg := hC.comp (hasDerivAt_const_mul_self (b := b) (t := t))
  beta_reduce at hg
  rw [show I.pi * 2⁻¹ * (b * t) ^ 2 = I.pi * 2⁻¹ * b ^ 2 * t ^ 2 by ring] at hg
  refine ⟨h1, fun Φ H1 => ⟨by from_hyps, ?_⟩⟩
  deriv_sum
  field_simp
  ring

/-- RUBI 8.2 #14, over ℝ. -/
theorem rubi08_02Rule014XPowerTimesFresnelCSquaredReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_02Rule014XPowerTimesFresnelCSquaredReduction.heads rubi08_02Rule014XPowerTimesFresnelCSquaredReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_02Rule014XPowerTimesFresnelCSquaredReduction.heads, Heads.fresnelC], fun E hE => rubi08_02Rule014XPowerTimesFresnelCSquaredReduction_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (FresnelCHeadHasItsMeaning.real (by simp [rubi08_02Rule014XPowerTimesFresnelCSquaredReduction.heads]) hE)⟩

/-- RUBI 8.2 #14, over ℂ. -/
theorem rubi08_02Rule014XPowerTimesFresnelCSquaredReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_02Rule014XPowerTimesFresnelCSquaredReduction.heads rubi08_02Rule014XPowerTimesFresnelCSquaredReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_02Rule014XPowerTimesFresnelCSquaredReduction.heads, Heads.fresnelC], fun E hE => rubi08_02Rule014XPowerTimesFresnelCSquaredReduction_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (FresnelCHeadHasItsMeaning.complex (by simp [rubi08_02Rule014XPowerTimesFresnelCSquaredReduction.heads]) hE)⟩

omit [CharZero 𝕜] in
/-- RUBI 8.2 #15, in any interpretation with these laws. -/
theorem rubi08_02Rule015LinearPowerTimesFresnelSSquaredSubstitution_holds_of_laws (K : PowerDerivativeLaws I P) {G : 𝕜 → 𝕜} (hS : FresnelSHeadHasItsMeaning I G) :
    SubstitutionHoldsForAllExponents I P "x" rubi08_02Rule015LinearPowerTimesFresnelSSquaredSubstitution.conditions rubi08_02Rule015LinearPowerTimesFresnelSSquaredSubstitution.body rubi08_02Rule015LinearPowerTimesFresnelSSquaredSubstitution.result rubi08_02Rule015LinearPowerTimesFresnelSSquaredSubstitution.integrals rubi08_02Rule015LinearPowerTimesFresnelSSquaredSubstitution.substs := by
  intro env hcs t hF
  simp [rubi08_02Rule015LinearPowerTimesFresnelSSquaredSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers, hS.head, hS.dom, I.toInt?_eq,
    K.pow_neg_one, K.pow_two, pow_four_of_powerDerivativeLaws K, two_ne_zero_of_trigAndExpLaws]
    at hcs hF ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "a" = a, env "b" = b at *
  casesm* _ ∧ _
  obtain ⟨n, rfl⟩ := ‹∃ n : ℤ, m = n›
  have hb : b ≠ 0 := ‹_›
  have hx := K.ne_zero _ _ hF.self_of_nhds
  have e : b * c + -(a * d) + d * (a + b * t) = b * (c + d * t) := by ring
  have e1 : ((n : 𝕜) + 1) = ((n + 1 : ℤ) : 𝕜) := by push_cast; rfl
  refine ⟨K.defined_affine_nhds (K.int_defined _ _ (e ▸ mul_ne_zero hb hx)), fun Φ H1 =>
    ⟨⟨e1 ▸ K.int_defined _ _ hb, .inl ?_⟩, ?_⟩⟩
  · rw [e1, K.pow_int]; exact zpow_ne_zero _ hb
  have H := (H1.comp t hasDerivAt_const_add_const_mul).const_mul (P.pow b (n + 1))⁻¹
  refine H.congr_deriv ?_
  rw [e, e1, K.pow_int, K.pow_int, K.pow_int, mul_zpow, zpow_add_one₀ hb]
  have h3 := zpow_ne_zero n hb
  field_simp

/-- RUBI 8.2 #15, over ℝ. -/
theorem rubi08_02Rule015LinearPowerTimesFresnelSSquaredSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_02Rule015LinearPowerTimesFresnelSSquaredSubstitution.heads rubi08_02Rule015LinearPowerTimesFresnelSSquaredSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_02Rule015LinearPowerTimesFresnelSSquaredSubstitution.heads, Heads.fresnelS], fun E hE => rubi08_02Rule015LinearPowerTimesFresnelSSquaredSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (FresnelSHeadHasItsMeaning.real (by simp [rubi08_02Rule015LinearPowerTimesFresnelSSquaredSubstitution.heads]) hE)⟩

/-- RUBI 8.2 #15, over ℂ. -/
theorem rubi08_02Rule015LinearPowerTimesFresnelSSquaredSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_02Rule015LinearPowerTimesFresnelSSquaredSubstitution.heads rubi08_02Rule015LinearPowerTimesFresnelSSquaredSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_02Rule015LinearPowerTimesFresnelSSquaredSubstitution.heads, Heads.fresnelS], fun E hE => rubi08_02Rule015LinearPowerTimesFresnelSSquaredSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (FresnelSHeadHasItsMeaning.complex (by simp [rubi08_02Rule015LinearPowerTimesFresnelSSquaredSubstitution.heads]) hE)⟩

omit [CharZero 𝕜] in
/-- RUBI 8.2 #16, in any interpretation with these laws. -/
theorem rubi08_02Rule016LinearPowerTimesFresnelCSquaredSubstitution_holds_of_laws (K : PowerDerivativeLaws I P) {G : 𝕜 → 𝕜} (hC : FresnelCHeadHasItsMeaning I G) :
    SubstitutionHoldsForAllExponents I P "x" rubi08_02Rule016LinearPowerTimesFresnelCSquaredSubstitution.conditions rubi08_02Rule016LinearPowerTimesFresnelCSquaredSubstitution.body rubi08_02Rule016LinearPowerTimesFresnelCSquaredSubstitution.result rubi08_02Rule016LinearPowerTimesFresnelCSquaredSubstitution.integrals rubi08_02Rule016LinearPowerTimesFresnelCSquaredSubstitution.substs := by
  intro env hcs t hF
  simp [rubi08_02Rule016LinearPowerTimesFresnelCSquaredSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers, hC.head, hC.dom, I.toInt?_eq,
    K.pow_neg_one, K.pow_two, pow_four_of_powerDerivativeLaws K, two_ne_zero_of_trigAndExpLaws]
    at hcs hF ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "a" = a, env "b" = b at *
  casesm* _ ∧ _
  obtain ⟨n, rfl⟩ := ‹∃ n : ℤ, m = n›
  have hb : b ≠ 0 := ‹_›
  have hx := K.ne_zero _ _ hF.self_of_nhds
  have e : b * c + -(a * d) + d * (a + b * t) = b * (c + d * t) := by ring
  have e1 : ((n : 𝕜) + 1) = ((n + 1 : ℤ) : 𝕜) := by push_cast; rfl
  refine ⟨K.defined_affine_nhds (K.int_defined _ _ (e ▸ mul_ne_zero hb hx)), fun Φ H1 =>
    ⟨⟨e1 ▸ K.int_defined _ _ hb, .inl ?_⟩, ?_⟩⟩
  · rw [e1, K.pow_int]; exact zpow_ne_zero _ hb
  have H := (H1.comp t hasDerivAt_const_add_const_mul).const_mul (P.pow b (n + 1))⁻¹
  refine H.congr_deriv ?_
  rw [e, e1, K.pow_int, K.pow_int, K.pow_int, mul_zpow, zpow_add_one₀ hb]
  have h3 := zpow_ne_zero n hb
  field_simp

/-- RUBI 8.2 #16, over ℝ. -/
theorem rubi08_02Rule016LinearPowerTimesFresnelCSquaredSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_02Rule016LinearPowerTimesFresnelCSquaredSubstitution.heads rubi08_02Rule016LinearPowerTimesFresnelCSquaredSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_02Rule016LinearPowerTimesFresnelCSquaredSubstitution.heads, Heads.fresnelC], fun E hE => rubi08_02Rule016LinearPowerTimesFresnelCSquaredSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (FresnelCHeadHasItsMeaning.real (by simp [rubi08_02Rule016LinearPowerTimesFresnelCSquaredSubstitution.heads]) hE)⟩

/-- RUBI 8.2 #16, over ℂ. -/
theorem rubi08_02Rule016LinearPowerTimesFresnelCSquaredSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_02Rule016LinearPowerTimesFresnelCSquaredSubstitution.heads rubi08_02Rule016LinearPowerTimesFresnelCSquaredSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_02Rule016LinearPowerTimesFresnelCSquaredSubstitution.heads, Heads.fresnelC], fun E hE => rubi08_02Rule016LinearPowerTimesFresnelCSquaredSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (FresnelCHeadHasItsMeaning.complex (by simp [rubi08_02Rule016LinearPowerTimesFresnelCSquaredSubstitution.heads]) hE)⟩

/-- RUBI 8.2 #19, in any interpretation with these laws. -/
theorem rubi08_02Rule019ExpOfQuadraticBinomialTimesFresnelSExpansion_holds_of_laws (K : PowerDerivativeLaws I P)
    (S : SignSymmetryLaws I) {G0 G1 : 𝕜 → 𝕜} (hE : ErfHeadHasItsMeaning I G0) (hS : FresnelSHeadHasItsMeaning I G1) {ι : 𝕜}
    (hi : I.ext.head ⟨"nums1", "i"⟩ [] = ι) (hid : I.ext.headDefined ⟨"nums1", "i"⟩ [])
    (hconv : ∀ z, G1 z = (1 + ι) * 4⁻¹ * G0 (I.root I.pi 2 * 2⁻¹ * (1 + ι) * z) +
      (1 + -ι) * 4⁻¹ * G0 (I.root I.pi 2 * 2⁻¹ * (1 + -ι) * z)) :
    ReductionHoldsForAllExponents I P "x" rubi08_02Rule019ExpOfQuadraticBinomialTimesFresnelSExpansion.conditions rubi08_02Rule019ExpOfQuadraticBinomialTimesFresnelSExpansion.body rubi08_02Rule019ExpOfQuadraticBinomialTimesFresnelSExpansion.result rubi08_02Rule019ExpOfQuadraticBinomialTimesFresnelSExpansion.integrals := by
  intro env hcs t hF
  simp [rubi08_02Rule019ExpOfQuadraticBinomialTimesFresnelSExpansion, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, hE.head, hE.dom, hS.head, hS.dom, hi, hid, I.toInt?_eq,
    K.pow_neg_one, K.pow_two, pow_four_of_powerDerivativeLaws K, S.rootPi, S.rootPi_ne, S.pi_ne, two_ne_zero_of_trigAndExpLaws]
    at hcs hF ⊢
  generalize env "c" = c, env "d" = d, env "b" = b at *
  casesm* _ ∧ _
  intro Φ H1 H2
  deriv_sum
  rw [hconv, show I.root I.pi 2 * 2⁻¹ * (1 + ι) * (b * t) = I.root I.pi 2 * 2⁻¹ * (1 + ι) * b * t by ring,
    show I.root I.pi 2 * 2⁻¹ * (1 + -ι) * (b * t) =
      I.root I.pi 2 * 2⁻¹ * (1 + -ι) * b * t by ring]
  ring

/-- RUBI 8.2 #19, over ℂ. -/
theorem rubi08_02Rule019ExpOfQuadraticBinomialTimesFresnelSExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_02Rule019ExpOfQuadraticBinomialTimesFresnelSExpansion.heads rubi08_02Rule019ExpOfQuadraticBinomialTimesFresnelSExpansion .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_02Rule019ExpOfQuadraticBinomialTimesFresnelSExpansion.heads, Heads.imaginaryUnit, Heads.erf, Heads.fresnelS], fun E hE => rubi08_02Rule019ExpOfQuadraticBinomialTimesFresnelSExpansion_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (SignSymmetryLaws.complex E)
    (ErfHeadHasItsMeaning.complex (by simp [rubi08_02Rule019ExpOfQuadraticBinomialTimesFresnelSExpansion.heads]) hE) (FresnelSHeadHasItsMeaning.complex (by simp [rubi08_02Rule019ExpOfQuadraticBinomialTimesFresnelSExpansion.heads]) hE) (imaginaryUnit_complex (by simp [rubi08_02Rule019ExpOfQuadraticBinomialTimesFresnelSExpansion.heads]) hE).1 (imaginaryUnit_complex (by simp [rubi08_02Rule019ExpOfQuadraticBinomialTimesFresnelSExpansion.heads]) hE).2 (complexFresnelS_erf _)⟩

/-- RUBI 8.2 #20, in any interpretation with these laws. -/
theorem rubi08_02Rule020ExpOfQuadraticBinomialTimesFresnelCExpansion_holds_of_laws (K : PowerDerivativeLaws I P)
    (S : SignSymmetryLaws I) {G0 G1 : 𝕜 → 𝕜} (hE : ErfHeadHasItsMeaning I G0) (hC : FresnelCHeadHasItsMeaning I G1) {ι : 𝕜}
    (hi : I.ext.head ⟨"nums1", "i"⟩ [] = ι) (hid : I.ext.headDefined ⟨"nums1", "i"⟩ [])
    (hconv : ∀ z, G1 z = (1 + -ι) * 4⁻¹ * G0 (I.root I.pi 2 * 2⁻¹ * (1 + ι) * z) +
      (1 + ι) * 4⁻¹ * G0 (I.root I.pi 2 * 2⁻¹ * (1 + -ι) * z)) :
    ReductionHoldsForAllExponents I P "x" rubi08_02Rule020ExpOfQuadraticBinomialTimesFresnelCExpansion.conditions rubi08_02Rule020ExpOfQuadraticBinomialTimesFresnelCExpansion.body rubi08_02Rule020ExpOfQuadraticBinomialTimesFresnelCExpansion.result rubi08_02Rule020ExpOfQuadraticBinomialTimesFresnelCExpansion.integrals := by
  intro env hcs t hF
  simp [rubi08_02Rule020ExpOfQuadraticBinomialTimesFresnelCExpansion, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, hE.head, hE.dom, hC.head, hC.dom, hi, hid, I.toInt?_eq,
    K.pow_neg_one, K.pow_two, pow_four_of_powerDerivativeLaws K, S.rootPi, S.rootPi_ne, S.pi_ne, two_ne_zero_of_trigAndExpLaws]
    at hcs hF ⊢
  generalize env "c" = c, env "d" = d, env "b" = b at *
  casesm* _ ∧ _
  intro Φ H1 H2
  deriv_sum
  rw [hconv, show I.root I.pi 2 * 2⁻¹ * (1 + ι) * (b * t) = I.root I.pi 2 * 2⁻¹ * (1 + ι) * b * t by ring,
    show I.root I.pi 2 * 2⁻¹ * (1 + -ι) * (b * t) =
      I.root I.pi 2 * 2⁻¹ * (1 + -ι) * b * t by ring]
  ring

/-- RUBI 8.2 #20, over ℂ. -/
theorem rubi08_02Rule020ExpOfQuadraticBinomialTimesFresnelCExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_02Rule020ExpOfQuadraticBinomialTimesFresnelCExpansion.heads rubi08_02Rule020ExpOfQuadraticBinomialTimesFresnelCExpansion .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_02Rule020ExpOfQuadraticBinomialTimesFresnelCExpansion.heads, Heads.imaginaryUnit, Heads.erf, Heads.fresnelC], fun E hE => rubi08_02Rule020ExpOfQuadraticBinomialTimesFresnelCExpansion_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (SignSymmetryLaws.complex E)
    (ErfHeadHasItsMeaning.complex (by simp [rubi08_02Rule020ExpOfQuadraticBinomialTimesFresnelCExpansion.heads]) hE) (FresnelCHeadHasItsMeaning.complex (by simp [rubi08_02Rule020ExpOfQuadraticBinomialTimesFresnelCExpansion.heads]) hE) (imaginaryUnit_complex (by simp [rubi08_02Rule020ExpOfQuadraticBinomialTimesFresnelCExpansion.heads]) hE).1 (imaginaryUnit_complex (by simp [rubi08_02Rule020ExpOfQuadraticBinomialTimesFresnelCExpansion.heads]) hE).2 (complexFresnelC_erf _)⟩

end

end OSR.Rubi
