module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter08.Section08_01.StatedRules025To048OfExpTimesPowersOfErfErfcAndErfi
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

/-! # Rubi section 8.1: proofs (core v2 layout, docs/core-v2.md)

Products of `e^(c + d x^2)`, a power of `x`, and `Erf`, `Erfc`, or `Erfi` of `a + b x`, in any
interpretation with the laws of the elementary functions. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- RUBI 8.1 #25, in any interpretation with these laws. -/
theorem rubi08_01Rule025ExpOfQuadraticBinomialTimesErfPowerSubstitution_holds_of_laws (K : PowerDerivativeLaws I P) (C : TrigAndExpLaws I)
    (S : SignSymmetryLaws I) {G : 𝕜 → 𝕜} (hE : ErfHeadHasItsMeaning I G) :
    SubstitutionHoldsForAllExponents I P "x" rubi08_01Rule025ExpOfQuadraticBinomialTimesErfPowerSubstitution.conditions rubi08_01Rule025ExpOfQuadraticBinomialTimesErfPowerSubstitution.body rubi08_01Rule025ExpOfQuadraticBinomialTimesErfPowerSubstitution.result rubi08_01Rule025ExpOfQuadraticBinomialTimesErfPowerSubstitution.integrals rubi08_01Rule025ExpOfQuadraticBinomialTimesErfPowerSubstitution.substs := by
  intro env hcs t hF
  simp [rubi08_01Rule025ExpOfQuadraticBinomialTimesErfPowerSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers, hE.head, hE.dom, I.toInt?_eq,
    K.pow_neg_one, K.pow_two, pow_four_of_powerDerivativeLaws K, S.rootPi, S.rootPi_ne, S.pi_ne, C.exp_ne, two_ne_zero_of_trigAndExpLaws]
    at hcs hF ⊢
  generalize env "c" = c, env "d" = d, env "b" = b, env "n" = n at *
  casesm* _ ∧ _
  have hb : b ≠ 0 := ‹_›
  subst d
  have hg := hE.comp (hasDerivAt_const_mul_self (b := b) (t := t))
  refine ⟨eventually_nhds_pow_defined K hF.self_of_nhds, fun Φ H1 => ⟨by from_hyps, ?_⟩⟩
  have H := H1.comp t hg
  simp only [Function.comp_def] at H
  deriv_sum
  rw [exp_of_sub C (show c + -b ^ 2 * t ^ 2 = c - (b * t) ^ 2 by ring)]
  have h2 := S.rootPi_ne
  have h3 := C.exp_ne ((b * t) ^ 2)
  field_simp
  ring

/-- RUBI 8.1 #25, over ℝ. -/
theorem rubi08_01Rule025ExpOfQuadraticBinomialTimesErfPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule025ExpOfQuadraticBinomialTimesErfPowerSubstitution.heads rubi08_01Rule025ExpOfQuadraticBinomialTimesErfPowerSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_01Rule025ExpOfQuadraticBinomialTimesErfPowerSubstitution.heads, Heads.erf], fun E hE => rubi08_01Rule025ExpOfQuadraticBinomialTimesErfPowerSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E) (SignSymmetryLaws.real E)
    (ErfHeadHasItsMeaning.real (by simp [rubi08_01Rule025ExpOfQuadraticBinomialTimesErfPowerSubstitution.heads]) hE)⟩

/-- RUBI 8.1 #25, over ℂ. -/
theorem rubi08_01Rule025ExpOfQuadraticBinomialTimesErfPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule025ExpOfQuadraticBinomialTimesErfPowerSubstitution.heads rubi08_01Rule025ExpOfQuadraticBinomialTimesErfPowerSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_01Rule025ExpOfQuadraticBinomialTimesErfPowerSubstitution.heads, Heads.erf], fun E hE => rubi08_01Rule025ExpOfQuadraticBinomialTimesErfPowerSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E) (SignSymmetryLaws.complex E)
    (ErfHeadHasItsMeaning.complex (by simp [rubi08_01Rule025ExpOfQuadraticBinomialTimesErfPowerSubstitution.heads]) hE)⟩

/-- RUBI 8.1 #26, in any interpretation with these laws. -/
theorem rubi08_01Rule026ExpOfQuadraticBinomialTimesErfcPowerSubstitution_holds_of_laws (K : PowerDerivativeLaws I P) (C : TrigAndExpLaws I)
    (S : SignSymmetryLaws I) {G : 𝕜 → 𝕜} (hEc : ErfcHeadHasItsMeaning I G) :
    SubstitutionHoldsForAllExponents I P "x" rubi08_01Rule026ExpOfQuadraticBinomialTimesErfcPowerSubstitution.conditions rubi08_01Rule026ExpOfQuadraticBinomialTimesErfcPowerSubstitution.body rubi08_01Rule026ExpOfQuadraticBinomialTimesErfcPowerSubstitution.result rubi08_01Rule026ExpOfQuadraticBinomialTimesErfcPowerSubstitution.integrals rubi08_01Rule026ExpOfQuadraticBinomialTimesErfcPowerSubstitution.substs := by
  intro env hcs t hF
  simp [rubi08_01Rule026ExpOfQuadraticBinomialTimesErfcPowerSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers, hEc.head, hEc.dom, I.toInt?_eq,
    K.pow_neg_one, K.pow_two, pow_four_of_powerDerivativeLaws K, S.rootPi, S.rootPi_ne, S.pi_ne, C.exp_ne, two_ne_zero_of_trigAndExpLaws]
    at hcs hF ⊢
  generalize env "c" = c, env "d" = d, env "b" = b, env "n" = n at *
  casesm* _ ∧ _
  have hb : b ≠ 0 := ‹_›
  subst d
  have hg := hEc.comp (hasDerivAt_const_mul_self (b := b) (t := t))
  refine ⟨eventually_nhds_pow_defined K hF.self_of_nhds, fun Φ H1 => ⟨by from_hyps, ?_⟩⟩
  have H := H1.comp t hg
  simp only [Function.comp_def] at H
  deriv_sum
  rw [exp_of_sub C (show c + -b ^ 2 * t ^ 2 = c - (b * t) ^ 2 by ring)]
  have h2 := S.rootPi_ne
  have h3 := C.exp_ne ((b * t) ^ 2)
  field_simp
  ring

/-- RUBI 8.1 #26, over ℝ. -/
theorem rubi08_01Rule026ExpOfQuadraticBinomialTimesErfcPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule026ExpOfQuadraticBinomialTimesErfcPowerSubstitution.heads rubi08_01Rule026ExpOfQuadraticBinomialTimesErfcPowerSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_01Rule026ExpOfQuadraticBinomialTimesErfcPowerSubstitution.heads, Heads.erfc], fun E hE => rubi08_01Rule026ExpOfQuadraticBinomialTimesErfcPowerSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E) (SignSymmetryLaws.real E)
    (ErfcHeadHasItsMeaning.real (by simp [rubi08_01Rule026ExpOfQuadraticBinomialTimesErfcPowerSubstitution.heads]) hE)⟩

/-- RUBI 8.1 #26, over ℂ. -/
theorem rubi08_01Rule026ExpOfQuadraticBinomialTimesErfcPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule026ExpOfQuadraticBinomialTimesErfcPowerSubstitution.heads rubi08_01Rule026ExpOfQuadraticBinomialTimesErfcPowerSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_01Rule026ExpOfQuadraticBinomialTimesErfcPowerSubstitution.heads, Heads.erfc], fun E hE => rubi08_01Rule026ExpOfQuadraticBinomialTimesErfcPowerSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E) (SignSymmetryLaws.complex E)
    (ErfcHeadHasItsMeaning.complex (by simp [rubi08_01Rule026ExpOfQuadraticBinomialTimesErfcPowerSubstitution.heads]) hE)⟩

/-- RUBI 8.1 #27, in any interpretation with these laws. -/
theorem rubi08_01Rule027ExpOfQuadraticBinomialTimesErfiPowerSubstitution_holds_of_laws (K : PowerDerivativeLaws I P) (C : TrigAndExpLaws I)
    (S : SignSymmetryLaws I) {G : 𝕜 → 𝕜} (hEi : ErfiHeadHasItsMeaning I G) :
    SubstitutionHoldsForAllExponents I P "x" rubi08_01Rule027ExpOfQuadraticBinomialTimesErfiPowerSubstitution.conditions rubi08_01Rule027ExpOfQuadraticBinomialTimesErfiPowerSubstitution.body rubi08_01Rule027ExpOfQuadraticBinomialTimesErfiPowerSubstitution.result rubi08_01Rule027ExpOfQuadraticBinomialTimesErfiPowerSubstitution.integrals rubi08_01Rule027ExpOfQuadraticBinomialTimesErfiPowerSubstitution.substs := by
  intro env hcs t hF
  simp [rubi08_01Rule027ExpOfQuadraticBinomialTimesErfiPowerSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers, hEi.head, hEi.dom, I.toInt?_eq,
    K.pow_neg_one, K.pow_two, pow_four_of_powerDerivativeLaws K, S.rootPi, S.rootPi_ne, S.pi_ne, C.exp_ne, two_ne_zero_of_trigAndExpLaws]
    at hcs hF ⊢
  generalize env "c" = c, env "d" = d, env "b" = b, env "n" = n at *
  casesm* _ ∧ _
  have hb : b ≠ 0 := ‹_›
  subst d
  have hg := hEi.comp (hasDerivAt_const_mul_self (b := b) (t := t))
  refine ⟨eventually_nhds_pow_defined K hF.self_of_nhds, fun Φ H1 => ⟨by from_hyps, ?_⟩⟩
  have H := H1.comp t hg
  simp only [Function.comp_def] at H
  deriv_sum
  rw [exp_of_add C (show c + b ^ 2 * t ^ 2 = c + (b * t) ^ 2 by ring)]
  have h2 := S.rootPi_ne
  have h3 := C.exp_ne ((b * t) ^ 2)
  field_simp
  ring

/-- RUBI 8.1 #27, over ℝ. -/
theorem rubi08_01Rule027ExpOfQuadraticBinomialTimesErfiPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule027ExpOfQuadraticBinomialTimesErfiPowerSubstitution.heads rubi08_01Rule027ExpOfQuadraticBinomialTimesErfiPowerSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_01Rule027ExpOfQuadraticBinomialTimesErfiPowerSubstitution.heads, Heads.erfi], fun E hE => rubi08_01Rule027ExpOfQuadraticBinomialTimesErfiPowerSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E) (SignSymmetryLaws.real E)
    (ErfiHeadHasItsMeaning.real (by simp [rubi08_01Rule027ExpOfQuadraticBinomialTimesErfiPowerSubstitution.heads]) hE)⟩

/-- RUBI 8.1 #27, over ℂ. -/
theorem rubi08_01Rule027ExpOfQuadraticBinomialTimesErfiPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule027ExpOfQuadraticBinomialTimesErfiPowerSubstitution.heads rubi08_01Rule027ExpOfQuadraticBinomialTimesErfiPowerSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_01Rule027ExpOfQuadraticBinomialTimesErfiPowerSubstitution.heads, Heads.erfi], fun E hE => rubi08_01Rule027ExpOfQuadraticBinomialTimesErfiPowerSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E) (SignSymmetryLaws.complex E)
    (ErfiHeadHasItsMeaning.complex (by simp [rubi08_01Rule027ExpOfQuadraticBinomialTimesErfiPowerSubstitution.heads]) hE)⟩

omit [CharZero 𝕜] in
/-- RUBI 8.1 #29, in any interpretation with these laws. -/
theorem rubi08_01Rule029ExpOfQuadraticBinomialTimesErfcExpansion_holds_of_laws (K : PowerDerivativeLaws I P) {G0 G1 : 𝕜 → 𝕜} (hE : ErfHeadHasItsMeaning I G0) (hEc : ErfcHeadHasItsMeaning I G1)
    (hs : ∀ z, G1 z = 1 - G0 z) :
    ReductionHoldsForAllExponents I P "x" rubi08_01Rule029ExpOfQuadraticBinomialTimesErfcExpansion.conditions rubi08_01Rule029ExpOfQuadraticBinomialTimesErfcExpansion.body rubi08_01Rule029ExpOfQuadraticBinomialTimesErfcExpansion.result rubi08_01Rule029ExpOfQuadraticBinomialTimesErfcExpansion.integrals := by
  intro env hcs t hF
  simp [rubi08_01Rule029ExpOfQuadraticBinomialTimesErfcExpansion, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, hE.head, hE.dom, hEc.head, hEc.dom, I.toInt?_eq,
    K.pow_neg_one, K.pow_two, pow_four_of_powerDerivativeLaws K, two_ne_zero_of_trigAndExpLaws]
    at hcs hF ⊢
  generalize env "c" = c, env "d" = d, env "b" = b at *
  casesm* _ ∧ _
  intro Φ H1 H2
  deriv_sum
  rw [hs]
  ring

/-- RUBI 8.1 #29, over ℝ. -/
theorem rubi08_01Rule029ExpOfQuadraticBinomialTimesErfcExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule029ExpOfQuadraticBinomialTimesErfcExpansion.heads rubi08_01Rule029ExpOfQuadraticBinomialTimesErfcExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_01Rule029ExpOfQuadraticBinomialTimesErfcExpansion.heads, Heads.erf, Heads.erfc], fun E hE => rubi08_01Rule029ExpOfQuadraticBinomialTimesErfcExpansion_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (ErfHeadHasItsMeaning.real (by simp [rubi08_01Rule029ExpOfQuadraticBinomialTimesErfcExpansion.heads]) hE) (ErfcHeadHasItsMeaning.real (by simp [rubi08_01Rule029ExpOfQuadraticBinomialTimesErfcExpansion.heads]) hE) (fun _ => rfl)⟩

/-- RUBI 8.1 #29, over ℂ. -/
theorem rubi08_01Rule029ExpOfQuadraticBinomialTimesErfcExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule029ExpOfQuadraticBinomialTimesErfcExpansion.heads rubi08_01Rule029ExpOfQuadraticBinomialTimesErfcExpansion .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_01Rule029ExpOfQuadraticBinomialTimesErfcExpansion.heads, Heads.erf, Heads.erfc], fun E hE => rubi08_01Rule029ExpOfQuadraticBinomialTimesErfcExpansion_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (ErfHeadHasItsMeaning.complex (by simp [rubi08_01Rule029ExpOfQuadraticBinomialTimesErfcExpansion.heads]) hE) (ErfcHeadHasItsMeaning.complex (by simp [rubi08_01Rule029ExpOfQuadraticBinomialTimesErfcExpansion.heads]) hE) (fun _ => rfl)⟩

/-- RUBI 8.1 #34, in any interpretation with these laws. -/
theorem rubi08_01Rule034XTimesExpOfQuadraticBinomialTimesErfReduction_holds_of_laws (K : PowerDerivativeLaws I P) (C : TrigAndExpLaws I)
    (S : SignSymmetryLaws I) {G : 𝕜 → 𝕜} (hE : ErfHeadHasItsMeaning I G) :
    ReductionHoldsForAllExponents I P "x" rubi08_01Rule034XTimesExpOfQuadraticBinomialTimesErfReduction.conditions rubi08_01Rule034XTimesExpOfQuadraticBinomialTimesErfReduction.body rubi08_01Rule034XTimesExpOfQuadraticBinomialTimesErfReduction.result rubi08_01Rule034XTimesExpOfQuadraticBinomialTimesErfReduction.integrals := by
  intro env hcs t hF
  simp [rubi08_01Rule034XTimesExpOfQuadraticBinomialTimesErfReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, hE.head, hE.dom, I.toInt?_eq,
    K.pow_neg_one, K.pow_two, pow_four_of_powerDerivativeLaws K, S.rootPi, S.rootPi_ne, S.pi_ne, C.exp_ne, two_ne_zero_of_trigAndExpLaws]
    at hcs hF ⊢
  generalize env "c" = c, env "d" = d, env "a" = a, env "b" = b at *
  casesm* _ ∧ _
  have hg := hE.comp (hasDerivAt_const_add_const_mul (a := a) (b := b) (t := t))
  have he := exp_comp C (hasDerivAt_add_mul_sq (a := c) (b := d) (t := t))
  intro Φ H1
  refine ⟨by from_hyps, ?_⟩
  deriv_sum
  rw [exp_of_sub C (show -a ^ 2 + c + -(2 * a * b * t) + (d + -b ^ 2) * t ^ 2 =
    c + d * t ^ 2 - (a + b * t) ^ 2 by ring)]
  have h2 := S.rootPi_ne
  have h3 := C.exp_ne ((a + b * t) ^ 2)
  field_simp
  ring

/-- RUBI 8.1 #34, over ℝ. -/
theorem rubi08_01Rule034XTimesExpOfQuadraticBinomialTimesErfReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule034XTimesExpOfQuadraticBinomialTimesErfReduction.heads rubi08_01Rule034XTimesExpOfQuadraticBinomialTimesErfReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_01Rule034XTimesExpOfQuadraticBinomialTimesErfReduction.heads, Heads.erf], fun E hE => rubi08_01Rule034XTimesExpOfQuadraticBinomialTimesErfReduction_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E) (SignSymmetryLaws.real E)
    (ErfHeadHasItsMeaning.real (by simp [rubi08_01Rule034XTimesExpOfQuadraticBinomialTimesErfReduction.heads]) hE)⟩

/-- RUBI 8.1 #34, over ℂ. -/
theorem rubi08_01Rule034XTimesExpOfQuadraticBinomialTimesErfReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule034XTimesExpOfQuadraticBinomialTimesErfReduction.heads rubi08_01Rule034XTimesExpOfQuadraticBinomialTimesErfReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_01Rule034XTimesExpOfQuadraticBinomialTimesErfReduction.heads, Heads.erf], fun E hE => rubi08_01Rule034XTimesExpOfQuadraticBinomialTimesErfReduction_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E) (SignSymmetryLaws.complex E)
    (ErfHeadHasItsMeaning.complex (by simp [rubi08_01Rule034XTimesExpOfQuadraticBinomialTimesErfReduction.heads]) hE)⟩

/-- RUBI 8.1 #35, in any interpretation with these laws. -/
theorem rubi08_01Rule035XTimesExpOfQuadraticBinomialTimesErfcReduction_holds_of_laws (K : PowerDerivativeLaws I P) (C : TrigAndExpLaws I)
    (S : SignSymmetryLaws I) {G : 𝕜 → 𝕜} (hEc : ErfcHeadHasItsMeaning I G) :
    ReductionHoldsForAllExponents I P "x" rubi08_01Rule035XTimesExpOfQuadraticBinomialTimesErfcReduction.conditions rubi08_01Rule035XTimesExpOfQuadraticBinomialTimesErfcReduction.body rubi08_01Rule035XTimesExpOfQuadraticBinomialTimesErfcReduction.result rubi08_01Rule035XTimesExpOfQuadraticBinomialTimesErfcReduction.integrals := by
  intro env hcs t hF
  simp [rubi08_01Rule035XTimesExpOfQuadraticBinomialTimesErfcReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, hEc.head, hEc.dom, I.toInt?_eq,
    K.pow_neg_one, K.pow_two, pow_four_of_powerDerivativeLaws K, S.rootPi, S.rootPi_ne, S.pi_ne, C.exp_ne, two_ne_zero_of_trigAndExpLaws]
    at hcs hF ⊢
  generalize env "c" = c, env "d" = d, env "a" = a, env "b" = b at *
  casesm* _ ∧ _
  have hg := hEc.comp (hasDerivAt_const_add_const_mul (a := a) (b := b) (t := t))
  have he := exp_comp C (hasDerivAt_add_mul_sq (a := c) (b := d) (t := t))
  intro Φ H1
  refine ⟨by from_hyps, ?_⟩
  deriv_sum
  rw [exp_of_sub C (show -a ^ 2 + c + -(2 * a * b * t) + (d + -b ^ 2) * t ^ 2 =
    c + d * t ^ 2 - (a + b * t) ^ 2 by ring)]
  have h2 := S.rootPi_ne
  have h3 := C.exp_ne ((a + b * t) ^ 2)
  field_simp
  ring

/-- RUBI 8.1 #35, over ℝ. -/
theorem rubi08_01Rule035XTimesExpOfQuadraticBinomialTimesErfcReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule035XTimesExpOfQuadraticBinomialTimesErfcReduction.heads rubi08_01Rule035XTimesExpOfQuadraticBinomialTimesErfcReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_01Rule035XTimesExpOfQuadraticBinomialTimesErfcReduction.heads, Heads.erfc], fun E hE => rubi08_01Rule035XTimesExpOfQuadraticBinomialTimesErfcReduction_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E) (SignSymmetryLaws.real E)
    (ErfcHeadHasItsMeaning.real (by simp [rubi08_01Rule035XTimesExpOfQuadraticBinomialTimesErfcReduction.heads]) hE)⟩

/-- RUBI 8.1 #35, over ℂ. -/
theorem rubi08_01Rule035XTimesExpOfQuadraticBinomialTimesErfcReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule035XTimesExpOfQuadraticBinomialTimesErfcReduction.heads rubi08_01Rule035XTimesExpOfQuadraticBinomialTimesErfcReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_01Rule035XTimesExpOfQuadraticBinomialTimesErfcReduction.heads, Heads.erfc], fun E hE => rubi08_01Rule035XTimesExpOfQuadraticBinomialTimesErfcReduction_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E) (SignSymmetryLaws.complex E)
    (ErfcHeadHasItsMeaning.complex (by simp [rubi08_01Rule035XTimesExpOfQuadraticBinomialTimesErfcReduction.heads]) hE)⟩

/-- RUBI 8.1 #36, in any interpretation with these laws. -/
theorem rubi08_01Rule036XTimesExpOfQuadraticBinomialTimesErfiReduction_holds_of_laws (K : PowerDerivativeLaws I P) (C : TrigAndExpLaws I)
    (S : SignSymmetryLaws I) {G : 𝕜 → 𝕜} (hEi : ErfiHeadHasItsMeaning I G) :
    ReductionHoldsForAllExponents I P "x" rubi08_01Rule036XTimesExpOfQuadraticBinomialTimesErfiReduction.conditions rubi08_01Rule036XTimesExpOfQuadraticBinomialTimesErfiReduction.body rubi08_01Rule036XTimesExpOfQuadraticBinomialTimesErfiReduction.result rubi08_01Rule036XTimesExpOfQuadraticBinomialTimesErfiReduction.integrals := by
  intro env hcs t hF
  simp [rubi08_01Rule036XTimesExpOfQuadraticBinomialTimesErfiReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, hEi.head, hEi.dom, I.toInt?_eq,
    K.pow_neg_one, K.pow_two, pow_four_of_powerDerivativeLaws K, S.rootPi, S.rootPi_ne, S.pi_ne, C.exp_ne, two_ne_zero_of_trigAndExpLaws]
    at hcs hF ⊢
  generalize env "c" = c, env "d" = d, env "a" = a, env "b" = b at *
  casesm* _ ∧ _
  have hg := hEi.comp (hasDerivAt_const_add_const_mul (a := a) (b := b) (t := t))
  have he := exp_comp C (hasDerivAt_add_mul_sq (a := c) (b := d) (t := t))
  intro Φ H1
  refine ⟨by from_hyps, ?_⟩
  deriv_sum
  rw [exp_of_add C (show a ^ 2 + c + 2 * a * b * t + (b ^ 2 + d) * t ^ 2 =
    c + d * t ^ 2 + (a + b * t) ^ 2 by ring)]
  have h2 := S.rootPi_ne
  have h3 := C.exp_ne ((a + b * t) ^ 2)
  field_simp
  ring

/-- RUBI 8.1 #36, over ℝ. -/
theorem rubi08_01Rule036XTimesExpOfQuadraticBinomialTimesErfiReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule036XTimesExpOfQuadraticBinomialTimesErfiReduction.heads rubi08_01Rule036XTimesExpOfQuadraticBinomialTimesErfiReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_01Rule036XTimesExpOfQuadraticBinomialTimesErfiReduction.heads, Heads.erfi], fun E hE => rubi08_01Rule036XTimesExpOfQuadraticBinomialTimesErfiReduction_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E) (SignSymmetryLaws.real E)
    (ErfiHeadHasItsMeaning.real (by simp [rubi08_01Rule036XTimesExpOfQuadraticBinomialTimesErfiReduction.heads]) hE)⟩

/-- RUBI 8.1 #36, over ℂ. -/
theorem rubi08_01Rule036XTimesExpOfQuadraticBinomialTimesErfiReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule036XTimesExpOfQuadraticBinomialTimesErfiReduction.heads rubi08_01Rule036XTimesExpOfQuadraticBinomialTimesErfiReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_01Rule036XTimesExpOfQuadraticBinomialTimesErfiReduction.heads, Heads.erfi], fun E hE => rubi08_01Rule036XTimesExpOfQuadraticBinomialTimesErfiReduction_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E) (SignSymmetryLaws.complex E)
    (ErfiHeadHasItsMeaning.complex (by simp [rubi08_01Rule036XTimesExpOfQuadraticBinomialTimesErfiReduction.heads]) hE)⟩

/-- RUBI 8.1 #37, in any interpretation with these laws. -/
theorem rubi08_01Rule037XPowerTimesExpOfQuadraticBinomialTimesErfReduction_holds_of_laws (K : PowerDerivativeLaws I P) (C : TrigAndExpLaws I)
    (S : SignSymmetryLaws I) {G : 𝕜 → 𝕜} (hE : ErfHeadHasItsMeaning I G) :
    ReductionHoldsForAllExponents I P "x" rubi08_01Rule037XPowerTimesExpOfQuadraticBinomialTimesErfReduction.conditions rubi08_01Rule037XPowerTimesExpOfQuadraticBinomialTimesErfReduction.body rubi08_01Rule037XPowerTimesExpOfQuadraticBinomialTimesErfReduction.result rubi08_01Rule037XPowerTimesExpOfQuadraticBinomialTimesErfReduction.integrals := by
  intro env hcs t hF
  simp [rubi08_01Rule037XPowerTimesExpOfQuadraticBinomialTimesErfReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, hE.head, hE.dom, I.toInt?_eq,
    K.pow_neg_one, K.pow_two, pow_four_of_powerDerivativeLaws K, S.rootPi, S.rootPi_ne, S.pi_ne, C.exp_ne, two_ne_zero_of_trigAndExpLaws]
    at hcs hF ⊢
  generalize env "m" = m, env "c" = c, env "d" = d, env "a" = a, env "b" = b at *
  casesm* _ ∧ _
  have h0 : t ≠ 0 := K.ne_zero _ _ hF.self_of_nhds
  have h1 := eventually_pow_defined_of_int_shift K (-1) hF (show m + -1 = m + ((-1 : ℤ) : 𝕜) by push_cast; rfl)
  have h2 := eventually_pow_defined_of_int_shift K (-2) hF (show m + -2 = m + ((-2 : ℤ) : 𝕜) by push_cast; rfl)
  have hp := K.hasDerivAt_pow_sub_one h1.self_of_nhds
  rw [show m + -1 - 1 = m + -2 by ring] at hp
  have e1 : P.pow t (m + -1) = P.pow t (m + -2) * t := by
    rw [← K.pow_add_one _ h0]; congr 1; ring
  have e2 : P.pow t m = P.pow t (m + -2) * t ^ 2 := by
    rw [← K.pow_add_two _ h0]; congr 1; ring
  have hg := hE.comp (hasDerivAt_const_add_const_mul (a := a) (b := b) (t := t))
  have he := exp_comp C (hasDerivAt_add_mul_sq (a := c) (b := d) (t := t))
  refine ⟨⟨h1, h2⟩, fun Φ H1 H2 => ⟨by from_hyps, ?_⟩⟩
  deriv_sum
  rw [e1, e2, exp_of_sub C (show -a ^ 2 + c + -(2 * a * b * t) + (d + -b ^ 2) * t ^ 2 =
    c + d * t ^ 2 - (a + b * t) ^ 2 by ring)]
  have h2 := S.rootPi_ne
  have h3 := C.exp_ne ((a + b * t) ^ 2)
  field_simp
  ring

/-- RUBI 8.1 #37, over ℝ. -/
theorem rubi08_01Rule037XPowerTimesExpOfQuadraticBinomialTimesErfReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule037XPowerTimesExpOfQuadraticBinomialTimesErfReduction.heads rubi08_01Rule037XPowerTimesExpOfQuadraticBinomialTimesErfReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_01Rule037XPowerTimesExpOfQuadraticBinomialTimesErfReduction.heads, Heads.erf], fun E hE => rubi08_01Rule037XPowerTimesExpOfQuadraticBinomialTimesErfReduction_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E) (SignSymmetryLaws.real E)
    (ErfHeadHasItsMeaning.real (by simp [rubi08_01Rule037XPowerTimesExpOfQuadraticBinomialTimesErfReduction.heads]) hE)⟩

/-- RUBI 8.1 #37, over ℂ. -/
theorem rubi08_01Rule037XPowerTimesExpOfQuadraticBinomialTimesErfReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule037XPowerTimesExpOfQuadraticBinomialTimesErfReduction.heads rubi08_01Rule037XPowerTimesExpOfQuadraticBinomialTimesErfReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_01Rule037XPowerTimesExpOfQuadraticBinomialTimesErfReduction.heads, Heads.erf], fun E hE => rubi08_01Rule037XPowerTimesExpOfQuadraticBinomialTimesErfReduction_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E) (SignSymmetryLaws.complex E)
    (ErfHeadHasItsMeaning.complex (by simp [rubi08_01Rule037XPowerTimesExpOfQuadraticBinomialTimesErfReduction.heads]) hE)⟩

/-- RUBI 8.1 #38, in any interpretation with these laws. -/
theorem rubi08_01Rule038XPowerTimesExpOfQuadraticBinomialTimesErfcReduction_holds_of_laws (K : PowerDerivativeLaws I P) (C : TrigAndExpLaws I)
    (S : SignSymmetryLaws I) {G : 𝕜 → 𝕜} (hEc : ErfcHeadHasItsMeaning I G) :
    ReductionHoldsForAllExponents I P "x" rubi08_01Rule038XPowerTimesExpOfQuadraticBinomialTimesErfcReduction.conditions rubi08_01Rule038XPowerTimesExpOfQuadraticBinomialTimesErfcReduction.body rubi08_01Rule038XPowerTimesExpOfQuadraticBinomialTimesErfcReduction.result rubi08_01Rule038XPowerTimesExpOfQuadraticBinomialTimesErfcReduction.integrals := by
  intro env hcs t hF
  simp [rubi08_01Rule038XPowerTimesExpOfQuadraticBinomialTimesErfcReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, hEc.head, hEc.dom, I.toInt?_eq,
    K.pow_neg_one, K.pow_two, pow_four_of_powerDerivativeLaws K, S.rootPi, S.rootPi_ne, S.pi_ne, C.exp_ne, two_ne_zero_of_trigAndExpLaws]
    at hcs hF ⊢
  generalize env "m" = m, env "c" = c, env "d" = d, env "a" = a, env "b" = b at *
  casesm* _ ∧ _
  have h0 : t ≠ 0 := K.ne_zero _ _ hF.self_of_nhds
  have h1 := eventually_pow_defined_of_int_shift K (-1) hF (show m + -1 = m + ((-1 : ℤ) : 𝕜) by push_cast; rfl)
  have h2 := eventually_pow_defined_of_int_shift K (-2) hF (show m + -2 = m + ((-2 : ℤ) : 𝕜) by push_cast; rfl)
  have hp := K.hasDerivAt_pow_sub_one h1.self_of_nhds
  rw [show m + -1 - 1 = m + -2 by ring] at hp
  have e1 : P.pow t (m + -1) = P.pow t (m + -2) * t := by
    rw [← K.pow_add_one _ h0]; congr 1; ring
  have e2 : P.pow t m = P.pow t (m + -2) * t ^ 2 := by
    rw [← K.pow_add_two _ h0]; congr 1; ring
  have hg := hEc.comp (hasDerivAt_const_add_const_mul (a := a) (b := b) (t := t))
  have he := exp_comp C (hasDerivAt_add_mul_sq (a := c) (b := d) (t := t))
  refine ⟨⟨h1, h2⟩, fun Φ H1 H2 => ⟨by from_hyps, ?_⟩⟩
  deriv_sum
  rw [e1, e2, exp_of_sub C (show -a ^ 2 + c + -(2 * a * b * t) + (d + -b ^ 2) * t ^ 2 =
    c + d * t ^ 2 - (a + b * t) ^ 2 by ring)]
  have h2 := S.rootPi_ne
  have h3 := C.exp_ne ((a + b * t) ^ 2)
  field_simp
  ring

/-- RUBI 8.1 #38, over ℝ. -/
theorem rubi08_01Rule038XPowerTimesExpOfQuadraticBinomialTimesErfcReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule038XPowerTimesExpOfQuadraticBinomialTimesErfcReduction.heads rubi08_01Rule038XPowerTimesExpOfQuadraticBinomialTimesErfcReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_01Rule038XPowerTimesExpOfQuadraticBinomialTimesErfcReduction.heads, Heads.erfc], fun E hE => rubi08_01Rule038XPowerTimesExpOfQuadraticBinomialTimesErfcReduction_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E) (SignSymmetryLaws.real E)
    (ErfcHeadHasItsMeaning.real (by simp [rubi08_01Rule038XPowerTimesExpOfQuadraticBinomialTimesErfcReduction.heads]) hE)⟩

/-- RUBI 8.1 #38, over ℂ. -/
theorem rubi08_01Rule038XPowerTimesExpOfQuadraticBinomialTimesErfcReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule038XPowerTimesExpOfQuadraticBinomialTimesErfcReduction.heads rubi08_01Rule038XPowerTimesExpOfQuadraticBinomialTimesErfcReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_01Rule038XPowerTimesExpOfQuadraticBinomialTimesErfcReduction.heads, Heads.erfc], fun E hE => rubi08_01Rule038XPowerTimesExpOfQuadraticBinomialTimesErfcReduction_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E) (SignSymmetryLaws.complex E)
    (ErfcHeadHasItsMeaning.complex (by simp [rubi08_01Rule038XPowerTimesExpOfQuadraticBinomialTimesErfcReduction.heads]) hE)⟩

/-- RUBI 8.1 #39, in any interpretation with these laws. -/
theorem rubi08_01Rule039XPowerTimesExpOfQuadraticBinomialTimesErfiReduction_holds_of_laws (K : PowerDerivativeLaws I P) (C : TrigAndExpLaws I)
    (S : SignSymmetryLaws I) {G : 𝕜 → 𝕜} (hEi : ErfiHeadHasItsMeaning I G) :
    ReductionHoldsForAllExponents I P "x" rubi08_01Rule039XPowerTimesExpOfQuadraticBinomialTimesErfiReduction.conditions rubi08_01Rule039XPowerTimesExpOfQuadraticBinomialTimesErfiReduction.body rubi08_01Rule039XPowerTimesExpOfQuadraticBinomialTimesErfiReduction.result rubi08_01Rule039XPowerTimesExpOfQuadraticBinomialTimesErfiReduction.integrals := by
  intro env hcs t hF
  simp [rubi08_01Rule039XPowerTimesExpOfQuadraticBinomialTimesErfiReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, hEi.head, hEi.dom, I.toInt?_eq,
    K.pow_neg_one, K.pow_two, pow_four_of_powerDerivativeLaws K, S.rootPi, S.rootPi_ne, S.pi_ne, C.exp_ne, two_ne_zero_of_trigAndExpLaws]
    at hcs hF ⊢
  generalize env "m" = m, env "c" = c, env "d" = d, env "a" = a, env "b" = b at *
  casesm* _ ∧ _
  have h0 : t ≠ 0 := K.ne_zero _ _ hF.self_of_nhds
  have h1 := eventually_pow_defined_of_int_shift K (-1) hF (show m + -1 = m + ((-1 : ℤ) : 𝕜) by push_cast; rfl)
  have h2 := eventually_pow_defined_of_int_shift K (-2) hF (show m + -2 = m + ((-2 : ℤ) : 𝕜) by push_cast; rfl)
  have hp := K.hasDerivAt_pow_sub_one h1.self_of_nhds
  rw [show m + -1 - 1 = m + -2 by ring] at hp
  have e1 : P.pow t (m + -1) = P.pow t (m + -2) * t := by
    rw [← K.pow_add_one _ h0]; congr 1; ring
  have e2 : P.pow t m = P.pow t (m + -2) * t ^ 2 := by
    rw [← K.pow_add_two _ h0]; congr 1; ring
  have hg := hEi.comp (hasDerivAt_const_add_const_mul (a := a) (b := b) (t := t))
  have he := exp_comp C (hasDerivAt_add_mul_sq (a := c) (b := d) (t := t))
  refine ⟨⟨h1, h2⟩, fun Φ H1 H2 => ⟨by from_hyps, ?_⟩⟩
  deriv_sum
  rw [e1, e2, exp_of_add C (show a ^ 2 + c + 2 * a * b * t + (b ^ 2 + d) * t ^ 2 =
    c + d * t ^ 2 + (a + b * t) ^ 2 by ring)]
  have h2 := S.rootPi_ne
  have h3 := C.exp_ne ((a + b * t) ^ 2)
  field_simp
  ring

/-- RUBI 8.1 #39, over ℝ. -/
theorem rubi08_01Rule039XPowerTimesExpOfQuadraticBinomialTimesErfiReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule039XPowerTimesExpOfQuadraticBinomialTimesErfiReduction.heads rubi08_01Rule039XPowerTimesExpOfQuadraticBinomialTimesErfiReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_01Rule039XPowerTimesExpOfQuadraticBinomialTimesErfiReduction.heads, Heads.erfi], fun E hE => rubi08_01Rule039XPowerTimesExpOfQuadraticBinomialTimesErfiReduction_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E) (SignSymmetryLaws.real E)
    (ErfiHeadHasItsMeaning.real (by simp [rubi08_01Rule039XPowerTimesExpOfQuadraticBinomialTimesErfiReduction.heads]) hE)⟩

/-- RUBI 8.1 #39, over ℂ. -/
theorem rubi08_01Rule039XPowerTimesExpOfQuadraticBinomialTimesErfiReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule039XPowerTimesExpOfQuadraticBinomialTimesErfiReduction.heads rubi08_01Rule039XPowerTimesExpOfQuadraticBinomialTimesErfiReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_01Rule039XPowerTimesExpOfQuadraticBinomialTimesErfiReduction.heads, Heads.erfi], fun E hE => rubi08_01Rule039XPowerTimesExpOfQuadraticBinomialTimesErfiReduction_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E) (SignSymmetryLaws.complex E)
    (ErfiHeadHasItsMeaning.complex (by simp [rubi08_01Rule039XPowerTimesExpOfQuadraticBinomialTimesErfiReduction.heads]) hE)⟩

/-- RUBI 8.1 #41, in any interpretation with these laws. -/
theorem rubi08_01Rule041ExpOfQuadraticBinomialTimesErfcOverXExpansion_holds_of_laws (K : PowerDerivativeLaws I P) {G0 G1 : 𝕜 → 𝕜} (hE : ErfHeadHasItsMeaning I G0) (hEc : ErfcHeadHasItsMeaning I G1)
    (hs : ∀ z, G1 z = 1 - G0 z) :
    ReductionHoldsForAllExponents I P "x" rubi08_01Rule041ExpOfQuadraticBinomialTimesErfcOverXExpansion.conditions rubi08_01Rule041ExpOfQuadraticBinomialTimesErfcOverXExpansion.body rubi08_01Rule041ExpOfQuadraticBinomialTimesErfcOverXExpansion.result rubi08_01Rule041ExpOfQuadraticBinomialTimesErfcOverXExpansion.integrals := by
  intro env hcs t hF
  simp [rubi08_01Rule041ExpOfQuadraticBinomialTimesErfcOverXExpansion, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, hE.head, hE.dom, hEc.head, hEc.dom, I.toInt?_eq,
    K.pow_neg_one, K.pow_two, pow_four_of_powerDerivativeLaws K, two_ne_zero_of_trigAndExpLaws]
    at hcs hF ⊢
  generalize env "c" = c, env "d" = d, env "b" = b at *
  casesm* _ ∧ _
  refine ⟨hF, ?_⟩
  intro Φ H1 H2
  deriv_sum
  rw [hs]
  ring

/-- RUBI 8.1 #41, over ℝ. -/
theorem rubi08_01Rule041ExpOfQuadraticBinomialTimesErfcOverXExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule041ExpOfQuadraticBinomialTimesErfcOverXExpansion.heads rubi08_01Rule041ExpOfQuadraticBinomialTimesErfcOverXExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_01Rule041ExpOfQuadraticBinomialTimesErfcOverXExpansion.heads, Heads.erf, Heads.erfc], fun E hE => rubi08_01Rule041ExpOfQuadraticBinomialTimesErfcOverXExpansion_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (ErfHeadHasItsMeaning.real (by simp [rubi08_01Rule041ExpOfQuadraticBinomialTimesErfcOverXExpansion.heads]) hE) (ErfcHeadHasItsMeaning.real (by simp [rubi08_01Rule041ExpOfQuadraticBinomialTimesErfcOverXExpansion.heads]) hE) (fun _ => rfl)⟩

/-- RUBI 8.1 #41, over ℂ. -/
theorem rubi08_01Rule041ExpOfQuadraticBinomialTimesErfcOverXExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule041ExpOfQuadraticBinomialTimesErfcOverXExpansion.heads rubi08_01Rule041ExpOfQuadraticBinomialTimesErfcOverXExpansion .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_01Rule041ExpOfQuadraticBinomialTimesErfcOverXExpansion.heads, Heads.erf, Heads.erfc], fun E hE => rubi08_01Rule041ExpOfQuadraticBinomialTimesErfcOverXExpansion_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (ErfHeadHasItsMeaning.complex (by simp [rubi08_01Rule041ExpOfQuadraticBinomialTimesErfcOverXExpansion.heads]) hE) (ErfcHeadHasItsMeaning.complex (by simp [rubi08_01Rule041ExpOfQuadraticBinomialTimesErfcOverXExpansion.heads]) hE) (fun _ => rfl)⟩

/-- RUBI 8.1 #43, in any interpretation with these laws. -/
theorem rubi08_01Rule043XPowerTimesExpOfQuadraticBinomialTimesErfReduction_holds_of_laws (K : PowerDerivativeLaws I P) (C : TrigAndExpLaws I)
    (S : SignSymmetryLaws I) {G : 𝕜 → 𝕜} (hE : ErfHeadHasItsMeaning I G) :
    ReductionHoldsForAllExponents I P "x" rubi08_01Rule043XPowerTimesExpOfQuadraticBinomialTimesErfReduction.conditions rubi08_01Rule043XPowerTimesExpOfQuadraticBinomialTimesErfReduction.body rubi08_01Rule043XPowerTimesExpOfQuadraticBinomialTimesErfReduction.result rubi08_01Rule043XPowerTimesExpOfQuadraticBinomialTimesErfReduction.integrals := by
  intro env hcs t hF
  simp [rubi08_01Rule043XPowerTimesExpOfQuadraticBinomialTimesErfReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, hE.head, hE.dom, I.toInt?_eq,
    K.pow_neg_one, K.pow_two, pow_four_of_powerDerivativeLaws K, S.rootPi, S.rootPi_ne, S.pi_ne, C.exp_ne, two_ne_zero_of_trigAndExpLaws]
    at hcs hF ⊢
  generalize env "m" = m, env "c" = c, env "d" = d, env "a" = a, env "b" = b at *
  casesm* _ ∧ _
  have hm : m + 1 ≠ 0 := S.add_one_ne_zero_of_pos_or_lt_neg_one (.inr (.inr (.inl ‹_›)))
  have h0 : t ≠ 0 := K.ne_zero _ _ hF.self_of_nhds
  have h1 := eventually_pow_defined_of_int_shift K 1 hF (show m + 1 = m + ((1 : ℤ) : 𝕜) by push_cast; rfl)
  have h2 := eventually_pow_defined_of_int_shift K 2 hF (show m + 2 = m + ((2 : ℤ) : 𝕜) by push_cast; rfl)
  have hp := K.hasDerivAt_pow_sub_one h1.self_of_nhds
  rw [add_sub_cancel_right] at hp
  have e1 : P.pow t (m + 1) = P.pow t m * t := K.pow_add_one _ h0
  have e2 : P.pow t (m + 2) = P.pow t m * t ^ 2 := K.pow_add_two _ h0
  have hg := hE.comp (hasDerivAt_const_add_const_mul (a := a) (b := b) (t := t))
  have he := exp_comp C (hasDerivAt_add_mul_sq (a := c) (b := d) (t := t))
  refine ⟨⟨h1, h2⟩, fun Φ H1 H2 => ⟨by from_hyps, ?_⟩⟩
  deriv_sum
  rw [e1, e2, exp_of_sub C (show -a ^ 2 + c + -(2 * a * b * t) + (d + -b ^ 2) * t ^ 2 =
    c + d * t ^ 2 - (a + b * t) ^ 2 by ring)]
  have h2 := S.rootPi_ne
  have h3 := C.exp_ne ((a + b * t) ^ 2)
  field_simp
  ring

/-- RUBI 8.1 #43, over ℝ. -/
theorem rubi08_01Rule043XPowerTimesExpOfQuadraticBinomialTimesErfReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule043XPowerTimesExpOfQuadraticBinomialTimesErfReduction.heads rubi08_01Rule043XPowerTimesExpOfQuadraticBinomialTimesErfReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_01Rule043XPowerTimesExpOfQuadraticBinomialTimesErfReduction.heads, Heads.erf], fun E hE => rubi08_01Rule043XPowerTimesExpOfQuadraticBinomialTimesErfReduction_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E) (SignSymmetryLaws.real E)
    (ErfHeadHasItsMeaning.real (by simp [rubi08_01Rule043XPowerTimesExpOfQuadraticBinomialTimesErfReduction.heads]) hE)⟩

/-- RUBI 8.1 #43, over ℂ. -/
theorem rubi08_01Rule043XPowerTimesExpOfQuadraticBinomialTimesErfReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule043XPowerTimesExpOfQuadraticBinomialTimesErfReduction.heads rubi08_01Rule043XPowerTimesExpOfQuadraticBinomialTimesErfReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_01Rule043XPowerTimesExpOfQuadraticBinomialTimesErfReduction.heads, Heads.erf], fun E hE => rubi08_01Rule043XPowerTimesExpOfQuadraticBinomialTimesErfReduction_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E) (SignSymmetryLaws.complex E)
    (ErfHeadHasItsMeaning.complex (by simp [rubi08_01Rule043XPowerTimesExpOfQuadraticBinomialTimesErfReduction.heads]) hE)⟩

/-- RUBI 8.1 #44, in any interpretation with these laws. -/
theorem rubi08_01Rule044XPowerTimesExpOfQuadraticBinomialTimesErfcReduction_holds_of_laws (K : PowerDerivativeLaws I P) (C : TrigAndExpLaws I)
    (S : SignSymmetryLaws I) {G : 𝕜 → 𝕜} (hEc : ErfcHeadHasItsMeaning I G) :
    ReductionHoldsForAllExponents I P "x" rubi08_01Rule044XPowerTimesExpOfQuadraticBinomialTimesErfcReduction.conditions rubi08_01Rule044XPowerTimesExpOfQuadraticBinomialTimesErfcReduction.body rubi08_01Rule044XPowerTimesExpOfQuadraticBinomialTimesErfcReduction.result rubi08_01Rule044XPowerTimesExpOfQuadraticBinomialTimesErfcReduction.integrals := by
  intro env hcs t hF
  simp [rubi08_01Rule044XPowerTimesExpOfQuadraticBinomialTimesErfcReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, hEc.head, hEc.dom, I.toInt?_eq,
    K.pow_neg_one, K.pow_two, pow_four_of_powerDerivativeLaws K, S.rootPi, S.rootPi_ne, S.pi_ne, C.exp_ne, two_ne_zero_of_trigAndExpLaws]
    at hcs hF ⊢
  generalize env "m" = m, env "c" = c, env "d" = d, env "a" = a, env "b" = b at *
  casesm* _ ∧ _
  have hm : m + 1 ≠ 0 := S.add_one_ne_zero_of_pos_or_lt_neg_one (.inr (.inr (.inl ‹_›)))
  have h0 : t ≠ 0 := K.ne_zero _ _ hF.self_of_nhds
  have h1 := eventually_pow_defined_of_int_shift K 1 hF (show m + 1 = m + ((1 : ℤ) : 𝕜) by push_cast; rfl)
  have h2 := eventually_pow_defined_of_int_shift K 2 hF (show m + 2 = m + ((2 : ℤ) : 𝕜) by push_cast; rfl)
  have hp := K.hasDerivAt_pow_sub_one h1.self_of_nhds
  rw [add_sub_cancel_right] at hp
  have e1 : P.pow t (m + 1) = P.pow t m * t := K.pow_add_one _ h0
  have e2 : P.pow t (m + 2) = P.pow t m * t ^ 2 := K.pow_add_two _ h0
  have hg := hEc.comp (hasDerivAt_const_add_const_mul (a := a) (b := b) (t := t))
  have he := exp_comp C (hasDerivAt_add_mul_sq (a := c) (b := d) (t := t))
  refine ⟨⟨h1, h2⟩, fun Φ H1 H2 => ⟨by from_hyps, ?_⟩⟩
  deriv_sum
  rw [e1, e2, exp_of_sub C (show -a ^ 2 + c + -(2 * a * b * t) + (d + -b ^ 2) * t ^ 2 =
    c + d * t ^ 2 - (a + b * t) ^ 2 by ring)]
  have h2 := S.rootPi_ne
  have h3 := C.exp_ne ((a + b * t) ^ 2)
  field_simp
  ring

/-- RUBI 8.1 #44, over ℝ. -/
theorem rubi08_01Rule044XPowerTimesExpOfQuadraticBinomialTimesErfcReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule044XPowerTimesExpOfQuadraticBinomialTimesErfcReduction.heads rubi08_01Rule044XPowerTimesExpOfQuadraticBinomialTimesErfcReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_01Rule044XPowerTimesExpOfQuadraticBinomialTimesErfcReduction.heads, Heads.erfc], fun E hE => rubi08_01Rule044XPowerTimesExpOfQuadraticBinomialTimesErfcReduction_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E) (SignSymmetryLaws.real E)
    (ErfcHeadHasItsMeaning.real (by simp [rubi08_01Rule044XPowerTimesExpOfQuadraticBinomialTimesErfcReduction.heads]) hE)⟩

/-- RUBI 8.1 #44, over ℂ. -/
theorem rubi08_01Rule044XPowerTimesExpOfQuadraticBinomialTimesErfcReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule044XPowerTimesExpOfQuadraticBinomialTimesErfcReduction.heads rubi08_01Rule044XPowerTimesExpOfQuadraticBinomialTimesErfcReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_01Rule044XPowerTimesExpOfQuadraticBinomialTimesErfcReduction.heads, Heads.erfc], fun E hE => rubi08_01Rule044XPowerTimesExpOfQuadraticBinomialTimesErfcReduction_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E) (SignSymmetryLaws.complex E)
    (ErfcHeadHasItsMeaning.complex (by simp [rubi08_01Rule044XPowerTimesExpOfQuadraticBinomialTimesErfcReduction.heads]) hE)⟩

omit [CharZero 𝕜] in
/-- RUBI 8.1 #45, in any interpretation with these laws. -/
theorem rubi08_01Rule045XPowerTimesExpOfQuadraticBinomialTimesErfiReduction_holds_of_laws (K : PowerDerivativeLaws I P) (C : TrigAndExpLaws I)
    (S : SignSymmetryLaws I) {G : 𝕜 → 𝕜} (hEi : ErfiHeadHasItsMeaning I G) :
    ReductionHoldsForAllExponents I P "x" rubi08_01Rule045XPowerTimesExpOfQuadraticBinomialTimesErfiReduction.conditions rubi08_01Rule045XPowerTimesExpOfQuadraticBinomialTimesErfiReduction.body rubi08_01Rule045XPowerTimesExpOfQuadraticBinomialTimesErfiReduction.result rubi08_01Rule045XPowerTimesExpOfQuadraticBinomialTimesErfiReduction.integrals := by
  intro env hcs t hF
  simp [rubi08_01Rule045XPowerTimesExpOfQuadraticBinomialTimesErfiReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, hEi.head, hEi.dom, I.toInt?_eq,
    K.pow_neg_one, K.pow_two, pow_four_of_powerDerivativeLaws K, S.rootPi, S.rootPi_ne, S.pi_ne, C.exp_ne, two_ne_zero_of_trigAndExpLaws]
    at hcs hF ⊢
  generalize env "m" = m, env "c" = c, env "d" = d, env "a" = a, env "b" = b at *
  casesm* _ ∧ _
  have hm : m + 1 ≠ 0 := S.add_one_ne_zero_of_pos_or_lt_neg_one (.inr (.inr (.inl ‹_›)))
  have h0 : t ≠ 0 := K.ne_zero _ _ hF.self_of_nhds
  have h1 := eventually_pow_defined_of_int_shift K 1 hF (show m + 1 = m + ((1 : ℤ) : 𝕜) by push_cast; rfl)
  have h2 := eventually_pow_defined_of_int_shift K 2 hF (show m + 2 = m + ((2 : ℤ) : 𝕜) by push_cast; rfl)
  have hp := K.hasDerivAt_pow_sub_one h1.self_of_nhds
  rw [add_sub_cancel_right] at hp
  have e1 : P.pow t (m + 1) = P.pow t m * t := K.pow_add_one _ h0
  have e2 : P.pow t (m + 2) = P.pow t m * t ^ 2 := K.pow_add_two _ h0
  have hg := hEi.comp (hasDerivAt_const_add_const_mul (a := a) (b := b) (t := t))
  have he := exp_comp C (hasDerivAt_add_mul_sq (a := c) (b := d) (t := t))
  refine ⟨⟨h1, h2⟩, fun Φ H1 H2 => ⟨by from_hyps, ?_⟩⟩
  deriv_sum
  rw [e1, e2, exp_of_add C (show a ^ 2 + c + 2 * a * b * t + (b ^ 2 + d) * t ^ 2 =
    c + d * t ^ 2 + (a + b * t) ^ 2 by ring)]
  have h2 := S.rootPi_ne
  have h3 := C.exp_ne ((a + b * t) ^ 2)
  field_simp
  ring

/-- RUBI 8.1 #45, over ℝ. -/
theorem rubi08_01Rule045XPowerTimesExpOfQuadraticBinomialTimesErfiReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule045XPowerTimesExpOfQuadraticBinomialTimesErfiReduction.heads rubi08_01Rule045XPowerTimesExpOfQuadraticBinomialTimesErfiReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_01Rule045XPowerTimesExpOfQuadraticBinomialTimesErfiReduction.heads, Heads.erfi], fun E hE => rubi08_01Rule045XPowerTimesExpOfQuadraticBinomialTimesErfiReduction_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E) (SignSymmetryLaws.real E)
    (ErfiHeadHasItsMeaning.real (by simp [rubi08_01Rule045XPowerTimesExpOfQuadraticBinomialTimesErfiReduction.heads]) hE)⟩

/-- RUBI 8.1 #45, over ℂ. -/
theorem rubi08_01Rule045XPowerTimesExpOfQuadraticBinomialTimesErfiReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule045XPowerTimesExpOfQuadraticBinomialTimesErfiReduction.heads rubi08_01Rule045XPowerTimesExpOfQuadraticBinomialTimesErfiReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_01Rule045XPowerTimesExpOfQuadraticBinomialTimesErfiReduction.heads, Heads.erfi], fun E hE => rubi08_01Rule045XPowerTimesExpOfQuadraticBinomialTimesErfiReduction_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E) (SignSymmetryLaws.complex E)
    (ErfiHeadHasItsMeaning.complex (by simp [rubi08_01Rule045XPowerTimesExpOfQuadraticBinomialTimesErfiReduction.heads]) hE)⟩

end

end OSR.Rubi
