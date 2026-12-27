module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter08.Section08_02.StatedRules019To034OfExpSinOrCosTimesPowersOfFresnelSAndFresnelC
public import OSR.Rubi.Chapter08.Section08_02.StatedRules035To050OfXPowerTimesSinOrCosTimesPowersOfFresnelSAndFresnelC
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

Products of the sine or the cosine of `c + d x^2`, a power of `x`, and a Fresnel integral of `b x`, for
`d^2 = π^2 b^4/4`, that is `d = ±π b^2/2`. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- RUBI 8.2 #23, in any interpretation with these laws. -/
theorem rubi08_02Rule023SinOfXSquaredTimesFresnelSPowerSubstitution_holds_of_laws (K : PowerDerivativeLaws I P) (C : TrigAndExpLaws I)
    (S : SignSymmetryLaws I) {G : 𝕜 → 𝕜} (hS : FresnelSHeadHasItsMeaning I G) :
    SubstitutionHoldsForAllExponents I P "x" rubi08_02Rule023SinOfXSquaredTimesFresnelSPowerSubstitution.conditions rubi08_02Rule023SinOfXSquaredTimesFresnelSPowerSubstitution.body rubi08_02Rule023SinOfXSquaredTimesFresnelSPowerSubstitution.result rubi08_02Rule023SinOfXSquaredTimesFresnelSPowerSubstitution.integrals rubi08_02Rule023SinOfXSquaredTimesFresnelSPowerSubstitution.substs := by
  intro env hcs t hF
  simp [rubi08_02Rule023SinOfXSquaredTimesFresnelSPowerSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers, hS.head, hS.dom, I.toInt?_eq,
    K.pow_neg_one, K.pow_two, pow_four_of_powerDerivativeLaws K, S.rootPi, S.rootPi_ne, S.pi_ne, C.exp_ne, two_ne_zero_of_trigAndExpLaws]
    at hcs hF ⊢
  generalize env "d" = d, env "b" = b, env "n" = n at *
  casesm* _ ∧ _
  have hb : b ≠ 0 := ‹_›
  have hd : d ≠ 0 := ‹_›
  obtain ⟨ε, hε, hpi, hg⟩ := exists_sign_hasDerivAt_fresnelS_mul S hS (t := t) ‹d ^ 2 = _› hb
  have h4 : ε ≠ 0 := by rcases hε with rfl | rfl <;> simp
  have hu : HasDerivAt (fun v => d * v ^ 2) (d * (2 * t)) t := by
    simpa using hasDerivAt_add_mul_sq (a := 0) (b := d) (t := t)
  have hs := sin_comp C hu
  have hc := cos_comp C hu
  have h6 := C.sq (d * t ^ 2)
  have hπ := S.pi_ne
  refine ⟨eventually_nhds_pow_defined K hF.self_of_nhds, fun Φ H1 => ⟨by from_hyps, ?_⟩⟩
  have H := H1.comp t hg
  simp only [Function.comp_def] at H
  deriv_sum
  rw [hpi]
  rcases hε with rfl | rfl <;> field_simp <;> ring

/-- RUBI 8.2 #23, over ℝ. -/
theorem rubi08_02Rule023SinOfXSquaredTimesFresnelSPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_02Rule023SinOfXSquaredTimesFresnelSPowerSubstitution.heads rubi08_02Rule023SinOfXSquaredTimesFresnelSPowerSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_02Rule023SinOfXSquaredTimesFresnelSPowerSubstitution.heads, Heads.fresnelS], fun E hE => rubi08_02Rule023SinOfXSquaredTimesFresnelSPowerSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E) (SignSymmetryLaws.real E)
    (FresnelSHeadHasItsMeaning.real (by simp [rubi08_02Rule023SinOfXSquaredTimesFresnelSPowerSubstitution.heads]) hE)⟩

/-- RUBI 8.2 #23, over ℂ. -/
theorem rubi08_02Rule023SinOfXSquaredTimesFresnelSPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_02Rule023SinOfXSquaredTimesFresnelSPowerSubstitution.heads rubi08_02Rule023SinOfXSquaredTimesFresnelSPowerSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_02Rule023SinOfXSquaredTimesFresnelSPowerSubstitution.heads, Heads.fresnelS], fun E hE => rubi08_02Rule023SinOfXSquaredTimesFresnelSPowerSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E) (SignSymmetryLaws.complex E)
    (FresnelSHeadHasItsMeaning.complex (by simp [rubi08_02Rule023SinOfXSquaredTimesFresnelSPowerSubstitution.heads]) hE)⟩

/-- RUBI 8.2 #24 for `d = π b^2/2`, in any interpretation with these laws. -/
theorem rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitutionNondegenerate_holds_of_laws (K : PowerDerivativeLaws I P) (C : TrigAndExpLaws I)
    (S : SignSymmetryLaws I) {G : 𝕜 → 𝕜} (hC : FresnelCHeadHasItsMeaning I G) :
    SubstitutionHoldsForAllExponents I P "x" rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitutionNondegenerate.conditions rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitutionNondegenerate.body rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitutionNondegenerate.result rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitutionNondegenerate.integrals rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitutionNondegenerate.substs := by
  intro env hcs t hF
  simp [rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitutionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers, hC.head, hC.dom, I.toInt?_eq,
    K.pow_neg_one, K.pow_two, pow_four_of_powerDerivativeLaws K, S.rootPi, S.rootPi_ne, S.pi_ne, C.exp_ne, two_ne_zero_of_trigAndExpLaws]
    at hcs hF ⊢
  generalize env "d" = d, env "b" = b, env "n" = n at *
  casesm* _ ∧ _
  have hb : b ≠ 0 := ‹_›
  have hd : d = I.pi * 2⁻¹ * b ^ 2 := ‹_›
  have hd0 : d ≠ 0 := ‹_›
  have hg := hC.comp (hasDerivAt_const_mul_self (b := b) (t := t))
  beta_reduce at hg
  rw [show I.pi * 2⁻¹ * (b * t) ^ 2 = d * t ^ 2 by rw [hd]; ring] at hg
  refine ⟨eventually_nhds_pow_defined K hF.self_of_nhds, fun Φ H1 => ⟨by from_hyps, ?_⟩⟩
  have H := H1.comp t hg
  simp only [Function.comp_def] at H
  have hπ := S.pi_ne
  deriv_sum
  rw [hd]
  field_simp
  ring

/-- RUBI 8.2 #24 for `d = π b^2/2`, over ℝ. -/
theorem rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitutionNondegenerate_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitutionNondegenerate.heads rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitutionNondegenerate .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitutionNondegenerate.heads, rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitution.heads, Heads.fresnelC], fun E hE => rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitutionNondegenerate_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E) (SignSymmetryLaws.real E)
    (FresnelCHeadHasItsMeaning.real (by simp [rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitutionNondegenerate.heads, rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitution.heads]) hE)⟩

/-- RUBI 8.2 #24 for `d = π b^2/2`, over ℂ. -/
theorem rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitutionNondegenerate_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitutionNondegenerate.heads rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitutionNondegenerate .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitutionNondegenerate.heads, rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitution.heads, Heads.fresnelC], fun E hE => rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitutionNondegenerate_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E) (SignSymmetryLaws.complex E)
    (FresnelCHeadHasItsMeaning.complex (by simp [rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitutionNondegenerate.heads, rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitution.heads]) hE)⟩

/-- RUBI 8.2 #25, in any interpretation with these laws. -/
theorem rubi08_02Rule025SinOfQuadraticBinomialTimesFresnelSExpansion_holds_of_laws (K : PowerDerivativeLaws I P) (C : TrigAndExpLaws I)
    (S : SignSymmetryLaws I) {G : 𝕜 → 𝕜} (hS : FresnelSHeadHasItsMeaning I G) :
    ReductionHoldsForAllExponents I P "x" rubi08_02Rule025SinOfQuadraticBinomialTimesFresnelSExpansion.conditions rubi08_02Rule025SinOfQuadraticBinomialTimesFresnelSExpansion.body rubi08_02Rule025SinOfQuadraticBinomialTimesFresnelSExpansion.result rubi08_02Rule025SinOfQuadraticBinomialTimesFresnelSExpansion.integrals := by
  intro env hcs t hF
  simp [rubi08_02Rule025SinOfQuadraticBinomialTimesFresnelSExpansion, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, hS.head, hS.dom, I.toInt?_eq,
    K.pow_neg_one, K.pow_two, pow_four_of_powerDerivativeLaws K, S.rootPi, S.rootPi_ne, S.pi_ne, C.exp_ne, two_ne_zero_of_trigAndExpLaws]
    at hcs hF ⊢
  generalize env "c" = c, env "d" = d, env "b" = b at *
  casesm* _ ∧ _
  intro Φ H1 H2
  deriv_sum
  rw [C.sin_add]
  ring

/-- RUBI 8.2 #25, over ℝ. -/
theorem rubi08_02Rule025SinOfQuadraticBinomialTimesFresnelSExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_02Rule025SinOfQuadraticBinomialTimesFresnelSExpansion.heads rubi08_02Rule025SinOfQuadraticBinomialTimesFresnelSExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_02Rule025SinOfQuadraticBinomialTimesFresnelSExpansion.heads, Heads.fresnelS], fun E hE => rubi08_02Rule025SinOfQuadraticBinomialTimesFresnelSExpansion_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E) (SignSymmetryLaws.real E)
    (FresnelSHeadHasItsMeaning.real (by simp [rubi08_02Rule025SinOfQuadraticBinomialTimesFresnelSExpansion.heads]) hE)⟩

/-- RUBI 8.2 #25, over ℂ. -/
theorem rubi08_02Rule025SinOfQuadraticBinomialTimesFresnelSExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_02Rule025SinOfQuadraticBinomialTimesFresnelSExpansion.heads rubi08_02Rule025SinOfQuadraticBinomialTimesFresnelSExpansion .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_02Rule025SinOfQuadraticBinomialTimesFresnelSExpansion.heads, Heads.fresnelS], fun E hE => rubi08_02Rule025SinOfQuadraticBinomialTimesFresnelSExpansion_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E) (SignSymmetryLaws.complex E)
    (FresnelSHeadHasItsMeaning.complex (by simp [rubi08_02Rule025SinOfQuadraticBinomialTimesFresnelSExpansion.heads]) hE)⟩

/-- RUBI 8.2 #26, in any interpretation with these laws. -/
theorem rubi08_02Rule026CosOfQuadraticBinomialTimesFresnelCExpansion_holds_of_laws (K : PowerDerivativeLaws I P) (C : TrigAndExpLaws I)
    (S : SignSymmetryLaws I) {G : 𝕜 → 𝕜} (hC : FresnelCHeadHasItsMeaning I G) :
    ReductionHoldsForAllExponents I P "x" rubi08_02Rule026CosOfQuadraticBinomialTimesFresnelCExpansion.conditions rubi08_02Rule026CosOfQuadraticBinomialTimesFresnelCExpansion.body rubi08_02Rule026CosOfQuadraticBinomialTimesFresnelCExpansion.result rubi08_02Rule026CosOfQuadraticBinomialTimesFresnelCExpansion.integrals := by
  intro env hcs t hF
  simp [rubi08_02Rule026CosOfQuadraticBinomialTimesFresnelCExpansion, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, hC.head, hC.dom, I.toInt?_eq,
    K.pow_neg_one, K.pow_two, pow_four_of_powerDerivativeLaws K, S.rootPi, S.rootPi_ne, S.pi_ne, C.exp_ne, two_ne_zero_of_trigAndExpLaws]
    at hcs hF ⊢
  generalize env "c" = c, env "d" = d, env "b" = b at *
  casesm* _ ∧ _
  intro Φ H1 H2
  deriv_sum
  rw [C.cos_add]
  ring

/-- RUBI 8.2 #26, over ℝ. -/
theorem rubi08_02Rule026CosOfQuadraticBinomialTimesFresnelCExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_02Rule026CosOfQuadraticBinomialTimesFresnelCExpansion.heads rubi08_02Rule026CosOfQuadraticBinomialTimesFresnelCExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_02Rule026CosOfQuadraticBinomialTimesFresnelCExpansion.heads, Heads.fresnelC], fun E hE => rubi08_02Rule026CosOfQuadraticBinomialTimesFresnelCExpansion_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E) (SignSymmetryLaws.real E)
    (FresnelCHeadHasItsMeaning.real (by simp [rubi08_02Rule026CosOfQuadraticBinomialTimesFresnelCExpansion.heads]) hE)⟩

/-- RUBI 8.2 #26, over ℂ. -/
theorem rubi08_02Rule026CosOfQuadraticBinomialTimesFresnelCExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_02Rule026CosOfQuadraticBinomialTimesFresnelCExpansion.heads rubi08_02Rule026CosOfQuadraticBinomialTimesFresnelCExpansion .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_02Rule026CosOfQuadraticBinomialTimesFresnelCExpansion.heads, Heads.fresnelC], fun E hE => rubi08_02Rule026CosOfQuadraticBinomialTimesFresnelCExpansion_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E) (SignSymmetryLaws.complex E)
    (FresnelCHeadHasItsMeaning.complex (by simp [rubi08_02Rule026CosOfQuadraticBinomialTimesFresnelCExpansion.heads]) hE)⟩

/-- RUBI 8.2 #31, in any interpretation with these laws. -/
theorem rubi08_02Rule031CosOfQuadraticBinomialTimesFresnelSExpansion_holds_of_laws (K : PowerDerivativeLaws I P) (C : TrigAndExpLaws I)
    (S : SignSymmetryLaws I) {G : 𝕜 → 𝕜} (hS : FresnelSHeadHasItsMeaning I G) :
    ReductionHoldsForAllExponents I P "x" rubi08_02Rule031CosOfQuadraticBinomialTimesFresnelSExpansion.conditions rubi08_02Rule031CosOfQuadraticBinomialTimesFresnelSExpansion.body rubi08_02Rule031CosOfQuadraticBinomialTimesFresnelSExpansion.result rubi08_02Rule031CosOfQuadraticBinomialTimesFresnelSExpansion.integrals := by
  intro env hcs t hF
  simp [rubi08_02Rule031CosOfQuadraticBinomialTimesFresnelSExpansion, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, hS.head, hS.dom, I.toInt?_eq,
    K.pow_neg_one, K.pow_two, pow_four_of_powerDerivativeLaws K, S.rootPi, S.rootPi_ne, S.pi_ne, C.exp_ne, two_ne_zero_of_trigAndExpLaws]
    at hcs hF ⊢
  generalize env "c" = c, env "d" = d, env "b" = b at *
  casesm* _ ∧ _
  intro Φ H1 H2
  deriv_sum
  rw [C.cos_add]
  ring

/-- RUBI 8.2 #31, over ℝ. -/
theorem rubi08_02Rule031CosOfQuadraticBinomialTimesFresnelSExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_02Rule031CosOfQuadraticBinomialTimesFresnelSExpansion.heads rubi08_02Rule031CosOfQuadraticBinomialTimesFresnelSExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_02Rule031CosOfQuadraticBinomialTimesFresnelSExpansion.heads, Heads.fresnelS], fun E hE => rubi08_02Rule031CosOfQuadraticBinomialTimesFresnelSExpansion_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E) (SignSymmetryLaws.real E)
    (FresnelSHeadHasItsMeaning.real (by simp [rubi08_02Rule031CosOfQuadraticBinomialTimesFresnelSExpansion.heads]) hE)⟩

/-- RUBI 8.2 #31, over ℂ. -/
theorem rubi08_02Rule031CosOfQuadraticBinomialTimesFresnelSExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_02Rule031CosOfQuadraticBinomialTimesFresnelSExpansion.heads rubi08_02Rule031CosOfQuadraticBinomialTimesFresnelSExpansion .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_02Rule031CosOfQuadraticBinomialTimesFresnelSExpansion.heads, Heads.fresnelS], fun E hE => rubi08_02Rule031CosOfQuadraticBinomialTimesFresnelSExpansion_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E) (SignSymmetryLaws.complex E)
    (FresnelSHeadHasItsMeaning.complex (by simp [rubi08_02Rule031CosOfQuadraticBinomialTimesFresnelSExpansion.heads]) hE)⟩

/-- RUBI 8.2 #32, in any interpretation with these laws. -/
theorem rubi08_02Rule032SinOfQuadraticBinomialTimesFresnelCExpansion_holds_of_laws (K : PowerDerivativeLaws I P) (C : TrigAndExpLaws I)
    (S : SignSymmetryLaws I) {G : 𝕜 → 𝕜} (hC : FresnelCHeadHasItsMeaning I G) :
    ReductionHoldsForAllExponents I P "x" rubi08_02Rule032SinOfQuadraticBinomialTimesFresnelCExpansion.conditions rubi08_02Rule032SinOfQuadraticBinomialTimesFresnelCExpansion.body rubi08_02Rule032SinOfQuadraticBinomialTimesFresnelCExpansion.result rubi08_02Rule032SinOfQuadraticBinomialTimesFresnelCExpansion.integrals := by
  intro env hcs t hF
  simp [rubi08_02Rule032SinOfQuadraticBinomialTimesFresnelCExpansion, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, hC.head, hC.dom, I.toInt?_eq,
    K.pow_neg_one, K.pow_two, pow_four_of_powerDerivativeLaws K, S.rootPi, S.rootPi_ne, S.pi_ne, C.exp_ne, two_ne_zero_of_trigAndExpLaws]
    at hcs hF ⊢
  generalize env "c" = c, env "d" = d, env "b" = b at *
  casesm* _ ∧ _
  intro Φ H1 H2
  deriv_sum
  rw [C.sin_add]
  ring

/-- RUBI 8.2 #32, over ℝ. -/
theorem rubi08_02Rule032SinOfQuadraticBinomialTimesFresnelCExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_02Rule032SinOfQuadraticBinomialTimesFresnelCExpansion.heads rubi08_02Rule032SinOfQuadraticBinomialTimesFresnelCExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_02Rule032SinOfQuadraticBinomialTimesFresnelCExpansion.heads, Heads.fresnelC], fun E hE => rubi08_02Rule032SinOfQuadraticBinomialTimesFresnelCExpansion_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E) (SignSymmetryLaws.real E)
    (FresnelCHeadHasItsMeaning.real (by simp [rubi08_02Rule032SinOfQuadraticBinomialTimesFresnelCExpansion.heads]) hE)⟩

/-- RUBI 8.2 #32, over ℂ. -/
theorem rubi08_02Rule032SinOfQuadraticBinomialTimesFresnelCExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_02Rule032SinOfQuadraticBinomialTimesFresnelCExpansion.heads rubi08_02Rule032SinOfQuadraticBinomialTimesFresnelCExpansion .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_02Rule032SinOfQuadraticBinomialTimesFresnelCExpansion.heads, Heads.fresnelC], fun E hE => rubi08_02Rule032SinOfQuadraticBinomialTimesFresnelCExpansion_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E) (SignSymmetryLaws.complex E)
    (FresnelCHeadHasItsMeaning.complex (by simp [rubi08_02Rule032SinOfQuadraticBinomialTimesFresnelCExpansion.heads]) hE)⟩

/-- RUBI 8.2 #35, in any interpretation with these laws. -/
theorem rubi08_02Rule035XTimesSinOfXSquaredTimesFresnelSReduction_holds_of_laws (K : PowerDerivativeLaws I P) (C : TrigAndExpLaws I)
    (S : SignSymmetryLaws I) {G : 𝕜 → 𝕜} (hS : FresnelSHeadHasItsMeaning I G) :
    ReductionHoldsForAllExponents I P "x" rubi08_02Rule035XTimesSinOfXSquaredTimesFresnelSReduction.conditions rubi08_02Rule035XTimesSinOfXSquaredTimesFresnelSReduction.body rubi08_02Rule035XTimesSinOfXSquaredTimesFresnelSReduction.result rubi08_02Rule035XTimesSinOfXSquaredTimesFresnelSReduction.integrals := by
  intro env hcs t hF
  simp [rubi08_02Rule035XTimesSinOfXSquaredTimesFresnelSReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, hS.head, hS.dom, I.toInt?_eq,
    K.pow_neg_one, K.pow_two, pow_four_of_powerDerivativeLaws K, S.rootPi, S.rootPi_ne, S.pi_ne, C.exp_ne, two_ne_zero_of_trigAndExpLaws]
    at hcs hF ⊢
  generalize env "d" = d, env "b" = b at *
  casesm* _ ∧ _
  have hb : b ≠ 0 := ‹_›
  have hd : d ≠ 0 := ‹_›
  obtain ⟨ε, hε, hpi, hg⟩ := exists_sign_hasDerivAt_fresnelS_mul S hS (t := t) ‹d ^ 2 = _› hb
  have h4 : ε ≠ 0 := by rcases hε with rfl | rfl <;> simp
  have hu : HasDerivAt (fun v => d * v ^ 2) (d * (2 * t)) t := by
    simpa using hasDerivAt_add_mul_sq (a := 0) (b := d) (t := t)
  have hs := sin_comp C hu
  have hc := cos_comp C hu
  have h6 := C.sq (d * t ^ 2)
  have hπ := S.pi_ne
  intro Φ H1
  refine ⟨by from_hyps, ?_⟩
  deriv_sum
  rw [show 2 * d * t ^ 2 = 2 * (d * t ^ 2) by ring, C.sin_two, hpi]
  rcases hε with rfl | rfl <;> field_simp <;> ring

/-- RUBI 8.2 #35, over ℝ. -/
theorem rubi08_02Rule035XTimesSinOfXSquaredTimesFresnelSReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_02Rule035XTimesSinOfXSquaredTimesFresnelSReduction.heads rubi08_02Rule035XTimesSinOfXSquaredTimesFresnelSReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_02Rule035XTimesSinOfXSquaredTimesFresnelSReduction.heads, Heads.fresnelS], fun E hE => rubi08_02Rule035XTimesSinOfXSquaredTimesFresnelSReduction_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E) (SignSymmetryLaws.real E)
    (FresnelSHeadHasItsMeaning.real (by simp [rubi08_02Rule035XTimesSinOfXSquaredTimesFresnelSReduction.heads]) hE)⟩

/-- RUBI 8.2 #35, over ℂ. -/
theorem rubi08_02Rule035XTimesSinOfXSquaredTimesFresnelSReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_02Rule035XTimesSinOfXSquaredTimesFresnelSReduction.heads rubi08_02Rule035XTimesSinOfXSquaredTimesFresnelSReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_02Rule035XTimesSinOfXSquaredTimesFresnelSReduction.heads, Heads.fresnelS], fun E hE => rubi08_02Rule035XTimesSinOfXSquaredTimesFresnelSReduction_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E) (SignSymmetryLaws.complex E)
    (FresnelSHeadHasItsMeaning.complex (by simp [rubi08_02Rule035XTimesSinOfXSquaredTimesFresnelSReduction.heads]) hE)⟩

/-- RUBI 8.2 #36, in any interpretation with these laws. -/
theorem rubi08_02Rule036XTimesCosOfXSquaredTimesFresnelCReduction_holds_of_laws (K : PowerDerivativeLaws I P) (C : TrigAndExpLaws I)
    (S : SignSymmetryLaws I) {G : 𝕜 → 𝕜} (hC : FresnelCHeadHasItsMeaning I G) :
    ReductionHoldsForAllExponents I P "x" rubi08_02Rule036XTimesCosOfXSquaredTimesFresnelCReduction.conditions rubi08_02Rule036XTimesCosOfXSquaredTimesFresnelCReduction.body rubi08_02Rule036XTimesCosOfXSquaredTimesFresnelCReduction.result rubi08_02Rule036XTimesCosOfXSquaredTimesFresnelCReduction.integrals := by
  intro env hcs t hF
  simp [rubi08_02Rule036XTimesCosOfXSquaredTimesFresnelCReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, hC.head, hC.dom, I.toInt?_eq,
    K.pow_neg_one, K.pow_two, pow_four_of_powerDerivativeLaws K, S.rootPi, S.rootPi_ne, S.pi_ne, C.exp_ne, two_ne_zero_of_trigAndExpLaws]
    at hcs hF ⊢
  generalize env "d" = d, env "b" = b at *
  casesm* _ ∧ _
  have hb : b ≠ 0 := ‹_›
  have hd : d ≠ 0 := ‹_›
  obtain ⟨ε, hε, hpi, hg⟩ := exists_sign_hasDerivAt_fresnelC_mul S hC (t := t) ‹d ^ 2 = _› hb
  have h4 : ε ≠ 0 := by rcases hε with rfl | rfl <;> simp
  have hu : HasDerivAt (fun v => d * v ^ 2) (d * (2 * t)) t := by
    simpa using hasDerivAt_add_mul_sq (a := 0) (b := d) (t := t)
  have hs := sin_comp C hu
  have hc := cos_comp C hu
  have h6 := C.sq (d * t ^ 2)
  have hπ := S.pi_ne
  intro Φ H1
  refine ⟨by from_hyps, ?_⟩
  deriv_sum
  rw [show 2 * d * t ^ 2 = 2 * (d * t ^ 2) by ring, C.sin_two]
  rcases hε with rfl | rfl <;> field_simp <;> ring

/-- RUBI 8.2 #36, over ℝ. -/
theorem rubi08_02Rule036XTimesCosOfXSquaredTimesFresnelCReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_02Rule036XTimesCosOfXSquaredTimesFresnelCReduction.heads rubi08_02Rule036XTimesCosOfXSquaredTimesFresnelCReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_02Rule036XTimesCosOfXSquaredTimesFresnelCReduction.heads, Heads.fresnelC], fun E hE => rubi08_02Rule036XTimesCosOfXSquaredTimesFresnelCReduction_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E) (SignSymmetryLaws.real E)
    (FresnelCHeadHasItsMeaning.real (by simp [rubi08_02Rule036XTimesCosOfXSquaredTimesFresnelCReduction.heads]) hE)⟩

/-- RUBI 8.2 #36, over ℂ. -/
theorem rubi08_02Rule036XTimesCosOfXSquaredTimesFresnelCReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_02Rule036XTimesCosOfXSquaredTimesFresnelCReduction.heads rubi08_02Rule036XTimesCosOfXSquaredTimesFresnelCReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_02Rule036XTimesCosOfXSquaredTimesFresnelCReduction.heads, Heads.fresnelC], fun E hE => rubi08_02Rule036XTimesCosOfXSquaredTimesFresnelCReduction_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E) (SignSymmetryLaws.complex E)
    (FresnelCHeadHasItsMeaning.complex (by simp [rubi08_02Rule036XTimesCosOfXSquaredTimesFresnelCReduction.heads]) hE)⟩

/-- RUBI 8.2 #37, in any interpretation with these laws. -/
theorem rubi08_02Rule037XPowerTimesSinOfXSquaredTimesFresnelSReduction_holds_of_laws (K : PowerDerivativeLaws I P) (C : TrigAndExpLaws I)
    (S : SignSymmetryLaws I) {G : 𝕜 → 𝕜} (hS : FresnelSHeadHasItsMeaning I G) :
    ReductionHoldsForAllExponents I P "x" rubi08_02Rule037XPowerTimesSinOfXSquaredTimesFresnelSReduction.conditions rubi08_02Rule037XPowerTimesSinOfXSquaredTimesFresnelSReduction.body rubi08_02Rule037XPowerTimesSinOfXSquaredTimesFresnelSReduction.result rubi08_02Rule037XPowerTimesSinOfXSquaredTimesFresnelSReduction.integrals := by
  intro env hcs t hF
  simp [rubi08_02Rule037XPowerTimesSinOfXSquaredTimesFresnelSReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, hS.head, hS.dom, I.toInt?_eq,
    K.pow_neg_one, K.pow_two, pow_four_of_powerDerivativeLaws K, S.rootPi, S.rootPi_ne, S.pi_ne, C.exp_ne, two_ne_zero_of_trigAndExpLaws]
    at hcs hF ⊢
  generalize env "m" = m, env "d" = d, env "b" = b at *
  casesm* _ ∧ _
  have hb : b ≠ 0 := ‹_›
  have hd : d ≠ 0 := ‹_›
  have h0 : t ≠ 0 := K.ne_zero _ _ hF.self_of_nhds
  have h1 := eventually_pow_defined_of_int_shift K (-1) hF (show m + -1 = m + ((-1 : ℤ) : 𝕜) by push_cast; rfl)
  have h2 := eventually_pow_defined_of_int_shift K (-2) hF (show m + -2 = m + ((-2 : ℤ) : 𝕜) by push_cast; rfl)
  have hp := K.hasDerivAt_pow_sub_one h1.self_of_nhds
  rw [show m + -1 - 1 = m + -2 by ring] at hp
  have e1 : P.pow t (m + -1) = P.pow t (m + -2) * t := by
    rw [← K.pow_add_one _ h0]; congr 1; ring
  have e2 : P.pow t m = P.pow t (m + -2) * t ^ 2 := by
    rw [← K.pow_add_two _ h0]; congr 1; ring
  obtain ⟨ε, hε, hpi, hg⟩ := exists_sign_hasDerivAt_fresnelS_mul S hS (t := t) ‹d ^ 2 = _› hb
  have h4 : ε ≠ 0 := by rcases hε with rfl | rfl <;> simp
  have hu : HasDerivAt (fun v => d * v ^ 2) (d * (2 * t)) t := by
    simpa using hasDerivAt_add_mul_sq (a := 0) (b := d) (t := t)
  have hs := sin_comp C hu
  have hc := cos_comp C hu
  have h6 := C.sq (d * t ^ 2)
  have hπ := S.pi_ne
  refine ⟨⟨h1, h2⟩, fun Φ H1 H2 => ⟨by from_hyps, ?_⟩⟩
  deriv_sum
  rw [e1, e2, show 2 * d * t ^ 2 = 2 * (d * t ^ 2) by ring, C.sin_two, hpi]
  rcases hε with rfl | rfl <;> field_simp <;> ring

/-- RUBI 8.2 #37, over ℝ. -/
theorem rubi08_02Rule037XPowerTimesSinOfXSquaredTimesFresnelSReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_02Rule037XPowerTimesSinOfXSquaredTimesFresnelSReduction.heads rubi08_02Rule037XPowerTimesSinOfXSquaredTimesFresnelSReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_02Rule037XPowerTimesSinOfXSquaredTimesFresnelSReduction.heads, Heads.fresnelS], fun E hE => rubi08_02Rule037XPowerTimesSinOfXSquaredTimesFresnelSReduction_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E) (SignSymmetryLaws.real E)
    (FresnelSHeadHasItsMeaning.real (by simp [rubi08_02Rule037XPowerTimesSinOfXSquaredTimesFresnelSReduction.heads]) hE)⟩

/-- RUBI 8.2 #37, over ℂ. -/
theorem rubi08_02Rule037XPowerTimesSinOfXSquaredTimesFresnelSReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_02Rule037XPowerTimesSinOfXSquaredTimesFresnelSReduction.heads rubi08_02Rule037XPowerTimesSinOfXSquaredTimesFresnelSReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_02Rule037XPowerTimesSinOfXSquaredTimesFresnelSReduction.heads, Heads.fresnelS], fun E hE => rubi08_02Rule037XPowerTimesSinOfXSquaredTimesFresnelSReduction_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E) (SignSymmetryLaws.complex E)
    (FresnelSHeadHasItsMeaning.complex (by simp [rubi08_02Rule037XPowerTimesSinOfXSquaredTimesFresnelSReduction.heads]) hE)⟩

/-- RUBI 8.2 #38, in any interpretation with these laws. -/
theorem rubi08_02Rule038XPowerTimesCosOfXSquaredTimesFresnelCReduction_holds_of_laws (K : PowerDerivativeLaws I P) (C : TrigAndExpLaws I)
    (S : SignSymmetryLaws I) {G : 𝕜 → 𝕜} (hC : FresnelCHeadHasItsMeaning I G) :
    ReductionHoldsForAllExponents I P "x" rubi08_02Rule038XPowerTimesCosOfXSquaredTimesFresnelCReduction.conditions rubi08_02Rule038XPowerTimesCosOfXSquaredTimesFresnelCReduction.body rubi08_02Rule038XPowerTimesCosOfXSquaredTimesFresnelCReduction.result rubi08_02Rule038XPowerTimesCosOfXSquaredTimesFresnelCReduction.integrals := by
  intro env hcs t hF
  simp [rubi08_02Rule038XPowerTimesCosOfXSquaredTimesFresnelCReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, hC.head, hC.dom, I.toInt?_eq,
    K.pow_neg_one, K.pow_two, pow_four_of_powerDerivativeLaws K, S.rootPi, S.rootPi_ne, S.pi_ne, C.exp_ne, two_ne_zero_of_trigAndExpLaws]
    at hcs hF ⊢
  generalize env "m" = m, env "d" = d, env "b" = b at *
  casesm* _ ∧ _
  have hb : b ≠ 0 := ‹_›
  have hd : d ≠ 0 := ‹_›
  have h0 : t ≠ 0 := K.ne_zero _ _ hF.self_of_nhds
  have h1 := eventually_pow_defined_of_int_shift K (-1) hF (show m + -1 = m + ((-1 : ℤ) : 𝕜) by push_cast; rfl)
  have h2 := eventually_pow_defined_of_int_shift K (-2) hF (show m + -2 = m + ((-2 : ℤ) : 𝕜) by push_cast; rfl)
  have hp := K.hasDerivAt_pow_sub_one h1.self_of_nhds
  rw [show m + -1 - 1 = m + -2 by ring] at hp
  have e1 : P.pow t (m + -1) = P.pow t (m + -2) * t := by
    rw [← K.pow_add_one _ h0]; congr 1; ring
  have e2 : P.pow t m = P.pow t (m + -2) * t ^ 2 := by
    rw [← K.pow_add_two _ h0]; congr 1; ring
  obtain ⟨ε, hε, hpi, hg⟩ := exists_sign_hasDerivAt_fresnelC_mul S hC (t := t) ‹d ^ 2 = _› hb
  have h4 : ε ≠ 0 := by rcases hε with rfl | rfl <;> simp
  have hu : HasDerivAt (fun v => d * v ^ 2) (d * (2 * t)) t := by
    simpa using hasDerivAt_add_mul_sq (a := 0) (b := d) (t := t)
  have hs := sin_comp C hu
  have hc := cos_comp C hu
  have h6 := C.sq (d * t ^ 2)
  have hπ := S.pi_ne
  refine ⟨⟨h1, h2⟩, fun Φ H1 H2 => ⟨by from_hyps, ?_⟩⟩
  deriv_sum
  rw [e1, e2, show 2 * d * t ^ 2 = 2 * (d * t ^ 2) by ring, C.sin_two]
  rcases hε with rfl | rfl <;> field_simp <;> ring

/-- RUBI 8.2 #38, over ℝ. -/
theorem rubi08_02Rule038XPowerTimesCosOfXSquaredTimesFresnelCReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_02Rule038XPowerTimesCosOfXSquaredTimesFresnelCReduction.heads rubi08_02Rule038XPowerTimesCosOfXSquaredTimesFresnelCReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_02Rule038XPowerTimesCosOfXSquaredTimesFresnelCReduction.heads, Heads.fresnelC], fun E hE => rubi08_02Rule038XPowerTimesCosOfXSquaredTimesFresnelCReduction_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E) (SignSymmetryLaws.real E)
    (FresnelCHeadHasItsMeaning.real (by simp [rubi08_02Rule038XPowerTimesCosOfXSquaredTimesFresnelCReduction.heads]) hE)⟩

/-- RUBI 8.2 #38, over ℂ. -/
theorem rubi08_02Rule038XPowerTimesCosOfXSquaredTimesFresnelCReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_02Rule038XPowerTimesCosOfXSquaredTimesFresnelCReduction.heads rubi08_02Rule038XPowerTimesCosOfXSquaredTimesFresnelCReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_02Rule038XPowerTimesCosOfXSquaredTimesFresnelCReduction.heads, Heads.fresnelC], fun E hE => rubi08_02Rule038XPowerTimesCosOfXSquaredTimesFresnelCReduction_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E) (SignSymmetryLaws.complex E)
    (FresnelCHeadHasItsMeaning.complex (by simp [rubi08_02Rule038XPowerTimesCosOfXSquaredTimesFresnelCReduction.heads]) hE)⟩

/-- RUBI 8.2 #39, in any interpretation with these laws. -/
theorem rubi08_02Rule039XPowerTimesSinOfXSquaredTimesFresnelSReduction_holds_of_laws (K : PowerDerivativeLaws I P) (C : TrigAndExpLaws I)
    (S : SignSymmetryLaws I) {G : 𝕜 → 𝕜} (hS : FresnelSHeadHasItsMeaning I G) :
    ReductionHoldsForAllExponents I P "x" rubi08_02Rule039XPowerTimesSinOfXSquaredTimesFresnelSReduction.conditions rubi08_02Rule039XPowerTimesSinOfXSquaredTimesFresnelSReduction.body rubi08_02Rule039XPowerTimesSinOfXSquaredTimesFresnelSReduction.result rubi08_02Rule039XPowerTimesSinOfXSquaredTimesFresnelSReduction.integrals := by
  intro env hcs t hF
  simp [rubi08_02Rule039XPowerTimesSinOfXSquaredTimesFresnelSReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, hS.head, hS.dom, I.toInt?_eq,
    K.pow_neg_one, K.pow_two, pow_four_of_powerDerivativeLaws K, S.rootPi, S.rootPi_ne, S.pi_ne, C.exp_ne, two_ne_zero_of_trigAndExpLaws]
    at hcs hF ⊢
  generalize env "m" = m, env "d" = d, env "b" = b at *
  casesm* _ ∧ _
  have hb : b ≠ 0 := ‹_›
  have hd : d ≠ 0 := ‹_›
  have hm : m + 1 ≠ 0 := S.add_one_ne_zero_of_pos_or_lt_neg_one (.inr (.inr (.inr ‹_›)))
  have h0 : t ≠ 0 := K.ne_zero _ _ hF.self_of_nhds
  have h1 := eventually_pow_defined_of_int_shift K 1 hF (show m + 1 = m + ((1 : ℤ) : 𝕜) by push_cast; rfl)
  have h2 := eventually_pow_defined_of_int_shift K 2 hF (show m + 2 = m + ((2 : ℤ) : 𝕜) by push_cast; rfl)
  have hp := K.hasDerivAt_pow_sub_one h1.self_of_nhds
  rw [add_sub_cancel_right] at hp
  have e1 : P.pow t (m + 1) = P.pow t m * t := K.pow_add_one _ h0
  have e2 : P.pow t (m + 2) = P.pow t m * t ^ 2 := K.pow_add_two _ h0
  have hm2 : m + 2 ≠ 0 := S.add_two_ne_zero_of_lt_neg_two ‹_›
  have hp2 := K.hasDerivAt_pow_sub_one h2.self_of_nhds
  rw [show m + 2 - 1 = m + 1 by ring, e1] at hp2
  obtain ⟨ε, hε, hpi, hg⟩ := exists_sign_hasDerivAt_fresnelS_mul S hS (t := t) ‹d ^ 2 = _› hb
  have h4 : ε ≠ 0 := by rcases hε with rfl | rfl <;> simp
  have hu : HasDerivAt (fun v => d * v ^ 2) (d * (2 * t)) t := by
    simpa using hasDerivAt_add_mul_sq (a := 0) (b := d) (t := t)
  have hs := sin_comp C hu
  have hc := cos_comp C hu
  have h6 := C.sq (d * t ^ 2)
  have hπ := S.pi_ne
  refine ⟨⟨h1, h2⟩, fun Φ H1 H2 => ⟨by from_hyps, ?_⟩⟩
  deriv_sum
  rw [e1, e2, show 2 * d * t ^ 2 = 2 * (d * t ^ 2) by ring, C.cos_two, hpi]
  rcases hε with rfl | rfl <;> field_simp <;> ring

/-- RUBI 8.2 #39, over ℝ. -/
theorem rubi08_02Rule039XPowerTimesSinOfXSquaredTimesFresnelSReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_02Rule039XPowerTimesSinOfXSquaredTimesFresnelSReduction.heads rubi08_02Rule039XPowerTimesSinOfXSquaredTimesFresnelSReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_02Rule039XPowerTimesSinOfXSquaredTimesFresnelSReduction.heads, Heads.fresnelS], fun E hE => rubi08_02Rule039XPowerTimesSinOfXSquaredTimesFresnelSReduction_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E) (SignSymmetryLaws.real E)
    (FresnelSHeadHasItsMeaning.real (by simp [rubi08_02Rule039XPowerTimesSinOfXSquaredTimesFresnelSReduction.heads]) hE)⟩

/-- RUBI 8.2 #39, over ℂ. -/
theorem rubi08_02Rule039XPowerTimesSinOfXSquaredTimesFresnelSReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_02Rule039XPowerTimesSinOfXSquaredTimesFresnelSReduction.heads rubi08_02Rule039XPowerTimesSinOfXSquaredTimesFresnelSReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_02Rule039XPowerTimesSinOfXSquaredTimesFresnelSReduction.heads, Heads.fresnelS], fun E hE => rubi08_02Rule039XPowerTimesSinOfXSquaredTimesFresnelSReduction_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E) (SignSymmetryLaws.complex E)
    (FresnelSHeadHasItsMeaning.complex (by simp [rubi08_02Rule039XPowerTimesSinOfXSquaredTimesFresnelSReduction.heads]) hE)⟩

/-- RUBI 8.2 #40, in any interpretation with these laws. -/
theorem rubi08_02Rule040XPowerTimesCosOfXSquaredTimesFresnelCReduction_holds_of_laws (K : PowerDerivativeLaws I P) (C : TrigAndExpLaws I)
    (S : SignSymmetryLaws I) {G : 𝕜 → 𝕜} (hC : FresnelCHeadHasItsMeaning I G) :
    ReductionHoldsForAllExponents I P "x" rubi08_02Rule040XPowerTimesCosOfXSquaredTimesFresnelCReduction.conditions rubi08_02Rule040XPowerTimesCosOfXSquaredTimesFresnelCReduction.body rubi08_02Rule040XPowerTimesCosOfXSquaredTimesFresnelCReduction.result rubi08_02Rule040XPowerTimesCosOfXSquaredTimesFresnelCReduction.integrals := by
  intro env hcs t hF
  simp [rubi08_02Rule040XPowerTimesCosOfXSquaredTimesFresnelCReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, hC.head, hC.dom, I.toInt?_eq,
    K.pow_neg_one, K.pow_two, pow_four_of_powerDerivativeLaws K, S.rootPi, S.rootPi_ne, S.pi_ne, C.exp_ne, two_ne_zero_of_trigAndExpLaws]
    at hcs hF ⊢
  generalize env "m" = m, env "d" = d, env "b" = b at *
  casesm* _ ∧ _
  have hb : b ≠ 0 := ‹_›
  have hd : d ≠ 0 := ‹_›
  have hm : m + 1 ≠ 0 := S.add_one_ne_zero_of_pos_or_lt_neg_one (.inr (.inr (.inr ‹_›)))
  have h0 : t ≠ 0 := K.ne_zero _ _ hF.self_of_nhds
  have h1 := eventually_pow_defined_of_int_shift K 1 hF (show m + 1 = m + ((1 : ℤ) : 𝕜) by push_cast; rfl)
  have h2 := eventually_pow_defined_of_int_shift K 2 hF (show m + 2 = m + ((2 : ℤ) : 𝕜) by push_cast; rfl)
  have hp := K.hasDerivAt_pow_sub_one h1.self_of_nhds
  rw [add_sub_cancel_right] at hp
  have e1 : P.pow t (m + 1) = P.pow t m * t := K.pow_add_one _ h0
  have e2 : P.pow t (m + 2) = P.pow t m * t ^ 2 := K.pow_add_two _ h0
  have hm2 : m + 2 ≠ 0 := S.add_two_ne_zero_of_lt_neg_two ‹_›
  have hp2 := K.hasDerivAt_pow_sub_one h2.self_of_nhds
  rw [show m + 2 - 1 = m + 1 by ring, e1] at hp2
  obtain ⟨ε, hε, hpi, hg⟩ := exists_sign_hasDerivAt_fresnelC_mul S hC (t := t) ‹d ^ 2 = _› hb
  have h4 : ε ≠ 0 := by rcases hε with rfl | rfl <;> simp
  have hu : HasDerivAt (fun v => d * v ^ 2) (d * (2 * t)) t := by
    simpa using hasDerivAt_add_mul_sq (a := 0) (b := d) (t := t)
  have hs := sin_comp C hu
  have hc := cos_comp C hu
  have h6 := C.sq (d * t ^ 2)
  have hπ := S.pi_ne
  refine ⟨⟨h1, h2⟩, fun Φ H1 H2 => ⟨by from_hyps, ?_⟩⟩
  deriv_sum
  rw [e1, e2, show 2 * d * t ^ 2 = 2 * (d * t ^ 2) by ring, C.cos_two, show I.sin (d * t ^ 2) ^ 2 = 1 - I.cos (d * t ^ 2) ^ 2 from
    eq_sub_of_add_eq h6]
  rcases hε with rfl | rfl <;> field_simp <;> ring

/-- RUBI 8.2 #40, over ℝ. -/
theorem rubi08_02Rule040XPowerTimesCosOfXSquaredTimesFresnelCReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_02Rule040XPowerTimesCosOfXSquaredTimesFresnelCReduction.heads rubi08_02Rule040XPowerTimesCosOfXSquaredTimesFresnelCReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_02Rule040XPowerTimesCosOfXSquaredTimesFresnelCReduction.heads, Heads.fresnelC], fun E hE => rubi08_02Rule040XPowerTimesCosOfXSquaredTimesFresnelCReduction_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E) (SignSymmetryLaws.real E)
    (FresnelCHeadHasItsMeaning.real (by simp [rubi08_02Rule040XPowerTimesCosOfXSquaredTimesFresnelCReduction.heads]) hE)⟩

/-- RUBI 8.2 #40, over ℂ. -/
theorem rubi08_02Rule040XPowerTimesCosOfXSquaredTimesFresnelCReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_02Rule040XPowerTimesCosOfXSquaredTimesFresnelCReduction.heads rubi08_02Rule040XPowerTimesCosOfXSquaredTimesFresnelCReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_02Rule040XPowerTimesCosOfXSquaredTimesFresnelCReduction.heads, Heads.fresnelC], fun E hE => rubi08_02Rule040XPowerTimesCosOfXSquaredTimesFresnelCReduction_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E) (SignSymmetryLaws.complex E)
    (FresnelCHeadHasItsMeaning.complex (by simp [rubi08_02Rule040XPowerTimesCosOfXSquaredTimesFresnelCReduction.heads]) hE)⟩

/-- RUBI 8.2 #43, in any interpretation with these laws. -/
theorem rubi08_02Rule043XTimesCosOfXSquaredTimesFresnelSReduction_holds_of_laws (K : PowerDerivativeLaws I P) (C : TrigAndExpLaws I)
    (S : SignSymmetryLaws I) {G : 𝕜 → 𝕜} (hS : FresnelSHeadHasItsMeaning I G) :
    ReductionHoldsForAllExponents I P "x" rubi08_02Rule043XTimesCosOfXSquaredTimesFresnelSReduction.conditions rubi08_02Rule043XTimesCosOfXSquaredTimesFresnelSReduction.body rubi08_02Rule043XTimesCosOfXSquaredTimesFresnelSReduction.result rubi08_02Rule043XTimesCosOfXSquaredTimesFresnelSReduction.integrals := by
  intro env hcs t hF
  simp [rubi08_02Rule043XTimesCosOfXSquaredTimesFresnelSReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, hS.head, hS.dom, I.toInt?_eq,
    K.pow_neg_one, K.pow_two, pow_four_of_powerDerivativeLaws K, S.rootPi, S.rootPi_ne, S.pi_ne, C.exp_ne, two_ne_zero_of_trigAndExpLaws]
    at hcs hF ⊢
  generalize env "d" = d, env "b" = b at *
  casesm* _ ∧ _
  have hb : b ≠ 0 := ‹_›
  have hd : d ≠ 0 := ‹_›
  obtain ⟨ε, hε, hpi, hg⟩ := exists_sign_hasDerivAt_fresnelS_mul S hS (t := t) ‹d ^ 2 = _› hb
  have h4 : ε ≠ 0 := by rcases hε with rfl | rfl <;> simp
  have hu : HasDerivAt (fun v => d * v ^ 2) (d * (2 * t)) t := by
    simpa using hasDerivAt_add_mul_sq (a := 0) (b := d) (t := t)
  have hs := sin_comp C hu
  have hc := cos_comp C hu
  have h6 := C.sq (d * t ^ 2)
  have hπ := S.pi_ne
  intro Φ H1
  refine ⟨by from_hyps, ?_⟩
  deriv_sum
  rw [hpi]
  rcases hε with rfl | rfl <;> field_simp <;> ring

/-- RUBI 8.2 #43, over ℝ. -/
theorem rubi08_02Rule043XTimesCosOfXSquaredTimesFresnelSReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_02Rule043XTimesCosOfXSquaredTimesFresnelSReduction.heads rubi08_02Rule043XTimesCosOfXSquaredTimesFresnelSReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_02Rule043XTimesCosOfXSquaredTimesFresnelSReduction.heads, Heads.fresnelS], fun E hE => rubi08_02Rule043XTimesCosOfXSquaredTimesFresnelSReduction_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E) (SignSymmetryLaws.real E)
    (FresnelSHeadHasItsMeaning.real (by simp [rubi08_02Rule043XTimesCosOfXSquaredTimesFresnelSReduction.heads]) hE)⟩

/-- RUBI 8.2 #43, over ℂ. -/
theorem rubi08_02Rule043XTimesCosOfXSquaredTimesFresnelSReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_02Rule043XTimesCosOfXSquaredTimesFresnelSReduction.heads rubi08_02Rule043XTimesCosOfXSquaredTimesFresnelSReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_02Rule043XTimesCosOfXSquaredTimesFresnelSReduction.heads, Heads.fresnelS], fun E hE => rubi08_02Rule043XTimesCosOfXSquaredTimesFresnelSReduction_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E) (SignSymmetryLaws.complex E)
    (FresnelSHeadHasItsMeaning.complex (by simp [rubi08_02Rule043XTimesCosOfXSquaredTimesFresnelSReduction.heads]) hE)⟩

/-- RUBI 8.2 #44, in any interpretation with these laws. -/
theorem rubi08_02Rule044XTimesSinOfXSquaredTimesFresnelCReduction_holds_of_laws (K : PowerDerivativeLaws I P) (C : TrigAndExpLaws I)
    (S : SignSymmetryLaws I) {G : 𝕜 → 𝕜} (hC : FresnelCHeadHasItsMeaning I G) :
    ReductionHoldsForAllExponents I P "x" rubi08_02Rule044XTimesSinOfXSquaredTimesFresnelCReduction.conditions rubi08_02Rule044XTimesSinOfXSquaredTimesFresnelCReduction.body rubi08_02Rule044XTimesSinOfXSquaredTimesFresnelCReduction.result rubi08_02Rule044XTimesSinOfXSquaredTimesFresnelCReduction.integrals := by
  intro env hcs t hF
  simp [rubi08_02Rule044XTimesSinOfXSquaredTimesFresnelCReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, hC.head, hC.dom, I.toInt?_eq,
    K.pow_neg_one, K.pow_two, pow_four_of_powerDerivativeLaws K, S.rootPi, S.rootPi_ne, S.pi_ne, C.exp_ne, two_ne_zero_of_trigAndExpLaws]
    at hcs hF ⊢
  generalize env "d" = d, env "b" = b at *
  casesm* _ ∧ _
  have hb : b ≠ 0 := ‹_›
  have hd : d ≠ 0 := ‹_›
  obtain ⟨ε, hε, hpi, hg⟩ := exists_sign_hasDerivAt_fresnelC_mul S hC (t := t) ‹d ^ 2 = _› hb
  have h4 : ε ≠ 0 := by rcases hε with rfl | rfl <;> simp
  have hu : HasDerivAt (fun v => d * v ^ 2) (d * (2 * t)) t := by
    simpa using hasDerivAt_add_mul_sq (a := 0) (b := d) (t := t)
  have hs := sin_comp C hu
  have hc := cos_comp C hu
  have h6 := C.sq (d * t ^ 2)
  have hπ := S.pi_ne
  intro Φ H1
  refine ⟨by from_hyps, ?_⟩
  deriv_sum
  rcases hε with rfl | rfl <;> field_simp <;> ring

/-- RUBI 8.2 #44, over ℝ. -/
theorem rubi08_02Rule044XTimesSinOfXSquaredTimesFresnelCReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_02Rule044XTimesSinOfXSquaredTimesFresnelCReduction.heads rubi08_02Rule044XTimesSinOfXSquaredTimesFresnelCReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_02Rule044XTimesSinOfXSquaredTimesFresnelCReduction.heads, Heads.fresnelC], fun E hE => rubi08_02Rule044XTimesSinOfXSquaredTimesFresnelCReduction_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E) (SignSymmetryLaws.real E)
    (FresnelCHeadHasItsMeaning.real (by simp [rubi08_02Rule044XTimesSinOfXSquaredTimesFresnelCReduction.heads]) hE)⟩

/-- RUBI 8.2 #44, over ℂ. -/
theorem rubi08_02Rule044XTimesSinOfXSquaredTimesFresnelCReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_02Rule044XTimesSinOfXSquaredTimesFresnelCReduction.heads rubi08_02Rule044XTimesSinOfXSquaredTimesFresnelCReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_02Rule044XTimesSinOfXSquaredTimesFresnelCReduction.heads, Heads.fresnelC], fun E hE => rubi08_02Rule044XTimesSinOfXSquaredTimesFresnelCReduction_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E) (SignSymmetryLaws.complex E)
    (FresnelCHeadHasItsMeaning.complex (by simp [rubi08_02Rule044XTimesSinOfXSquaredTimesFresnelCReduction.heads]) hE)⟩

/-- RUBI 8.2 #45, in any interpretation with these laws. -/
theorem rubi08_02Rule045XPowerTimesCosOfXSquaredTimesFresnelSReduction_holds_of_laws (K : PowerDerivativeLaws I P) (C : TrigAndExpLaws I)
    (S : SignSymmetryLaws I) {G : 𝕜 → 𝕜} (hS : FresnelSHeadHasItsMeaning I G) :
    ReductionHoldsForAllExponents I P "x" rubi08_02Rule045XPowerTimesCosOfXSquaredTimesFresnelSReduction.conditions rubi08_02Rule045XPowerTimesCosOfXSquaredTimesFresnelSReduction.body rubi08_02Rule045XPowerTimesCosOfXSquaredTimesFresnelSReduction.result rubi08_02Rule045XPowerTimesCosOfXSquaredTimesFresnelSReduction.integrals := by
  intro env hcs t hF
  simp [rubi08_02Rule045XPowerTimesCosOfXSquaredTimesFresnelSReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, hS.head, hS.dom, I.toInt?_eq,
    K.pow_neg_one, K.pow_two, pow_four_of_powerDerivativeLaws K, S.rootPi, S.rootPi_ne, S.pi_ne, C.exp_ne, two_ne_zero_of_trigAndExpLaws]
    at hcs hF ⊢
  generalize env "m" = m, env "d" = d, env "b" = b at *
  casesm* _ ∧ _
  have hb : b ≠ 0 := ‹_›
  have hd : d ≠ 0 := ‹_›
  have h0 : t ≠ 0 := K.ne_zero _ _ hF.self_of_nhds
  have h1 := eventually_pow_defined_of_int_shift K (-1) hF (show m + -1 = m + ((-1 : ℤ) : 𝕜) by push_cast; rfl)
  have h2 := eventually_pow_defined_of_int_shift K (-2) hF (show m + -2 = m + ((-2 : ℤ) : 𝕜) by push_cast; rfl)
  have hp := K.hasDerivAt_pow_sub_one h1.self_of_nhds
  rw [show m + -1 - 1 = m + -2 by ring] at hp
  have e1 : P.pow t (m + -1) = P.pow t (m + -2) * t := by
    rw [← K.pow_add_one _ h0]; congr 1; ring
  have e2 : P.pow t m = P.pow t (m + -2) * t ^ 2 := by
    rw [← K.pow_add_two _ h0]; congr 1; ring
  obtain ⟨ε, hε, hpi, hg⟩ := exists_sign_hasDerivAt_fresnelS_mul S hS (t := t) ‹d ^ 2 = _› hb
  have h4 : ε ≠ 0 := by rcases hε with rfl | rfl <;> simp
  have hu : HasDerivAt (fun v => d * v ^ 2) (d * (2 * t)) t := by
    simpa using hasDerivAt_add_mul_sq (a := 0) (b := d) (t := t)
  have hs := sin_comp C hu
  have hc := cos_comp C hu
  have h6 := C.sq (d * t ^ 2)
  have hπ := S.pi_ne
  refine ⟨⟨h1, h2⟩, fun Φ H1 H2 => ⟨by from_hyps, ?_⟩⟩
  deriv_sum
  rw [e1, e2, hpi]
  rcases hε with rfl | rfl <;> field_simp <;> ring

/-- RUBI 8.2 #45, over ℝ. -/
theorem rubi08_02Rule045XPowerTimesCosOfXSquaredTimesFresnelSReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_02Rule045XPowerTimesCosOfXSquaredTimesFresnelSReduction.heads rubi08_02Rule045XPowerTimesCosOfXSquaredTimesFresnelSReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_02Rule045XPowerTimesCosOfXSquaredTimesFresnelSReduction.heads, Heads.fresnelS], fun E hE => rubi08_02Rule045XPowerTimesCosOfXSquaredTimesFresnelSReduction_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E) (SignSymmetryLaws.real E)
    (FresnelSHeadHasItsMeaning.real (by simp [rubi08_02Rule045XPowerTimesCosOfXSquaredTimesFresnelSReduction.heads]) hE)⟩

/-- RUBI 8.2 #45, over ℂ. -/
theorem rubi08_02Rule045XPowerTimesCosOfXSquaredTimesFresnelSReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_02Rule045XPowerTimesCosOfXSquaredTimesFresnelSReduction.heads rubi08_02Rule045XPowerTimesCosOfXSquaredTimesFresnelSReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_02Rule045XPowerTimesCosOfXSquaredTimesFresnelSReduction.heads, Heads.fresnelS], fun E hE => rubi08_02Rule045XPowerTimesCosOfXSquaredTimesFresnelSReduction_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E) (SignSymmetryLaws.complex E)
    (FresnelSHeadHasItsMeaning.complex (by simp [rubi08_02Rule045XPowerTimesCosOfXSquaredTimesFresnelSReduction.heads]) hE)⟩

/-- RUBI 8.2 #46, in any interpretation with these laws. -/
theorem rubi08_02Rule046XPowerTimesSinOfXSquaredTimesFresnelCReduction_holds_of_laws (K : PowerDerivativeLaws I P) (C : TrigAndExpLaws I)
    (S : SignSymmetryLaws I) {G : 𝕜 → 𝕜} (hC : FresnelCHeadHasItsMeaning I G) :
    ReductionHoldsForAllExponents I P "x" rubi08_02Rule046XPowerTimesSinOfXSquaredTimesFresnelCReduction.conditions rubi08_02Rule046XPowerTimesSinOfXSquaredTimesFresnelCReduction.body rubi08_02Rule046XPowerTimesSinOfXSquaredTimesFresnelCReduction.result rubi08_02Rule046XPowerTimesSinOfXSquaredTimesFresnelCReduction.integrals := by
  intro env hcs t hF
  simp [rubi08_02Rule046XPowerTimesSinOfXSquaredTimesFresnelCReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, hC.head, hC.dom, I.toInt?_eq,
    K.pow_neg_one, K.pow_two, pow_four_of_powerDerivativeLaws K, S.rootPi, S.rootPi_ne, S.pi_ne, C.exp_ne, two_ne_zero_of_trigAndExpLaws]
    at hcs hF ⊢
  generalize env "m" = m, env "d" = d, env "b" = b at *
  casesm* _ ∧ _
  have hb : b ≠ 0 := ‹_›
  have hd : d ≠ 0 := ‹_›
  have h0 : t ≠ 0 := K.ne_zero _ _ hF.self_of_nhds
  have h1 := eventually_pow_defined_of_int_shift K (-1) hF (show m + -1 = m + ((-1 : ℤ) : 𝕜) by push_cast; rfl)
  have h2 := eventually_pow_defined_of_int_shift K (-2) hF (show m + -2 = m + ((-2 : ℤ) : 𝕜) by push_cast; rfl)
  have hp := K.hasDerivAt_pow_sub_one h1.self_of_nhds
  rw [show m + -1 - 1 = m + -2 by ring] at hp
  have e1 : P.pow t (m + -1) = P.pow t (m + -2) * t := by
    rw [← K.pow_add_one _ h0]; congr 1; ring
  have e2 : P.pow t m = P.pow t (m + -2) * t ^ 2 := by
    rw [← K.pow_add_two _ h0]; congr 1; ring
  obtain ⟨ε, hε, hpi, hg⟩ := exists_sign_hasDerivAt_fresnelC_mul S hC (t := t) ‹d ^ 2 = _› hb
  have h4 : ε ≠ 0 := by rcases hε with rfl | rfl <;> simp
  have hu : HasDerivAt (fun v => d * v ^ 2) (d * (2 * t)) t := by
    simpa using hasDerivAt_add_mul_sq (a := 0) (b := d) (t := t)
  have hs := sin_comp C hu
  have hc := cos_comp C hu
  have h6 := C.sq (d * t ^ 2)
  have hπ := S.pi_ne
  refine ⟨⟨h1, h2⟩, fun Φ H1 H2 => ⟨by from_hyps, ?_⟩⟩
  deriv_sum
  rw [e1, e2]
  rcases hε with rfl | rfl <;> field_simp <;> ring

/-- RUBI 8.2 #46, over ℝ. -/
theorem rubi08_02Rule046XPowerTimesSinOfXSquaredTimesFresnelCReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_02Rule046XPowerTimesSinOfXSquaredTimesFresnelCReduction.heads rubi08_02Rule046XPowerTimesSinOfXSquaredTimesFresnelCReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_02Rule046XPowerTimesSinOfXSquaredTimesFresnelCReduction.heads, Heads.fresnelC], fun E hE => rubi08_02Rule046XPowerTimesSinOfXSquaredTimesFresnelCReduction_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E) (SignSymmetryLaws.real E)
    (FresnelCHeadHasItsMeaning.real (by simp [rubi08_02Rule046XPowerTimesSinOfXSquaredTimesFresnelCReduction.heads]) hE)⟩

/-- RUBI 8.2 #46, over ℂ. -/
theorem rubi08_02Rule046XPowerTimesSinOfXSquaredTimesFresnelCReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_02Rule046XPowerTimesSinOfXSquaredTimesFresnelCReduction.heads rubi08_02Rule046XPowerTimesSinOfXSquaredTimesFresnelCReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_02Rule046XPowerTimesSinOfXSquaredTimesFresnelCReduction.heads, Heads.fresnelC], fun E hE => rubi08_02Rule046XPowerTimesSinOfXSquaredTimesFresnelCReduction_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E) (SignSymmetryLaws.complex E)
    (FresnelCHeadHasItsMeaning.complex (by simp [rubi08_02Rule046XPowerTimesSinOfXSquaredTimesFresnelCReduction.heads]) hE)⟩

/-- RUBI 8.2 #47, in any interpretation with these laws. -/
theorem rubi08_02Rule047XPowerTimesCosOfXSquaredTimesFresnelSReduction_holds_of_laws (K : PowerDerivativeLaws I P) (C : TrigAndExpLaws I)
    (S : SignSymmetryLaws I) {G : 𝕜 → 𝕜} (hS : FresnelSHeadHasItsMeaning I G) :
    ReductionHoldsForAllExponents I P "x" rubi08_02Rule047XPowerTimesCosOfXSquaredTimesFresnelSReduction.conditions rubi08_02Rule047XPowerTimesCosOfXSquaredTimesFresnelSReduction.body rubi08_02Rule047XPowerTimesCosOfXSquaredTimesFresnelSReduction.result rubi08_02Rule047XPowerTimesCosOfXSquaredTimesFresnelSReduction.integrals := by
  intro env hcs t hF
  simp [rubi08_02Rule047XPowerTimesCosOfXSquaredTimesFresnelSReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, hS.head, hS.dom, I.toInt?_eq,
    K.pow_neg_one, K.pow_two, pow_four_of_powerDerivativeLaws K, S.rootPi, S.rootPi_ne, S.pi_ne, C.exp_ne, two_ne_zero_of_trigAndExpLaws]
    at hcs hF ⊢
  generalize env "m" = m, env "d" = d, env "b" = b at *
  casesm* _ ∧ _
  have hb : b ≠ 0 := ‹_›
  have hd : d ≠ 0 := ‹_›
  have hm : m + 1 ≠ 0 := S.add_one_ne_zero_of_pos_or_lt_neg_one (.inr (.inr (.inl ‹_›)))
  have h0 : t ≠ 0 := K.ne_zero _ _ hF.self_of_nhds
  have h1 := eventually_pow_defined_of_int_shift K 1 hF (show m + 1 = m + ((1 : ℤ) : 𝕜) by push_cast; rfl)
  have h2 := eventually_pow_defined_of_int_shift K 2 hF (show m + 2 = m + ((2 : ℤ) : 𝕜) by push_cast; rfl)
  have hp := K.hasDerivAt_pow_sub_one h1.self_of_nhds
  rw [add_sub_cancel_right] at hp
  have e1 : P.pow t (m + 1) = P.pow t m * t := K.pow_add_one _ h0
  have e2 : P.pow t (m + 2) = P.pow t m * t ^ 2 := K.pow_add_two _ h0
  obtain ⟨ε, hε, hpi, hg⟩ := exists_sign_hasDerivAt_fresnelS_mul S hS (t := t) ‹d ^ 2 = _› hb
  have h4 : ε ≠ 0 := by rcases hε with rfl | rfl <;> simp
  have hu : HasDerivAt (fun v => d * v ^ 2) (d * (2 * t)) t := by
    simpa using hasDerivAt_add_mul_sq (a := 0) (b := d) (t := t)
  have hs := sin_comp C hu
  have hc := cos_comp C hu
  have h6 := C.sq (d * t ^ 2)
  have hπ := S.pi_ne
  refine ⟨⟨h1, h2⟩, fun Φ H1 H2 => ⟨by from_hyps, ?_⟩⟩
  deriv_sum
  rw [e1, e2, show 2 * d * t ^ 2 = 2 * (d * t ^ 2) by ring, C.sin_two, hpi]
  rcases hε with rfl | rfl <;> field_simp <;> ring

/-- RUBI 8.2 #47, over ℝ. -/
theorem rubi08_02Rule047XPowerTimesCosOfXSquaredTimesFresnelSReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_02Rule047XPowerTimesCosOfXSquaredTimesFresnelSReduction.heads rubi08_02Rule047XPowerTimesCosOfXSquaredTimesFresnelSReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_02Rule047XPowerTimesCosOfXSquaredTimesFresnelSReduction.heads, Heads.fresnelS], fun E hE => rubi08_02Rule047XPowerTimesCosOfXSquaredTimesFresnelSReduction_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E) (SignSymmetryLaws.real E)
    (FresnelSHeadHasItsMeaning.real (by simp [rubi08_02Rule047XPowerTimesCosOfXSquaredTimesFresnelSReduction.heads]) hE)⟩

/-- RUBI 8.2 #47, over ℂ. -/
theorem rubi08_02Rule047XPowerTimesCosOfXSquaredTimesFresnelSReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_02Rule047XPowerTimesCosOfXSquaredTimesFresnelSReduction.heads rubi08_02Rule047XPowerTimesCosOfXSquaredTimesFresnelSReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_02Rule047XPowerTimesCosOfXSquaredTimesFresnelSReduction.heads, Heads.fresnelS], fun E hE => rubi08_02Rule047XPowerTimesCosOfXSquaredTimesFresnelSReduction_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E) (SignSymmetryLaws.complex E)
    (FresnelSHeadHasItsMeaning.complex (by simp [rubi08_02Rule047XPowerTimesCosOfXSquaredTimesFresnelSReduction.heads]) hE)⟩

/-- RUBI 8.2 #48, in any interpretation with these laws. -/
theorem rubi08_02Rule048XPowerTimesSinOfXSquaredTimesFresnelCReduction_holds_of_laws (K : PowerDerivativeLaws I P) (C : TrigAndExpLaws I)
    (S : SignSymmetryLaws I) {G : 𝕜 → 𝕜} (hC : FresnelCHeadHasItsMeaning I G) :
    ReductionHoldsForAllExponents I P "x" rubi08_02Rule048XPowerTimesSinOfXSquaredTimesFresnelCReduction.conditions rubi08_02Rule048XPowerTimesSinOfXSquaredTimesFresnelCReduction.body rubi08_02Rule048XPowerTimesSinOfXSquaredTimesFresnelCReduction.result rubi08_02Rule048XPowerTimesSinOfXSquaredTimesFresnelCReduction.integrals := by
  intro env hcs t hF
  simp [rubi08_02Rule048XPowerTimesSinOfXSquaredTimesFresnelCReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, hC.head, hC.dom, I.toInt?_eq,
    K.pow_neg_one, K.pow_two, pow_four_of_powerDerivativeLaws K, S.rootPi, S.rootPi_ne, S.pi_ne, C.exp_ne, two_ne_zero_of_trigAndExpLaws]
    at hcs hF ⊢
  generalize env "m" = m, env "d" = d, env "b" = b at *
  casesm* _ ∧ _
  have hb : b ≠ 0 := ‹_›
  have hd : d ≠ 0 := ‹_›
  have hm : m + 1 ≠ 0 := S.add_one_ne_zero_of_pos_or_lt_neg_one (.inr (.inr (.inl ‹_›)))
  have h0 : t ≠ 0 := K.ne_zero _ _ hF.self_of_nhds
  have h1 := eventually_pow_defined_of_int_shift K 1 hF (show m + 1 = m + ((1 : ℤ) : 𝕜) by push_cast; rfl)
  have h2 := eventually_pow_defined_of_int_shift K 2 hF (show m + 2 = m + ((2 : ℤ) : 𝕜) by push_cast; rfl)
  have hp := K.hasDerivAt_pow_sub_one h1.self_of_nhds
  rw [add_sub_cancel_right] at hp
  have e1 : P.pow t (m + 1) = P.pow t m * t := K.pow_add_one _ h0
  have e2 : P.pow t (m + 2) = P.pow t m * t ^ 2 := K.pow_add_two _ h0
  obtain ⟨ε, hε, hpi, hg⟩ := exists_sign_hasDerivAt_fresnelC_mul S hC (t := t) ‹d ^ 2 = _› hb
  have h4 : ε ≠ 0 := by rcases hε with rfl | rfl <;> simp
  have hu : HasDerivAt (fun v => d * v ^ 2) (d * (2 * t)) t := by
    simpa using hasDerivAt_add_mul_sq (a := 0) (b := d) (t := t)
  have hs := sin_comp C hu
  have hc := cos_comp C hu
  have h6 := C.sq (d * t ^ 2)
  have hπ := S.pi_ne
  refine ⟨⟨h1, h2⟩, fun Φ H1 H2 => ⟨by from_hyps, ?_⟩⟩
  deriv_sum
  rw [e1, e2, show 2 * d * t ^ 2 = 2 * (d * t ^ 2) by ring, C.sin_two]
  rcases hε with rfl | rfl <;> field_simp <;> ring

/-- RUBI 8.2 #48, over ℝ. -/
theorem rubi08_02Rule048XPowerTimesSinOfXSquaredTimesFresnelCReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_02Rule048XPowerTimesSinOfXSquaredTimesFresnelCReduction.heads rubi08_02Rule048XPowerTimesSinOfXSquaredTimesFresnelCReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_02Rule048XPowerTimesSinOfXSquaredTimesFresnelCReduction.heads, Heads.fresnelC], fun E hE => rubi08_02Rule048XPowerTimesSinOfXSquaredTimesFresnelCReduction_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E) (SignSymmetryLaws.real E)
    (FresnelCHeadHasItsMeaning.real (by simp [rubi08_02Rule048XPowerTimesSinOfXSquaredTimesFresnelCReduction.heads]) hE)⟩

/-- RUBI 8.2 #48, over ℂ. -/
theorem rubi08_02Rule048XPowerTimesSinOfXSquaredTimesFresnelCReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_02Rule048XPowerTimesSinOfXSquaredTimesFresnelCReduction.heads rubi08_02Rule048XPowerTimesSinOfXSquaredTimesFresnelCReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_02Rule048XPowerTimesSinOfXSquaredTimesFresnelCReduction.heads, Heads.fresnelC], fun E hE => rubi08_02Rule048XPowerTimesSinOfXSquaredTimesFresnelCReduction_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E) (SignSymmetryLaws.complex E)
    (FresnelCHeadHasItsMeaning.complex (by simp [rubi08_02Rule048XPowerTimesSinOfXSquaredTimesFresnelCReduction.heads]) hE)⟩

end

end OSR.Rubi
