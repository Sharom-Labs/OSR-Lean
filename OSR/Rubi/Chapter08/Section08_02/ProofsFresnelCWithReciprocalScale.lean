module

public import OSR.FractionalPower.Functions
public import OSR.Rubi.Chapter08.Section08_02.StatedRules019To034OfExpSinOrCosTimesPowersOfFresnelSAndFresnelC
public import OSR.Toolkit.ErrorIntegrals
public import OSR.Toolkit.VariantCoverage
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Rubi.Stated.Common
import OSR.Toolkit.ElementaryDerivatives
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

/-- The reciprocal of the Fresnel scale is correct on both phase signs. -/
def rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitutionWithReciprocalScale : CalculusRule := { rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitution with
  id := "integration.rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitutionWithReciprocalScale"
  result := .app2 .mul (.pow (.var "b") (.int (-1))) (.var "I1")
  conditions := [.eq (.pow (.var "d") (.int 2))
    (.app2 .mul (.app2 .mul (.pow (.const .pi) (.int 2)) (.pow (.int 4) (.int (-1)))) (.pow (.var "b") (.int 4))),
    .ne (.var "b") (.int 0)] }

noncomputable def rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitutionWithReciprocalScale.heads : List HeadSemantics := rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitution.heads

/-- RUBI 8.2 #24 for either sign of `d`, in any interpretation with these laws. -/
theorem rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitutionWithReciprocalScale_holds_of_laws (K : PowerDerivativeLaws I P) (_C : TrigAndExpLaws I)
    (S : SignSymmetryLaws I) {G : 𝕜 → 𝕜} (hC : FresnelCHeadHasItsMeaning I G) :
    SubstitutionHoldsForAllExponents I P "x" rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitutionWithReciprocalScale.conditions rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitutionWithReciprocalScale.body rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitutionWithReciprocalScale.result rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitutionWithReciprocalScale.integrals rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitutionWithReciprocalScale.substs := by
  intro env hcs t hF
  simp [rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitutionWithReciprocalScale, rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers, hC.head, hC.dom, I.toInt?_eq,
    K.pow_neg_one, K.pow_two, pow_four_of_powerDerivativeLaws K, S.pi_ne]
    at hcs hF ⊢
  generalize env "d" = d, env "b" = b, env "n" = n at *
  casesm* _ ∧ _
  have hb : b ≠ 0 := ‹_›
  obtain ⟨_, _, _, hg⟩ := exists_sign_hasDerivAt_fresnelC_mul S hC (t := t) ‹d ^ 2 = _› hb
  refine ⟨eventually_nhds_pow_defined K hF.self_of_nhds, fun Φ H1 => ⟨by from_hyps, ?_⟩⟩
  have H := H1.comp t hg
  simp only [Function.comp_def] at H
  deriv_sum
  field_simp
  ring

/-- RUBI 8.2 #24 for either sign of `d`, over ℝ. -/
theorem rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitutionWithReciprocalScale_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitutionWithReciprocalScale.heads rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitutionWithReciprocalScale .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitutionWithReciprocalScale.heads, rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitution.heads, Heads.fresnelC], fun E hE => rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitutionWithReciprocalScale_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E) (SignSymmetryLaws.real E)
    (FresnelCHeadHasItsMeaning.real (by simp [rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitutionWithReciprocalScale.heads, rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitution.heads]) hE)⟩

/-- RUBI 8.2 #24 for either sign of `d`, over ℂ. -/
theorem rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitutionWithReciprocalScale_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitutionWithReciprocalScale.heads rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitutionWithReciprocalScale .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitutionWithReciprocalScale.heads, rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitution.heads, Heads.fresnelC], fun E hE => rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitutionWithReciprocalScale_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E) (SignSymmetryLaws.complex E)
    (FresnelCHeadHasItsMeaning.complex (by simp [rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitutionWithReciprocalScale.heads, rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitution.heads]) hE)⟩

end

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The displayed Fresnel rule has only the squared phase relation as a parameter test. -/
def rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitutionAsPrinted : CalculusRule := { rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitution with
  id := "integration.rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitutionAsPrinted"
  conditions := [rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitution.conditions.head!] }

noncomputable def rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitutionAsPrinted.heads : List HeadSemantics := rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitution.heads

private theorem rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitutionAsPrinted_coversAt_real (E : HeadInterpretation ℝ)
    (hE : E.Admits HeadSemantics.real rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitutionAsPrinted.heads) :
    (CoverageReading.real E).CoversAt rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitutionAsPrinted [rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitutionWithReciprocalScale] := by
  intro env t ⟨hc, ht⟩
  have hC := FresnelCHeadHasItsMeaning.real (by simp [rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitutionAsPrinted.heads, rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitution.heads]) hE
  have hb : env "b" ≠ 0 := by
    intro h
    have hF := ht.self_of_nhds
    have hZero : Heads.realFresnelC (0 : ℝ) = 0 := by simp [Heads.realFresnelC]
    have he := (hC.head 0).trans hZero
    change E.head ⟨"rubi1", "FresnelC"⟩ [0] = 0 at he
    simp [rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitutionAsPrinted, rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitution, CoverageReading.real, DefinedWithPowers, DefinedArgumentsWithPowers,
      evalWithPowers, evalArgumentsWithPowers, FieldInterpretation.withHeadInterpretation,
      Function.update, h, he, PowerExtension.realWithHeads] at hF
  refine ⟨rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitutionWithReciprocalScale, List.mem_singleton.mpr rfl, ?_, ?_⟩
  · intro c hm
    simp only [rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitutionWithReciprocalScale, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact hc _ (List.mem_cons_self ..)
    · simp [CoverageReading.real, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, hb]
  · simpa [CoverageReading.real, rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitutionWithReciprocalScale, rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitutionAsPrinted, rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitution,
      undefinedAtZerosOf, undefinedOnBranchCutsOf, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles] using ht

private theorem rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitutionAsPrinted_coversAt_complex (E : HeadInterpretation ℂ)
    (hE : E.Admits HeadSemantics.complex rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitutionAsPrinted.heads) :
    (CoverageReading.complex E).CoversAt rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitutionAsPrinted [rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitutionWithReciprocalScale] := by
  intro env t ⟨hc, ht⟩
  have hC := FresnelCHeadHasItsMeaning.complex (by simp [rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitutionAsPrinted.heads, rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitution.heads]) hE
  have hb : env "b" ≠ 0 := by
    intro h
    have hF := ht.self_of_nhds
    have hZero : Heads.complexFresnelC (0 : ℂ) = 0 := by simpa [Heads.realFresnelC] using Heads.complexFresnelC_ofReal 0
    have he := (hC.head 0).trans hZero
    change E.head ⟨"rubi1", "FresnelC"⟩ [0] = 0 at he
    simp [rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitutionAsPrinted, rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitution, CoverageReading.complex, HasValueOffCuts, ArgumentsHaveValuesOffCuts, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
      evalWithPowers, evalArgumentsWithPowers, FieldInterpretation.withHeadInterpretation,
      Function.update, h, he, PowerExtension.complexWithHeads, Complex.slitPlane] at hF
  refine ⟨rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitutionWithReciprocalScale, List.mem_singleton.mpr rfl, ?_, ?_⟩
  · intro c hm
    simp only [rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitutionWithReciprocalScale, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact hc _ (List.mem_cons_self ..)
    · simp [CoverageReading.complex, ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers, hb]
  · simpa [CoverageReading.complex, rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitutionWithReciprocalScale, rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitutionAsPrinted, rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitution,
      undefinedAtZerosOf, undefinedOnBranchCutsOf, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles] using ht

theorem rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitutionAsPrinted_covered_by_variants_real :
    rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitutionAsPrinted.CoveredByVariants rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitutionAsPrinted.heads
      [rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitutionWithReciprocalScale] .real := by
  refine ⟨by simp, ?_, ?_, fun E hE => rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitutionAsPrinted_coversAt_real E hE⟩
  · intro v hv
    obtain rfl := List.mem_singleton.mp hv
    exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _
      (by simp [rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitutionAsPrinted.heads, rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitution.heads, AllHeadsHaveMeaning, Heads.fresnelC] :
        AllHeadsHaveMeaning HeadSemantics.real rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitutionAsPrinted.heads)
    have hC := FresnelCHeadHasItsMeaning.real (by simp [rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitutionAsPrinted.heads, rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitution.heads]) hE
    obtain ⟨t, ht⟩ : ∃ t : ℝ, Heads.realFresnelC t ≠ 0 := by
      by_contra! hh
      have h := Heads.hasDerivAt_realFresnelC 0
      rw [show Heads.realFresnelC = fun _ => 0 from funext hh] at h
      have hz := h.unique (hasDerivAt_const (0 : ℝ) (0 : ℝ))
      norm_num at hz
    let env : String → ℝ := fun s => if s = "d" then (Real.pi : ℝ) / 2 else 1
    refine ⟨E, env, t, hE, ?_, ?_⟩
    · intro c hc
      simp only [rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitutionAsPrinted, rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitution, List.mem_singleton] at hc
      have K := PowerDerivativeLaws.realWithHeads E
      subst c

      norm_num [CoverageReading.real, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
          FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, env, K.pow_two,
          K.pow_neg_one, pow_four_of_powerDerivativeLaws K, Real.pi_ne_zero, intValue?_eq_some_iff]
      ring
    · have hU := (Heads.hasDerivAt_realFresnelC t).continuousAt.eventually (isOpen_ne.mem_nhds ht)
      filter_upwards [hU] with v hv
      norm_num [rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitutionAsPrinted, rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitution, CoverageReading.real, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, env, Function.update,
        FieldInterpretation.withHeadInterpretation, hC.head, hC.dom, PowerExtension.realWithHeads,
        intValue?_eq_some_iff, hv]
      refine ⟨hC.dom v, .inr ⟨?_, 1, by norm_num⟩⟩
      simpa only [FieldInterpretation.withHeadInterpretation] using (hC.head v).symm ▸ hv

theorem rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitutionAsPrinted_covered_by_variants_complex :
    rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitutionAsPrinted.CoveredByVariants rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitutionAsPrinted.heads
      [rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitutionWithReciprocalScale] .complex := by
  refine ⟨by simp, ?_, ?_, fun E hE => rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitutionAsPrinted_coversAt_complex E hE⟩
  · intro v hv
    obtain rfl := List.mem_singleton.mp hv
    exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _
      (by simp [rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitutionAsPrinted.heads, rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitution.heads, AllHeadsHaveMeaning, Heads.fresnelC] :
        AllHeadsHaveMeaning HeadSemantics.complex rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitutionAsPrinted.heads)
    have hC := FresnelCHeadHasItsMeaning.complex (by simp [rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitutionAsPrinted.heads, rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitution.heads]) hE
    obtain ⟨t, ht⟩ : ∃ t : ℂ, Heads.complexFresnelC t ≠ 0 := by
      by_contra! hh
      have h := Heads.hasDerivAt_complexFresnelC 0
      rw [show Heads.complexFresnelC = fun _ => 0 from funext hh] at h
      have hz := h.unique (hasDerivAt_const (0 : ℂ) (0 : ℂ))
      norm_num at hz
    let env : String → ℂ := fun s => if s = "d" then (Real.pi : ℂ) / 2 else 1
    refine ⟨E, env, t, hE, ?_, ?_⟩
    · intro c hc
      simp only [rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitutionAsPrinted, rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitution, List.mem_singleton] at hc
      have K := PowerDerivativeLaws.complexWithHeads E
      subst c

      norm_num [CoverageReading.complex, ConditionHoldsWithPrincipalValues, HasValueOffCuts, DefinedWithPowers, evalWithPowers,
          FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, env, K.pow_two,
          K.pow_neg_one, pow_four_of_powerDerivativeLaws K, Complex.ofReal_ne_zero.mpr Real.pi_ne_zero, intValue?_eq_some_iff]
      ring
    · have hU := (Heads.hasDerivAt_complexFresnelC t).continuousAt.eventually (isOpen_ne.mem_nhds ht)
      filter_upwards [hU] with v hv
      norm_num [rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitutionAsPrinted, rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitution, CoverageReading.complex, HasValueOffCuts, ArgumentsHaveValuesOffCuts, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList, evalWithPowers, evalArgumentsWithPowers, env, Function.update,
        FieldInterpretation.withHeadInterpretation, hC.head, hC.dom, PowerExtension.complexWithHeads,
        intValue?_eq_some_iff, hv]
      refine ⟨hC.dom v, .inr ⟨?_, 1, by norm_num⟩⟩
      simpa only [FieldInterpretation.withHeadInterpretation] using (hC.head v).symm ▸ hv

end OSR.Rubi
