module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_04.StatedRules121To161WithLogarithmsAndGeneralForms
import OSR.Toolkit.UndefinedWrittenResult
import OSR.Toolkit.BranchCutLogarithm
import OSR.Toolkit.ComplexArctanDerivative
import OSR.Toolkit.SubstitutionDomain
import OSR.Toolkit.InverseSecantSubstitution
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.BranchCutConstants
public import OSR.Toolkit.VariantCoverage
import OSR.ComplexArctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

@[expose] public section
namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The printed selector imposes only the quadratic coefficient identity. -/
def rubi05_03_04Rule137OneOverProductOfQuadraticBinomialAndLinearInArccotAndLinearInArctanClosedFormAsPrinted : CalculusRule :=
  { rubi05_03_04Rule137OneOverProductOfQuadraticBinomialAndLinearInArccotAndLinearInArctanClosedForm with
    id := "integration.rubi05_03_04Rule137OneOverProductOfQuadraticBinomialAndLinearInArccotAndLinearInArctanClosedFormAsPrinted"
    conditions := rubi05_03_04Rule137OneOverProductOfQuadraticBinomialAndLinearInArccotAndLinearInArctanClosedForm.conditions.take 1
    offCutComplex := [] }

private noncomputable def oppositeArctanSample (s : String) : ℂ :=
  if s = "a" then (Real.pi : ℂ) / 4 else if s = "b" then -1 else 1

private theorem oppositeArctanSampleValues :
    let t : ℂ := (Real.sqrt 3 : ℝ)
    ComplexFunctions.arctan t = (Real.pi : ℂ) / 3 ∧
    ComplexFunctions.arctan t⁻¹ = (Real.pi : ℂ) / 6 := by
  simp [← ComplexFunctions.ofReal_arctan, ← Complex.ofReal_inv, Real.arctan_sqrt_three, Real.arctan_inv_sqrt_three]

set_option linter.unusedSimpArgs false in
private theorem oppositeArctanSampleSource :
    let t : ℂ := (Real.sqrt 3 : ℝ)
    ∀ᶠ z in 𝓝 t, HasValueOffCuts FieldInterpretation.complex PowerExtension.complex PrincipalDomain.complex
      rubi05_03_04Rule137OneOverProductOfQuadraticBinomialAndLinearInArccotAndLinearInArctanClosedFormAsPrinted.varyingVariables (Function.update oppositeArctanSample "x" z)
      rubi05_03_04Rule137OneOverProductOfQuadraticBinomialAndLinearInArccotAndLinearInArctanClosedFormAsPrinted.body := by
  intro t
  obtain ⟨hT, hU⟩ := oppositeArctanSampleValues
  change ComplexFunctions.arctan t = _ at hT
  change ComplexFunctions.arctan t⁻¹ = _ at hU
  have h0 : t ≠ 0 := by
    dsimp [t]; exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)).ne'
  have hr : 0 < (1 + t ^ 2).re := by norm_num [t, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  have hr' : 0 < (1 + t⁻¹ ^ 2).re := by
    simp only [t, ← Complex.ofReal_inv, ← Complex.ofReal_pow, Complex.add_re, Complex.one_re, Complex.ofReal_re]
    positivity
  have ha (w : ℂ) (hw : 0 < (1 + w ^ 2).re) : ContinuousAt ComplexFunctions.arctan w :=
    (hasDerivAt_arctan_complex (Or.inl hw)).continuousAt
  have hP : ContinuousAt (fun z : ℂ => 1 + z ^ 2) t := by fun_prop
  have hi := (continuousAt_id.inv₀ h0 : ContinuousAt (fun z : ℂ => z⁻¹) t)
  have hP' : ContinuousAt (fun z : ℂ => 1 + z⁻¹ ^ 2) t := (continuousAt_const.add (hi.pow 2))
  have hl : ContinuousAt (fun z : ℂ => (Real.pi : ℂ) / 4 + -1 * ComplexFunctions.arctan z) t :=
    continuousAt_const.add (continuousAt_const.mul (ha t hr))
  have hl' : ContinuousAt (fun z : ℂ => (Real.pi : ℂ) / 4 + -1 * ComplexFunctions.arctan z⁻¹) t :=
    continuousAt_const.add (continuousAt_const.mul ((ha t⁻¹ hr').comp hi))
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  have hl0 : (Real.pi : ℂ) / 4 + -1 * ComplexFunctions.arctan t ≠ 0 := by
    rw [hT]; intro H; apply hp; linear_combination -12 * H
  have hl0' : (Real.pi : ℂ) / 4 + -1 * ComplexFunctions.arctan t⁻¹ ≠ 0 := by
    rw [hU]; intro H; apply hp; linear_combination 12 * H
  filter_upwards [eventually_ne_nhds h0, (Complex.continuous_re.continuousAt.comp hP).eventually (lt_mem_nhds hr),
    (Complex.continuous_re.continuousAt.comp hP').eventually (lt_mem_nhds hr'), hl.eventually_ne hl0, hl'.eventually_ne hl0'] with z hz hR hR' hzL hzL'
  norm_num [rubi05_03_04Rule137OneOverProductOfQuadraticBinomialAndLinearInArccotAndLinearInArctanClosedFormAsPrinted,
    rubi05_03_04Rule137OneOverProductOfQuadraticBinomialAndLinearInArccotAndLinearInArctanClosedForm, oppositeArctanSample,
    HasValueOffCuts, PrincipalDomain.complex, FieldInterpretation.complex, PowerExtension.complex, evalWithPowers,
    Function.update, Expr.variesWith, Expr.varList, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles,
    Complex.cpow_natCast, Complex.cpow_neg_one, intValue?_eq_some_iff, hz]
  refine ⟨⟨Or.inl (by simpa [inv_pow] using hR'), Or.inl hR⟩, Or.inl ⟨⟨?_, by simpa using hzL'⟩, by simpa using hzL⟩⟩
  exact Complex.slitPlane_ne_zero (Or.inl hR)

set_option linter.unusedSimpArgs false in
/-- At the positive real sample `√3`, the two affine arctangent values are nonzero and cancel in the printed divisor. -/
theorem rubi05_03_04Rule137OneOverProductOfQuadraticBinomialAndLinearInArccotAndLinearInArctanClosedFormAsPrinted_not_holds_complex :
    ¬ rubi05_03_04Rule137OneOverProductOfQuadraticBinomialAndLinearInArccotAndLinearInArctanClosedFormAsPrinted.HoldsForAllExponents .complex := by
  intro h
  let t : ℂ := (Real.sqrt 3 : ℝ)
  obtain ⟨hT, hU⟩ := oppositeArctanSampleValues
  change ComplexFunctions.arctan t = _ at hT
  change ComplexFunctions.arctan t⁻¹ = _ at hU
  refine not_holdsOnDomain_of_closed_form_undefined
    (r := rubi05_03_04Rule137OneOverProductOfQuadraticBinomialAndLinearInArccotAndLinearInArctanClosedFormAsPrinted)
    rfl oppositeArctanSample t ?_ ?_ ?_ h
  · norm_num [rubi05_03_04Rule137OneOverProductOfQuadraticBinomialAndLinearInArccotAndLinearInArctanClosedFormAsPrinted,
      rubi05_03_04Rule137OneOverProductOfQuadraticBinomialAndLinearInArccotAndLinearInArctanClosedForm,
      oppositeArctanSample, ConditionHoldsWithPrincipalValues, HasValueOffCuts, PrincipalDomain.complex,
      FieldInterpretation.complex, PowerExtension.complex, evalWithPowers, Complex.cpow_natCast, intValue?_eq_some_iff]
  · exact oppositeArctanSampleSource
  · norm_num [rubi05_03_04Rule137OneOverProductOfQuadraticBinomialAndLinearInArccotAndLinearInArctanClosedFormAsPrinted,
      rubi05_03_04Rule137OneOverProductOfQuadraticBinomialAndLinearInArccotAndLinearInArctanClosedForm, oppositeArctanSample,
      HasValueOffCuts, PrincipalDomain.complex, FieldInterpretation.complex, PowerExtension.complex, evalWithPowers,
      Function.update, Expr.variesWith, Expr.varList, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles,
      Complex.cpow_natCast, Complex.cpow_neg_one, intValue?_eq_some_iff, hT, hU]
    ring_nf
    simp [Complex.mem_slitPlane_iff]

/-- The arctangent coordinate cancels the quadratic factor without dividing by the sum of the two affine angles. -/
def rubi05_03_04Rule137OneOverProductOfQuadraticBinomialAndLinearInArccotAndLinearInArctanClosedFormByArctanSubstitution : CalculusRule :=
  { rubi05_03_04Rule137OneOverProductOfQuadraticBinomialAndLinearInArccotAndLinearInArctanClosedFormAsPrinted with
    id := "integration.rubi05_03_04Rule137OneOverProductOfQuadraticBinomialAndLinearInArccotAndLinearInArctanClosedFormByArctanSubstitution"
    shape := .antiderivSubst
    result := .app2 .mul (.pow (.app2 .mul (.var "c") (.var "d")) (.int (-1))) (.var "I1")
    integrals := [("I1", .pow (.app2 .mul
      (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))
      (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app1 .tan (.var "x")) (.int (-1))))))) (.int (-1)))]
    substs := [("I1", .app1 .arctan (.app2 .mul (.var "c") (.var "x")))] }

private theorem arctan_arccot_substitution_holds {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (A : ArctanDerivativeLaws I)
    (hM : NonzeroDerivativeMapsAreOpen 𝕜)
    (hT : ∀ u, I.arctanDefined u → u ≠ 0 → I.tanDefined (I.arctan u) ∧ I.tan (I.arctan u) = u) :
    SubstitutionHoldsForAllExponents I P "x" rubi05_03_04Rule137OneOverProductOfQuadraticBinomialAndLinearInArccotAndLinearInArctanClosedFormByArctanSubstitution.conditions rubi05_03_04Rule137OneOverProductOfQuadraticBinomialAndLinearInArccotAndLinearInArctanClosedFormByArctanSubstitution.body
      rubi05_03_04Rule137OneOverProductOfQuadraticBinomialAndLinearInArccotAndLinearInArctanClosedFormByArctanSubstitution.result rubi05_03_04Rule137OneOverProductOfQuadraticBinomialAndLinearInArccotAndLinearInArctanClosedFormByArctanSubstitution.integrals rubi05_03_04Rule137OneOverProductOfQuadraticBinomialAndLinearInArccotAndLinearInArctanClosedFormByArctanSubstitution.substs := by
  refine L.substitution_open_map_near hM fun env hC => ?_
  simp only [rubi05_03_04Rule137OneOverProductOfQuadraticBinomialAndLinearInArccotAndLinearInArctanClosedFormByArctanSubstitution, rubi05_03_04Rule137OneOverProductOfQuadraticBinomialAndLinearInArccotAndLinearInArctanClosedFormAsPrinted, rubi05_03_04Rule137OneOverProductOfQuadraticBinomialAndLinearInArccotAndLinearInArctanClosedForm] at hC ⊢
  simp only [List.take_succ_cons, List.take_zero] at hC
  read_rule at hC ⊢
  refine ⟨fun v => I.arctan (env "c" * v), fun v => (1 + (env "c" * v) ^ 2)⁻¹ * env "c", fun _ => (env "c" * env "d")⁻¹,
    fun _ => rfl, fun _ _ => rfl, fun t ht _ => ?_⟩
  let z := env "c" * t
  obtain ⟨⟨⟨hz, ha'⟩, ha⟩, hsrc⟩ := ht
  change z ≠ 0 at hz
  change I.arctanDefined z at ha
  change I.arctanDefined z⁻¹ at ha'
  have hc0 := left_ne_zero_of_mul hz
  obtain ⟨htan, he⟩ := hT z ha hz
  have hq : env "d" + env "e" * t ^ 2 = env "d" * (1 + z ^ 2) := by rw [hC]; dsimp [z]; ring
  have hU := right_ne_zero_of_mul hsrc
  have hV := right_ne_zero_of_mul (left_ne_zero_of_mul hsrc)
  have hq0 := left_ne_zero_of_mul (left_ne_zero_of_mul hsrc)
  have hd0 := left_ne_zero_of_mul (hq ▸ hq0 : env "d" * (1 + z ^ 2) ≠ 0)
  have hder : HasDerivAt (fun v => env "c" * v) (env "c") t := by simpa using (hasDerivAt_id' t).const_mul (env "c")
  have hg := (A.arctan _ ha).comp t hder
  simp only [show I.tan (I.arctan (env "c" * t)) = z from he, hq]
  refine ⟨hg, mul_ne_zero (inv_ne_zero (A.ne _ ha)) hc0, hasDerivAt_const _ _, ha,
    ?_, ?_, mul_ne_zero hc0 hd0⟩
  · exact ⟨⟨⟨htan, hz⟩, ha'⟩, mul_ne_zero hU hV⟩
  · simp only [one_mul]

    change ((env "d" * (1 + z ^ 2)) * (env "a" + env "b" * I.arctan z⁻¹) *
        (env "a" + env "b" * I.arctan z))⁻¹ =
        (env "c" * env "d")⁻¹ * (((env "a" + env "b" * I.arctan z) *
          (env "a" + env "b" * I.arctan z⁻¹))⁻¹ * ((1 + z ^ 2)⁻¹ * env "c"))
    generalize I.arctan z = W at *
    generalize I.arctan z⁻¹ = U at *
    generalize 1 + z ^ 2 = Q at *
    field_simp [hc0, hd0, hU, hV, show Q ≠ 0 from right_ne_zero_of_mul (hq ▸ hq0)]

/-- This substitution covers the resonance and the logarithm cuts over the complex source. -/
theorem rubi05_03_04Rule137OneOverProductOfQuadraticBinomialAndLinearInArccotAndLinearInArctanClosedFormByArctanSubstitution_holds_complex :
    rubi05_03_04Rule137OneOverProductOfQuadraticBinomialAndLinearInArccotAndLinearInArctanClosedFormByArctanSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  arctan_arccot_substitution_holds InterpretationLaws.complex (ArctanDerivativeLaws.complex_with_heads .none) nonzeroDerivativeMapsAreOpen_complex
    (by
      intro u hu hu0
      have hn : 1 + u ^ 2 ≠ 0 := Complex.slitPlane_ne_zero hu
      have h₁ : u ≠ Complex.I := by intro h; apply hn; rw [h, Complex.I_sq, add_neg_cancel]
      have h₂ : u ≠ -Complex.I := by intro h; apply hn; rw [h, neg_sq, Complex.I_sq, add_neg_cancel]
      have he := ComplexFunctions.tan_arctan h₁ h₂
      refine ⟨?_, he⟩
      change Complex.cos (ComplexFunctions.arctan u) ≠ 0
      intro h
      apply hu0
      rw [← he, Complex.tan_eq_sin_div_cos, h, div_zero])

set_option linter.unusedSimpArgs false in
theorem rubi05_03_04Rule137OneOverProductOfQuadraticBinomialAndLinearInArccotAndLinearInArctanClosedFormAsPrinted_covered_by_variants_complex :
    rubi05_03_04Rule137OneOverProductOfQuadraticBinomialAndLinearInArccotAndLinearInArctanClosedFormAsPrinted.CoveredByVariants [] [rubi05_03_04Rule137OneOverProductOfQuadraticBinomialAndLinearInArccotAndLinearInArctanClosedFormByArctanSubstitution] .complex := by
  refine ⟨by simp, by decide, ?_, ?_⟩
  · refine ⟨.none, oppositeArctanSample, ((Real.sqrt 3 : ℝ) : ℂ), by simp [HeadInterpretation.Admits],
      ?_, oppositeArctanSampleSource⟩
    norm_num [CoverageReading.complex, rubi05_03_04Rule137OneOverProductOfQuadraticBinomialAndLinearInArccotAndLinearInArctanClosedFormAsPrinted, rubi05_03_04Rule137OneOverProductOfQuadraticBinomialAndLinearInArccotAndLinearInArctanClosedForm, oppositeArctanSample,
      ConditionHoldsWithPrincipalValues, HasValueOffCuts, PrincipalDomain.complex, FieldInterpretation.complex,
      FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, PowerExtension.complex,
      evalWithPowers, Complex.cpow_natCast, intValue?_eq_some_iff]
  · intro E _ env t h
    exact ⟨rubi05_03_04Rule137OneOverProductOfQuadraticBinomialAndLinearInArccotAndLinearInArctanClosedFormByArctanSubstitution, List.mem_singleton_self _, h⟩

end OSR.Rubi
