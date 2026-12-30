module

public import OSR.Rubi.Chapter06.Section06_07_09.StatedRules051To096WithHyperbolicFunctionsOfOtherArguments
public import OSR.Toolkit.VariantCoverage
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.Hyperbolic
import OSR.Toolkit.LinearCombination
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

def resonancePhase : Expr := .app2 .sub
  (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.pow (.var "d") (.int (-1)))) (.var "a")

def resonantConditions : List Condition :=
  [.eq (.app2 .sub (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.int 0),
   .ne (.var "b") (.int 0), .eq (.app1 .sinh resonancePhase) (.int 0)]

/-- Use a single hyperbolic primitive when the relative phase has zero hyperbolic sine. -/
def rubi06_07_09Rule088TwoSechsExpansionAtResonance : CalculusRule :=
  { rubi06_07_09Rule088TwoSechsExpansion with
    id := "integration.rubi06_07_09Rule088TwoSechsExpansionAtResonance"
    shape := .antideriv
    integrals := []
    conditions := resonantConditions
    result := .app2 .mul (.app1 .tanh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))
      (.pow (.app2 .mul (.var "b") (.app1 .cosh resonancePhase)) (.int (-1))) }

theorem rubi06_07_09Rule088TwoSechsExpansionAtResonance_holds_complex :
    rubi06_07_09Rule088TwoSechsExpansionAtResonance.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| by
  let L := InterpretationLaws.complex
  let K := PowerDerivativeLaws.complex
  intro env hc t hF
  simp [rubi06_07_09Rule088TwoSechsExpansionAtResonance, resonantConditions, resonancePhase, rubi06_07_09Rule088TwoSechsExpansion,
    DefinedWithPowers, evalWithPowers, ConditionHoldsWithPowers, K.pow_neg_one, K.pow_two] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨hsq, hb, hphase, hs⟩ := hc
  let u := a + b * t
  let v := c + d * t
  let δ := b * c * d⁻¹ - a
  change Complex.sinh δ = 0 at hs
  have hd : d ≠ 0 := fun hz => hb (by simpa [hz] using hsq)
  have hδ : Complex.cosh δ ≠ 0 := by
    have h := Complex.cosh_sq_sub_sinh_sq δ
    rw [hs] at h
    exact fun hz => by simp [hz] at h
  have he : (d - b) * (d + b) = 0 := by linear_combination -hsq
  have hfun : ∀ᶠ x in 𝓝 t, FieldInterpretation.complex.fnDefined .tanh (a + b * x) := hF.1
  refine ⟨⟨hfun, ⟨hphase.1, L.cosh_defined _⟩, .inl ⟨hb, hδ⟩⟩, ?_⟩
  have h1 := L.fn.sech_ne _ hF.1.self_of_nhds
  have H := (hasDerivAt_tanh_of_cosh_ne_zero L.fn h1).comp t
    (hasStrictDerivAt_affine a b t).hasDerivAt
  refine (H.mul_const ((Complex.cosh δ)⁻¹ * b⁻¹)).congr_deriv ?_
  simp only [L.fn.sech_eq]
  change _ = (Complex.cosh u)⁻¹ * (Complex.cosh v)⁻¹
  have hS : Complex.cosh v = (1 : ℂ) * Complex.cosh u * Complex.cosh δ := by
    rcases mul_eq_zero.mp he with hp | hm
    · have hbd := sub_eq_zero.mp hp
      have hv : v = u + δ := by dsimp [v, u, δ]; rw [hbd]; field_simp; ring
      simp [hv, Complex.cosh_add, hs]
    · have hbd : d = -b := eq_neg_of_add_eq_zero_left hm
      have hv : v = -(u + δ) := by dsimp [v, u, δ]; rw [hbd]; field_simp; ring
      simp [hv, Complex.cosh_neg, Complex.cosh_add, hs, mul_comm]
  rw [hS]
  change ((Complex.cosh u ^ 2)⁻¹ * b) * ((Complex.cosh δ)⁻¹ * b⁻¹) = _
  change Complex.cosh u ≠ 0 at h1
  field_simp

/-- Use a single hyperbolic primitive when the relative phase has zero hyperbolic sine. -/
def rubi06_07_09Rule089TwoCschsExpansionAtResonance : CalculusRule :=
  { rubi06_07_09Rule089TwoCschsExpansion with
    id := "integration.rubi06_07_09Rule089TwoCschsExpansionAtResonance"
    shape := .antideriv
    integrals := []
    conditions := resonantConditions
    result := .app2 .mul (.app2 .mul (.int (-1)) (.app1 .coth (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))
      (.pow (.app2 .mul (.var "d") (.app1 .cosh resonancePhase)) (.int (-1))) }

theorem rubi06_07_09Rule089TwoCschsExpansionAtResonance_holds_complex :
    rubi06_07_09Rule089TwoCschsExpansionAtResonance.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| by
  let L := InterpretationLaws.complex
  let K := PowerDerivativeLaws.complex
  intro env hc t hF
  simp [rubi06_07_09Rule089TwoCschsExpansionAtResonance, resonantConditions, resonancePhase, rubi06_07_09Rule089TwoCschsExpansion,
    DefinedWithPowers, evalWithPowers, ConditionHoldsWithPowers, K.pow_neg_one, K.pow_two] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨hsq, hb, hphase, hs⟩ := hc
  let u := a + b * t
  let v := c + d * t
  let δ := b * c * d⁻¹ - a
  change Complex.sinh δ = 0 at hs
  have hd : d ≠ 0 := fun hz => hb (by simpa [hz] using hsq)
  have hδ : Complex.cosh δ ≠ 0 := by
    have h := Complex.cosh_sq_sub_sinh_sq δ
    rw [hs] at h
    exact fun hz => by simp [hz] at h
  have he : (d - b) * (d + b) = 0 := by linear_combination -hsq
  have hfun : ∀ᶠ x in 𝓝 t, FieldInterpretation.complex.fnDefined .coth (a + b * x) := hF.1
  refine ⟨⟨hfun, ⟨hphase.1, L.cosh_defined _⟩, .inl ⟨hd, hδ⟩⟩, ?_⟩
  have h1 := L.fn.csch_ne _ hF.1.self_of_nhds
  have H := (hasDerivAt_coth_of_sinh_ne_zero L.fn h1).comp t
    (hasStrictDerivAt_affine a b t).hasDerivAt
  refine ((H.mul_const ((Complex.cosh δ)⁻¹ * d⁻¹)).neg).congr_deriv ?_
  simp only [L.fn.csch_eq]
  change _ = (Complex.sinh u)⁻¹ * (Complex.sinh v)⁻¹
  have hS : Complex.sinh v = (d * b⁻¹) * Complex.sinh u * Complex.cosh δ := by
    rcases mul_eq_zero.mp he with hp | hm
    · have hbd := sub_eq_zero.mp hp
      have hv : v = u + δ := by dsimp [v, u, δ]; rw [hbd]; field_simp; ring
      rw [hv, Complex.sinh_add, hs, hbd]
      field_simp
      ring
    · have hbd : d = -b := eq_neg_of_add_eq_zero_left hm
      have hv : v = -(u + δ) := by dsimp [v, u, δ]; rw [hbd]; field_simp; ring
      rw [hv, Complex.sinh_neg, Complex.sinh_add, hs, hbd]
      field_simp
      ring
  rw [hS]
  change -((-(Complex.sinh u ^ 2)⁻¹ * b) * ((Complex.cosh δ)⁻¹ * d⁻¹)) = _
  change Complex.sinh u ≠ 0 at h1
  field_simp

/-- The printed rule tests the affine determinant, not its hyperbolic sine. -/
def rubi06_07_09Rule088TwoSechsExpansionAsWritten : CalculusRule :=
  { rubi06_07_09Rule088TwoSechsExpansion with
    id := "integration.rubi06_07_09Rule088TwoSechsExpansionAsWritten"
    conditions := [rubi06_07_09Rule088TwoSechsExpansion.conditions[0]!,
      .ne (.app2 .sub (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int 0)] }

theorem rubi06_07_09Rule088TwoSechsExpansionAsWritten_covered_by_variants_complex :
    rubi06_07_09Rule088TwoSechsExpansionAsWritten.CoveredByVariants [] [rubi06_07_09Rule088TwoSechsExpansion, rubi06_07_09Rule088TwoSechsExpansionAtResonance] .complex := by
  refine ⟨by simp, by decide, ?_, ?_⟩
  · let env : String → ℂ := fun s => if s = "c" then 2 else 1
    let E := HeadInterpretation.none (α := ℂ)
    have K := PowerDerivativeLaws.complexWithHeads E
    refine ⟨E, env, 0, by simp [HeadInterpretation.Admits], ?_⟩
    constructor
    · norm_num [rubi06_07_09Rule088TwoSechsExpansionAsWritten, rubi06_07_09Rule088TwoSechsExpansion, CoverageReading.complex, ConditionHoldsWithPrincipalValues,
        HasValueOffCuts, evalWithPowers, K.pow_two, env]
    · have h1 : Complex.cosh 1 ≠ 0 := by
        intro h
        have hr := congrArg Complex.re h
        rw [show (1 : ℂ) = ((1 : ℝ) : ℂ) by norm_num, Complex.cosh_ofReal_re] at hr
        exact (ne_of_gt (Real.cosh_pos 1)) hr
      have h2 : Complex.cosh 2 ≠ 0 := by
        intro h
        have hr := congrArg Complex.re h
        rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.cosh_ofReal_re] at hr
        exact (ne_of_gt (Real.cosh_pos 2)) hr
      have hnear (a : ℂ) (ha : Complex.cosh a ≠ 0) : ∀ᶠ v in 𝓝 (0 : ℂ), Complex.cosh (a + v) ≠ 0 := by
        have hC : ContinuousAt (fun v : ℂ => Complex.cosh (a + v)) 0 := by fun_prop
        exact hC.eventually_ne (by simpa using ha)
      simpa [rubi06_07_09Rule088TwoSechsExpansionAsWritten, rubi06_07_09Rule088TwoSechsExpansion, CoverageReading.complex, HasValueOffCuts, evalWithPowers,
        FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList, PrincipalDomain.complex, env] using (hnear 1 h1).and (hnear 2 h2)
  · intro E _ env t h
    obtain ⟨hc, ht⟩ := h
    have K := PowerDerivativeLaws.complexWithHeads E
    simp [rubi06_07_09Rule088TwoSechsExpansionAsWritten, rubi06_07_09Rule088TwoSechsExpansion, CoverageReading.complex, ConditionHoldsWithPrincipalValues,
      evalWithPowers, K.pow_two] at hc
    have hslope : env "b" ^ 2 = env "d" ^ 2 := by linear_combination hc.1.2.2
    have hd : env "d" ≠ 0 := by
      intro hz
      have hb : env "b" = 0 := by simpa [hz] using hslope
      exact hc.2.2.2 (by simp [hz, hb])
    have hb : env "b" ≠ 0 := by
      intro hz
      exact hd (by simpa [hz] using hslope.symm)
    let δ := env "b" * env "c" * (env "d")⁻¹ - env "a"
    have he : (env "b" * env "c" + -(env "a" * env "d")) * (env "d")⁻¹ = δ := by
      dsimp [δ]; field_simp; ring
    have i2 : ∃ n, intValue? (2 : ℂ) = some n := ⟨2, (intValue?_eq_some_iff _ _).2 (by norm_num)⟩
    by_cases hz : Complex.sinh δ = 0
    · refine ⟨rubi06_07_09Rule088TwoSechsExpansionAtResonance, by simp, ?_, ht⟩
      simp [rubi06_07_09Rule088TwoSechsExpansionAtResonance, resonantConditions, resonancePhase, CoverageReading.complex,
        ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers, K.pow_two, K.pow_neg_one,
        sub_eq_zero.mpr hslope, hb, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex,

        i2, Expr.variesWith, Expr.varList, hd, PrincipalDomain.complex]
      exact hz
    · refine ⟨rubi06_07_09Rule088TwoSechsExpansion, by simp, ?_, ht⟩
      simp [rubi06_07_09Rule088TwoSechsExpansion, CoverageReading.complex, ConditionHoldsWithPrincipalValues,
        HasValueOffCuts, evalWithPowers, K.pow_two, K.pow_neg_one, hc.1.2.2, hb,

        he, hz, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, i2, Expr.variesWith, Expr.varList, hd, PrincipalDomain.complex]

/-- The printed rule tests the affine determinant, not its hyperbolic sine. -/
def rubi06_07_09Rule089TwoCschsExpansionAsWritten : CalculusRule :=
  { rubi06_07_09Rule089TwoCschsExpansion with
    id := "integration.rubi06_07_09Rule089TwoCschsExpansionAsWritten"
    conditions := [rubi06_07_09Rule089TwoCschsExpansion.conditions[0]!,
      .ne (.app2 .sub (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int 0)] }

theorem rubi06_07_09Rule089TwoCschsExpansionAsWritten_covered_by_variants_complex :
    rubi06_07_09Rule089TwoCschsExpansionAsWritten.CoveredByVariants [] [rubi06_07_09Rule089TwoCschsExpansion, rubi06_07_09Rule089TwoCschsExpansionAtResonance] .complex := by
  refine ⟨by simp, by decide, ?_, ?_⟩
  · let env : String → ℂ := fun s => if s = "c" then 2 else 1
    let E := HeadInterpretation.none (α := ℂ)
    have K := PowerDerivativeLaws.complexWithHeads E
    refine ⟨E, env, 0, by simp [HeadInterpretation.Admits], ?_⟩
    constructor
    · norm_num [rubi06_07_09Rule089TwoCschsExpansionAsWritten, rubi06_07_09Rule089TwoCschsExpansion, CoverageReading.complex, ConditionHoldsWithPrincipalValues,
        HasValueOffCuts, evalWithPowers, K.pow_two, env]
    · have h1 : Complex.sinh 1 ≠ 0 := by
        intro h
        have hr := congrArg Complex.re h
        rw [show (1 : ℂ) = ((1 : ℝ) : ℂ) by norm_num, Complex.sinh_ofReal_re] at hr
        exact (ne_of_gt (Real.sinh_pos_iff.mpr (by norm_num))) hr
      have h2 : Complex.sinh 2 ≠ 0 := by
        intro h
        have hr := congrArg Complex.re h
        rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.sinh_ofReal_re] at hr
        exact (ne_of_gt (Real.sinh_pos_iff.mpr (by norm_num))) hr
      have hnear (a : ℂ) (ha : Complex.sinh a ≠ 0) : ∀ᶠ v in 𝓝 (0 : ℂ), Complex.sinh (a + v) ≠ 0 := by
        have hC : ContinuousAt (fun v : ℂ => Complex.sinh (a + v)) 0 := by fun_prop
        exact hC.eventually_ne (by simpa using ha)
      simpa [rubi06_07_09Rule089TwoCschsExpansionAsWritten, rubi06_07_09Rule089TwoCschsExpansion, CoverageReading.complex, HasValueOffCuts, evalWithPowers,
        FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList, PrincipalDomain.complex, env] using (hnear 1 h1).and (hnear 2 h2)
  · intro E _ env t h
    obtain ⟨hc, ht⟩ := h
    have K := PowerDerivativeLaws.complexWithHeads E
    simp [rubi06_07_09Rule089TwoCschsExpansionAsWritten, rubi06_07_09Rule089TwoCschsExpansion, CoverageReading.complex, ConditionHoldsWithPrincipalValues,
      evalWithPowers, K.pow_two] at hc
    have hslope : env "b" ^ 2 = env "d" ^ 2 := by linear_combination hc.1.2.2
    have hd : env "d" ≠ 0 := by
      intro hz
      have hb : env "b" = 0 := by simpa [hz] using hslope
      exact hc.2.2.2 (by simp [hz, hb])
    have hb : env "b" ≠ 0 := by
      intro hz
      exact hd (by simpa [hz] using hslope.symm)
    let δ := env "b" * env "c" * (env "d")⁻¹ - env "a"
    have he : (env "b" * env "c" + -(env "a" * env "d")) * (env "d")⁻¹ = δ := by
      dsimp [δ]; field_simp; ring
    have i2 : ∃ n, intValue? (2 : ℂ) = some n := ⟨2, (intValue?_eq_some_iff _ _).2 (by norm_num)⟩
    by_cases hz : Complex.sinh δ = 0
    · refine ⟨rubi06_07_09Rule089TwoCschsExpansionAtResonance, by simp, ?_, ht⟩
      simp [rubi06_07_09Rule089TwoCschsExpansionAtResonance, resonantConditions, resonancePhase, CoverageReading.complex,
        ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers, K.pow_two, K.pow_neg_one,
        sub_eq_zero.mpr hslope, hb, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex,

        i2, Expr.variesWith, Expr.varList, hd, PrincipalDomain.complex]
      exact hz
    · refine ⟨rubi06_07_09Rule089TwoCschsExpansion, by simp, ?_, ht⟩
      simp [rubi06_07_09Rule089TwoCschsExpansion, CoverageReading.complex, ConditionHoldsWithPrincipalValues,
        HasValueOffCuts, evalWithPowers, K.pow_two, K.pow_neg_one, hc.1.2.2, hb,

        he, hz, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, i2, Expr.variesWith, Expr.varList, hd, PrincipalDomain.complex]
end OSR.Rubi
