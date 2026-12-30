module

public import OSR.Rubi.Chapter07.Section07_02_04.ProofsRules045To055OfXPowerAndPowerOfLinearInArccosh
public import OSR.Toolkit.VariantCoverage
import OSR.FractionalPower.ComplexArccosh
import OSR.Toolkit.WeightedDegreeReductions

@[expose] public section
noncomputable section

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Keep the two printed selectors, without the coefficient tests added to the translation. -/
def rubi07_02_04Rule050XTimesQuadraticBinomialPowerTimesLinearInArccoshReductionAsPrinted : CalculusRule := { rubi07_02_04Rule050XTimesQuadraticBinomialPowerTimesLinearInArccoshReduction with
  id := rubi07_02_04Rule050XTimesQuadraticBinomialPowerTimesLinearInArccoshReduction.id ++ "AsPrinted"
  conditions := rubi07_02_04Rule050XTimesQuadraticBinomialPowerTimesLinearInArccoshReduction.conditions.take 2 }

private def zeroArccoshQuadraticEnv (s : String) : ℂ :=
  if s = "a" ∨ s = "b" ∨ s = "c" ∨ s = "d" ∨ s = "p" then 1 else 0

private theorem zero_arccosh_quadratic_conditions : ∀ c ∈ rubi07_02_04Rule050XTimesQuadraticBinomialPowerTimesLinearInArccoshReductionAsPrinted.conditions,
    ConditionHoldsWithPrincipalValues FieldInterpretation.complex PowerExtension.complex PrincipalDomain.complex zeroArccoshQuadraticEnv c := by
  intro c hc
  simp only [rubi07_02_04Rule050XTimesQuadraticBinomialPowerTimesLinearInArccoshReductionAsPrinted, rubi07_02_04Rule050XTimesQuadraticBinomialPowerTimesLinearInArccoshReduction, List.take_succ_cons, List.take_zero, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl <;> complex_defined [zeroArccoshQuadraticEnv]

private theorem zero_arccosh_quadratic_source : ∀ᶠ v in 𝓝 (2 : ℂ),
    HasValueOffCuts FieldInterpretation.complex PowerExtension.complex PrincipalDomain.complex
      rubi07_02_04Rule050XTimesQuadraticBinomialPowerTimesLinearInArccoshReductionAsPrinted.varyingVariables (Function.update zeroArccoshQuadraticEnv "x" v) rubi07_02_04Rule050XTimesQuadraticBinomialPowerTimesLinearInArccoshReductionAsPrinted.body := by
  have h : ∀ᶠ v in 𝓝 (2 : ℂ), 1 < v.re := Complex.continuous_re.continuousAt.eventually (lt_mem_nhds (by norm_num))
  filter_upwards [h] with v hv
  complex_defined [rubi07_02_04Rule050XTimesQuadraticBinomialPowerTimesLinearInArccoshReductionAsPrinted, rubi07_02_04Rule050XTimesQuadraticBinomialPowerTimesLinearInArccoshReduction, zeroArccoshQuadraticEnv, Complex.one_mem_slitPlane, Complex.mem_slitPlane_iff]
  exact Or.inl hv

/-- With the quadratic coefficient zero, the printed result divides by zero on a regular source neighborhood. -/
theorem rubi07_02_04Rule050XTimesQuadraticBinomialPowerTimesLinearInArccoshReductionAsPrinted_not_holds_complex : ¬ rubi07_02_04Rule050XTimesQuadraticBinomialPowerTimesLinearInArccoshReductionAsPrinted.HoldsForAllExponents .complex := by
  intro h
  refine not_holdsOnDomain_of_reduction_result_undefined (r := rubi07_02_04Rule050XTimesQuadraticBinomialPowerTimesLinearInArccoshReductionAsPrinted) rfl (by decide)
    zeroArccoshQuadraticEnv 2 zero_arccosh_quadratic_conditions zero_arccosh_quadratic_source ?_ h
  intro Φ
  complex_defined [rubi07_02_04Rule050XTimesQuadraticBinomialPowerTimesLinearInArccoshReductionAsPrinted, rubi07_02_04Rule050XTimesQuadraticBinomialPowerTimesLinearInArccoshReduction, zeroArccoshQuadraticEnv]

/-- At `e = 0`, integrate the factor `x` rather than dividing by the derivative of the constant binomial. -/
def rubi07_02_04Rule050XTimesQuadraticBinomialPowerTimesLinearInArccoshReductionAtZeroQuadraticCoefficient : CalculusRule := { rubi07_02_04Rule050XTimesQuadraticBinomialPowerTimesLinearInArccoshReduction with
  id := rubi07_02_04Rule050XTimesQuadraticBinomialPowerTimesLinearInArccoshReduction.id ++ "AtZeroQuadraticCoefficient"
  conditions := [.eq (.var "e") (.int 0)]
  result :=
    let scale := .app2 .mul (.pow (.var "d") (.var "p")) (.pow (.int 2) (.int (-1)))
    .app2 .mul scale (.app2 .add (.app2 .mul (.pow (.var "x") (.int 2)) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "c") (.var "x"))))))
      (.app1 .neg (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I1"))))
  integrals := [("I1", .app2 .mul (.pow (.var "x") (.int 2)) (.pow (.app2 .mul (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.int (-1)) (.app2 .mul (.var "c") (.var "x"))) (.int 2))) (.int (-1))))] }

private theorem zero_arccosh_quadratic_holds {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜}
    {P : PowerExtension I} (K : PowerDerivativeLaws I P) (ic : InverseFunctionDerivativeLaws I)
    (chc : ArccoshDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_02_04Rule050XTimesQuadraticBinomialPowerTimesLinearInArccoshReductionAtZeroQuadraticCoefficient.conditions rubi07_02_04Rule050XTimesQuadraticBinomialPowerTimesLinearInArccoshReductionAtZeroQuadraticCoefficient.body rubi07_02_04Rule050XTimesQuadraticBinomialPowerTimesLinearInArccoshReductionAtZeroQuadraticCoefficient.result rubi07_02_04Rule050XTimesQuadraticBinomialPowerTimesLinearInArccoshReductionAtZeroQuadraticCoefficient.integrals := by
  intro env hc t hF
  simp [rubi07_02_04Rule050XTimesQuadraticBinomialPowerTimesLinearInArccoshReductionAtZeroQuadraticCoefficient, rubi07_02_04Rule050XTimesQuadraticBinomialPowerTimesLinearInArccoshReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    assignmentWithIntegralValues, K.pow_two, K.pow_neg_one] at hc hF ⊢
  simp only [hc, zero_mul, add_zero] at hF ⊢
  have hbb := hF.2
  have hroot := chc.eventually_sqrt_factors_defined_ne_zero ic hbb
  have hn := hroot.2.self_of_nhds
  have hzero := ic.radicand_ne_zero_of_root_ne_zero hroot.1.self_of_nhds.1 hn.1
  have hA := (hasDerivAt_fun_comp (f := fun v => env "c" * v)
    (chc.arccosh _ hbb.self_of_nhds hzero) ((hasDerivAt_id' t).const_mul _)).const_mul (env "b") |>.const_add (env "a")
  refine ⟨?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · exact ⟨⟨hroot.1.mono fun _ h => h.2, hroot.1.mono fun _ h => h.1⟩,
      hroot.2.mono fun _ h => Or.inl ⟨h.2, h.1⟩⟩
  · exact ⟨hF.1.self_of_nhds, hF.2⟩
  · simp only [← sub_eq_add_neg]
    apply (((((hasDerivAt_id' t).fun_pow 2).fun_mul hA).fun_sub
        (hΦ.const_mul (env "b" * env "c"))).const_mul (P.pow (env "d") (env "p") * (2:𝕜)⁻¹)).congr_deriv
    simp [hc, div_eq_mul_inv]
    ring

theorem rubi07_02_04Rule050XTimesQuadraticBinomialPowerTimesLinearInArccoshReductionAtZeroQuadraticCoefficient_holds_complex : rubi07_02_04Rule050XTimesQuadraticBinomialPowerTimesLinearInArccoshReductionAtZeroQuadraticCoefficient.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  zero_arccosh_quadratic_holds PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex ArccoshDerivativeLaws.complex

theorem rubi07_02_04Rule050XTimesQuadraticBinomialPowerTimesLinearInArccoshReductionAsPrinted_covered_by_variants_complex :
    rubi07_02_04Rule050XTimesQuadraticBinomialPowerTimesLinearInArccoshReductionAsPrinted.CoveredByVariants [] [rubi07_02_04Rule050XTimesQuadraticBinomialPowerTimesLinearInArccoshReductionAtZeroQuadraticCoefficient, rubi07_02_04Rule050XTimesQuadraticBinomialPowerTimesLinearInArccoshReductionNondegenerate] .complex := by
  refine ⟨by simp, ?_, ⟨HeadInterpretation.none, zeroArccoshQuadraticEnv, 2, by simp [HeadInterpretation.Admits], zero_arccosh_quadratic_conditions, zero_arccosh_quadratic_source⟩, ?_⟩
  · intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩
  · intro E _
    apply CoverageReading.coversAt_of_eq_or_ne (fun env => env "e")
    · intro env t h he
      refine ⟨?_, h.2⟩
      intro c hc
      obtain rfl := List.mem_singleton.1 hc
      simp [CoverageReading.complex, ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers, he]
    · intro env t h he
      refine ⟨?_, h.2⟩
      intro c hc
      simp only [rubi07_02_04Rule050XTimesQuadraticBinomialPowerTimesLinearInArccoshReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl
      · exact h.1 _ (List.mem_of_getElem? (i := 0) rfl)
      · exact h.1 _ (List.mem_of_getElem? (i := 1) rfl)
      · have hp := h.1 _ (List.mem_of_getElem? (i := 1) (show rubi07_02_04Rule050XTimesQuadraticBinomialPowerTimesLinearInArccoshReductionAsPrinted.conditions[1]? = some (.ne (.var "p") (.int (-1))) from rfl))
        simp [CoverageReading.complex, ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers] at hp ⊢
        exact ⟨he, fun h => hp (eq_neg_of_add_eq_zero_left h)⟩

end OSR.Rubi
