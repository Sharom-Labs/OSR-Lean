module

public import OSR.Rubi.Chapter06.Section06_07_07.ProofsReciprocalHyperbolicRationalCharts
public import OSR.Rubi.Chapter06.Section06_07_07.ProofsRule021ExpTimesSechPowerClosedForm
public import OSR.Rubi.Chapter06.Section06_07_07.ProofsSechOnReflectedHypergeometricSlit
public import OSR.Toolkit.VariantCoverage
import OSR.FractionalPower.PrincipalValues.ThinCuts
import OSR.Toolkit.ExponentialRoot

@[expose] public noncomputable section
namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The stationary, rational, and hypergeometric cases cover the entire real source. -/
theorem rubi06_07_07Rule021ExpTimesSechPowerClosedFormAsPrinted_covered_by_variants_real :
    rubi06_07_07Rule021ExpTimesSechPowerClosedFormAsPrinted.CoveredByVariants rubi06_07_07Rule021ExpTimesSechPowerClosedFormAsPrinted.heads
      [rubi06_07_07Rule021ExpTimesSechPowerClosedFormWithStationarySechAndConstantWeight, rubi06_07_07Rule021ExpTimesSechPowerClosedFormWithStationarySechAndVaryingWeight, rubi06_07_07Rule021ExpTimesSechPowerClosedFormByRationalSubstitutionWithConstantWeight, rubi06_07_07Rule021ExpTimesSechPowerClosedFormByRationalSubstitution, rubi06_07_07Rule021ExpTimesSechPowerClosedForm] .real := by
  refine ⟨by simp, by decide, ?_, ?_⟩
  · obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ (rubi06_07_07Rule021ExpTimesSechPowerClosedForm_holds_real).1
    let env : String → ℝ := fun s => if s = "F" then 1 else 0
    refine ⟨E, env, 0, hE, ?_, ?_⟩
    · intro c hc
      simp [rubi06_07_07Rule021ExpTimesSechPowerClosedFormAsPrinted] at hc
      subst c
      norm_num [CoverageReading.real, env, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
        FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, intValue?_eq_some_iff,
        show ∃ k : ℤ, (0 : ℝ) = k from ⟨0, by simp⟩]
    · exact .of_forall fun t => by
        norm_num [CoverageReading.real, rubi06_07_07Rule021ExpTimesSechPowerClosedFormAsPrinted, rubi06_07_07Rule021ExpTimesSechPowerClosedForm, env, DefinedWithPowers, evalWithPowers,
          PowerExtension.realWithHeads, PowerExtension.real, FieldInterpretation.withHeadInterpretation,
          FieldInterpretation.real, Function.update, RealFunctions.sech]
  · intro E _ env t h
    have hN := h.1 _ (List.mem_singleton_self (Condition.int (.var "n")))
    simp [CoverageReading.real, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
      FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, intValue?_eq_some_iff] at hN
    have hD := h.2
    by_cases hb : env "b" = 0 ∨ env "c" = 0
    · by_cases he : env "e" = 0
      · refine ⟨rubi06_07_07Rule021ExpTimesSechPowerClosedFormWithStationarySechAndConstantWeight, by simp, ?_, hD⟩
        have hz : env "b" = 0 ∨ env "c" = 0 ∨ env "F" = 1 := hb.imp id Or.inl
        intro c hc
        simp [rubi06_07_07Rule021ExpTimesSechPowerClosedFormWithStationarySechAndConstantWeight, rubi06_07_07Rule021ExpTimesSechPowerClosedFormAsPrinted] at hc
        rcases hc with rfl | rfl | rfl <;>
          simp [CoverageReading.real, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
            FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, intValue?_eq_some_iff,
            stationarySech, hN, hz, he]
      · refine ⟨rubi06_07_07Rule021ExpTimesSechPowerClosedFormByRationalSubstitutionWithConstantWeight, by simp, ?_, hD⟩
        intro c hc
        simp [rubi06_07_07Rule021ExpTimesSechPowerClosedFormByRationalSubstitutionWithConstantWeight, reciprocalHyperbolicRationalChartWithConstantWeight] at hc
        rcases hc with rfl | rfl | rfl <;>
          simp [CoverageReading.real, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
            FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, intValue?_eq_some_iff, hN, hb, he]
    have hbc := not_or.mp hb
    have hpw : ∀ᶠ z in 𝓝 t, PowerExtension.real.powDefined (env "F") (env "c" * env "a" + (env "c" * env "b") * z) := by
      filter_upwards [hD] with z hz
      have hEq : env "c" * (env "a" + env "b" * z) = env "c" * env "a" + (env "c" * env "b") * z := by ring
      simpa [CoverageReading.real, rubi06_07_07Rule021ExpTimesSechPowerClosedFormAsPrinted, rubi06_07_07Rule021ExpTimesSechPowerClosedForm, DefinedWithPowers, evalWithPowers, Function.update,
        PowerExtension.realWithHeads, PowerExtension.real, FieldInterpretation.withHeadInterpretation, hEq] using hz.1
    have hF := ConstantBasePowerLaws.real.near _ _ _ _ (mul_ne_zero hbc.2 hbc.1) hpw
    by_cases he : env "e" = 0
    · by_cases h1 : env "F" = 1
      · refine ⟨rubi06_07_07Rule021ExpTimesSechPowerClosedFormWithStationarySechAndConstantWeight, by simp, ?_, hD⟩
        intro c hc
        simp [rubi06_07_07Rule021ExpTimesSechPowerClosedFormWithStationarySechAndConstantWeight, rubi06_07_07Rule021ExpTimesSechPowerClosedFormAsPrinted] at hc
        rcases hc with rfl | rfl | rfl <;>
          simp [CoverageReading.real, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
            FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, intValue?_eq_some_iff,
            stationarySech, hN, h1, he]
      · refine ⟨rubi06_07_07Rule021ExpTimesSechPowerClosedFormWithStationarySechAndVaryingWeight, by simp, ?_, hD⟩
        have hr := Real.log_ne_zero_of_pos_of_ne_one hF h1
        intro c hc
        simp [rubi06_07_07Rule021ExpTimesSechPowerClosedFormWithStationarySechAndVaryingWeight, rubi06_07_07Rule021ExpTimesSechPowerClosedFormAsPrinted] at hc
        rcases hc with rfl | rfl | rfl <;>
          simp [CoverageReading.real, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
            FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, intValue?_eq_some_iff,
            stationarySech, sechExponentialRate, hN, he, show 0 < env "F" from hF, hbc.1, hbc.2, hr]
    · let k := env "n" * (2 : ℝ)⁻¹ + env "b" * env "c" * Real.log (env "F") * ((env "e")⁻¹ * (2 : ℝ)⁻¹)
      have hk : (env "e" * env "n" + env "b" * env "c" * Real.log (env "F")) / (2 * env "e") = k := by
        dsimp [k]; field_simp
      by_cases hi : ∃ j : ℤ, k = j
      · refine ⟨rubi06_07_07Rule021ExpTimesSechPowerClosedFormByRationalSubstitution, by simp, ?_, hD⟩
        intro c hc
        simp [rubi06_07_07Rule021ExpTimesSechPowerClosedFormByRationalSubstitution, reciprocalHyperbolicRationalChart] at hc
        rcases hc with rfl | rfl | rfl <;>
          simp [CoverageReading.real, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
            FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, intValue?_eq_some_iff,
            sechCoordinateOrder, sechExponentialRate, twiceSechSlope, hk, hN, he, hi, show 0 < env "F" from hF]
      · refine ⟨rubi06_07_07Rule021ExpTimesSechPowerClosedForm, by simp, ?_, hD⟩
        intro c hc
        simp only [rubi06_07_07Rule021ExpTimesSechPowerClosedForm, List.mem_cons, List.mem_nil_iff, or_false] at hc
        rcases hc with rfl | rfl | rfl
        · simpa [CoverageReading.real, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
            FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, intValue?_eq_some_iff] using hN
        · simp [CoverageReading.real, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, he]
        · left
          simpa [CoverageReading.real, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
            FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, intValue?_eq_some_iff,
            PowerExtension.realWithHeads, PowerExtension.real, Real.rpow_neg_one,
            mul_inv_rev, mul_assoc, k, he, show 0 < env "F" from hF] using hi

/-- If `1 + z` is on the cut and nonzero, `1 + 1/z` is off the cut. -/
theorem one_add_inv_on_slit_of_one_add_off_slit {z : ℂ} (hz : 1 + z ≠ 0)
    (ho : 1 + z ∉ Complex.slitPlane) : 1 + z⁻¹ ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff, not_or] at ho
  have hi : z.im = 0 := by simpa using not_ne_iff.mp ho.2
  have hp : 1 + z.re ≤ 0 := by simpa using le_of_not_gt ho.1
  have hr : z.re ≤ -1 := by linarith
  have hne : z.re ≠ -1 := by
    intro he
    apply hz
    exact Complex.ext (by simp [he]) (by simp [hi])
  have hlt := lt_of_le_of_ne hr hne
  have hw : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [hi])
  apply Or.inl
  rw [hw, ← Complex.ofReal_inv, Complex.add_re, Complex.one_re, Complex.ofReal_re]
  have hinv := (inv_lt_inv_of_neg (by norm_num : (-1 : ℝ) < 0) (by linarith : z.re < 0)).2 hlt
  norm_num at hinv
  linarith

local macro "sech_complex_data" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp [CoverageReading.complex, ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers,
    FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, PrincipalDomain.complex,
    PowerExtension.complexWithHeads, PowerExtension.complex, intValue?_eq_some_iff,
    Complex.cpow_neg_one, Function.update, Expr.variesWith, Expr.varList,
    CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, stationarySech, sechExponentialRate,
    sechCoordinateOrder, twiceSechSlope] $[$loc]?)

/-- Off singularities of the source, a moving phase has a rational or one of two Gauss charts. -/
theorem rubi06_07_07Rule021ExpTimesSechPowerClosedFormAsPrinted_covered_by_variants_complex :
    rubi06_07_07Rule021ExpTimesSechPowerClosedFormAsPrinted.CoveredByVariants rubi06_07_07Rule021ExpTimesSechPowerClosedFormAsPrinted.heads
      [rubi06_07_07Rule021ExpTimesSechPowerClosedFormWithStationarySechAndConstantWeight, rubi06_07_07Rule021ExpTimesSechPowerClosedFormWithStationarySechAndVaryingWeight, rubi06_07_07Rule021ExpTimesSechPowerClosedFormByRationalSubstitution, rubi06_07_07Rule021ExpTimesSechPowerClosedForm, rubi06_07_07Rule021ExpTimesSechPowerClosedFormOnReflectedHypergeometricSlit] .complex := by
  refine ⟨by simp, by decide, ?_, ?_⟩
  · obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ (rubi06_07_07Rule021ExpTimesSechPowerClosedForm_holds_complex).1
    let env : String → ℂ := fun s => if s = "F" then 1 else 0
    refine ⟨E, env, 0, hE, ?_, ?_⟩
    · intro c hc
      simp [rubi06_07_07Rule021ExpTimesSechPowerClosedFormAsPrinted] at hc
      subst c
      sech_complex_data
      exact ⟨0, by simp [env]⟩
    · exact .of_forall fun t => by
        norm_num [CoverageReading.complex, rubi06_07_07Rule021ExpTimesSechPowerClosedFormAsPrinted, rubi06_07_07Rule021ExpTimesSechPowerClosedForm, env, HasValueOffCuts, evalWithPowers,
          PrincipalDomain.complex, PowerExtension.complexWithHeads, PowerExtension.complex, FieldInterpretation.withHeadInterpretation,
          FieldInterpretation.complex, Function.update, ComplexFunctions.sech, Expr.variesWith, Expr.varList,
          CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles]
  · intro E _ env t h
    have hN := h.1 _ (List.mem_singleton_self (Condition.int (.var "n")))
    sech_complex_data at hN
    obtain ⟨n, hn⟩ := hN
    let u (z : ℂ) := env "d" + env "e" * z
    have hD := h.2
    have hD0 := hD.self_of_nhds
    change HasValueOffCuts _ _ _ rubi06_07_07Rule021ExpTimesSechPowerClosedFormAsPrinted.varyingVariables (Function.update env "x" t) rubi06_07_07Rule021ExpTimesSechPowerClosedFormAsPrinted.body at hD0
    have hF : env "F" ≠ 0 := by
      simp [rubi06_07_07Rule021ExpTimesSechPowerClosedFormAsPrinted, rubi06_07_07Rule021ExpTimesSechPowerClosedForm, HasValueOffCuts, evalWithPowers, PrincipalDomain.complex,
        Function.update, Expr.variesWith, Expr.varList, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles] at hD0
      exact hD0.1
    by_cases he : env "e" = 0
    · by_cases hr : env "b" = 0 ∨ env "c" = 0 ∨ env "F" = 1
      · refine ⟨rubi06_07_07Rule021ExpTimesSechPowerClosedFormWithStationarySechAndConstantWeight, by simp, ?_, hD⟩
        intro c hc
        simp [rubi06_07_07Rule021ExpTimesSechPowerClosedFormWithStationarySechAndConstantWeight, rubi06_07_07Rule021ExpTimesSechPowerClosedFormAsPrinted] at hc
        rcases hc with rfl | rfl | rfl <;> (sech_complex_data; first | exact ⟨n, hn⟩ | exact .inl he | exact hr)
      · have hnr := not_or.mp hr
        have hnr' := not_or.mp hnr.2
        have hlog : Complex.log (env "F") ≠ 0 := by
          intro hl
          apply hnr'.2
          rw [← Complex.exp_log hF, hl, Complex.exp_zero]
        refine ⟨rubi06_07_07Rule021ExpTimesSechPowerClosedFormWithStationarySechAndVaryingWeight, by simp, ?_, hD⟩
        intro c hc
        simp [rubi06_07_07Rule021ExpTimesSechPowerClosedFormWithStationarySechAndVaryingWeight, rubi06_07_07Rule021ExpTimesSechPowerClosedFormAsPrinted] at hc
        rcases hc with rfl | rfl | rfl <;>
          (sech_complex_data; first | exact ⟨n, hn⟩ | exact .inl he | exact ⟨hF, ⟨hnr.1, hnr'.1⟩, hlog⟩)
    · let k := env "n" * (2 : ℂ)⁻¹ + env "b" * env "c" * Complex.log (env "F") * ((env "e")⁻¹ * (2 : ℂ)⁻¹)
      have hk : (env "e" * env "n" + env "b" * env "c" * Complex.log (env "F")) / (2 * env "e") = k := by
        dsimp [k]; field_simp
      by_cases hi : ∃ j : ℤ, k = j
      · refine ⟨rubi06_07_07Rule021ExpTimesSechPowerClosedFormByRationalSubstitution, by simp, ?_, hD⟩
        intro c hc
        simp [rubi06_07_07Rule021ExpTimesSechPowerClosedFormByRationalSubstitution, reciprocalHyperbolicRationalChart] at hc
        rcases hc with rfl | rfl | rfl <;>
          (sech_complex_data; first | exact ⟨n, hn⟩ | exact he | rw [hk]; exact ⟨⟨hF, he⟩, hi⟩)
      · let Z (v : ℂ) := 1 + Complex.exp (2 * u v)
        let Z' (v : ℂ) := 1 + Complex.exp (-2 * u v)
        have hZ : Z t ≠ 0 := by
          have hcosh : Complex.cosh (u t) ≠ 0 := by
            simp [rubi06_07_07Rule021ExpTimesSechPowerClosedFormAsPrinted, rubi06_07_07Rule021ExpTimesSechPowerClosedForm, HasValueOffCuts, evalWithPowers,
              FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, PrincipalDomain.complex,
              Function.update, Expr.variesWith, Expr.varList, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles] at hD0
            exact hD0.2.1
          intro h0
          apply hcosh
          have he0 := Complex.exp_ne_zero (u t)
          rw [Complex.cosh, Complex.exp_neg]
          dsimp [Z] at h0
          rw [two_mul, Complex.exp_add] at h0
          field_simp
          linear_combination h0
        have hc : Continuous Z := by fun_prop
        have hc' : Continuous Z' := by fun_prop
        by_cases hZs : Z t ∈ Complex.slitPlane
        · refine ⟨rubi06_07_07Rule021ExpTimesSechPowerClosedForm, by simp, ?_, ?_⟩
          · intro c hc
            simp only [rubi06_07_07Rule021ExpTimesSechPowerClosedForm, List.mem_cons, List.mem_nil_iff, or_false] at hc
            rcases hc with rfl | rfl | rfl
            · sech_complex_data
              exact ⟨n, hn⟩
            · sech_complex_data
              exact he
            · left
              sech_complex_data
              exact ⟨⟨hF, he⟩, fun j hj => hi ⟨j, by simpa [k, mul_inv_rev, mul_assoc] using hj⟩⟩
          · filter_upwards [hD, hc.continuousAt.eventually (Complex.isOpen_slitPlane.mem_nhds hZs)] with x hx hz
            change HasValueOffCuts _ _ _ rubi06_07_07Rule021ExpTimesSechPowerClosedForm.varyingVariables _
              (undefinedOnBranchCutsOf rubi06_07_07Rule021ExpTimesSechPowerClosedForm.body rubi06_07_07Rule021ExpTimesSechPowerClosedForm.offCutComplex)
            refine hasValueOffCuts_undefinedOnBranchCutsOf hx ?_
            intro c hc
            obtain rfl := List.mem_singleton.1 hc
            refine ⟨by simp [HasValueOffCuts], ?_⟩
            simpa [Z, u, rubi06_07_07Rule021ExpTimesSechPowerClosedFormAsPrinted, rubi06_07_07Rule021ExpTimesSechPowerClosedForm, evalWithPowers, Function.update, FieldInterpretation.withHeadInterpretation,
              FieldInterpretation.complex, Complex.mem_slitPlane_iff, neg_mul, mul_neg] using hz
        · have hZs' : Z' t ∈ Complex.slitPlane := by
            simpa [Z', Z, neg_mul, Complex.exp_neg] using one_add_inv_on_slit_of_one_add_off_slit hZ hZs
          refine ⟨rubi06_07_07Rule021ExpTimesSechPowerClosedFormOnReflectedHypergeometricSlit, by simp, ?_, ?_⟩
          · intro c hc
            simp only [rubi06_07_07Rule021ExpTimesSechPowerClosedFormOnReflectedHypergeometricSlit, List.mem_cons, List.mem_nil_iff, or_false] at hc
            rcases hc with rfl | rfl | rfl
            · sech_complex_data
              exact ⟨n, hn⟩
            · sech_complex_data
              exact he
            · left
              sech_complex_data
              refine ⟨⟨hF, he⟩, fun j hj => hi ⟨n - j, ?_⟩⟩
              push_cast
              dsimp [k]
              linear_combination (norm := (rw [hn]; ring)) -hj
          · filter_upwards [hD, hc'.continuousAt.eventually (Complex.isOpen_slitPlane.mem_nhds hZs')] with x hx hz
            change HasValueOffCuts _ _ _ rubi06_07_07Rule021ExpTimesSechPowerClosedFormOnReflectedHypergeometricSlit.varyingVariables _
              (undefinedOnBranchCutsOf rubi06_07_07Rule021ExpTimesSechPowerClosedFormOnReflectedHypergeometricSlit.body rubi06_07_07Rule021ExpTimesSechPowerClosedFormOnReflectedHypergeometricSlit.offCutComplex)
            refine hasValueOffCuts_undefinedOnBranchCutsOf hx ?_
            intro c hc
            obtain rfl := List.mem_singleton.1 hc
            refine ⟨by simp [HasValueOffCuts], ?_⟩
            have hp : 2 * (-env "d" + -(env "e" * x)) = -2 * (env "d" + env "e" * x) := by ring
            simpa [Z', u, rubi06_07_07Rule021ExpTimesSechPowerClosedFormAsPrinted, rubi06_07_07Rule021ExpTimesSechPowerClosedForm, hp, evalWithPowers, Function.update, FieldInterpretation.withHeadInterpretation,
              FieldInterpretation.complex, Complex.mem_slitPlane_iff, neg_mul, mul_neg] using hz

end OSR.Rubi
