module

public import OSR.Rubi.Chapter06.Section06_07_07.ProofsReciprocalHyperbolicRationalCharts
import OSR.Rubi.Chapter06.Section06_07_07.ProofsSechCoverage
public import OSR.Rubi.Chapter06.Section06_07_07.ProofsCschAtZeroExteriorRate
public import OSR.Rubi.Chapter06.Section06_07_07.ProofsCschAtConstantPhase
public import OSR.Rubi.Chapter06.Section06_07_07.ProofsCschOnHypergeometricSlit
public import OSR.Rubi.Chapter06.Section06_07_07.ProofsCschOnReflectedHypergeometricSlit
public import OSR.Toolkit.VariantCoverage
import OSR.FractionalPower.PrincipalValues.ThinCuts
import OSR.Toolkit.ExponentialRoot
import OSR.Toolkit.BranchCuts

@[expose] public noncomputable section
namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

local macro "csch_complex_data" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp [CoverageReading.complex, ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers,
    FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, PrincipalDomain.complex,
    PowerExtension.complexWithHeads, PowerExtension.complex, intValue?_eq_some_iff,
    Complex.cpow_neg_one, Function.update, Expr.variesWith, Expr.varList,
    CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, cschWeightRate, sechExponentialRate,
    sechCoordinateOrder, twiceSechSlope] $[$loc]?)

/-- The stationary and rational cases plus the two signs of the affine phase cover the real source. -/
theorem rubi06_07_07Rule022ExpTimesCschPowerClosedFormAsPrinted_covered_by_variants_real :
    rubi06_07_07Rule022ExpTimesCschPowerClosedFormAsPrinted.CoveredByVariants rubi06_07_07Rule022ExpTimesCschPowerClosedFormAsPrinted.heads
      [rubi06_07_07Rule022ExpTimesCschPowerClosedFormAtConstantPhaseWithConstantWeight, rubi06_07_07Rule022ExpTimesCschPowerClosedFormAtConstantPhaseWithVaryingWeight, rubi06_07_07Rule022ExpTimesCschPowerClosedFormByRationalSubstitutionWithConstantWeight, rubi06_07_07Rule022ExpTimesCschPowerClosedFormByRationalSubstitution, rubi06_07_07Rule022ExpTimesCschPowerClosedFormOnHypergeometricSlit, rubi06_07_07Rule022ExpTimesCschPowerClosedFormOnReflectedHypergeometricSlit] .real := by
  refine ⟨by simp, by decide, ?_, ?_⟩
  · obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ (rubi06_07_07Rule022ExpTimesCschPowerClosedFormOnHypergeometricSlit_holds_real).1
    let env : String → ℝ := fun s => if s = "F" ∨ s = "d" then 1 else 0
    refine ⟨E, env, 0, hE, ?_, ?_⟩
    · intro c hc
      simp [rubi06_07_07Rule022ExpTimesCschPowerClosedFormAsPrinted] at hc
      subst c
      norm_num [CoverageReading.real, env, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
        FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, intValue?_eq_some_iff,
        show ∃ k : ℤ, (0 : ℝ) = k from ⟨0, by simp⟩]
    · exact .of_forall fun t => by
        norm_num [CoverageReading.real, rubi06_07_07Rule022ExpTimesCschPowerClosedFormAsPrinted, rubi06_07_07Rule022ExpTimesCschPowerClosedForm, env, DefinedWithPowers, evalWithPowers,
          PowerExtension.realWithHeads, PowerExtension.real, FieldInterpretation.withHeadInterpretation,
          FieldInterpretation.real, Function.update, RealFunctions.csch, (by positivity : 0 < Real.sinh 1).ne']
  · intro E _ env t h
    have hN := h.1 _ (List.mem_singleton_self (Condition.int (.var "n")))
    simp [CoverageReading.real, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
      FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, intValue?_eq_some_iff] at hN
    have hD := h.2
    by_cases hb : env "b" = 0 ∨ env "c" = 0
    · by_cases he : env "e" = 0
      · refine ⟨rubi06_07_07Rule022ExpTimesCschPowerClosedFormAtConstantPhaseWithConstantWeight, by simp, ?_, hD⟩
        have hz : env "b" = 0 ∨ env "c" = 0 ∨ env "F" = 1 := hb.imp id Or.inl
        intro c hc
        simp [rubi06_07_07Rule022ExpTimesCschPowerClosedFormAtConstantPhaseWithConstantWeight, rubi06_07_07Rule022ExpTimesCschPowerClosedFormAsPrinted] at hc
        rcases hc with rfl | rfl | rfl <;>
          simp [CoverageReading.real, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
            FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, intValue?_eq_some_iff, hN, hz, he]
      · refine ⟨rubi06_07_07Rule022ExpTimesCschPowerClosedFormByRationalSubstitutionWithConstantWeight, by simp, ?_, hD⟩
        intro c hc
        simp [rubi06_07_07Rule022ExpTimesCschPowerClosedFormByRationalSubstitutionWithConstantWeight, reciprocalHyperbolicRationalChartWithConstantWeight] at hc
        rcases hc with rfl | rfl | rfl <;>
          simp [CoverageReading.real, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
            FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, intValue?_eq_some_iff, hN, hb, he]
    have hbc := not_or.mp hb
    have hpw : ∀ᶠ z in 𝓝 t, PowerExtension.real.powDefined (env "F") (env "c" * env "a" + (env "c" * env "b") * z) := by
      filter_upwards [hD] with z hz
      have hEq : env "c" * (env "a" + env "b" * z) = env "c" * env "a" + (env "c" * env "b") * z := by ring
      simpa [CoverageReading.real, rubi06_07_07Rule022ExpTimesCschPowerClosedFormAsPrinted, rubi06_07_07Rule022ExpTimesCschPowerClosedForm, DefinedWithPowers, evalWithPowers, Function.update,
        PowerExtension.realWithHeads, PowerExtension.real, FieldInterpretation.withHeadInterpretation, hEq] using hz.1
    have hF := ConstantBasePowerLaws.real.near _ _ _ _ (mul_ne_zero hbc.2 hbc.1) hpw
    by_cases he : env "e" = 0
    · by_cases h1 : env "F" = 1
      · refine ⟨rubi06_07_07Rule022ExpTimesCschPowerClosedFormAtConstantPhaseWithConstantWeight, by simp, ?_, hD⟩
        intro c hc
        simp [rubi06_07_07Rule022ExpTimesCschPowerClosedFormAtConstantPhaseWithConstantWeight, rubi06_07_07Rule022ExpTimesCschPowerClosedFormAsPrinted] at hc
        rcases hc with rfl | rfl | rfl <;>
          simp [CoverageReading.real, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
            FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, intValue?_eq_some_iff, hN, h1, he]
      · refine ⟨rubi06_07_07Rule022ExpTimesCschPowerClosedFormAtConstantPhaseWithVaryingWeight, by simp, ?_, hD⟩
        have hr := Real.log_ne_zero_of_pos_of_ne_one hF h1
        intro c hc
        simp [rubi06_07_07Rule022ExpTimesCschPowerClosedFormAtConstantPhaseWithVaryingWeight, rubi06_07_07Rule022ExpTimesCschPowerClosedFormAsPrinted] at hc
        rcases hc with rfl | rfl | rfl <;>
          simp [CoverageReading.real, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
            FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, intValue?_eq_some_iff,
            cschWeightRate, hN, he, show 0 < env "F" from hF, hbc.1, hbc.2, hr]
    · let k := env "n" * (2 : ℝ)⁻¹ + env "b" * env "c" * Real.log (env "F") * ((env "e")⁻¹ * (2 : ℝ)⁻¹)
      have hk : (env "e" * env "n" + env "b" * env "c" * Real.log (env "F")) / (2 * env "e") = k := by
        dsimp [k]; field_simp
      by_cases hi : ∃ j : ℤ, k = j
      · refine ⟨rubi06_07_07Rule022ExpTimesCschPowerClosedFormByRationalSubstitution, by simp, ?_, hD⟩
        intro c hc
        simp [rubi06_07_07Rule022ExpTimesCschPowerClosedFormByRationalSubstitution, reciprocalHyperbolicRationalChart] at hc
        rcases hc with rfl | rfl | rfl <;>
          simp [CoverageReading.real, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
            FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, intValue?_eq_some_iff,
            sechCoordinateOrder, sechExponentialRate, twiceSechSlope, hk, hN, he, hi, show 0 < env "F" from hF]
      · let u (x : ℝ) := env "d" + env "e" * x
        have hu : Continuous u := by fun_prop
        have hu0 : u t ≠ 0 := by
          have ht := hD.self_of_nhds
          change DefinedWithPowers _ _ _ rubi06_07_07Rule022ExpTimesCschPowerClosedFormAsPrinted.body at ht
          simp [rubi06_07_07Rule022ExpTimesCschPowerClosedFormAsPrinted, rubi06_07_07Rule022ExpTimesCschPowerClosedForm, DefinedWithPowers, evalWithPowers,
            FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, Function.update, u] at ht ⊢
          intro hh
          exact ht.2.1 hh
        rcases lt_or_gt_of_ne hu0 with hneg | hpos
        · refine ⟨rubi06_07_07Rule022ExpTimesCschPowerClosedFormOnHypergeometricSlit, by simp, ?_, ?_⟩
          · intro cond hc
            simp only [rubi06_07_07Rule022ExpTimesCschPowerClosedFormOnHypergeometricSlit, List.mem_cons, List.mem_nil_iff, or_false] at hc
            rcases hc with rfl | rfl | rfl
            · simpa [CoverageReading.real, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
                FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, intValue?_eq_some_iff] using hN
            · simp [CoverageReading.real, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, he]
            · left
              simpa [CoverageReading.real, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
                FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, intValue?_eq_some_iff,
                PowerExtension.realWithHeads, PowerExtension.real, Real.rpow_neg_one,
                mul_inv_rev, mul_assoc, k, he, show 0 < env "F" from hF] using hi
          · change ∀ᶠ x in 𝓝 t, DefinedWithPowers _ _ _ (undefinedOnBranchCutsOf rubi06_07_07Rule022ExpTimesCschPowerClosedFormOnHypergeometricSlit.body rubi06_07_07Rule022ExpTimesCschPowerClosedFormOnHypergeometricSlit.offCutReal)
            filter_upwards [hD, hu.continuousAt.eventually (Iio_mem_nhds hneg)] with x hx hux
            refine (definedWithPowers_undefinedOnBranchCutsOf_real _ _).2 ⟨hx, ?_⟩
            intro f hf
            obtain rfl := List.mem_singleton.1 hf
            have hex : Real.exp (2 * u x) < 1 := Real.exp_lt_one_iff.2 (by linarith)
            simp [cschGaussCutArgument, DefinedWithPowers, evalWithPowers, Function.update,
              rubi06_07_07Rule022ExpTimesCschPowerClosedFormOnHypergeometricSlit, rubi06_07_07Rule022ExpTimesCschPowerClosedForm, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, ← show u x = _ from rfl]
            linarith
        · refine ⟨rubi06_07_07Rule022ExpTimesCschPowerClosedFormOnReflectedHypergeometricSlit, by simp, ?_, ?_⟩
          · intro cond hc
            simp only [rubi06_07_07Rule022ExpTimesCschPowerClosedFormOnReflectedHypergeometricSlit, List.mem_cons, List.mem_nil_iff, or_false] at hc
            rcases hc with rfl | rfl | rfl
            · simpa [CoverageReading.real, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
                FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, intValue?_eq_some_iff] using hN
            · simp [CoverageReading.real, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, he]
            · left
              have ⟨n, hn⟩ := hN
              simp [CoverageReading.real, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
                FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, intValue?_eq_some_iff,
                PowerExtension.realWithHeads, PowerExtension.real, Real.rpow_neg_one, mul_inv_rev, he, show 0 < env "F" from hF]
              intro j hj
              apply hi
              refine ⟨n-j, ?_⟩
              push_cast
              dsimp [k]
              linear_combination (norm := (rw [hn]; ring)) -hj
          · change ∀ᶠ x in 𝓝 t, DefinedWithPowers _ _ _ (undefinedOnBranchCutsOf rubi06_07_07Rule022ExpTimesCschPowerClosedFormOnReflectedHypergeometricSlit.body rubi06_07_07Rule022ExpTimesCschPowerClosedFormOnReflectedHypergeometricSlit.offCutReal)
            filter_upwards [hD, hu.continuousAt.eventually (Ioi_mem_nhds hpos)] with x hx hux
            refine (definedWithPowers_undefinedOnBranchCutsOf_real _ _).2 ⟨hx, ?_⟩
            intro f hf
            obtain rfl := List.mem_singleton.1 hf
            have hex : Real.exp (-2 * u x) < 1 := Real.exp_lt_one_iff.2 (by linarith)
            have hph : 2 * (-env "d" + -(env "e" * x)) = -2 * u x := by dsimp [u]; ring
            simp [cschReflectedGaussCutArgument, DefinedWithPowers, evalWithPowers, Function.update,
              rubi06_07_07Rule022ExpTimesCschPowerClosedFormOnReflectedHypergeometricSlit, rubi06_07_07Rule022ExpTimesCschPowerClosedForm, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, hph]
            linarith

/-- Off singularities of the source, a moving phase has a rational or one of two Gauss charts. -/
theorem rubi06_07_07Rule022ExpTimesCschPowerClosedFormAsPrinted_covered_by_variants_complex :
    rubi06_07_07Rule022ExpTimesCschPowerClosedFormAsPrinted.CoveredByVariants rubi06_07_07Rule022ExpTimesCschPowerClosedFormAsPrinted.heads
      [rubi06_07_07Rule022ExpTimesCschPowerClosedFormAtConstantPhaseWithConstantWeight, rubi06_07_07Rule022ExpTimesCschPowerClosedFormAtConstantPhaseWithVaryingWeight, rubi06_07_07Rule022ExpTimesCschPowerClosedFormByRationalSubstitution, rubi06_07_07Rule022ExpTimesCschPowerClosedFormOnHypergeometricSlit, rubi06_07_07Rule022ExpTimesCschPowerClosedFormOnReflectedHypergeometricSlit] .complex := by
  refine ⟨by simp, by decide, ?_, ?_⟩
  · obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ (rubi06_07_07Rule022ExpTimesCschPowerClosedFormOnHypergeometricSlit_holds_complex).1
    let env : String → ℂ := fun s => if s = "F" ∨ s = "d" then 1 else 0
    refine ⟨E, env, 0, hE, ?_, ?_⟩
    · intro c hc
      simp [rubi06_07_07Rule022ExpTimesCschPowerClosedFormAsPrinted] at hc
      subst c
      csch_complex_data
      exact ⟨0, by simp [env]⟩
    · have hS : Complex.sinh 1 ≠ 0 := by
        rw [show (1 : ℂ) = ((1 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_sinh, Complex.ofReal_ne_zero]
        exact (by positivity : 0 < Real.sinh 1).ne'
      exact .of_forall fun t => by
        norm_num [CoverageReading.complex, rubi06_07_07Rule022ExpTimesCschPowerClosedFormAsPrinted, rubi06_07_07Rule022ExpTimesCschPowerClosedForm, env, HasValueOffCuts, evalWithPowers,
          PrincipalDomain.complex, PowerExtension.complexWithHeads, PowerExtension.complex, FieldInterpretation.withHeadInterpretation,
          FieldInterpretation.complex, Function.update, ComplexFunctions.csch, hS, Expr.variesWith, Expr.varList,
          CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles]
        exact .inr ⟨0, by simp⟩
  · intro E _ env t h
    have hN := h.1 _ (List.mem_singleton_self (Condition.int (.var "n")))
    csch_complex_data at hN
    obtain ⟨n, hn⟩ := hN
    let u (z : ℂ) := env "d" + env "e" * z
    have hD := h.2
    have hD0 := hD.self_of_nhds
    change HasValueOffCuts _ _ _ rubi06_07_07Rule022ExpTimesCschPowerClosedFormAsPrinted.varyingVariables (Function.update env "x" t) rubi06_07_07Rule022ExpTimesCschPowerClosedFormAsPrinted.body at hD0
    have hF : env "F" ≠ 0 := by
      simp [rubi06_07_07Rule022ExpTimesCschPowerClosedFormAsPrinted, rubi06_07_07Rule022ExpTimesCschPowerClosedForm, HasValueOffCuts, evalWithPowers, PrincipalDomain.complex,
        Function.update, Expr.variesWith, Expr.varList, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles] at hD0
      exact hD0.1
    by_cases he : env "e" = 0
    · by_cases hr : env "b" = 0 ∨ env "c" = 0 ∨ env "F" = 1
      · refine ⟨rubi06_07_07Rule022ExpTimesCschPowerClosedFormAtConstantPhaseWithConstantWeight, by simp, ?_, hD⟩
        intro c hc
        simp [rubi06_07_07Rule022ExpTimesCschPowerClosedFormAtConstantPhaseWithConstantWeight, rubi06_07_07Rule022ExpTimesCschPowerClosedFormAsPrinted] at hc
        rcases hc with rfl | rfl | rfl <;> (csch_complex_data; first | exact ⟨n, hn⟩ | exact he | exact hr)
      · have hnr := not_or.mp hr
        have hnr' := not_or.mp hnr.2
        have hlog : Complex.log (env "F") ≠ 0 := by
          intro hl
          apply hnr'.2
          rw [← Complex.exp_log hF, hl, Complex.exp_zero]
        refine ⟨rubi06_07_07Rule022ExpTimesCschPowerClosedFormAtConstantPhaseWithVaryingWeight, by simp, ?_, hD⟩
        intro c hc
        simp [rubi06_07_07Rule022ExpTimesCschPowerClosedFormAtConstantPhaseWithVaryingWeight, rubi06_07_07Rule022ExpTimesCschPowerClosedFormAsPrinted] at hc
        rcases hc with rfl | rfl | rfl <;>
          (csch_complex_data; first | exact ⟨n, hn⟩ | exact he | exact ⟨hF, ⟨hnr.1, hnr'.1⟩, hlog⟩)
    · let k := env "n" * (2 : ℂ)⁻¹ + env "b" * env "c" * Complex.log (env "F") * ((env "e")⁻¹ * (2 : ℂ)⁻¹)
      have hk : (env "e" * env "n" + env "b" * env "c" * Complex.log (env "F")) / (2 * env "e") = k := by
        dsimp [k]; field_simp
      by_cases hi : ∃ j : ℤ, k = j
      · refine ⟨rubi06_07_07Rule022ExpTimesCschPowerClosedFormByRationalSubstitution, by simp, ?_, hD⟩
        intro c hc
        simp [rubi06_07_07Rule022ExpTimesCschPowerClosedFormByRationalSubstitution, reciprocalHyperbolicRationalChart] at hc
        rcases hc with rfl | rfl | rfl <;>
          (csch_complex_data; first | exact ⟨n, hn⟩ | exact he | rw [hk]; exact ⟨⟨hF, he⟩, hi⟩)
      · let Z (v : ℂ) := 1 - Complex.exp (2 * u v)
        let Z' (v : ℂ) := 1 - Complex.exp (-2 * u v)
        have hZ : Z t ≠ 0 := by
          have hsinh : Complex.sinh (u t) ≠ 0 := by
            simp [rubi06_07_07Rule022ExpTimesCschPowerClosedFormAsPrinted, rubi06_07_07Rule022ExpTimesCschPowerClosedForm, HasValueOffCuts, evalWithPowers,
              FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, PrincipalDomain.complex,
              Function.update, Expr.variesWith, Expr.varList, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles] at hD0
            exact hD0.2.1
          intro h0
          apply hsinh
          have he0 := Complex.exp_ne_zero (u t)
          rw [Complex.sinh, Complex.exp_neg]
          dsimp [Z] at h0
          rw [two_mul, Complex.exp_add] at h0
          field_simp
          linear_combination -h0
        have hc : Continuous Z := by fun_prop
        have hc' : Continuous Z' := by fun_prop
        by_cases hZs : Z t ∈ Complex.slitPlane
        · refine ⟨rubi06_07_07Rule022ExpTimesCschPowerClosedFormOnHypergeometricSlit, by simp, ?_, ?_⟩
          · intro c hc
            simp only [rubi06_07_07Rule022ExpTimesCschPowerClosedFormOnHypergeometricSlit, List.mem_cons, List.mem_nil_iff, or_false] at hc
            rcases hc with rfl | rfl | rfl
            · csch_complex_data
              exact ⟨n, hn⟩
            · csch_complex_data
              exact he
            · left
              csch_complex_data
              exact ⟨⟨hF, he⟩, fun j hj => hi ⟨j, by simpa [k, mul_inv_rev, mul_assoc] using hj⟩⟩
          · filter_upwards [hD, hc.continuousAt.eventually (Complex.isOpen_slitPlane.mem_nhds hZs)] with x hx hz
            change HasValueOffCuts _ _ _ rubi06_07_07Rule022ExpTimesCschPowerClosedFormOnHypergeometricSlit.varyingVariables _
              (undefinedOnBranchCutsOf rubi06_07_07Rule022ExpTimesCschPowerClosedFormOnHypergeometricSlit.body rubi06_07_07Rule022ExpTimesCschPowerClosedFormOnHypergeometricSlit.offCutComplex)
            refine hasValueOffCuts_undefinedOnBranchCutsOf hx ?_
            intro c hc
            obtain rfl := List.mem_singleton.1 hc
            refine ⟨by simp [HasValueOffCuts, cschGaussCutArgument], ?_⟩
            simpa [Z, u, cschGaussCutArgument, sub_eq_add_neg, rubi06_07_07Rule022ExpTimesCschPowerClosedFormAsPrinted, rubi06_07_07Rule022ExpTimesCschPowerClosedForm, evalWithPowers, Function.update, FieldInterpretation.withHeadInterpretation,
              FieldInterpretation.complex, Complex.mem_slitPlane_iff, neg_mul, mul_neg] using hz
        · have hZs' : Z' t ∈ Complex.slitPlane := by
            have hZ0 : 1 + -Complex.exp (2 * u t) ≠ 0 := by simpa [Z, sub_eq_add_neg] using hZ
            have hZi : 1 + -Complex.exp (2 * u t) ∉ Complex.slitPlane := by simpa [Z, sub_eq_add_neg] using hZs
            simpa [Z', neg_mul, Complex.exp_neg, sub_eq_add_neg, inv_neg] using one_add_inv_on_slit_of_one_add_off_slit hZ0 hZi
          refine ⟨rubi06_07_07Rule022ExpTimesCschPowerClosedFormOnReflectedHypergeometricSlit, by simp, ?_, ?_⟩
          · intro c hc
            simp only [rubi06_07_07Rule022ExpTimesCschPowerClosedFormOnReflectedHypergeometricSlit, List.mem_cons, List.mem_nil_iff, or_false] at hc
            rcases hc with rfl | rfl | rfl
            · csch_complex_data
              exact ⟨n, hn⟩
            · csch_complex_data
              exact he
            · left
              csch_complex_data
              refine ⟨⟨hF, he⟩, fun j hj => hi ⟨n - j, ?_⟩⟩
              push_cast
              dsimp [k]
              linear_combination (norm := (rw [hn]; ring)) -hj
          · filter_upwards [hD, hc'.continuousAt.eventually (Complex.isOpen_slitPlane.mem_nhds hZs')] with x hx hz
            change HasValueOffCuts _ _ _ rubi06_07_07Rule022ExpTimesCschPowerClosedFormOnReflectedHypergeometricSlit.varyingVariables _
              (undefinedOnBranchCutsOf rubi06_07_07Rule022ExpTimesCschPowerClosedFormOnReflectedHypergeometricSlit.body rubi06_07_07Rule022ExpTimesCschPowerClosedFormOnReflectedHypergeometricSlit.offCutComplex)
            refine hasValueOffCuts_undefinedOnBranchCutsOf hx ?_
            intro c hc
            obtain rfl := List.mem_singleton.1 hc
            refine ⟨by simp [HasValueOffCuts, cschReflectedGaussCutArgument], ?_⟩
            have hp : 2 * (-env "d" + -(env "e" * x)) = -2 * (env "d" + env "e" * x) := by ring
            simpa [Z', u, cschReflectedGaussCutArgument, sub_eq_add_neg, rubi06_07_07Rule022ExpTimesCschPowerClosedFormAsPrinted, rubi06_07_07Rule022ExpTimesCschPowerClosedForm, hp, evalWithPowers, Function.update, FieldInterpretation.withHeadInterpretation,
              FieldInterpretation.complex, Complex.mem_slitPlane_iff, neg_mul, mul_neg] using hz

end OSR.Rubi
