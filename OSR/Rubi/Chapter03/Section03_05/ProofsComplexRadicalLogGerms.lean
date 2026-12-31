module

public import OSR.Rubi.Chapter03.Section03_05.ProofsLogarithmsByClippedAffineBranches
public import OSR.Toolkit.VariantCoverage
import Mathlib.Analysis.Complex.OpenMapping
import OSR.FractionalPower.PrincipalValues.AnalyticRadicands
import OSR.Toolkit.AcrossThinCuts
import OSR.Toolkit.WeightedPrincipalLogGerm

@[expose] public noncomputable section

namespace OSR.Rubi
open OSR OSR.Calculus OSR.Toolkit OSR.FractionalPower Filter Topology

abbrev logRadicalComplexQ (env : String → ℂ) (z : ℂ) : ℂ := env "a" + env "b"*z + env "c"*z^2
abbrev logRadicalComplexU (env : String → ℂ) (z : ℂ) : ℂ :=
  env "d" + env "e"*z + env "f"*ComplexFunctions.sqrt (logRadicalComplexQ env z)
abbrev logRadicalComplexWeight (weighted : Bool) (env : String → ℂ) (z : ℂ) : ℂ :=
  if weighted then (env "g"*z)^env "m" else 1

/-- A holomorphic radicand that stays in the slit plane or at zero is
locally zero if it takes the value zero at the center. -/
theorem eventually_zero_of_analytic_slit_or_zero {Q : ℂ → ℂ} {t : ℂ} (hQ : AnalyticAt ℂ Q t)
    (hroot : ∀ᶠ z in 𝓝 t, Q z ∈ Complex.slitPlane ∨ Q z = 0) (hz : Q t = 0) :
    ∀ᶠ z in 𝓝 t, Q z = 0 := by
  rcases hQ.eventually_constant_or_nhds_le_map_nhds_aux with h | h
  · exact h.mono fun _ he => he.trans hz
  · have hp : ∀ᶠ w in 𝓝 (0 : ℂ), w ∈ Complex.slitPlane ∨ w = 0 := by
      rw [← hz]
      apply h
      change ∀ᶠ z in 𝓝 t, Q z ∈ Complex.slitPlane ∨ Q z = Q t
      simpa only [hz] using hroot
    have hneg : Tendsto (fun u : ℝ => ((-u : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 0) := by
      have H : ContinuousAt (fun u : ℝ => ((-u : ℝ) : ℂ)) 0 := by fun_prop
      simpa using H.tendsto.mono_left nhdsWithin_le_nhds
    have hn : ∀ᶠ u : ℝ in 𝓝[>] 0, 0 < u := self_mem_nhdsWithin
    obtain ⟨r, hr, hρ⟩ := ((hneg.eventually hp).and hn).exists
    rcases hr with hslit | hzero
    · simp [Complex.mem_slitPlane_iff, not_lt.mpr hρ.le] at hslit
    · exact False.elim (hρ.ne' (by simpa using hzero))

private theorem analytic_sqrt_of_written_root {Q : ℂ → ℂ} {t : ℂ} (hQ : AnalyticAt ℂ Q t)
    (hroot : ∀ᶠ z in 𝓝 t, Q z ∈ Complex.slitPlane ∨ Q z = 0) :
    AnalyticAt ℂ (ComplexFunctions.sqrt ∘ Q) t := by
  rcases hroot.self_of_nhds with hs | hz
  · exact analyticAt_cpow_const hQ (Or.inr hs)
  · apply (analyticAt_const (v := ComplexFunctions.sqrt 0)).congr
    exact (eventually_zero_of_analytic_slit_or_zero hQ hroot hz).mono
      fun _ h => (congrArg ComplexFunctions.sqrt h).symm

local macro "complex_log_radical" "[" ts:Lean.Parser.Tactic.simpLemma,* "]"
    l:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp [$ts,*, CoverageReading.complex, HasValueOffCuts, evalWithPowers,
    FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads,
    Function.update, Expr.variesWith, Expr.varList, CalculusRule.varyingVariables,
    CalculusRule.residualIntegralHoles, Complex.cpow_natCast, intValue?_eq_some_iff,
    PrincipalDomain.complex, foldSource, foldWithWeight,
    rubi03_05Rule016LogOfSumOfXAndSqrtQuadraticReductionAsPrinted,
    rubi03_05Rule018XPowerTimesLogOfSumOfXAndSqrtQuadraticReductionAsPrinted,
    rubi03_05Rule016LogOfSumOfXAndSqrtQuadraticReduction,
    rubi03_05Rule018XPowerTimesLogOfSumOfXAndSqrtQuadraticReduction, -eventually_and] $[$l]?)

theorem written_radical_log_values (E : HeadInterpretation ℂ) (weighted : Bool)
    (env : String → ℂ) (z : ℂ)
    (h : (CoverageReading.complex E).defined (foldSource weighted)
      (Function.update env (foldSource weighted).x z) (foldSource weighted).body) :
    (logRadicalComplexQ env z ∈ Complex.slitPlane ∨ logRadicalComplexQ env z = 0) ∧
    logRadicalComplexU env z ≠ 0 ∧
    (weighted = true → (PowerExtension.complexWithHeads E).powDefined (env "g"*z) (env "m")) := by
  have h2 : ∃ n : ℤ, (2 : ℂ) = ↑n ∧ (n < 0 → z ≠ 0) := ⟨2, by norm_num, by norm_num⟩
  cases weighted <;> complex_log_radical [h2] at h ⊢
  · exact h
  · exact ⟨h.2.1, h.2.2, h.1⟩

/-- On the written complex source, a primitive exists locally exactly off the
moving logarithm cut, with a stationary logarithm allowed on the cut. -/
theorem log_radical_written_complex_local_primitive_iff (E : HeadInterpretation ℂ) (weighted : Bool)
    (env : String → ℂ) (t : ℂ) (h : (CoverageReading.complex E).SourceAt (foldSource weighted) env t) :
    let p := foldSource weighted
    (∃ F : ℂ → ℂ, ∀ᶠ z in 𝓝 t, HasDerivAt F
      (evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) (Function.update env p.x z) p.body) z) ↔
    logRadicalComplexU env t ∈ Complex.slitPlane ∨
      (∀ᶠ z in 𝓝 t, logRadicalComplexU env z = logRadicalComplexU env t) := by
  have hD := h.2.mono fun z hz => written_radical_log_values E weighted env z hz
  let U := logRadicalComplexU env
  let W := logRadicalComplexWeight weighted env
  have hQ : AnalyticAt ℂ (logRadicalComplexQ env) t := by fun_prop
  have hrs := analytic_sqrt_of_written_root hQ (hD.mono fun _ h => h.1)
  have hU : AnalyticAt ℂ U t := by
    unfold U logRadicalComplexU
    exact (analyticAt_const.add (analyticAt_const.mul analyticAt_id)).add (analyticAt_const.mul hrs)
  have hW : AnalyticAt ℂ W t ∧ W t ≠ 0 := by
    cases weighted
    · exact ⟨analyticAt_const, one_ne_zero⟩
    · have H := hD.mono fun _ h => h.2.2 rfl
      exact ⟨analyticAt_cpow_const_of_defined (by fun_prop) H.self_of_nhds,
        by simp [W, logRadicalComplexWeight, Complex.cpow_eq_zero_iff, PowerDerivativeLaws.complex.ne_zero _ _ H.self_of_nhds]⟩
  have H := weighted_log_local_primitive_iff hU hD.self_of_nhds.2.1 hW.1 hW.2
    (analyticAt_const (v := (0 : ℂ)))
  cases weighted <;> simpa [W, U, foldSource, evalWithPowers, FieldInterpretation.complex,
    FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, Function.update,
    Complex.cpow_natCast, rubi03_05Rule016LogOfSumOfXAndSqrtQuadraticReductionAsPrinted,
    rubi03_05Rule018XPowerTimesLogOfSumOfXAndSqrtQuadraticReductionAsPrinted,
    rubi03_05Rule016LogOfSumOfXAndSqrtQuadraticReduction,
    rubi03_05Rule018XPowerTimesLogOfSumOfXAndSqrtQuadraticReduction] using H

end OSR.Rubi
