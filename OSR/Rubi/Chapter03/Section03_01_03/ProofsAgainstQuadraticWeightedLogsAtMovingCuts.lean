module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_01_03.StatedRules003To021
public import OSR.Toolkit.VariantCoverage
import Mathlib.Data.String.Basic
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.LogarithmCutValues

@[expose] public section
noncomputable section

/-! # Rubi section 3.1.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- At `x=-1`, use `d=q=b=c=n=1` and `a=e=0`. The written result
has a principal-log jump even after choosing smooth affine residual primitives. -/
theorem rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReduction_not_holds_complex :
    ¬ rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReduction.HoldsForAllExponents .complex := by
  intro h
  let r := rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReduction
  let env : String → ℂ := fun s => if s = "d" ∨ s = "q" ∨ s = "b" ∨ s = "c" ∨ s = "n" then 1 else 0
  let Φ (name : String) (v : ℂ) := v * (if name = "I1" then 1 else Complex.log (-1))
  have hc : ∀ c ∈ r.conditions, ConditionHoldsWithPrincipalValues FieldInterpretation.complex
      PowerExtension.complex .complex env c := by
    norm_num [r, rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReduction, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
      evalWithPowers, FieldInterpretation.complex, env]
  have hF : ∀ᶠ v in 𝓝 (-1 : ℂ), HasValueOffCuts FieldInterpretation.complex PowerExtension.complex
      .complex r.varyingVariables (Function.update env "x" v) r.body := by
    filter_upwards [eventually_ne_nhds (show (-1 : ℂ) ≠ 0 by norm_num)] with v hv
    have hi : ∃ k : ℤ, (1 : ℂ) = k := ⟨1, by norm_num⟩
    norm_num [r, rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReduction, HasValueOffCuts, evalWithPowers, FieldInterpretation.complex,
      PowerExtension.complex, PrincipalDomain.complex, Complex.slitPlane, CalculusRule.varyingVariables,
      CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList, env, Function.update, hv, hi]
  have H := ((h env hc (-1) hF).2 Φ (by
    simp only [r, rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReduction, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    constructor <;> (simp [Φ, env, evalWithPowers, PowerExtension.complex, Function.update]; first | exact hasDerivAt_id' _ | exact hasDerivAt_mul_const _))).2.continuousAt
  have hfun : (fun v => evalWithPowers FieldInterpretation.complex PowerExtension.complex (assignmentWithIntegralValues env
      (rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReduction.integrals.map (·.1)) Φ rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReduction.x v) rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReduction.result) = fun w => (fun w l => w * l * (2 + 1)⁻¹) w (Complex.log w) + (fun w => -((2 + 1)⁻¹ * Φ "I1" w) + 2 * (2 + 1)⁻¹ * Φ "I2" w) w := by
    funext w
    simp [Φ, env, rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReduction, evalWithPowers, PowerExtension.complex, Complex.cpow_one, Complex.cpow_zero, Complex.cpow_neg_one, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_zero, Toolkit.intValue_one, Toolkit.intValue_two, Toolkit.intValue_neg_one, Toolkit.intValue_complex_two_add_neg_one]
    ring
  rw [hfun] at H
  exact (Toolkit.not_continuousAt_comp_log_add_of_jump (fun w l => w * l * (2 + 1)⁻¹) (by fun_prop) (by
    intro h
    apply mul_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero) Complex.I_ne_zero
    linear_combination (-3 / 2 : ℂ) * h)
    (fun w => -((2 + 1)⁻¹ * Φ "I1" w) + 2 * (2 + 1)⁻¹ * Φ "I2" w) (by unfold Φ; fun_prop)) H

private def quadraticLogCutSample (s : String) : ℂ :=
  if s = "c" then -1 else if s = "a" ∨ s = "e" then 0 else 1

/-- The written source can itself jump while its powers stay off their cuts. -/
theorem rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReduction_no_local_antiderivative_complex :
    ∃ (E : HeadInterpretation ℂ) (env : String → ℂ) (t : ℂ), E.Admits HeadSemantics.complex [] ∧
      (CoverageReading.complex E).SourceAt rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReduction env t ∧
      ¬∃ F : ℂ → ℂ, ∀ᶠ v in 𝓝 t, HasDerivAt F
        (evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
          (Function.update env "x" v) rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReduction.body) v := by
  let E := FieldInterpretation.complex.ext
  let r := rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReduction
  refine ⟨E, quadraticLogCutSample, 1, by simp [HeadInterpretation.Admits], ⟨?_, ?_⟩, ?_⟩
  · norm_num [r, rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReduction, CoverageReading.complex,
      ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers, FieldInterpretation.complex,
      FieldInterpretation.withHeadInterpretation, quadraticLogCutSample]
  · filter_upwards [Complex.isOpen_slitPlane.mem_nhds
      (show (1 : ℂ) ∈ Complex.slitPlane from Or.inl (by norm_num))] with v hv
    norm_num [r, rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReduction, CoverageReading.complex, HasValueOffCuts, evalWithPowers,
      FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads,
      PrincipalDomain.complex, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles,
      Expr.variesWith, Expr.varList, Expr.closed, Function.update, quadraticLogCutSample,
      Complex.cpow_one, Complex.slitPlane_ne_zero hv, hv, Complex.mem_slitPlane_iff]
    exact Or.inl (Complex.mem_slitPlane_iff.mp hv)
  · refine Toolkit.no_antiderivative_across_negative_log (W := fun _ => 1) (a := 0)
      continuousAt_const one_ne_zero (.of_forall fun z => ?_)
    norm_num [r, rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReduction, evalWithPowers, FieldInterpretation.complex,
      FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, Function.update,
      quadraticLogCutSample, Complex.cpow_one]

end OSR.Rubi
