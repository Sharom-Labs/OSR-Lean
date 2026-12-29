module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_05.StatedRules001To040
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section

/-!
# Proportional binomials in quadratic and quartic reductions

All binomial coefficients are one. The source is regular near one, including the principal
square roots where present, but the inverse of the printed determinant is undefined.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.FractionalPower.RealCounterexample Filter Topology

private theorem binomial_sample_real (n : ℕ) : ∀ᶠ v : ℝ in 𝓝 1, 0 < 1 + v ^ n := by
  have h : ContinuousAt (fun v : ℝ => 1 + v ^ n) 1 := by fun_prop
  exact h.eventually (lt_mem_nhds (by norm_num))

private theorem binomial_sample_complex (n : ℕ) :
    ∀ᶠ v : ℂ in 𝓝 1, 1 + v ^ n ∈ Complex.slitPlane := by
  have h : ContinuousAt (fun v : ℂ => 1 + v ^ n) 1 := by fun_prop
  exact h.eventually (Complex.isOpen_slitPlane.mem_nhds (by simp [Complex.mem_slitPlane_iff]))

private theorem half_power_ne_zero (z : ℂ) (hz : z ≠ 0) : z ^ (1 / 2 : ℂ) ≠ 0 := by
  intro h
  have hs : (z ^ (1 / 2 : ℂ)) ^ (2 : ℕ) = z := by
    simp [one_div]
  rw [h, zero_pow (by decide)] at hs
  exact hz hs.symm

local macro "complex_defined" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| norm_num [$ts,*, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
    Function.update, evalWithPowers, FieldInterpretation.complex, ComplexFunctions.sqrt,
    intValue?_eq_some_iff, Expr.variesWith, Expr.varList, CalculusRule.varyingVariables,
    CalculusRule.residualIntegralHoles, PrincipalDomain.complex, PowerExtension.complex,
    assignmentWithIntegralValues])

/-- The source near one does not remove the printed determinant divisor. -/
theorem rubi01_01_02_05Rule002QuadraticBinomialOverTwoQuadraticBinomialsExpansion_not_holds_real :
    ¬ rubi01_01_02_05Rule002QuadraticBinomialOverTwoQuadraticBinomialsExpansion.HoldsForAllExponents .real := by
  let r := rubi01_01_02_05Rule002QuadraticBinomialOverTwoQuadraticBinomialsExpansion
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ (fun _ => 1) (1 : ℝ) ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_02_05Rule002QuadraticBinomialOverTwoQuadraticBinomialsExpansion] at hi
    rcases hi with rfl | rfl <;> rfl
  · real_defined [r, rubi01_01_02_05Rule002QuadraticBinomialOverTwoQuadraticBinomialsExpansion, FieldInterpretation.real]
  · filter_upwards [binomial_sample_real 2] with v hv
    real_defined [r, rubi01_01_02_05Rule002QuadraticBinomialOverTwoQuadraticBinomialsExpansion, hv, hv.ne', (mul_pos hv hv).ne']
  · intro Φ
    real_defined [r, rubi01_01_02_05Rule002QuadraticBinomialOverTwoQuadraticBinomialsExpansion, FieldInterpretation.real, PowerExtension.real]

/-- The source near one does not remove the printed determinant divisor. -/
theorem rubi01_01_02_05Rule002QuadraticBinomialOverTwoQuadraticBinomialsExpansion_not_holds_complex :
    ¬ rubi01_01_02_05Rule002QuadraticBinomialOverTwoQuadraticBinomialsExpansion.HoldsForAllExponents .complex := by
  let r := rubi01_01_02_05Rule002QuadraticBinomialOverTwoQuadraticBinomialsExpansion
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ (fun _ => 1) (1 : ℂ) ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_02_05Rule002QuadraticBinomialOverTwoQuadraticBinomialsExpansion] at hi
    rcases hi with rfl | rfl <;> rfl
  · complex_defined [r, rubi01_01_02_05Rule002QuadraticBinomialOverTwoQuadraticBinomialsExpansion]
  · filter_upwards [binomial_sample_complex 2] with v hv
    have hn := Complex.slitPlane_ne_zero hv
    complex_defined [r, rubi01_01_02_05Rule002QuadraticBinomialOverTwoQuadraticBinomialsExpansion, hv, hn, mul_ne_zero hn hn]
  · intro Φ
    complex_defined [r, rubi01_01_02_05Rule002QuadraticBinomialOverTwoQuadraticBinomialsExpansion]

/-- The source near one does not remove the printed determinant divisor. -/
theorem rubi01_01_02_05Rule005ThreeQuadraticBinomialPowersExpansion_not_holds_complex :
    ¬ rubi01_01_02_05Rule005ThreeQuadraticBinomialPowersExpansion.HoldsForAllExponents .complex := by
  let r := rubi01_01_02_05Rule005ThreeQuadraticBinomialPowersExpansion
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ (fun _ => 1) (1 : ℂ) ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_02_05Rule005ThreeQuadraticBinomialPowersExpansion] at hi
    rcases hi with rfl | rfl <;> rfl
  · complex_defined [r, rubi01_01_02_05Rule005ThreeQuadraticBinomialPowersExpansion]
  · filter_upwards [binomial_sample_complex 2] with v hv
    have hn := Complex.slitPlane_ne_zero hv
    have hs := half_power_ne_zero _ hn
    complex_defined [r, rubi01_01_02_05Rule005ThreeQuadraticBinomialPowersExpansion, hv, hn, mul_ne_zero hn hn, hs, mul_ne_zero (mul_ne_zero hn hn) hs, mul_ne_zero hs (mul_ne_zero hn hn)]
  · intro Φ
    complex_defined [r, rubi01_01_02_05Rule005ThreeQuadraticBinomialPowersExpansion]

/-- The source near one does not remove the printed determinant divisor. -/
theorem rubi01_01_02_05Rule007TwoQuadraticBinomialPowersTimesQuadraticBinomialReduction_not_holds_real :
    ¬ rubi01_01_02_05Rule007TwoQuadraticBinomialPowersTimesQuadraticBinomialReduction.HoldsForAllExponents .real := by
  let r := rubi01_01_02_05Rule007TwoQuadraticBinomialPowersTimesQuadraticBinomialReduction
  let env : String → ℝ := fun s => if s = "p" then -2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env (1 : ℝ) ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_02_05Rule007TwoQuadraticBinomialPowersTimesQuadraticBinomialReduction] at hi
    subst i; rfl
  · real_defined [r, env, rubi01_01_02_05Rule007TwoQuadraticBinomialPowersTimesQuadraticBinomialReduction, FieldInterpretation.real]
  · filter_upwards [binomial_sample_real 2] with v hv
    real_defined [r, env, rubi01_01_02_05Rule007TwoQuadraticBinomialPowersTimesQuadraticBinomialReduction, hv, hv.ne', (mul_pos hv hv).ne']
  · intro Φ
    real_defined [r, env, rubi01_01_02_05Rule007TwoQuadraticBinomialPowersTimesQuadraticBinomialReduction, FieldInterpretation.real, PowerExtension.real]

/-- The source near one does not remove the printed determinant divisor. -/
theorem rubi01_01_02_05Rule007TwoQuadraticBinomialPowersTimesQuadraticBinomialReduction_not_holds_complex :
    ¬ rubi01_01_02_05Rule007TwoQuadraticBinomialPowersTimesQuadraticBinomialReduction.HoldsForAllExponents .complex := by
  let r := rubi01_01_02_05Rule007TwoQuadraticBinomialPowersTimesQuadraticBinomialReduction
  let env : String → ℂ := fun s => if s = "p" then -2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env (1 : ℂ) ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_02_05Rule007TwoQuadraticBinomialPowersTimesQuadraticBinomialReduction] at hi
    subst i; rfl
  · complex_defined [r, env, rubi01_01_02_05Rule007TwoQuadraticBinomialPowersTimesQuadraticBinomialReduction]
  · filter_upwards [binomial_sample_complex 2] with v hv
    have hn := Complex.slitPlane_ne_zero hv
    complex_defined [r, env, rubi01_01_02_05Rule007TwoQuadraticBinomialPowersTimesQuadraticBinomialReduction, hv, hn, mul_ne_zero hn hn]
  · intro Φ
    complex_defined [r, env, rubi01_01_02_05Rule007TwoQuadraticBinomialPowersTimesQuadraticBinomialReduction]

/-- The source near one does not remove the printed determinant divisor. -/
theorem rubi01_01_02_05Rule009ThreeQuarticBinomialPowersExpansion_not_holds_complex :
    ¬ rubi01_01_02_05Rule009ThreeQuarticBinomialPowersExpansion.HoldsForAllExponents .complex := by
  let r := rubi01_01_02_05Rule009ThreeQuarticBinomialPowersExpansion
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ (fun _ => 1) (1 : ℂ) ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_02_05Rule009ThreeQuarticBinomialPowersExpansion] at hi
    rcases hi with rfl | rfl <;> rfl
  · complex_defined [r, rubi01_01_02_05Rule009ThreeQuarticBinomialPowersExpansion]
  · filter_upwards [binomial_sample_complex 4] with v hv
    have hn := Complex.slitPlane_ne_zero hv
    complex_defined [r, rubi01_01_02_05Rule009ThreeQuarticBinomialPowersExpansion, hv, hn, mul_ne_zero hn hn]
  · intro Φ
    complex_defined [r, rubi01_01_02_05Rule009ThreeQuarticBinomialPowersExpansion]

/-- The source near one does not remove the printed determinant divisor. -/
theorem rubi01_01_02_05Rule012OneOverProductOfTwoQuadraticBinomialsAndSqrtQuadraticBinomialExpansion_not_holds_real :
    ¬ rubi01_01_02_05Rule012OneOverProductOfTwoQuadraticBinomialsAndSqrtQuadraticBinomialExpansion.HoldsForAllExponents .real := by
  let r := rubi01_01_02_05Rule012OneOverProductOfTwoQuadraticBinomialsAndSqrtQuadraticBinomialExpansion
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ (fun _ => 1) (1 : ℝ) ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_02_05Rule012OneOverProductOfTwoQuadraticBinomialsAndSqrtQuadraticBinomialExpansion] at hi
    rcases hi with rfl | rfl <;> rfl
  · real_defined [r, rubi01_01_02_05Rule012OneOverProductOfTwoQuadraticBinomialsAndSqrtQuadraticBinomialExpansion, FieldInterpretation.real]
  · filter_upwards [binomial_sample_real 2] with v hv
    have hs := Real.sqrt_pos.2 hv
    real_defined [r, rubi01_01_02_05Rule012OneOverProductOfTwoQuadraticBinomialsAndSqrtQuadraticBinomialExpansion, hv, hv.ne', (mul_pos hv hv).ne', hs, hs.ne', (mul_pos (mul_pos hv hv) hs).ne']
  · intro Φ
    real_defined [r, rubi01_01_02_05Rule012OneOverProductOfTwoQuadraticBinomialsAndSqrtQuadraticBinomialExpansion, FieldInterpretation.real, PowerExtension.real]

/-- The source near one does not remove the printed determinant divisor. -/
theorem rubi01_01_02_05Rule012OneOverProductOfTwoQuadraticBinomialsAndSqrtQuadraticBinomialExpansion_not_holds_complex :
    ¬ rubi01_01_02_05Rule012OneOverProductOfTwoQuadraticBinomialsAndSqrtQuadraticBinomialExpansion.HoldsForAllExponents .complex := by
  let r := rubi01_01_02_05Rule012OneOverProductOfTwoQuadraticBinomialsAndSqrtQuadraticBinomialExpansion
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ (fun _ => 1) (1 : ℂ) ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_02_05Rule012OneOverProductOfTwoQuadraticBinomialsAndSqrtQuadraticBinomialExpansion] at hi
    rcases hi with rfl | rfl <;> rfl
  · complex_defined [r, rubi01_01_02_05Rule012OneOverProductOfTwoQuadraticBinomialsAndSqrtQuadraticBinomialExpansion]
  · filter_upwards [binomial_sample_complex 2] with v hv
    have hn := Complex.slitPlane_ne_zero hv
    have hs := half_power_ne_zero _ hn
    complex_defined [r, rubi01_01_02_05Rule012OneOverProductOfTwoQuadraticBinomialsAndSqrtQuadraticBinomialExpansion, hv, hn, mul_ne_zero hn hn, hs, mul_ne_zero (mul_ne_zero hn hn) hs, mul_ne_zero hs (mul_ne_zero hn hn)]
  · intro Φ
    complex_defined [r, rubi01_01_02_05Rule012OneOverProductOfTwoQuadraticBinomialsAndSqrtQuadraticBinomialExpansion]

/-- The source near one does not remove the printed determinant divisor. -/
theorem rubi01_01_02_05Rule012OneOverProductOfTwoQuadraticBinomialsAndSqrtQuadraticBinomialExpansionCopyFrom01_01_03_05_not_holds_real :
    ¬ rubi01_01_02_05Rule012OneOverProductOfTwoQuadraticBinomialsAndSqrtQuadraticBinomialExpansionCopyFrom01_01_03_05.HoldsForAllExponents .real := by
  let r := rubi01_01_02_05Rule012OneOverProductOfTwoQuadraticBinomialsAndSqrtQuadraticBinomialExpansionCopyFrom01_01_03_05
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ (fun _ => 1) (1 : ℝ) ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_02_05Rule012OneOverProductOfTwoQuadraticBinomialsAndSqrtQuadraticBinomialExpansionCopyFrom01_01_03_05] at hi
    rcases hi with rfl | rfl <;> rfl
  · real_defined [r, rubi01_01_02_05Rule012OneOverProductOfTwoQuadraticBinomialsAndSqrtQuadraticBinomialExpansionCopyFrom01_01_03_05, FieldInterpretation.real]
  · filter_upwards [binomial_sample_real 2] with v hv
    have hs := Real.sqrt_pos.2 hv
    real_defined [r, rubi01_01_02_05Rule012OneOverProductOfTwoQuadraticBinomialsAndSqrtQuadraticBinomialExpansionCopyFrom01_01_03_05, hv, hv.ne', (mul_pos hv hv).ne', hs, hs.ne', (mul_pos (mul_pos hv hv) hs).ne']
  · intro Φ
    real_defined [r, rubi01_01_02_05Rule012OneOverProductOfTwoQuadraticBinomialsAndSqrtQuadraticBinomialExpansionCopyFrom01_01_03_05, FieldInterpretation.real, PowerExtension.real]

/-- The source near one does not remove the printed determinant divisor. -/
theorem rubi01_01_02_05Rule012OneOverProductOfTwoQuadraticBinomialsAndSqrtQuadraticBinomialExpansionCopyFrom01_01_03_05_not_holds_complex :
    ¬ rubi01_01_02_05Rule012OneOverProductOfTwoQuadraticBinomialsAndSqrtQuadraticBinomialExpansionCopyFrom01_01_03_05.HoldsForAllExponents .complex := by
  let r := rubi01_01_02_05Rule012OneOverProductOfTwoQuadraticBinomialsAndSqrtQuadraticBinomialExpansionCopyFrom01_01_03_05
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ (fun _ => 1) (1 : ℂ) ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_02_05Rule012OneOverProductOfTwoQuadraticBinomialsAndSqrtQuadraticBinomialExpansionCopyFrom01_01_03_05] at hi
    rcases hi with rfl | rfl <;> rfl
  · complex_defined [r, rubi01_01_02_05Rule012OneOverProductOfTwoQuadraticBinomialsAndSqrtQuadraticBinomialExpansionCopyFrom01_01_03_05]
  · filter_upwards [binomial_sample_complex 2] with v hv
    have hn := Complex.slitPlane_ne_zero hv
    have hs := half_power_ne_zero _ hn
    complex_defined [r, rubi01_01_02_05Rule012OneOverProductOfTwoQuadraticBinomialsAndSqrtQuadraticBinomialExpansionCopyFrom01_01_03_05, hv, hn, mul_ne_zero hn hn, hs, mul_ne_zero (mul_ne_zero hn hn) hs, mul_ne_zero hs (mul_ne_zero hn hn)]
  · intro Φ
    complex_defined [r, rubi01_01_02_05Rule012OneOverProductOfTwoQuadraticBinomialsAndSqrtQuadraticBinomialExpansionCopyFrom01_01_03_05]

/-- The source near one does not remove the printed determinant divisor. -/
theorem rubi01_01_02_05Rule022ThreeQuadraticBinomialPowersExpansion_not_holds_complex :
    ¬ rubi01_01_02_05Rule022ThreeQuadraticBinomialPowersExpansion.HoldsForAllExponents .complex := by
  let r := rubi01_01_02_05Rule022ThreeQuadraticBinomialPowersExpansion
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ (fun _ => 1) (1 : ℂ) ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_02_05Rule022ThreeQuadraticBinomialPowersExpansion] at hi
    rcases hi with rfl | rfl <;> rfl
  · complex_defined [r, rubi01_01_02_05Rule022ThreeQuadraticBinomialPowersExpansion]
  · filter_upwards [binomial_sample_complex 2] with v hv
    have hn := Complex.slitPlane_ne_zero hv
    have hs := half_power_ne_zero _ hn
    complex_defined [r, rubi01_01_02_05Rule022ThreeQuadraticBinomialPowersExpansion, hv, hn, mul_ne_zero hn hn, hs, mul_ne_zero (mul_ne_zero hn hn) hs, mul_ne_zero hs (mul_ne_zero hn hn)]
  · intro Φ
    complex_defined [r, rubi01_01_02_05Rule022ThreeQuadraticBinomialPowersExpansion]

/-- The source near one does not remove the printed determinant divisor. -/
theorem rubi01_01_02_05Rule023ThreeQuadraticBinomialPowersExpansion_not_holds_complex :
    ¬ rubi01_01_02_05Rule023ThreeQuadraticBinomialPowersExpansion.HoldsForAllExponents .complex := by
  let r := rubi01_01_02_05Rule023ThreeQuadraticBinomialPowersExpansion
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ (fun _ => 1) (1 : ℂ) ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_02_05Rule023ThreeQuadraticBinomialPowersExpansion] at hi
    rcases hi with rfl | rfl <;> rfl
  · complex_defined [r, rubi01_01_02_05Rule023ThreeQuadraticBinomialPowersExpansion]
  · filter_upwards [binomial_sample_complex 2] with v hv
    have hn := Complex.slitPlane_ne_zero hv
    complex_defined [r, rubi01_01_02_05Rule023ThreeQuadraticBinomialPowersExpansion, hv, hn, mul_ne_zero hn hn]
  · intro Φ
    complex_defined [r, rubi01_01_02_05Rule023ThreeQuadraticBinomialPowersExpansion]

/-- The source near one does not remove the printed determinant divisor. -/
theorem rubi01_01_02_05Rule028TwoQuadraticBinomialPowersOverQuadraticBinomialExpansion_not_holds_real :
    ¬ rubi01_01_02_05Rule028TwoQuadraticBinomialPowersOverQuadraticBinomialExpansion.HoldsForAllExponents .real := by
  let r := rubi01_01_02_05Rule028TwoQuadraticBinomialPowersOverQuadraticBinomialExpansion
  let env : String → ℝ := fun s => if s = "q" then -2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env (1 : ℝ) ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_02_05Rule028TwoQuadraticBinomialPowersOverQuadraticBinomialExpansion] at hi
    rcases hi with rfl | rfl <;> rfl
  · real_defined [r, env, rubi01_01_02_05Rule028TwoQuadraticBinomialPowersOverQuadraticBinomialExpansion, FieldInterpretation.real]
  · filter_upwards [binomial_sample_real 2] with v hv
    real_defined [r, env, rubi01_01_02_05Rule028TwoQuadraticBinomialPowersOverQuadraticBinomialExpansion, hv, hv.ne', (mul_pos hv hv).ne']
  · intro Φ
    real_defined [r, env, rubi01_01_02_05Rule028TwoQuadraticBinomialPowersOverQuadraticBinomialExpansion, FieldInterpretation.real, PowerExtension.real]

/-- The source near one does not remove the printed determinant divisor. -/
theorem rubi01_01_02_05Rule028TwoQuadraticBinomialPowersOverQuadraticBinomialExpansion_not_holds_complex :
    ¬ rubi01_01_02_05Rule028TwoQuadraticBinomialPowersOverQuadraticBinomialExpansion.HoldsForAllExponents .complex := by
  let r := rubi01_01_02_05Rule028TwoQuadraticBinomialPowersOverQuadraticBinomialExpansion
  let env : String → ℂ := fun s => if s = "q" then -2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env (1 : ℂ) ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_02_05Rule028TwoQuadraticBinomialPowersOverQuadraticBinomialExpansion] at hi
    rcases hi with rfl | rfl <;> rfl
  · complex_defined [r, env, rubi01_01_02_05Rule028TwoQuadraticBinomialPowersOverQuadraticBinomialExpansion]
  · filter_upwards [binomial_sample_complex 2] with v hv
    have hn := Complex.slitPlane_ne_zero hv
    complex_defined [r, env, rubi01_01_02_05Rule028TwoQuadraticBinomialPowersOverQuadraticBinomialExpansion, hv, hn, mul_ne_zero hn hn]
  · intro Φ
    complex_defined [r, env, rubi01_01_02_05Rule028TwoQuadraticBinomialPowersOverQuadraticBinomialExpansion]

/-- The source near one does not remove the printed determinant divisor. -/
theorem rubi01_01_02_05Rule032ThreeQuadraticBinomialPowersExpansion_not_holds_real :
    ¬ rubi01_01_02_05Rule032ThreeQuadraticBinomialPowersExpansion.HoldsForAllExponents .real := by
  let r := rubi01_01_02_05Rule032ThreeQuadraticBinomialPowersExpansion
  let env : String → ℝ := fun s => if s = "p" ∨ s = "q" then -2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env (1 : ℝ) ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_02_05Rule032ThreeQuadraticBinomialPowersExpansion] at hi
    rcases hi with rfl | rfl <;> rfl
  · real_defined [r, env, rubi01_01_02_05Rule032ThreeQuadraticBinomialPowersExpansion, FieldInterpretation.real]
  · filter_upwards [binomial_sample_real 2] with v hv
    real_defined [r, env, rubi01_01_02_05Rule032ThreeQuadraticBinomialPowersExpansion, hv, hv.ne', (mul_pos hv hv).ne']
  · intro Φ
    real_defined [r, env, rubi01_01_02_05Rule032ThreeQuadraticBinomialPowersExpansion, FieldInterpretation.real, PowerExtension.real]

/-- The source near one does not remove the printed determinant divisor. -/
theorem rubi01_01_02_05Rule032ThreeQuadraticBinomialPowersExpansion_not_holds_complex :
    ¬ rubi01_01_02_05Rule032ThreeQuadraticBinomialPowersExpansion.HoldsForAllExponents .complex := by
  let r := rubi01_01_02_05Rule032ThreeQuadraticBinomialPowersExpansion
  let env : String → ℂ := fun s => if s = "p" ∨ s = "q" then -2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env (1 : ℂ) ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_02_05Rule032ThreeQuadraticBinomialPowersExpansion] at hi
    rcases hi with rfl | rfl <;> rfl
  · complex_defined [r, env, rubi01_01_02_05Rule032ThreeQuadraticBinomialPowersExpansion]
  · filter_upwards [binomial_sample_complex 2] with v hv
    have hn := Complex.slitPlane_ne_zero hv
    complex_defined [r, env, rubi01_01_02_05Rule032ThreeQuadraticBinomialPowersExpansion, hv, hn, mul_ne_zero hn hn]
  · intro Φ
    complex_defined [r, env, rubi01_01_02_05Rule032ThreeQuadraticBinomialPowersExpansion]

end OSR.Rubi
