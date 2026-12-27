module

public import OSR.Rubi.Chapter05.Section05_03_07.ProofsRules022To025OfPowersOfArctanOrArccotOfXOverSqrtQuadraticBinomial -- shake: keep (proof discovery)
public import OSR.Rubi.Chapter05.Section05_03_07.ProofsRules025To026ByExpansion -- shake: keep (proof discovery)
public import OSR.Rubi.Chapter05.Section05_03_07.ProofsRules026To050OfLinearPowerByReduction -- shake: keep (proof discovery)

@[expose] public section

/-! # The residual inverse tangent can be undefined on the constant root cut -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

private noncomputable def sample (sign : ℂ) (s : String) : ℂ :=
  if s = "s" then sign else if s = "v" then (5 / 4 : ℂ) * Complex.I
  else if s = "w" then -9 / 16 else 1

private theorem sample_root : FieldInterpretation.complex.root (-9 / 16) 2 = (3 / 4 : ℂ) * Complex.I := by
  let z : ℂ := (3 / 4 : ℂ) * Complex.I
  have hs : z ^ 2 = -9 / 16 := by
    dsimp [z]
    rw [mul_pow, Complex.I_sq]
    norm_num
  have ha : z.arg = Real.pi / 2 := by
    have hz : z = ((3 / 4 : ℝ) : ℂ) * Complex.I := by simp [z, Complex.ofReal_div]
    rw [hz]
    rw [Complex.arg_real_mul _ (by norm_num), Complex.arg_I]
  have h : (Complex.log z * (2 : ℂ)).im = Real.pi := by
    rw [Complex.mul_im, Complex.log_im, ha]
    norm_num
  change ComplexFunctions.sqrt (-9 / 16) = z
  unfold ComplexFunctions.sqrt
  rw [← hs, ← Complex.cpow_natCast, ← Complex.cpow_mul _ (by norm_cast; rw [h]; linarith [Real.pi_pos]) (by norm_cast; rw [h])]
  norm_num

private theorem not_residual : ¬FieldInterpretation.complex.arctanDefined ((5 / 4 : ℂ) * Complex.I) := by
  change ¬(1 + ((5 / 4 : ℂ) * Complex.I) ^ 2) ∈ Complex.slitPlane
  rw [mul_pow, Complex.I_sq]
  norm_num [Complex.mem_slitPlane_iff, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.div_re, Complex.div_im]

private theorem small_argument (s : ℂ) (hs : s = 1 ∨ s = -1) :
    FieldInterpretation.complex.arctanDefined (s * (1 / 2 : ℂ) * Complex.I) := by
  change (1 + (s * (1 / 2 : ℂ) * Complex.I) ^ 2) ∈ Complex.slitPlane
  rcases hs with rfl | rfl <;> rw [mul_pow, Complex.I_sq] <;>
    norm_num [Complex.mem_slitPlane_iff, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.div_re, Complex.div_im]

/-- The constant principal root is defined, but the residual inverse tangent is on its cut. -/
theorem rubi05_03_07Rule025FunctionTimesArctanOfLinearInFunctionAndSqrtFunctionExpansion_not_holds_complex :
    ¬ rubi05_03_07Rule025FunctionTimesArctanOfLinearInFunctionAndSqrtFunctionExpansion.HoldsForAllExponents .complex := by
  intro h
  have hc : ∀ c ∈ rubi05_03_07Rule025FunctionTimesArctanOfLinearInFunctionAndSqrtFunctionExpansion.conditions,
      ConditionHoldsWithPrincipalValues FieldInterpretation.complex PowerExtension.complex .complex (sample (-1)) c := by
    simp [rubi05_03_07Rule025FunctionTimesArctanOfLinearInFunctionAndSqrtFunctionExpansion]
    constructor <;> norm_num [sample, ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers, PowerExtension.complex,
      Expr.variesWith, Expr.varList, PrincipalDomain.complex, intValue?_eq_some_iff, mul_pow, Complex.I_sq]
  have hb : ∀ᶠ x in 𝓝 (0 : ℂ), HasValueOffCuts FieldInterpretation.complex PowerExtension.complex .complex
      rubi05_03_07Rule025FunctionTimesArctanOfLinearInFunctionAndSqrtFunctionExpansion.varyingVariables (Function.update (sample (-1)) "x" x) rubi05_03_07Rule025FunctionTimesArctanOfLinearInFunctionAndSqrtFunctionExpansion.body := by
    apply Eventually.of_forall
    intro x
    simp [rubi05_03_07Rule025FunctionTimesArctanOfLinearInFunctionAndSqrtFunctionExpansion, sample, HasValueOffCuts,
      CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
      PrincipalDomain.complex, intValue?_eq_some_iff, evalWithPowers, sample_root]
    convert small_argument 1 (.inl rfl) using 1; ring
  have hbad := ((h (sample (-1)) hc 0 hb).1 ("I2", .app2 .mul (.var "u") (.app1 .arctan (.var "v"))) (by
      simp [rubi05_03_07Rule025FunctionTimesArctanOfLinearInFunctionAndSqrtFunctionExpansion])).self_of_nhds
  apply not_residual
  simpa [rubi05_03_07Rule025FunctionTimesArctanOfLinearInFunctionAndSqrtFunctionExpansion, sample, HasValueOffCuts, evalWithPowers] using hbad

/-- The constant principal root is defined, but the residual inverse tangent is on its cut. -/
theorem rubi05_03_07Rule026FunctionTimesArccotOfLinearInFunctionAndSqrtFunctionExpansion_not_holds_complex :
    ¬ rubi05_03_07Rule026FunctionTimesArccotOfLinearInFunctionAndSqrtFunctionExpansion.HoldsForAllExponents .complex := by
  intro h
  have hc : ∀ c ∈ rubi05_03_07Rule026FunctionTimesArccotOfLinearInFunctionAndSqrtFunctionExpansion.conditions,
      ConditionHoldsWithPrincipalValues FieldInterpretation.complex PowerExtension.complex .complex (sample 1) c := by
    simp [rubi05_03_07Rule026FunctionTimesArccotOfLinearInFunctionAndSqrtFunctionExpansion]
    constructor <;> norm_num [sample, ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers, PowerExtension.complex,
      Expr.variesWith, Expr.varList, PrincipalDomain.complex, intValue?_eq_some_iff, mul_pow, Complex.I_sq]
  have hb : ∀ᶠ x in 𝓝 (0 : ℂ), HasValueOffCuts FieldInterpretation.complex PowerExtension.complex .complex
      rubi05_03_07Rule026FunctionTimesArccotOfLinearInFunctionAndSqrtFunctionExpansion.varyingVariables (Function.update (sample 1) "x" x) rubi05_03_07Rule026FunctionTimesArccotOfLinearInFunctionAndSqrtFunctionExpansion.body := by
    apply Eventually.of_forall
    intro x
    simp [rubi05_03_07Rule026FunctionTimesArccotOfLinearInFunctionAndSqrtFunctionExpansion, sample, HasValueOffCuts,
      CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
      PrincipalDomain.complex, intValue?_eq_some_iff, evalWithPowers, sample_root]
    rw [show (5 / 4 : ℂ) * Complex.I + 3 / 4 * Complex.I = 2 * Complex.I by ring]
    refine ⟨mul_ne_zero (by norm_num) Complex.I_ne_zero, ?_⟩
    change FieldInterpretation.complex.arctanDefined ((2 * Complex.I) ^ (-1 : ℂ))
    rw [Complex.cpow_neg_one, mul_inv, Complex.inv_I]
    convert small_argument (-1) (.inr rfl) using 1; ring
  have hbad := ((h (sample 1) hc 0 hb).1 ("I2", .app2 .mul (.var "u") (.app1 .arctan (.var "v"))) (by
      simp [rubi05_03_07Rule026FunctionTimesArccotOfLinearInFunctionAndSqrtFunctionExpansion])).self_of_nhds
  apply not_residual
  simpa [rubi05_03_07Rule026FunctionTimesArccotOfLinearInFunctionAndSqrtFunctionExpansion, sample, HasValueOffCuts, evalWithPowers] using hbad

end OSR.Rubi
