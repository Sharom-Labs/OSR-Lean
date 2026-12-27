module

public import OSR.Rubi.Chapter05.Section05_03_07.ProofsRules022To025OfPowersOfArctanOrArccotOfXOverSqrtQuadraticBinomial -- shake: keep (proof discovery)
public import OSR.Rubi.Chapter05.Section05_03_07.ProofsRules025To026ByExpansion -- shake: keep (proof discovery)
public import OSR.Rubi.Chapter05.Section05_03_07.ProofsRules026To050OfLinearPowerByReduction -- shake: keep (proof discovery)

@[expose] public section

/-!
# The expansions of the inverse tangent fail on the lower branch cut

At `v = -5i/4` the constant `w = v² + 1 = -9/16` has the principal root `3i/4`, and `arctan v` is on the lower branch cut.
Mathlib's value there has the real part `π/2`, so the two sides differ by `π/2`.  With the other usual convention (DLMF 4.23),
where the real part is `-π/2`, the two sides agree at this point.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

private noncomputable def sample (sign : ℂ) (s : String) : ℂ :=
  if s = "s" then sign else if s = "v" then -((5 / 4 : ℂ) * Complex.I)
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

private theorem re_arctan_of_ratio {z : ℂ} {r : ℝ} (h : (1 + z * Complex.I) / (1 - z * Complex.I) = r) :
    (Complex.arctan z).re = (r : ℂ).arg / 2 := by
  rw [Complex.arctan, h, ← Complex.log_im]
  simp [Complex.mul_re, Complex.div_re, Complex.div_im, Complex.normSq]
  ring

private theorem re_arctan_lower_cut : (Complex.arctan (-((5 / 4 : ℂ) * Complex.I))).re = Real.pi / 2 := by
  rw [re_arctan_of_ratio (r := -9), Complex.arg_ofReal_of_neg (by norm_num)]
  rw [show (1 : ℂ) + -(5 / 4 * Complex.I) * Complex.I = 9 / 4 by linear_combination (-5 / 4) * Complex.I_mul_I,
    show (1 : ℂ) - -(5 / 4 * Complex.I) * Complex.I = -1 / 4 by linear_combination (5 / 4) * Complex.I_mul_I]
  norm_num

private theorem re_arctan_neg_half : (Complex.arctan (-((1 / 2 : ℂ) * Complex.I))).re = 0 := by
  rw [re_arctan_of_ratio (r := 3), Complex.arg_ofReal_of_nonneg (by norm_num), zero_div]
  rw [show (1 : ℂ) + -(1 / 2 * Complex.I) * Complex.I = 3 / 2 by linear_combination (-1 / 2) * Complex.I_mul_I,
    show (1 : ℂ) - -(1 / 2 * Complex.I) * Complex.I = 1 / 2 by linear_combination (1 / 2) * Complex.I_mul_I]
  norm_num

private theorem re_arctan_half : (Complex.arctan ((1 / 2 : ℂ) * Complex.I)).re = 0 := by
  rw [re_arctan_of_ratio (r := 1 / 3), Complex.arg_ofReal_of_nonneg (by norm_num), zero_div]
  rw [show (1 : ℂ) + 1 / 2 * Complex.I * Complex.I = 1 / 2 by linear_combination (1 / 2) * Complex.I_mul_I,
    show (1 : ℂ) - 1 / 2 * Complex.I * Complex.I = 3 / 2 by linear_combination (-1 / 2) * Complex.I_mul_I]
  norm_num

/-- The antiderivatives of the two remaining integrals: `x`, and `arctan(v) x`. -/
private noncomputable def remaining (n : String) (x : ℂ) : ℂ :=
  if n = "I1" then x else Complex.arctan (-((5 / 4 : ℂ) * Complex.I)) * x

private theorem remaining_first : remaining "I1" = id := rfl

private theorem remaining_second : remaining "I2" = fun x => Complex.arctan (-((5 / 4 : ℂ) * Complex.I)) * x := rfl

/-- Over ℂ at `u = 1`, `s = 1`, `v = -5i/4`, and `w = -9/16`: `arctan(v + s √w) = arctan(-i/2)` has the real part 0, and
`π s/4 + arctan(v)/2` has the real part `π/2`, because `arctan v` is on the lower branch cut and has the real part `π/2` there. -/
theorem rubi05_03_07Rule025FunctionTimesArctanOfLinearInFunctionAndSqrtFunctionExpansion_not_holds_complex :
    ¬ rubi05_03_07Rule025FunctionTimesArctanOfLinearInFunctionAndSqrtFunctionExpansion.HoldsForAllExponents .complex := by
  intro h
  have hc : ∀ c ∈ rubi05_03_07Rule025FunctionTimesArctanOfLinearInFunctionAndSqrtFunctionExpansion.conditions,
      ConditionHoldsWithPrincipalValues FieldInterpretation.complex PowerExtension.complex .complex (sample 1) c := by
    simp [rubi05_03_07Rule025FunctionTimesArctanOfLinearInFunctionAndSqrtFunctionExpansion]
    constructor <;> norm_num [sample, ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers, PowerExtension.complex,
      Expr.variesWith, Expr.varList, PrincipalDomain.complex, intValue?_eq_some_iff, mul_pow, Complex.I_sq]
  have hv : -((5 / 4 : ℂ) * Complex.I) + 3 / 4 * Complex.I = -((1 / 2 : ℂ) * Complex.I) := by ring
  have hb : ∀ᶠ x in 𝓝 (0 : ℂ), HasValueOffCuts FieldInterpretation.complex PowerExtension.complex .complex
      rubi05_03_07Rule025FunctionTimesArctanOfLinearInFunctionAndSqrtFunctionExpansion.varyingVariables (Function.update (sample 1) "x" x)
      rubi05_03_07Rule025FunctionTimesArctanOfLinearInFunctionAndSqrtFunctionExpansion.body := by
    refine Eventually.of_forall fun x => ?_
    simp [rubi05_03_07Rule025FunctionTimesArctanOfLinearInFunctionAndSqrtFunctionExpansion, sample, HasValueOffCuts,
      CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
      PrincipalDomain.complex, intValue?_eq_some_iff, evalWithPowers, sample_root, hv, mul_pow]
    norm_num
  have hd := ((h (sample 1) hc 0 hb).2 remaining (by
    simp only [rubi05_03_07Rule025FunctionTimesArctanOfLinearInFunctionAndSqrtFunctionExpansion, List.forall_mem_cons, List.not_mem_nil,
      false_implies, implies_true, and_true]
    constructor
    · simpa [remaining_first, sample, evalWithPowers] using hasDerivAt_id (0 : ℂ)
    · simpa [remaining_second, sample, evalWithPowers, FieldInterpretation.complex] using
        (hasDerivAt_id (0 : ℂ)).const_mul (Complex.arctan (-((5 / 4 : ℂ) * Complex.I))))).2
  have h2 : HasDerivAt (fun x : ℂ => (Real.pi / 4 + Complex.arctan (-((5 / 4 : ℂ) * Complex.I)) / 2) * x)
      (Complex.arctan (-((1 / 2 : ℂ) * Complex.I))) 0 := by
    convert hd using 1
    · funext x
      simp [rubi05_03_07Rule025FunctionTimesArctanOfLinearInFunctionAndSqrtFunctionExpansion, assignmentWithIntegralValues, remaining, sample,
        evalWithPowers, FieldInterpretation.complex, PowerExtension.complex, Complex.cpow_neg_one]
      ring
    · simp [rubi05_03_07Rule025FunctionTimesArctanOfLinearInFunctionAndSqrtFunctionExpansion, sample, evalWithPowers, sample_root, hv]
      rfl
  have e := h2.unique (by simpa using (hasDerivAt_id (0 : ℂ)).const_mul (Real.pi / 4 + Complex.arctan (-((5 / 4 : ℂ) * Complex.I)) / 2 : ℂ))
  have e := congrArg Complex.re e
  rw [re_arctan_neg_half, Complex.add_re, Complex.div_ofNat_re, Complex.div_ofNat_re, re_arctan_lower_cut, Complex.ofReal_re] at e
  linarith [Real.pi_pos]

/-- Over ℂ at `u = 1`, `s = -1`, `v = -5i/4`, and `w = -9/16`: `arccot(v + s √w) = arctan(i/2)` has the real part 0, and
`π s/4 - arctan(v)/2` has the real part `-π/2`, because `arctan v` is on the lower branch cut and has the real part `π/2` there. -/
theorem rubi05_03_07Rule026FunctionTimesArccotOfLinearInFunctionAndSqrtFunctionExpansion_not_holds_complex :
    ¬ rubi05_03_07Rule026FunctionTimesArccotOfLinearInFunctionAndSqrtFunctionExpansion.HoldsForAllExponents .complex := by
  intro h
  have hc : ∀ c ∈ rubi05_03_07Rule026FunctionTimesArccotOfLinearInFunctionAndSqrtFunctionExpansion.conditions,
      ConditionHoldsWithPrincipalValues FieldInterpretation.complex PowerExtension.complex .complex (sample (-1)) c := by
    simp [rubi05_03_07Rule026FunctionTimesArccotOfLinearInFunctionAndSqrtFunctionExpansion]
    constructor <;> norm_num [sample, ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers, PowerExtension.complex,
      Expr.variesWith, Expr.varList, PrincipalDomain.complex, intValue?_eq_some_iff, mul_pow, Complex.I_sq]
  have hv : -((5 / 4 : ℂ) * Complex.I) + -(3 / 4 * Complex.I) = -(2 * Complex.I) := by ring
  have hi : (-(2 * Complex.I))⁻¹ = (1 / 2 : ℂ) * Complex.I := by
    rw [inv_eq_iff_eq_inv, mul_inv, Complex.inv_I]; ring
  have hb : ∀ᶠ x in 𝓝 (0 : ℂ), HasValueOffCuts FieldInterpretation.complex PowerExtension.complex .complex
      rubi05_03_07Rule026FunctionTimesArccotOfLinearInFunctionAndSqrtFunctionExpansion.varyingVariables (Function.update (sample (-1)) "x" x)
      rubi05_03_07Rule026FunctionTimesArccotOfLinearInFunctionAndSqrtFunctionExpansion.body := by
    refine Eventually.of_forall fun x => ?_
    simp [rubi05_03_07Rule026FunctionTimesArccotOfLinearInFunctionAndSqrtFunctionExpansion, sample, HasValueOffCuts,
      CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
      PrincipalDomain.complex, intValue?_eq_some_iff, evalWithPowers, sample_root, hv, PowerExtension.complex, Complex.cpow_neg_one, mul_pow]
    norm_num
  have hd := ((h (sample (-1)) hc 0 hb).2 remaining (by
    simp only [rubi05_03_07Rule026FunctionTimesArccotOfLinearInFunctionAndSqrtFunctionExpansion, List.forall_mem_cons, List.not_mem_nil,
      false_implies, implies_true, and_true]
    constructor
    · simpa [remaining_first, sample, evalWithPowers] using hasDerivAt_id (0 : ℂ)
    · simpa [remaining_second, sample, evalWithPowers, FieldInterpretation.complex] using
        (hasDerivAt_id (0 : ℂ)).const_mul (Complex.arctan (-((5 / 4 : ℂ) * Complex.I))))).2
  have h2 : HasDerivAt (fun x : ℂ => (-(Real.pi / 4) - Complex.arctan (-((5 / 4 : ℂ) * Complex.I)) / 2) * x)
      (Complex.arctan ((1 / 2 : ℂ) * Complex.I)) 0 := by
    convert hd using 1
    · funext x
      simp [rubi05_03_07Rule026FunctionTimesArccotOfLinearInFunctionAndSqrtFunctionExpansion, assignmentWithIntegralValues, remaining, sample,
        evalWithPowers, FieldInterpretation.complex, PowerExtension.complex, Complex.cpow_neg_one]
      ring
    · have hu : sample (-1) "u" = 1 := by simp [sample]
      have ha : (sample (-1) "v" + sample (-1) "s" * FieldInterpretation.complex.root (sample (-1) "w") 2)⁻¹ = (1 / 2 : ℂ) * Complex.I := by
        rw [← hi, ← hv]; simp [sample, sample_root]
      simp only [rubi05_03_07Rule026FunctionTimesArccotOfLinearInFunctionAndSqrtFunctionExpansion, evalWithPowers]
      simp [PowerExtension.complex, Complex.cpow_neg_one]
      rw [ha, hu, one_mul, one_div]
      rfl
  have e := h2.unique (by simpa using (hasDerivAt_id (0 : ℂ)).const_mul (-(Real.pi / 4) - Complex.arctan (-((5 / 4 : ℂ) * Complex.I)) / 2 : ℂ))
  have e := congrArg Complex.re e
  rw [re_arctan_half, Complex.sub_re, Complex.neg_re, Complex.div_ofNat_re, Complex.div_ofNat_re, re_arctan_lower_cut, Complex.ofReal_re] at e
  linarith [Real.pi_pos]

end OSR.Rubi
