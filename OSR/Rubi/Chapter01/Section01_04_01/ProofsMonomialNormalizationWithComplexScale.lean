module

public import OSR.Rubi.Chapter01.Section01_04_01.ProofsRules062To066OfPowerOfQuotientOfBinomialByBinomialAndXPowerByRewriting
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public noncomputable section

/-! # A locally constant ratio of scaled complex monomial powers

The normalization uses the powers that are actually written. Their ratio
need not be the principal power of the scale; it need only have derivative zero.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- The corrected formula, with no sign test on the nonzero scale. -/
def rubi01_04_01Rule063XPowerTimesPowerOfQuotientOfBinomialByBinomialRewritingCorrectedWithComplexScale : CalculusRule := { rubi01_04_01Rule063XPowerTimesPowerOfQuotientOfBinomialByBinomialRewritingCorrected with
  id := "integration.rubi01_04_01Rule063XPowerTimesPowerOfQuotientOfBinomialByBinomialRewritingCorrectedWithComplexScale"
  legacyId := rubi01_04_01Rule063XPowerTimesPowerOfQuotientOfBinomialByBinomialRewritingCorrected.legacyId
  conditions := rubi01_04_01Rule063XPowerTimesPowerOfQuotientOfBinomialByBinomialRewriting.conditions }

/-- Definedness of `x^n` suffices for `x^m` when `(m+1)/n` is integral.
Either `x` already avoids the cut or `n` is integral, which makes `m` integral too.
-/
private theorem normalized_monomial_order_defined {x m n : ℂ} (hn : n ≠ 0)
    (hk : ∃ k : ℤ, (m + 1) * n⁻¹ = k) (hd : PowerExtension.complex.powDefined x n) :
    PowerExtension.complex.powDefined x m := by
  rcases hd with h | ⟨hx, j, hj⟩
  · exact .inl h
  obtain ⟨k, hk⟩ := hk
  have hm : m = ((k * j - 1 : ℤ) : ℂ) := by
    have he := (mul_inv_eq_iff_eq_mul₀ hn).1 hk
    push_cast
    rw [← hj]
    linear_combination he
  exact .inr ⟨hx, _, hm⟩

/-- The logarithmic derivatives of `x^m` and `(f x)^m` agree locally. -/
private theorem complex_monomial_ratio_deriv_zero {f t m : ℂ}
    (hA : PowerExtension.complex.powDefined (f * t) m) (hB : PowerExtension.complex.powDefined t m) :
    HasDerivAt (fun x => (f * x) ^ m * (x ^ m)⁻¹) 0 t := by
  let K := PowerDerivativeLaws.complex
  have hA0 := K.ne_zero _ _ hA
  have hB0 := K.ne_zero _ _ hB
  have hM0 := PowerAlgebraLaws.complex.ne_zero _ _ hB
  refine ((K.hasDerivAt_const_mul_pow_div hA).mul ((K.hasDerivAt_pow_div hB).inv hM0)).congr_deriv ?_
  simp only [Pi.inv_apply]
  field_simp [left_ne_zero_of_mul hA0]
  ring

/-- The ratio has zero derivative wherever the source is defined near the point.
This proof does not identify the ratio with a single constant on disconnected charts. -/
theorem rubi01_04_01Rule063XPowerTimesPowerOfQuotientOfBinomialByBinomialRewritingCorrectedWithComplexScale_holds_off_all_cuts :
    rubi01_04_01Rule063XPowerTimesPowerOfQuotientOfBinomialByBinomialRewritingCorrectedWithComplexScale.HoldsOffAllCuts .complex := by
  intro env hcs t hF
  let K := PowerDerivativeLaws.complex
  simp [rubi01_04_01Rule063XPowerTimesPowerOfQuotientOfBinomialByBinomialRewritingCorrectedWithComplexScale, rubi01_04_01Rule063XPowerTimesPowerOfQuotientOfBinomialByBinomialRewritingCorrected, rubi01_04_01Rule063XPowerTimesPowerOfQuotientOfBinomialByBinomialRewriting,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues,
    FieldInterpretation.complex, intValue?_eq_some_iff, K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f,
    env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨h1, h2, h3⟩ := hF
  -- No new cut is needed for the unscaled base: the source already uses `x^n`.
  -- The scaled power is shared with the source and so is defined near the point.
  have hM : ∀ᶠ x in 𝓝 t, PowerExtension.complex.powDefined x m :=
    h2.1.mono fun _ h => normalized_monomial_order_defined hcs.2.2.2.2.2.1 hcs.1.2 h
  have hM0 : ∀ᶠ x in 𝓝 t, PowerExtension.complex.pow x m ≠ 0 :=
    hM.mono fun x hx => PowerAlgebraLaws.complex.ne_zero _ _ hx
  refine ⟨⟨hM, h2, h3⟩, fun Φ hΦ => ⟨⟨h1, hM, hM0.mono fun _ h => Or.inl ⟨-1, by norm_num, fun _ => h⟩⟩, ?_⟩⟩
  -- Different charts may give different constant ratios; only this derivative is needed.
  have hquot := complex_monomial_ratio_deriv_zero h1.self_of_nhds hM.self_of_nhds
  refine (hquot.mul hΦ).congr_deriv ?_
  simp only [zero_mul, zero_add]
  have h0 : t ^ m ≠ 0 := hM0.self_of_nhds
  simp only [PowerExtension.complex] at ⊢
  rw [mul_assoc, ← mul_assoc _ (t ^ m), inv_mul_cancel₀ h0, one_mul]

theorem rubi01_04_01Rule063XPowerTimesPowerOfQuotientOfBinomialByBinomialRewritingCorrectedWithComplexScale_holds_complex :
    rubi01_04_01Rule063XPowerTimesPowerOfQuotientOfBinomialByBinomialRewritingCorrectedWithComplexScale.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) rubi01_04_01Rule063XPowerTimesPowerOfQuotientOfBinomialByBinomialRewritingCorrectedWithComplexScale_holds_off_all_cuts

/-- An imaginary scale at a nonintegral order, at `x = 1`. -/
theorem rubi01_04_01Rule063XPowerTimesPowerOfQuotientOfBinomialByBinomialRewritingCorrectedWithComplexScale_instance_complex :
    let env : String → ℂ := fun k => if k = "f" then Complex.I else if k = "m" then 1 / 2 else if k = "n" then 3 / 2 else 1
    let r := rubi01_04_01Rule063XPowerTimesPowerOfQuotientOfBinomialByBinomialRewritingCorrectedWithComplexScale
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers .complex .complex env c) ∧
    DefinedWithPowers .complex .complex (Function.update env "x" 1) r.body ∧
    ¬ ConditionHoldsWithPowers .complex .complex env (.or (.int (.var "m")) (.gt (.var "f") (.int 0))) := by
  norm_num [rubi01_04_01Rule063XPowerTimesPowerOfQuotientOfBinomialByBinomialRewritingCorrectedWithComplexScale, rubi01_04_01Rule063XPowerTimesPowerOfQuotientOfBinomialByBinomialRewritingCorrected, rubi01_04_01Rule063XPowerTimesPowerOfQuotientOfBinomialByBinomialRewriting,
    ConditionHoldsWithPowers, DefinedWithPowers, FieldInterpretation.complex, PowerExtension.complex,
    evalWithPowers, Function.update, intValue?_eq_some_iff, Complex.mem_slitPlane_iff,
    Complex.cpow_neg_one, Complex.one_cpow]
  intro k hk
  have hr := congrArg Complex.re hk
  norm_num [Complex.div_re] at hr
  have hi : (2 * k : ℤ) = 1 := by exact_mod_cast (show (2 : ℝ) * k = 1 by linarith)
  omega

end OSR.Rubi
