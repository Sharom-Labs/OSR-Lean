module

public import OSR.Rubi.C7.S7_3_4.Stated
public import OSR.Toolkit.NoCommonDomain

@[expose] public section

/-! # Rubi section 7.3.4: rules whose two sides never both have a real value

`arctanh (1 / (c x))` in the integrand is real only for `c² x² > 1`, and `√(1 - c² x²)` in the result only for
`c² x² ≤ 1`. -/

namespace OSR.Rubi.S7_3_4

open OSR OSR.Calculus OSR.FractionalPower

/-- No point has a real value of both sides, whatever the sign of `d` is. -/
theorem rule28_listRule22_no_common_real_domain : rule28_listRule22.NoCommonRealDomain [] := by
  refine CRule.noCommonRealDomain_of fun E _ env hc v hF hO => ?_
  obtain ⟨w, hw, hG, -⟩ := hO
  have wc : w "c" = env "c" := by rw [hw "c" (by simp [rule28_listRule22])]; simp [rule28_listRule22]
  have wx : w "x" = v := by rw [hw "x" (by simp [rule28_listRule22])]; simp [rule28_listRule22]
  simp only [rule28_listRule22, DefinedF, evalF, wc, wx, ↓definedF_neg_one, ↓evalF_neg_one, ↓definedF_two,
    ↓evalF_two] at hF hG
  have b0 : env "c" * v ≠ 0 := by
    intro hh
    simp [intValue?_eq, Interp.real, Interp.withExt, mul_eq_zero.1 hh] at hF
  have b1 : -1 < (env "c" * v)⁻¹ := by
    by_contra hh
    rw [mul_inv, mul_comm] at hh
    simp [intValue?_eq, Interp.real, Interp.withExt, hh] at hF
  have b2 : (env "c" * v)⁻¹ < 1 := by
    by_contra hh
    rw [mul_inv, mul_comm] at hh
    simp [intValue?_eq, Interp.real, Interp.withExt, hh] at hF
  have b : 1 < (env "c" * v) ^ 2 := by
    have h := sq_lt_one_iff_abs_lt_one _ |>.2 (abs_lt.2 ⟨b1, b2⟩)
    rw [inv_pow] at h
    exact (inv_lt_one₀ (by positivity)).1 h
  have k : 0 ≤ 1 + -1 * env "c" ^ 2 * v ^ 2 := by
    by_contra hh
    simp [intValue?_eq, Interp.real, Interp.withExt] at hG hh
    linarith [hG.1]
  nlinarith

/-- No point has a real value of both sides, whatever the sign of `d` is. -/
theorem rule96_listRule88_no_common_real_domain : rule96_listRule88.NoCommonRealDomain [] := by
  refine CRule.noCommonRealDomain_of fun E _ env hc v hF hO => ?_
  obtain ⟨w, hw, hG, -⟩ := hO
  have wc : w "c" = env "c" := by rw [hw "c" (by simp [rule96_listRule88])]; simp [rule96_listRule88]
  have wx : w "x" = v := by rw [hw "x" (by simp [rule96_listRule88])]; simp [rule96_listRule88]
  simp only [rule96_listRule88, DefinedF, evalF, wc, wx, ↓definedF_neg_one, ↓evalF_neg_one, ↓definedF_two,
    ↓evalF_two] at hF hG
  have b0 : env "c" * v ≠ 0 := by
    intro hh
    simp [intValue?_eq, Interp.real, Interp.withExt, mul_eq_zero.1 hh] at hF
  have b1 : -1 < (env "c" * v)⁻¹ := by
    by_contra hh
    rw [mul_inv, mul_comm] at hh
    simp [intValue?_eq, Interp.real, Interp.withExt, hh] at hF
  have b2 : (env "c" * v)⁻¹ < 1 := by
    by_contra hh
    rw [mul_inv, mul_comm] at hh
    simp [intValue?_eq, Interp.real, Interp.withExt, hh] at hF
  have b : 1 < (env "c" * v) ^ 2 := by
    have h := sq_lt_one_iff_abs_lt_one _ |>.2 (abs_lt.2 ⟨b1, b2⟩)
    rw [inv_pow] at h
    exact (inv_lt_one₀ (by positivity)).1 h
  have k : 0 ≤ 1 + -1 * env "c" ^ 2 * v ^ 2 := by
    by_contra hh
    simp [intValue?_eq, Interp.real, Interp.withExt] at hG hh
    linarith [hG.1]
  nlinarith

end OSR.Rubi.S7_3_4
