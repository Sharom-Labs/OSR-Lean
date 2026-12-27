module

public import OSR.Toolkit.BranchCutLogarithm
public import OSR.Toolkit.SqrtRatio
import OSR.Toolkit.Nonconstant
import OSR.Toolkit.UniqueSquareRoots

@[expose] public section

/-!
# `y = √(1 + u)/√(1 - u)` over ℂ off the branch cuts

`y` has a positive real part, so `arctan(y)` and `Li₂(±i y)` are off their cuts wherever the square roots
are. `arctanh(y)` and `Li₂(y)` are on their cuts exactly where `y ≥ 1`, that is for real `u` in `[0, 1)`;
for `u ≠ 0` this is where `1 - 1/u` is a negative real number or 0.
-/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

theorem mem_slitPlane_of_rootDefined_of_root_ne_zero {E : HeadInterpretation ℂ} {z : ℂ} (h : (complexAwayFromLogCut E).rootDefined z 2)
    (h0 : (complexAwayFromLogCut E).root z 2 ≠ 0) : z ∈ Complex.slitPlane :=
  h.2.resolve_right fun e => h0 (by
    change ComplexFunctions.sqrt z = 0
    simp [e, ComplexFunctions.sqrt])

theorem sqrtRatio_re_pos {E : HeadInterpretation ℂ} {u : ℂ} (h : OffRootCuts (complexAwayFromLogCut E) u) :
    0 < (sqrtRatio (complexAwayFromLogCut E) u).re :=
  (re_div_and_re_mul_pos_of_sq_add_sq (complex_sqrt_re_pos (mem_slitPlane_of_rootDefined_of_root_ne_zero h.1.1 h.1.2))
    (complex_sqrt_re_pos (mem_slitPlane_of_rootDefined_of_root_ne_zero h.2.1 h.2.2))
    (by rw [complex_sqrt_sq, complex_sqrt_sq]; ring)).1

theorem SqrtRatioDerivativeLaws.complex_away_from_log_cut (E : HeadInterpretation ℂ)
    (pl : PolyLogDerivativeLaws (complexAwayFromLogCut E) Heads.complexPolyLog Heads.polyLogPlane) :
    SqrtRatioDerivativeLaws (complexAwayFromLogCut E) Heads.complexPolyLog Heads.polyLogPlane Complex.I := by
  have pl' : PolyLogDerivativeLaws (FieldInterpretation.complex.withHeadInterpretation E) Heads.complexPolyLog Heads.polyLogPlane :=
    ⟨pl.head, pl.dom, pl.deriv, pl.zero, pl.one⟩
  have R := complex E pl' rfl
  refine ⟨R.i_sq, R.split, fun u h => ?_, R.arctan_at, R.arctanh⟩
  refine ⟨?_, (R.arctan u h).2⟩
  have h1 := sqrtRatio_re_pos h
  change 1 + sqrtRatio (complexAwayFromLogCut E) u ^ 2 ∈ Complex.slitPlane
  generalize sqrtRatio (complexAwayFromLogCut E) u = y at h1
  rw [Complex.mem_slitPlane_iff]
  by_cases h2 : y.im = 0
  · left
    simp only [sq, Complex.add_re, Complex.one_re, Complex.mul_re, h2]
    nlinarith
  · right
    simp only [sq, Complex.add_im, Complex.one_im, Complex.mul_im]
    intro h3
    exact mul_ne_zero h1.ne' h2 (by linarith)

theorem arctanhDefinedAtSqrtRatio_complexAwayFromLogCut {E : HeadInterpretation ℂ}
    (pl : PolyLogDerivativeLaws (complexAwayFromLogCut E) Heads.complexPolyLog Heads.polyLogPlane) {u : ℂ}
    (h : OffRootCuts (complexAwayFromLogCut E) u) (h1 : 1 + (-u)⁻¹ ∈ Complex.slitPlane) (h0 : u ≠ 0) :
    ArctanhDefinedAtSqrtRatio (complexAwayFromLogCut E) Heads.complexPolyLog Heads.polyLogPlane u := by
  have h3 := sqrtRatio_re_pos h
  have h2 := mem_slitPlane_of_rootDefined_of_root_ne_zero h.2.1 h.2.2
  have h4 : sqrtRatio (complexAwayFromLogCut E) u ^ 2 * (1 + -u) = 1 + u := by
    simpa only [one_mul] using
      (hasDerivAt_sqrtRatio (I := complexAwayFromLogCut E) (t := u) (κ := 1) (inverseFunctionDerivativeLaws_complexAwayFromLogCut E) two_ne_zero
        (by simpa only [one_mul] using h)).2.2.2.1
  have h5 : ∀ r : ℝ, sqrtRatio (complexAwayFromLogCut E) u = r → r < 1 := fun r hy => by
    by_contra h6
    rw [hy] at h4
    have h8 : (1 + (r : ℂ) ^ 2) * u = r ^ 2 - 1 := by linear_combination -h4
    have h9 : (0 : ℝ) < 1 + r ^ 2 := by positivity
    have h9' : (1 + (r : ℂ) ^ 2) ≠ 0 := by exact_mod_cast h9.ne'
    obtain rfl : u = ((r ^ 2 - 1) / (1 + r ^ 2) : ℝ) := by
      push_cast
      rw [eq_div_iff h9']
      linear_combination h8
    have h10 : (r ^ 2 - 1) / (1 + r ^ 2) ≠ 0 := by exact_mod_cast h0
    have h11 : 0 < (r ^ 2 - 1) / (1 + r ^ 2) :=
      lt_of_le_of_ne (div_nonneg (by nlinarith [not_lt.1 h6]) h9.le) h10.symm
    have h12 : (r ^ 2 - 1) / (1 + r ^ 2) < 1 := (div_lt_one h9).2 (by linarith)
    generalize (r ^ 2 - 1) / (1 + r ^ 2) = s at *
    rw [show 1 + (-(s : ℂ))⁻¹ = ((1 + (-s)⁻¹ : ℝ) : ℂ) by push_cast; ring,
      Complex.ofReal_mem_slitPlane, inv_neg] at h1
    linarith [(one_lt_inv₀ h11).2 h12]
  unfold ArctanhDefinedAtSqrtRatio
  generalize sqrtRatio (complexAwayFromLogCut E) u = y at *
  have m0 : y ∈ Heads.polyLogPlane := by
    by_cases h6 : y.im = 0
    · exact .inr (h5 y.re (Complex.ext rfl (by simpa using h6)))
    · exact .inl h6
  have m1 : -y ∈ Heads.polyLogPlane := .inr (by simp; linarith)
  refine ⟨⟨Complex.mem_slitPlane_iff.2 (.inl (by simp; linarith)),
    Complex.mem_slitPlane_iff.2 (m0.symm.imp (fun h => ?_) fun h => ?_)⟩, m1, m0, ?_⟩
  · simpa using h
  · simpa using h
  · rw [pl.one _ m1, pl.one _ m0]
    change -Complex.log _ - -Complex.log _ =
      -(2 * ((Complex.log (1 + y) - Complex.log (1 - y)) / 2))
    rw [sub_neg_eq_add]
    ring

/-- `1 + 1/z²` is off the negative axis only if `1 + i/z` is. -/
theorem one_add_I_mul_mem_slitPlane {z : ℂ} (h : 1 + z ^ 2 ∈ Complex.slitPlane) :
    1 + Complex.I * z ∈ Complex.slitPlane := by
  by_contra hn
  rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_not] at hn
  obtain ⟨r, hr⟩ : ∃ r : ℝ, 1 + Complex.I * z = r :=
    ⟨_, Complex.ext rfl (by rw [hn.2, Complex.ofReal_im])⟩
  rw [hr, Complex.ofReal_re] at hn
  have h2 : 1 + z ^ 2 = ((1 - (r - 1) ^ 2 : ℝ) : ℂ) := by
    push_cast
    rw [← hr]
    linear_combination z ^ 2 * Complex.I_sq
  rw [h2, Complex.ofReal_mem_slitPlane] at h
  nlinarith [hn.1]

/-- `1 + k/(c x)` varies: the cut of `Li₂(y)`. -/
theorem hasNonzeroDerivativeNear_one_add_mul_inv {k c t : ℂ} (hk : k ≠ 0) (hc : c ≠ 0) (h : ∀ᶠ v in 𝓝 t, v ≠ 0) :
    HasNonzeroDerivativeNear t fun v => 1 + k * (c * v)⁻¹ :=
  ⟨fun v => k * (-c * ((c * v) ^ 2)⁻¹), nhdsWithin_le_nhds (h.mono fun v hv =>
    ⟨((((hasDerivAt_id' v).const_mul c).fun_inv (mul_ne_zero hc hv)).const_mul k).const_add 1
      |>.congr_deriv (by ring), mul_ne_zero hk (mul_ne_zero (neg_ne_zero.2 hc)
        (inv_ne_zero (pow_ne_zero 2 (mul_ne_zero hc hv))))⟩)⟩

end OSR.Toolkit
