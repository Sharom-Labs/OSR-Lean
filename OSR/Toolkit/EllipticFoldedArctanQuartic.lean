module

public import OSR.Heads.EllipticE
import OSR.Toolkit.EllipticArc
import OSR.Toolkit.EllipticReal

@[expose] public section
noncomputable section

/-! # A full-domain real angle for the even quartic

The double arctangent can cross an interval where the elliptic radicand is negative before
returning to admissible real values. Use the angle in `(-π/2, π/2)` with the same tangent.
Its only possible poles are at `q*x = ±1`, which are outside the quartic domain when `m > 1`.
-/

namespace OSR.Toolkit

open OSR.Heads

private theorem real_folded_quartic_angle {a b c q m t : ℝ} (ha : 0 < a) (hm : 1 < m)
    (hA : 0 < a + b * t ^ 2 + c * t ^ 4)
    (hfac : a + b * t ^ 2 + c * t ^ 4 = a * ((1 + (q * t) ^ 2) ^ 2 - 4 * m * (q * t) ^ 2)) :
    let Z := fun x : ℝ => 2 * (q * x) / (1 - (q * x) ^ 2)
    let φ := fun x : ℝ => Real.arctan (Z x)
    (1 - (q * t) ^ 2 ≠ 0) ∧ RealEllipticDomain (φ t) m ∧
      HasDerivAt φ (2 * q / (1 + (q * t) ^ 2)) t ∧
      1 - m * Real.sin (φ t) ^ 2 = (a + b * t ^ 2 + c * t ^ 4) / (a * (1 + (q * t) ^ 2) ^ 2) := by
  let Z := fun x : ℝ => 2 * (q * x) / (1 - (q * x) ^ 2)
  have hD : 1 - (q * t) ^ 2 ≠ 0 := by
    intro hz
    have he : (q * t) ^ 2 = 1 := by linarith
    rw [hfac, he] at hA
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos ha.le (by linarith))) hA
  have dY := (hasDerivAt_id' t).const_mul q
  have hZ : HasDerivAt Z (2 * q * (1 + (q * t) ^ 2) / (1 - (q * t) ^ 2) ^ 2) t := by
    refine ((dY.const_mul 2).div ((dY.fun_pow 2).const_sub 1) hD).congr_deriv ?_
    generalize hD' : 1 - (q * t) ^ 2 = d at *
    field_simp [hD]
    rw [← hD']
    ring
  have eqU : 1 + Z t ^ 2 = (1 + (q * t) ^ 2) ^ 2 / (1 - (q * t) ^ 2) ^ 2 := by
    dsimp only [Z]
    generalize hD' : 1 - (q * t) ^ 2 = d at *
    field_simp [hD]
    rw [← hD']
    ring
  have eqP : 1 + (1 - m) * Z t ^ 2 = (a + b * t ^ 2 + c * t ^ 4) / (a * (1 - (q * t) ^ 2) ^ 2) := by
    rw [hfac]
    dsimp only [Z]
    generalize hD' : 1 - (q * t) ^ 2 = d at *
    field_simp [hD, ha.ne']
    rw [← hD']
    ring
  have hP : 0 < 1 + (1 - m) * Z t ^ 2 := by
    rw [eqP]
    exact div_pos hA (mul_pos ha (sq_pos_of_ne_zero hD))
  have hU : 1 + (q * t) ^ 2 ≠ 0 := by positivity
  refine ⟨hD, realEllipticDomain_arctan hP, hZ.arctan.congr_deriv ?_, ?_⟩
  · rw [eqU]
    generalize hD' : 1 - (q * t) ^ 2 = d at *
    generalize hU' : 1 + (q * t) ^ 2 = u at *
    field_simp [hD, hU]
  · change 1 - m * Real.sin (Real.arctan (Z t)) ^ 2 = _
    rw [sin_arctan_sq, eqU, hfac]
    dsimp only [Z]
    generalize hD' : 1 - (q * t) ^ 2 = d at *
    generalize hU' : 1 + (q * t) ^ 2 = u at *
    field_simp [hD, hU, ha.ne']
    ring

/-- The folded arctangent keeps both elliptic primitives real on the entire admissible domain. -/
theorem hasDerivAt_elliptic_folded_arctan_quartic {a b c q m t : ℝ} (ha : 0 < a) (hq : 0 < q)
    (hm : 1 < m) (hA : 0 < a + b * t ^ 2 + c * t ^ 4)
    (hfac : a + b * t ^ 2 + c * t ^ 4 = a * ((1 + (q * t) ^ 2) ^ 2 - 4 * m * (q * t) ^ 2)) :
    let A := fun x : ℝ => a + b * x ^ 2 + c * x ^ 4
    let φ := fun x : ℝ => Real.arctan (2 * (q * x) / (1 - (q * x) ^ 2))
    (1 - (q * t) ^ 2 ≠ 0) ∧ RealEllipticDomain (φ t) m ∧
    HasDerivAt (fun x => realEllipticF (φ x) m) (2 * q * √a / √(A t)) t ∧
    HasDerivAt (fun x => realEllipticE (φ x) m)
      (2 * q * √(A t) / (√a * (1 + (q * t) ^ 2) ^ 2)) t := by
  obtain ⟨hD, hd, hφ, hs⟩ := real_folded_quartic_angle ha hm hA hfac
  let φ := fun x : ℝ => Real.arctan (2 * (q * x) / (1 - (q * x) ^ 2))
  refine ⟨hD, hd,
    (hasDerivAt_realEllipticF_comp (g := φ) hd hφ hs).congr_deriv ?_,
    (hasDerivAt_realEllipticE_comp hφ hs).congr_deriv ?_⟩
  all_goals
    rw [sqrt_div_mul_one_add_sq_sq (A := fun x => a + b * x ^ 2 + c * x ^ 4) (q := q) ha hA]
    have h1 := (Real.sqrt_pos.2 hA).ne'
    have h2 := (Real.sqrt_pos.2 ha).ne'
    have h3 : 1 + (q * t) ^ 2 ≠ 0 := by positivity
    dsimp only
    field_simp [h1, h2, h3]

/-- With two positive roots in `x²`, the double-angle parameter is greater than one. -/
theorem positive_quartic_folded_parameters {a b c q : ℝ} (ha : 0 < a) (hb : b < 0) (hq : 0 < q)
    (hc : c = a * q ^ 4) (hΔ : 0 < b ^ 2 - 4 * a * c) :
    let m := (2 : ℝ)⁻¹ + -(b * q ^ 2 * (c⁻¹ * 4⁻¹))
    1 < m ∧ ∀ x : ℝ, a + b * x ^ 2 + c * x ^ 4 = a * ((1 + (q * x) ^ 2) ^ 2 - 4 * m * (q * x) ^ 2) := by
  dsimp only
  have hq' : 0 < 2 * a * q ^ 2 := by positivity
  have hb' : b < -(2 * a * q ^ 2) := by
    by_contra! h
    have hprod := mul_nonneg (sub_nonneg.mpr h) (by linarith : 0 ≤ 2 * a * q ^ 2 - b)
    rw [hc] at hΔ
    nlinarith
  have hparam : b * q ^ 2 * (c⁻¹ * 4⁻¹) = b / (4 * a * q ^ 2) := by
    rw [hc]
    field_simp [ha.ne', hq.ne']
  rw [hparam]
  refine ⟨?_, fun x => ?_⟩
  · have hfrac := (div_lt_iff₀ (show 0 < 4 * a * q ^ 2 by positivity)).2
      (show b < -(1 / 2) * (4 * a * q ^ 2) by linarith)
    linarith
  · rw [hc]
    field_simp [ha.ne', hq.ne']
    ring

end OSR.Toolkit
