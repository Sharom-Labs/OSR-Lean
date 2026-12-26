module

public import OSR.Heads.EllipticE
import Mathlib.Analysis.SpecialFunctions.Sqrt
import OSR.Toolkit.EllipticReal

@[expose] public section
noncomputable section

/-! # Real elliptic primitives between the positive roots of an even quartic

For a negative leading coefficient, the quartic is positive between its two roots in `x²`.
An arcsine coordinate gives one formula on both components; `x / |x|` is locally constant
and accounts for their opposite orientations.
-/

namespace OSR.Toolkit

open OSR.Heads Filter Topology

/-- Primitives between the two positive roots in `x²` of a quartic with negative leading coefficient. -/
theorem hasDerivAt_bounded_quartic_elliptic {C L H t : ℝ} (hC : 0 < C) (hL : 0 < L)
    (htL : L < t ^ 2) (htH : t ^ 2 < H) :
    let A := fun x : ℝ => C * ((x ^ 2 - L) * (H - x ^ 2))
    let φ := fun x : ℝ => Real.arcsin (√((H - x ^ 2) / (H - L)))
    let m := (H - L) / H
    let K := fun x : ℝ => -x / (|x| * √(C * H))
    RealEllipticDomain (φ t) m ∧
    HasDerivAt (fun x => K x * realEllipticF (φ x) m) (√(A t))⁻¹ t ∧
    HasDerivAt (fun x => K x * H * realEllipticE (φ x) m) (t ^ 2 / √(A t)) t := by
  let A := fun x : ℝ => C * ((x ^ 2 - L) * (H - x ^ 2))
  let φ := fun x : ℝ => Real.arcsin (√((H - x ^ 2) / (H - L)))
  let u := fun x : ℝ => √((H - x ^ 2) / (H - L))
  let m := (H - L) / H
  let K := fun x : ℝ => -x / (|x| * √(C * H))
  have hh : 0 < H := hL.trans (htL.trans htH)
  have ht0 : t ≠ 0 := by rintro rfl; norm_num at htL; linarith
  have hD := sub_pos.2 (htL.trans htH)
  have hup : 0 < (H - t ^ 2) / (H - L) := div_pos (sub_pos.2 htH) hD
  have hu0 : 0 < u t := Real.sqrt_pos.2 hup
  have hu2 : u t ^ 2 = (H - t ^ 2) / (H - L) := Real.sq_sqrt hup.le
  have hv2 : 1 - u t ^ 2 = (t ^ 2 - L) / (H - L) := by rw [hu2]; field_simp [hD.ne']; ring
  have hv0 : 0 < 1 - u t ^ 2 := hv2 ▸ div_pos (sub_pos.2 htL) hD
  have he : 1 - m * u t ^ 2 = t ^ 2 / H := by rw [hu2]; dsimp [m]; field_simp [hh.ne', hD.ne']; ring
  have hm : 0 < 1 - m * u t ^ 2 := he ▸ div_pos (sq_pos_of_ne_zero ht0) hh
  have hB := neg_one_le_and_le_one_of_sq_eq (rfl : u t ^ 2 = u t ^ 2) hv0.le
  have hd : RealEllipticDomain (φ t) m := realEllipticDomain_arcsin hB.1 hB.2 hm
  have dI := hasDerivAt_id' t
  have dw := (((dI.fun_pow 2).const_sub H).div_const (H - L))
  have du : HasDerivAt u (-t / ((H - L) * u t)) t := by
    refine ((Real.hasDerivAt_sqrt hup.ne').comp t dw).congr_deriv ?_
    change 1 / (2 * u t) * _ = _
    field_simp [hD.ne', hu0.ne']
    ring
  have dφ : HasDerivAt φ ((√(1 - u t ^ 2))⁻¹ * (-t / ((H - L) * u t))) t := by
    simpa only [mul_zero, zero_add] using hasDerivAt_arcsin_of_sq du rfl hv0
  have hφ : 1 - m * Real.sin (φ t) ^ 2 = t ^ 2 / H := by
    change 1 - m * Real.sin (Real.arcsin (u t)) ^ 2 = _
    rw [Real.sin_arcsin hB.1 hB.2, he]
  have hK : ∀ᶠ x in 𝓝 t, K x = K t := by
    rcases lt_or_gt_of_ne ht0 with ht | ht
    · filter_upwards [gt_mem_nhds ht] with x hx
      dsimp only [K]
      rw [abs_of_neg hx, abs_of_neg ht]
      field_simp [hx.ne, ht.ne, (Real.sqrt_pos.2 (mul_pos hC hh)).ne']
    · filter_upwards [lt_mem_nhds ht] with x hx
      dsimp only [K]
      rw [abs_of_pos hx, abs_of_pos ht]
      field_simp [hx.ne', ht.ne', (Real.sqrt_pos.2 (mul_pos hC hh)).ne']
  have hS : √(A t) = √C * (H - L) * (u t * √(1 - u t ^ 2)) := by
    have hA : A t = C * ((H - L) ^ 2 * (u t ^ 2 * (1 - u t ^ 2))) := by
      rw [hv2, hu2]; dsimp only [A]; field_simp [hD.ne']
    rw [hA, Real.sqrt_mul hC.le, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hD.le,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hu0.le]
    ring
  have hT : √(t ^ 2 / H) = |t| / √H := by rw [Real.sqrt_div (sq_nonneg t), Real.sqrt_sq_eq_abs]
  have dF := (hasDerivAt_realEllipticF_comp hd dφ hφ).const_mul (K t)
  have dE := (hasDerivAt_realEllipticE_comp dφ hφ).const_mul (K t * H)
  refine ⟨hd, (dF.congr_of_eventuallyEq (hK.mono fun x hx =>
      show K x * realEllipticF (φ x) m = K t * realEllipticF (φ x) m by rw [hx])).congr_deriv ?_,
    (dE.congr_of_eventuallyEq (hK.mono fun x hx =>
      show K x * H * realEllipticE (φ x) m = K t * H * realEllipticE (φ x) m by rw [hx])).congr_deriv ?_⟩
  all_goals
    rw [hS, hT]
    dsimp only [K]
    rw [Real.sqrt_mul hC.le]
    have hAbs := abs_pos.2 ht0
    have hSqrtH := Real.sqrt_pos.2 hh
    have hSqrtC := Real.sqrt_pos.2 hC
    have hV := Real.sqrt_pos.2 hv0
    field_simp [hD.ne', hu0.ne', hAbs.ne', hSqrtH.ne', hSqrtC.ne', hV.ne']
    simp only [sq_abs, Real.sq_sqrt hh.le]

/-- In the negative-leading case the two real components lie between positive roots in `x²`. -/
theorem bounded_quartic_parameters {a b c D : ℝ} (ha : a < 0) (hb : 0 < b) (hc : c < 0) (hD : 0 < D)
    (hDsq : D ^ 2 = b ^ 2 - 4 * a * c) :
    let L := (b - D) / (-2 * c)
    let H := (b + D) / (-2 * c)
    0 < L ∧ L < H ∧ ∀ x : ℝ, a + b * x ^ 2 + c * x ^ 4 = -c * ((x ^ 2 - L) * (H - x ^ 2)) := by
  have hc' : 0 < -2 * c := by linarith
  have hDb : D < b := by
    have hpos := mul_pos_of_neg_of_neg ha hc
    nlinarith
  refine ⟨div_pos (sub_pos.mpr hDb) hc', (div_lt_div_iff_of_pos_right hc').2 (by linarith), fun x => ?_⟩
  field_simp [hc.ne]
  linear_combination hDsq

/-- A positive value of the negative-leading factored quartic forces both interval inequalities. -/
theorem bounded_quartic_mem {C L H x : ℝ} (hC : 0 < C) (hLH : L < H)
    (h : 0 < C * ((x ^ 2 - L) * (H - x ^ 2))) : L < x ^ 2 ∧ x ^ 2 < H := by
  rcases mul_pos_iff.mp (pos_of_mul_pos_right h hC.le) with hh | hh
  · exact ⟨sub_pos.mp hh.1, sub_pos.mp hh.2⟩
  · linarith only [hh.1, hh.2, hLH]

end OSR.Toolkit
