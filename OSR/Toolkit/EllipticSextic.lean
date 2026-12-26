module

public import OSR.Heads.EllipticF
import Mathlib.Analysis.SpecialFunctions.Sqrt
import OSR.Toolkit.EllipticArc

@[expose] public section
noncomputable section

namespace OSR.Toolkit

open OSR.Heads

/-- The doubled arctangent avoids the removable singularity at zero in the printed
    sextic amplitude. The sign of `ρ` is chosen so that `a * ρ * k > 0`. -/
theorem hasDerivAt_ellipticF_sextic_real {a k ρ t : ℝ} (hρ : ρ ^ 2 = 3)
    (hr : 0 < a * ρ * k) (hf : 0 < a * (1 + (k * t ^ 2) ^ 3)) :
    let r := √(a * ρ * k)
    HasDerivAt (fun x => (|a| / (2 * r * a)) *
      realEllipticF (2 * Real.arctan (r * x / √(a * (1 + k * x ^ 2)))) ((2 + ρ) / 4))
      (√(a * (1 + (k * t ^ 2) ^ 3)))⁻¹ t := by
  dsimp only
  let u : ℝ → ℝ := fun x => k * x ^ 2
  let p : ℝ → ℝ := fun x => a * (1 + u x)
  let r := √(a * ρ * k)
  let w := √(p t)
  let q := 1 - u t + u t ^ 2
  let c := p t + r ^ 2 * t ^ 2
  let y : ℝ → ℝ := fun x => r * x / √(p x)
  let φ : ℝ → ℝ := fun x => 2 * Real.arctan (y x)
  let m := (2 + ρ) / 4
  change HasDerivAt (fun x => (|a| / (2 * r * a)) * realEllipticF (φ x) m) _ t
  have rpos : 0 < r := Real.sqrt_pos.2 hr
  have rsq := Real.sq_sqrt hr.le
  change r ^ 2 = _ at rsq
  have qpos : 0 < q := by dsimp [q]; nlinarith [sq_nonneg (u t - 1 / 2)]
  have hfp : a * (1 + (k * t ^ 2) ^ 3) = p t * q := by dsimp [p, q, u]; ring
  have ppos : 0 < p t := (mul_pos_iff_of_pos_right qpos).1 (hfp ▸ hf)
  have wpos : 0 < w := Real.sqrt_pos.2 ppos
  have wsq : w ^ 2 = p t := Real.sq_sqrt ppos.le
  have cpos : 0 < c := add_pos_of_pos_of_nonneg ppos (mul_nonneg (sq_nonneg r) (sq_nonneg t))
  have a0 : a ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hr.ne')
  have dy : HasDerivAt y (r * a / (w * p t)) t := by
    have dp : HasDerivAt p (2 * a * k * t) t :=
      ((((hasDerivAt_id' t).fun_pow 2).const_mul k).const_add 1 |>.const_mul a).congr_deriv (by simp; ring)
    refine (((hasDerivAt_id' t).const_mul r).div ((Real.hasDerivAt_sqrt ppos.ne').comp t dp) wpos.ne').congr_deriv ?_
    change ((r * 1) * w - (r * t) * ((1 / (2 * w)) * (2 * a * k * t))) / w ^ 2 = _
    field_simp [wpos.ne', ppos.ne']
    rw [wsq]
    dsimp [p, u]
    ring
  have hy : 1 + y t ^ 2 = c / p t := by
    change 1 + (r * t / w) ^ 2 = _
    rw [div_pow, wsq]
    field_simp [ppos.ne']
    dsimp [c]
  have dφ : HasDerivAt φ (2 * r * a / (w * c)) t := by
    refine (((Real.hasDerivAt_arctan (y t)).comp t dy).const_mul 2).congr_deriv ?_
    rw [hy]
    field_simp [ppos.ne', cpos.ne', wpos.ne']
  have hsin : Real.sin (φ t) ^ 2 = 4 * y t ^ 2 / (1 + y t ^ 2) ^ 2 := by
    change Real.sin (2 * Real.arctan (y t)) ^ 2 = _
    rw [Real.sin_two_mul, mul_pow, mul_pow, show Real.cos (Real.arctan (y t)) ^ 2 =
      1 - Real.sin (Real.arctan (y t)) ^ 2 by linarith [Real.sin_sq_add_cos_sq (Real.arctan (y t))],
        sin_arctan_sq]
    field_simp [show 1 + y t ^ 2 ≠ 0 by positivity]
    ring
  have hker : 1 - m * Real.sin (φ t) ^ 2 = a ^ 2 * q / c ^ 2 := by
    rw [hsin, hy]
    change 1 - m * (4 * (r * t / w) ^ 2 / (c / p t) ^ 2) = _
    rw [div_pow, wsq]
    field_simp [ppos.ne', cpos.ne']
    dsimp [c]
    rw [rsq]
    dsimp [m, p, q, u]
    ring_nf; simp [hρ]; ring
  have hkroot : √(1 - m * Real.sin (φ t) ^ 2) = |a| * √q / c := by
    rw [hker, Real.sqrt_div (by positivity), Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq_eq_abs,
      Real.sqrt_sq cpos.le]
  have hm : m < 1 := by dsimp [m]; nlinarith [sq_nonneg (ρ - 2)]
  refine (((hasDerivAt_realEllipticF (realEllipticDomain_of_lt_one hm (φ t))).comp t dφ).const_mul _).congr_deriv ?_
  rw [hkroot, hfp, Real.sqrt_mul ppos.le]
  change |a| / (2 * r * a) * ((|a| * √q / c)⁻¹ * (2 * r * a / (w * c))) = _
  field_simp [a0, abs_ne_zero.mpr a0, rpos.ne', cpos.ne', wpos.ne', (Real.sqrt_pos.2 qpos).ne']
  ring

end OSR.Toolkit
