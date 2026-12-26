module

public import OSR.Heads.EllipticE
import Mathlib.Analysis.SpecialFunctions.Sqrt
import OSR.Toolkit.CubeRootQuotient
import OSR.Toolkit.EllipticArc

@[expose] public section
noncomputable section

namespace OSR.Toolkit

open OSR OSR.Heads

private theorem real_sextic_arctangent_derivatives {a k ρ t : ℝ} (hρ : ρ ^ 2 = 3)
    (hr : 0 < a * ρ * k) (hf : 0 < a * (1 + (k * t ^ 2) ^ 3)) :
    let r := √(a * ρ * k)
    let φ := fun x : ℝ => 2 * Real.arctan (r * x / √(a * (1 + k * x ^ 2)))
    let m := (2 + ρ) / 4
    let w := √(a * (1 + (k * t ^ 2) ^ 3))
    let D := 1 + (1 + ρ) * (k * t ^ 2)
    let q := 1 - k * t ^ 2 + (k * t ^ 2) ^ 2
    let S := |a| / (2 * r * a)
    0 < a * D ∧ HasDerivAt (fun x => S * realEllipticF (φ x) m) w⁻¹ t ∧
      HasDerivAt (fun x => S * realEllipticE (φ x) m) (q / D ^ 2 * w⁻¹) t := by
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
  let D := 1 + (1 + ρ) * u t
  have hc : c = a * D := by dsimp [c, D, p, u]; rw [rsq]; ring
  have D0 : D ≠ 0 := right_ne_zero_of_mul (hc ▸ cpos.ne')
  refine ⟨hc ▸ cpos, ?_, ?_⟩
  · refine (((hasDerivAt_realEllipticF (realEllipticDomain_of_lt_one hm (φ t))).comp t dφ).const_mul _).congr_deriv ?_
    rw [hkroot, hfp, Real.sqrt_mul ppos.le]
    change |a| / (2 * r * a) * ((|a| * √q / c)⁻¹ * (2 * r * a / (w * c))) = _
    field_simp [a0, abs_ne_zero.mpr a0, rpos.ne', cpos.ne', wpos.ne', (Real.sqrt_pos.2 qpos).ne']
    ring
  · refine (((hasDerivAt_realEllipticE (φ t) m).comp t dφ).const_mul _).congr_deriv ?_
    rw [hkroot, hfp, Real.sqrt_mul ppos.le]
    change |a| / (2 * r * a) * ((|a| * √q / c) * (2 * r * a / (w * c))) = q / D ^ 2 * (w * √q)⁻¹
    rw [hc]
    field_simp [a0, rpos.ne', D0, wpos.ne', (Real.sqrt_pos.2 qpos).ne']
    simp only [sq_abs, Real.sq_sqrt qpos.le]

/-- The doubled arctangent avoids the removable singularity at zero in the printed
    sextic amplitude. The sign of `ρ` is chosen so that `a * ρ * k > 0`. -/
theorem hasDerivAt_ellipticF_sextic_real {a k ρ t : ℝ} (hρ : ρ ^ 2 = 3)
    (hr : 0 < a * ρ * k) (hf : 0 < a * (1 + (k * t ^ 2) ^ 3)) :
    let r := √(a * ρ * k)
    HasDerivAt (fun x => (|a| / (2 * r * a)) *
      realEllipticF (2 * Real.arctan (r * x / √(a * (1 + k * x ^ 2)))) ((2 + ρ) / 4))
      (√(a * (1 + (k * t ^ 2) ^ 3)))⁻¹ t := by
  exact (real_sextic_arctangent_derivatives hρ hr hf).2.1

/-- The same sextic coordinate integrates any quadratic polynomial in `x²` with no `x²`
    term. The coefficients follow by comparing the rational kernels after differentiation. -/
theorem hasDerivAt_elliptic_sextic_weighted_real {a k ρ c e t : ℝ} (hρ : ρ ^ 2 = 3)
    (hr : 0 < a * ρ * k) (hf : 0 < a * (1 + (k * t ^ 2) ^ 3)) :
    let r := √(a * ρ * k)
    let φ := fun x : ℝ => 2 * Real.arctan (r * x / √(a * (1 + k * x ^ 2)))
    let m := (2 + ρ) / 4
    let f := fun x : ℝ => a * (1 + (k * x ^ 2) ^ 3)
    let p := fun x : ℝ => a * (1 + (1 + ρ) * (k * x ^ 2))
    let S := |a| / (2 * r * a)
    HasDerivAt (fun x => e * (1 + ρ) / 2 * (x * √(f x) / p x) - e * ρ * (S * realEllipticE (φ x) m) +
      (c + e * (ρ - 1) / 2) * (S * realEllipticF (φ x) m))
      ((c + e * (k * t ^ 2) ^ 2) / √(f t)) t := by
  dsimp only
  let f : ℝ → ℝ := fun x => a * (1 + (k * x ^ 2) ^ 3)
  let p : ℝ → ℝ := fun x => a * (1 + (1 + ρ) * (k * x ^ 2))
  let w := √(f t)
  let u := k * t ^ 2
  let L := 1 + ρ
  let D := 1 + L * u
  let q := 1 - u + u ^ 2
  obtain ⟨hp, dF, dE⟩ := real_sextic_arctangent_derivatives hρ hr hf
  change 0 < p t at hp
  have a0 : a ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hr.ne')
  have D0 : D ≠ 0 := right_ne_zero_of_mul hp.ne'
  have w0 : w ≠ 0 := (Real.sqrt_pos.2 hf).ne'
  have hw : w ^ 2 = a * (1 + u ^ 3) := Real.sq_sqrt hf.le
  have df : HasDerivAt f (6 * a * k * t * u ^ 2) t := by
    refine ((((((hasDerivAt_id' t).fun_pow 2).const_mul k).fun_pow 3).const_add 1).const_mul a).congr_deriv ?_
    dsimp only [u]; ring
  have dp : HasDerivAt p (2 * a * L * k * t) t := by
    refine (((((hasDerivAt_id' t).fun_pow 2).const_mul k).const_mul L).const_add 1 |>.const_mul a).congr_deriv ?_
    ring
  have dH : HasDerivAt (fun x => x * √(f x) / p x)
      ((D * (1 + 4 * u ^ 3) - 2 * L * u * (1 + u ^ 3)) / D ^ 2 * w⁻¹) t := by
    refine (((hasDerivAt_id' t).fun_mul ((Real.hasDerivAt_sqrt hf.ne').comp t df)).div dp hp.ne').congr_deriv ?_
    change ((1 * w + t * ((1 / (2 * w)) * (6 * a * k * t * u ^ 2))) * (a * D) -
      (t * w) * (2 * a * L * k * t)) / (a * D) ^ 2 = _
    field_simp [a0, D0, w0]
    rw [hw]
    dsimp only [D, u]
    ring
  refine (((dH.const_mul (e * L / 2)).sub (dE.const_mul (e * ρ))).add
    (dF.const_mul (c + e * (ρ - 1) / 2))).congr_deriv ?_
  change e * L / 2 * ((D * (1 + 4 * u ^ 3) - 2 * L * u * (1 + u ^ 3)) / D ^ 2 * w⁻¹) -
    e * ρ * (q / D ^ 2 * w⁻¹) + (c + e * (ρ - 1) / 2) * w⁻¹ = (c + e * u ^ 2) / w
  field_simp [D0, w0]
  dsimp only [D, L, q]
  ring_nf
  rw [show ρ ^ 3 = ρ * ρ ^ 2 by ring, hρ]
  ring

def sexticRatio : Expr := .app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))
def signedSexticCubeRoot : Expr := .app2 .mul
  (.app2 .mul sexticRatio (.pow (.app1 .abs sexticRatio) (.int (-1))))
  (.pow (.app1 .abs sexticRatio) (.pow (.int 3) (.int (-1))))
def sexticRho : Expr := .app2 .mul
  (.app2 .mul (.var "b") (.pow (.app1 .abs (.var "b")) (.int (-1)))) (.app2 .root (.int 3) (.int 2))
def realSexticR : Expr := .app2 .root
  (.app2 .mul (.app2 .mul (.var "a") sexticRho) signedSexticCubeRoot) (.int 2)
def realSexticP : Expr := .app2 .mul (.var "a")
  (.app2 .add (.int 1) (.app2 .mul signedSexticCubeRoot (.pow (.var "x") (.int 2))))

theorem real_sextic_constants {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    let z := b * a⁻¹
    let k := z * |z|⁻¹ * |z| ^ (3⁻¹ : ℝ)
    let ρ := b * |b|⁻¹ * √3
    k ^ 3 = z ∧ ρ ^ 2 = 3 ∧ 0 < a * ρ * k := by
  dsimp only
  let z := b * a⁻¹
  have hz : z ≠ 0 := mul_ne_zero hb (inv_ne_zero ha)
  have hp := abs_pos.mpr hz
  have k3 := (rpow_thirds hp).2.2.1
  have kpos := (rpow_thirds hp).2.2.2.2
  refine ⟨?_, ?_, ?_⟩
  · change (z * |z|⁻¹ * |z| ^ (3⁻¹ : ℝ)) ^ 3 = z
    rw [mul_pow, mul_pow, k3, inv_pow]
    rcases abs_choice z with h | h <;> rw [h] <;> field_simp [hz]
  · rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), inv_pow, sq_abs]
    field_simp [hb]
  · change 0 < a * (b * |b|⁻¹ * √3) * (z * |z|⁻¹ * |z| ^ (3⁻¹ : ℝ))
    have he : a * (b * |b|⁻¹ * √3) * (z * |z|⁻¹ * |z| ^ (3⁻¹ : ℝ)) =
        b ^ 2 * (|b|⁻¹ * √3 * |z|⁻¹ * |z| ^ (3⁻¹ : ℝ)) := by
      dsimp only [z]; field_simp [ha, abs_ne_zero.mpr hb, abs_ne_zero.mpr hz]
    rw [he]
    positivity

/-- Both real arctangent denominators are positive whenever the sextic is positive. -/
theorem real_sextic_radicands_pos {a k ρ t : ℝ} (hr : 0 < a * ρ * k)
    (hf : 0 < a * (1 + (k * t ^ 2) ^ 3)) :
    0 < a * (1 + k * t ^ 2) ∧ 0 < a * (1 + (1 + ρ) * (k * t ^ 2)) := by
  have hq : 0 < 1 - k * t ^ 2 + (k * t ^ 2) ^ 2 := by nlinarith [sq_nonneg (k * t ^ 2 - 1 / 2)]
  have hp : 0 < a * (1 + k * t ^ 2) := by
    apply (mul_pos_iff_of_pos_right hq).1
    convert hf using 1
    ring
  refine ⟨hp, ?_⟩
  have he : a * (1 + (1 + ρ) * (k * t ^ 2)) = a * (1 + k * t ^ 2) + (a * ρ * k) * t ^ 2 := by ring
  rw [he]
  exact add_pos_of_pos_of_nonneg hp (mul_nonneg hr.le (sq_nonneg _))

end OSR.Toolkit
