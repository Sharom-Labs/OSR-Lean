module

public import OSR.Heads.EllipticF
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

@[expose] public section
noncomputable section

namespace OSR.Toolkit

open OSR.Heads

private theorem octic_factor {α β t : ℝ} (h₁ : α + β = 1) (h₂ : α * β = 1 / 8) :
    ((1 + t ^ 2) ^ 2 - 4 * α * t ^ 2) * ((1 + t ^ 2) ^ 2 - 4 * β * t ^ 2) = 1 + t ^ 8 := by
  calc
    _ = (1 + t ^ 2) ^ 4 - 4 * (α + β) * t ^ 2 * (1 + t ^ 2) ^ 2 + 16 * (α * β) * t ^ 4 := by ring
    _ = _ := by rw [h₁, h₂]; ring

/-- An arcsine coordinate with bounded argument integrates the difference of the two weights. -/
theorem hasDerivAt_elliptic_octic_sub_real {α β t : ℝ} (hα : α < 1) (hβ : 0 < β)
    (hβα : β < α) (h₁ : α + β = 1) (h₂ : α * β = 1 / 8) :
    let q := 2 * √α
    let w := fun x : ℝ => q * x / (1 + x ^ 2)
    |w t| < 1 ∧ HasDerivAt (fun x => q⁻¹ * realEllipticF (Real.arcsin (w x)) (β / α))
      ((1 - t ^ 2) / √(1 + t ^ 8)) t := by
  dsimp only
  let q := 2 * √α
  let w := fun x : ℝ => q * x / (1 + x ^ 2)
  let p := 1 + t ^ 2
  let m := β / α
  have hα₀ := hβ.trans hβα
  have hp : 0 < p := by dsimp [p]; positivity
  have hq : 0 < q := by dsimp [q]; positivity
  have hq₂ : q ^ 2 = 4 * α := by dsimp [q]; rw [mul_pow, Real.sq_sqrt hα₀.le]; norm_num
  have hm : m < 1 := (div_lt_one hα₀).2 hβα
  have A : 0 < p ^ 2 - 4 * α * t ^ 2 := by
    rcases eq_or_ne t 0 with rfl | ht
    · norm_num [p]
    · have : 0 < 4 * (1 - α) * t ^ 2 := mul_pos (by linarith) (sq_pos_of_ne_zero ht)
      dsimp [p]; nlinarith [sq_nonneg (1 - t ^ 2)]
  have hw : 1 - w t ^ 2 = (p ^ 2 - 4 * α * t ^ 2) / p ^ 2 := by
    change 1 - (q * t / p) ^ 2 = _
    rw [div_pow, mul_pow, hq₂]; field_simp
  have hw' : 1 - m * w t ^ 2 = (p ^ 2 - 4 * β * t ^ 2) / p ^ 2 := by
    change 1 - β / α * (q * t / p) ^ 2 = _
    rw [div_pow, mul_pow, hq₂]; field_simp
  have hw₀ : 0 < 1 - w t ^ 2 := by rw [hw]; positivity
  have hwt : |w t| < 1 := abs_lt.2 (by constructor <;> nlinarith [sq_nonneg (w t + 1), sq_nonneg (w t - 1)])
  have dW : HasDerivAt w (q * (1 - t ^ 2) / p ^ 2) t := by
    have dp := ((hasDerivAt_id' t).fun_pow 2).const_add 1
    refine (((hasDerivAt_id' t).const_mul q).div dp hp.ne').congr_deriv ?_
    change (q * 1 * p - (q * t) * (2 * t ^ 1 * 1)) / p ^ 2 = _
    dsimp only [p]; ring
  have dφ := (Real.hasDerivAt_arcsin (abs_lt.1 hwt).1.ne' (abs_lt.1 hwt).2.ne).comp t dW
  have dF := hasDerivAt_realEllipticF (realEllipticDomain_of_lt_one hm (Real.arcsin (w t)))
  have d := (dF.comp t dφ).const_mul q⁻¹
  refine ⟨hwt, d.congr_deriv ?_⟩
  rw [Real.sin_arcsin (abs_lt.1 hwt).1.le (abs_lt.1 hwt).2.le]
  have wk : 0 < 1 - m * w t ^ 2 := (realEllipticDomain_of_lt_one hm (Real.arcsin (w t))).pos |> fun h => by
    rwa [Real.sin_arcsin (abs_lt.1 hwt).1.le (abs_lt.1 hwt).2.le] at h
  have hv : √(1 - m * w t ^ 2) * √(1 - w t ^ 2) = √(1 + t ^ 8) / p ^ 2 := by
    rw [← Real.sqrt_mul wk.le, hw', hw, div_mul_div_comm, mul_comm (p ^ 2 - 4 * β * t ^ 2),
      octic_factor h₁ h₂ (t := t), Real.sqrt_div (by positivity), ← pow_add, show 2 + 2 = 2 * 2 by decide,
      pow_mul, Real.sqrt_sq (by positivity : 0 ≤ p ^ 2)]
  change q⁻¹ * ((√(1 - m * w t ^ 2))⁻¹ * ((1 / √(1 - w t ^ 2)) * (q * (1 - t ^ 2) / p ^ 2))) = _
  rw [one_div, ← mul_assoc (√(1 - m * w t ^ 2))⁻¹, ← mul_inv, hv]
  field_simp [hq.ne', hp.ne', Real.sqrt_ne_zero'.2 (by positivity : 0 < 1 + t ^ 8)]

/-- The half-angle denominator stays positive on the whole real line. -/
theorem octic_half_angle_pos {α : ℝ} (hα : 0 < α) (t : ℝ) :
    let A := 1 - t ^ 2
    let N := 2 * √α * t
    let T := √(A ^ 2 + N ^ 2)
    0 < T ^ 2 ∧ 0 < T + A := by
  dsimp only
  rcases eq_or_ne t 0 with rfl | ht
  · norm_num
  let A := 1 - t ^ 2
  let N := 2 * √α * t
  let T := √(A ^ 2 + N ^ 2)
  have hz : N ≠ 0 := mul_ne_zero (by positivity : 2 * √α ≠ 0) ht
  have hP : 0 < A ^ 2 + N ^ 2 := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hz)
  have hT : 0 < T := Real.sqrt_pos.2 hP
  have hs : T ^ 2 = A ^ 2 + N ^ 2 := Real.sq_sqrt hP.le
  change 0 < T ^ 2 ∧ 0 < T + A
  refine ⟨sq_pos_of_pos hT, ?_⟩
  by_contra! hn
  have hh := mul_nonneg (show 0 ≤ -A - T by linarith) (show 0 ≤ -A + T by linarith)
  nlinarith [sq_pos_of_ne_zero hz]

/-- The doubled half-angle is defined even where the reciprocal coordinate has poles. -/
theorem hasDerivAt_elliptic_octic_add_real {α β t : ℝ} (hβ : 0 < β) (hβα : β < α)
    (h₁ : α + β = 1) (h₂ : α * β = 1 / 8) :
    let q := 2 * √α
    let A := fun x : ℝ => 1 - x ^ 2
    let N := fun x : ℝ => q * x
    let T := fun x => √(A x ^ 2 + N x ^ 2)
    let φ := fun x => 2 * Real.arctan (N x / (T x + A x))
    HasDerivAt (fun x => q⁻¹ * realEllipticF (φ x) ((α - β) / α))
      ((1 + t ^ 2) / √(1 + t ^ 8)) t := by
  dsimp only
  let q := 2 * √α
  let A := fun x : ℝ => 1 - x ^ 2
  let N := fun x : ℝ => q * x
  let T := fun x => √(A x ^ 2 + N x ^ 2)
  let H := fun x => T x + A x
  let w := fun x => N x / H x
  let φ := fun x => 2 * Real.arctan (w x)
  let m := (α - β) / α
  have hα := hβ.trans hβα
  have hq : 0 < q := by dsimp [q]; positivity
  have hq₂ : q ^ 2 = 4 * α := by dsimp [q]; rw [mul_pow, Real.sq_sqrt hα.le]; norm_num
  have hm : m < 1 := (div_lt_one hα).2 (sub_lt_self _ hβ)
  obtain ⟨hT₂, hH⟩ := octic_half_angle_pos hα t
  change 0 < T t ^ 2 at hT₂
  change 0 < H t at hH
  have hT : 0 < T t := lt_of_le_of_ne (Real.sqrt_nonneg _) fun hz => hT₂.ne' (by rw [← hz]; norm_num)
  have hP : 0 < A t ^ 2 + N t ^ 2 := Real.sqrt_pos.1 hT
  have hs : T t ^ 2 = A t ^ 2 + N t ^ 2 := Real.sq_sqrt hP.le
  have hDen : H t ^ 2 + N t ^ 2 = 2 * T t * H t := by dsimp only [H]; nlinarith only [hs]
  have hDen' : 1 + w t ^ 2 = 2 * T t / H t := by
    change 1 + (N t / H t) ^ 2 = _
    field_simp [hH.ne']; linarith only [hDen]
  have dA : HasDerivAt A (-2 * t) t := by
    exact (((hasDerivAt_id' t).fun_pow 2).const_sub 1).congr_deriv (by simp)
  have dN : HasDerivAt N q t := by simpa [N] using (hasDerivAt_id' t).const_mul q
  have dT : HasDerivAt T ((A t * (-2 * t) + N t * q) / T t) t := by
    have dP := (dA.fun_pow 2).fun_add (dN.fun_pow 2)
    refine ((Real.hasDerivAt_sqrt hP.ne').comp t dP).congr_deriv ?_
    change 1 / (2 * T t) * (2 * A t ^ 1 * (-2 * t) + 2 * N t ^ 1 * q) = _
    field_simp [hT.ne']
  have dW : HasDerivAt w (q * (1 + t ^ 2) / (T t * H t)) t := by
    refine (dN.div (dT.fun_add dA) hH.ne').congr_deriv ?_
    change (q * H t - N t * ((A t * (-2 * t) + N t * q) / T t + -2 * t)) / H t ^ 2 = _
    field_simp [hT.ne', hH.ne']
    calc
      _ = q * (T t ^ 2 - N t ^ 2) + (q * A t + 2 * t * N t) * T t + 2 * t * N t * A t := by
        dsimp only [H]; ring
      _ = _ := by rw [hs]; dsimp only [H, A, N]; ring
  have dφ : HasDerivAt φ (q * (1 + t ^ 2) / T t ^ 2) t := by
    have d := ((Real.hasDerivAt_arctan (w t)).comp t dW).const_mul (2 : ℝ)
    refine d.congr_deriv ?_
    rw [hDen']; field_simp [hT.ne', hH.ne']
  have hSin : Real.sin (φ t) = N t / T t := by
    dsimp only [φ]
    rw [Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
    have hz : √(1 + w t ^ 2) ≠ 0 := Real.sqrt_ne_zero'.2 (by positivity)
    calc
      _ = 2 * w t / (1 + w t ^ 2) := by
        field_simp [hz]
        rw [Real.sq_sqrt (by positivity : 0 ≤ 1 + w t ^ 2)]
      _ = _ := by rw [hDen']; dsimp only [w]; field_simp [hH.ne', hT.ne']
  have hx := (realEllipticDomain_of_lt_one hm (φ t)).pos
  have hProd : (1 - m * Real.sin (φ t) ^ 2) * (T t ^ 2) ^ 2 = 1 + t ^ 8 := by
    rw [hSin, div_pow]
    have hS : T t ^ 2 = (1 + t ^ 2) ^ 2 - 4 * β * t ^ 2 := by
      rw [hs]; dsimp only [N, A]; rw [mul_pow, hq₂, show α = 1 - β by linarith]; ring
    have hK : (1 - m * (N t ^ 2 / T t ^ 2)) * T t ^ 2 = (1 + t ^ 2) ^ 2 - 4 * α * t ^ 2 := by
      rw [sub_mul, one_mul, mul_assoc, div_mul_cancel₀ _ hT₂.ne', hS]
      dsimp only [N, m]; rw [mul_pow, hq₂]; field_simp [hα.ne']; ring
    rw [sq (T t ^ 2), ← mul_assoc, hK, hS]; exact octic_factor h₁ h₂
  have hv : √(1 - m * Real.sin (φ t) ^ 2) * T t ^ 2 = √(1 + t ^ 8) := by
    rw [← Real.sqrt_sq hT₂.le, ← Real.sqrt_mul hx.le, hProd]
  have dF := hasDerivAt_realEllipticF (realEllipticDomain_of_lt_one hm (φ t))
  have d := (dF.comp t dφ).const_mul q⁻¹
  refine d.congr_deriv ?_
  rw [← hv]
  field_simp [hq.ne', hT.ne', Real.sqrt_ne_zero'.2 hx]

def octicAlpha : ℝ := (1 + √2 / 2) / 2

def octicBeta : ℝ := (1 - √2 / 2) / 2

theorem octic_parameters : 0 < octicBeta ∧ octicBeta < octicAlpha ∧ octicAlpha < 1 ∧
    octicAlpha + octicBeta = 1 ∧ octicAlpha * octicBeta = 1 / 8 := by
  have hs : (√(2 : ℝ)) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h₀ : 0 < √(2 : ℝ) := by positivity
  have h₂ : √(2 : ℝ) < 2 := by nlinarith
  unfold octicAlpha octicBeta
  refine ⟨by linarith, by linarith, by linarith, by ring, by nlinarith⟩

/-- The sum and difference coordinates give arbitrary constant and quadratic weights. -/
theorem hasDerivAt_elliptic_octic_weighted_real {a b k c d t : ℝ} (ha : 0 < a) (hk : 0 < k)
    (hb : a * k ^ 8 = b) :
    let α := octicAlpha
    let β := octicBeta
    let q := 2 * √α
    let y := fun x : ℝ => k * x
    let A := fun x => 1 - y x ^ 2
    let N := fun x => q * y x
    let T := fun x => √(A x ^ 2 + N x ^ 2)
    let φ := fun x => 2 * Real.arctan (N x / (T x + A x))
    let ψ := fun x => Real.arcsin (N x / (1 + y x ^ 2))
    let scale := (2 * q * k * √a)⁻¹
    HasDerivAt (fun x => scale * ((c + d / k ^ 2) * realEllipticF (φ x) ((α - β) / α) +
      (c - d / k ^ 2) * realEllipticF (ψ x) (β / α)))
      ((c + d * t ^ 2) / √(a + b * t ^ 8)) t := by
  dsimp only
  obtain ⟨hβ, hβα, hα, h₁, h₂⟩ := octic_parameters
  let q := 2 * √octicAlpha
  have hq : 0 < q := by dsimp [q]; have := hβ.trans hβα; positivity
  have hka : 0 < √a := Real.sqrt_pos.2 ha
  have dy : HasDerivAt (fun x => k * x) k t := by simpa using (hasDerivAt_id' t).const_mul k
  have d₁ := (hasDerivAt_elliptic_octic_add_real (t := k * t) hβ hβα h₁ h₂).comp t dy
  have d₂ := (hasDerivAt_elliptic_octic_sub_real (t := k * t) hα hβ hβα h₁ h₂).2.comp t dy
  have D := ((d₁.const_mul (c + d / k ^ 2)).add (d₂.const_mul (c - d / k ^ 2))).const_mul (2 * k * √a)⁻¹
  refine (D.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun x => ?_)
  · have hf : a + b * t ^ 8 = a * (1 + (k * t) ^ 8) := by rw [← hb, mul_pow]; ring
    rw [hf, Real.sqrt_mul ha.le]
    field_simp [hk.ne', hka.ne', Real.sqrt_ne_zero'.2 (by positivity : 0 < 1 + (k * t) ^ 8)]
    ring
  · simp only [Function.comp_apply, Pi.add_apply, mul_inv]
    ring

end OSR.Toolkit
