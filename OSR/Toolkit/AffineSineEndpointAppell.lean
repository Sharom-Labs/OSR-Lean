module

public import OSR.FractionalPower.Semantics
public import OSR.Toolkit.AppellF1
import OSR.FractionalPower.Functions
import OSR.Toolkit.WeightedCosecantAppell

@[expose] public section
noncomputable section

namespace OSR.Toolkit

open OSR.FractionalPower Filter Topology

/-- The sign of a nonzero real as an expression using only division and absolute value. -/
def quotientSign (x : ℝ) : ℝ := x / |x|

theorem quotientSign_sq {x : ℝ} (hx : x ≠ 0) : quotientSign x ^ 2 = 1 := by
  rw [quotientSign, div_pow, sq_abs, div_self (pow_ne_zero _ hx)]

theorem quotientSign_eventually_eq {u : ℝ → ℝ} {t : ℝ} (hu : ContinuousAt u t) (h : u t ≠ 0) :
    ∀ᶠ v in 𝓝 t, quotientSign (u v) = quotientSign (u t) := by
  rcases lt_or_gt_of_ne h with h | h
  · filter_upwards [hu.eventually_lt continuousAt_const h] with v hv
    simp [quotientSign, abs_of_neg h, abs_of_neg hv, h.ne, hv.ne]
  · filter_upwards [continuousAt_const.eventually_lt hu h] with v hv
    simp [quotientSign, abs_of_pos h, abs_of_pos hv, h.ne', hv.ne']

/-- The endpoint on the same side of the affine zero as `s`. Its affine value has the same sign. -/
theorem affine_sine_endpoint_ratio {a b s : ℝ} (hb : b ≠ 0) (hX : a + b*s ≠ 0)
    (hs : |s| < 1) :
    let d := quotientSign (b*(a+b*s))
    0 < 1-d*s ∧ 0 < 1+d*s ∧ 0 < (a+b*s)/(a+d*b) := by
  dsimp only
  let d := quotientSign (b*(a+b*s))
  have hd := quotientSign_sq (mul_ne_zero hb hX)
  have ha : |d| = 1 := by rw [← Real.sqrt_sq_eq_abs, hd, Real.sqrt_one]
  have hbds : |d*s| < 1 := by rwa [abs_mul, ha, one_mul]
  have ⟨h₁,h₂⟩ := abs_lt.mp hbds
  have h₃ : 0 < d*b*(a+b*s) := by
    rw [mul_assoc]; change 0 < (b*(a+b*s))/|b*(a+b*s)| * (b*(a+b*s))
    rw [div_mul_eq_mul_div, ← sq]
    exact div_pos (sq_pos_of_ne_zero (mul_ne_zero hb hX)) (abs_pos.mpr (mul_ne_zero hb hX))
  have h₄ : (a+b*s)*(a+d*b) = (a+b*s)^2 + d*b*(a+b*s)*(1-d*s) := by
    linear_combination b*s*(a+b*s)*hd
  refine ⟨by linarith, by linarith, ?_⟩
  have h₅ : 0 < (a+b*s)*(a+d*b) := by
    rw [h₄]; positivity
  have hA := right_ne_zero_of_mul h₅.ne'
  rw [show (a+b*s)/(a+d*b) = (a+b*s)*(a+d*b)/(a+d*b)^2 by field_simp]
  positivity

/-- Signed endpoint primitive. The multiplier keeps the sign of the original cosine power. -/
theorem hasDerivAt_affine_sine_endpoint {a b e f g p t : ℝ} {m : ℤ}
    (hf : f ≠ 0) (hb : b ≠ 0) (hX : a+b*Real.sin (e+f*t) ≠ 0)
    (hG : PowerExtension.real.powDefined (g*Real.cos (e+f*t)) p)
    (hB : ¬ IsNonpositiveInteger ((p+1)/2)) :
    let q := (p-1)/2
    let B := (p+1)/2
    let s := fun v => Real.sin (e+f*v)
    let c := fun v => Real.cos (e+f*v)
    let d := fun v => quotientSign (b*(a+b*s v))
    let j := fun v => quotientSign (c v)
    let A := fun v => a+d v*b
    let w := fun v => 1-d v*s v
    HasDerivAt (fun v => (-d v*j v*(g*j v)^p * (2:ℝ)^q * (A v)^(m:ℝ) / f) *
      (w v^B / B * realAppellF1 B (-q) (-(m:ℝ)) ((1/2)*w v) ((d v*b/A v)*w v)))
      ((g*c t)^p * (a+b*s t)^(m:ℝ)) t := by
  dsimp only
  let q := (p-1)/2
  let B := (p+1)/2
  let s := fun v => Real.sin (e+f*v)
  let c := fun v => Real.cos (e+f*v)
  let d := quotientSign (b*(a+b*s t))
  let j := quotientSign (c t)
  let A := a+d*b
  let w := fun v => 1-d*s v
  change a+b*s t ≠ 0 at hX
  change PowerExtension.real.powDefined (g*c t) p at hG
  change ¬ IsNonpositiveInteger B at hB
  have hc := right_ne_zero_of_mul (PowerDerivativeLaws.real.ne_zero _ _ hG)
  have hphase : HasDerivAt (fun v : ℝ => e+f*v) f t := by
    convert ((hasDerivAt_id t).const_mul f).const_add e using 1 <;> simp [add_comm]
  have hs : HasDerivAt s (Real.cos (e+f*t)*f) t := (Real.hasDerivAt_sin _).comp t hphase
  have hs' : |s t| < 1 := by
    have h := Real.sin_sq_add_cos_sq (e+f*t)
    change s t ^ 2 + c t ^ 2 = 1 at h
    nlinarith [sq_pos_of_ne_zero hc, sq_abs (s t), abs_nonneg (s t)]
  obtain ⟨hw₀,hw₂,hA⟩ := affine_sine_endpoint_ratio hb hX hs'
  change 0 < w t at hw₀
  change 0 < 1+d*s t at hw₂
  change 0 < (a+b*s t)/A at hA
  have hA₀ : A ≠ 0 := by intro h; simp [h] at hA
  have hd := quotientSign_sq (mul_ne_zero hb hX)
  have hj := quotientSign_sq hc
  have hw' : HasDerivAt w (-(d*(c t*f))) t := (hs.const_mul d).const_sub 1
  have hfirst : 1-(1/2)*w t = (1+d*s t)/2 := by dsimp [w]; ring
  have hsecond : 1-(d*b/A)*w t = (a+b*s t)/A := by
    dsimp only [w]; field_simp [hA₀]; dsimp only [A]; linear_combination b*s t*hd
  have hF := hasDerivAt_appellF1_linear (b := -q) (c := -(m:ℝ)) hw₀ hB
    (show (1/2)*w t < 1 by linarith) (show (d*b/A)*w t < 1 by linarith)
  have hn : ∀ᶠ v in 𝓝 t, quotientSign (b*(a+b*s v)) = d ∧ quotientSign (c v) = j :=
    (quotientSign_eventually_eq (u := fun v => b*(a+b*s v)) (t := t) (by fun_prop) (mul_ne_zero hb hX)).and
      (quotientSign_eventually_eq (u := c) (by fun_prop) hc)
  refine (((hF.comp t hw').const_mul (-d*j*(g*j)^p * (2:ℝ)^q * A^(m:ℝ) / f)).congr_deriv ?_).congr_of_eventuallyEq ?_
  · simp only [neg_neg, hsecond, hfirst, show B-1=q by dsimp [B,q]; ring]
    have hW : w t * (1+d*s t) = c t^2 := by
      dsimp only [w]; linear_combination -(s t)^2 * hd - Real.sin_sq_add_cos_sq (e+f*t)
    have hPow : (2:ℝ)^q * (w t^q * ((1+d*s t)/2)^q) = |c t|^(p-1) := by
      rw [← Real.mul_rpow hw₀.le (by positivity), ← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (by positivity)]
      rw [show 2 * (w t * ((1+d*s t)/2)) = c t^2 by linear_combination hW]
      rw [← sq_abs, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
      congr 1
      push_cast
      dsimp [q]
      ring
    have hInt : A^(m:ℝ) * ((a+b*s t)/A)^(m:ℝ) = (a+b*s t)^(m:ℝ) := by
      rw [Real.rpow_intCast, Real.rpow_intCast, Real.rpow_intCast, ← mul_zpow, mul_div_cancel₀ _ hA₀]
    have hjc : j * c t = |c t| := by
      change c t / |c t| * c t = |c t|
      have hh := abs_pos.mpr hc
      rw [div_mul_eq_mul_div, ← sq, ← sq_abs, pow_two, mul_div_cancel_right₀ _ hh.ne']
    have hcj : j * |c t| = c t := div_mul_cancel₀ _ (abs_ne_zero.mpr hc)
    have hGC : (g*c t)^p = (g*j)^p * |c t|^p := by
      have hh : PowerExtension.real.powDefined (g*j) p := by
        rcases hG with h | ⟨hn,hm⟩
        · exact .inl (pos_of_mul_pos_left (show 0 < (g*j)*|c t| by rwa [mul_assoc,hcj]) (abs_nonneg _))
        · exact .inr ⟨by intro he; apply hn; rw [← hcj, ← mul_assoc,he,zero_mul],hm⟩
      have H := PowerAlgebraLaws.real.mul_base |c t| (g*j) p
        (.inr (show 0 < |c t| from abs_pos.mpr hc)) (by rwa [mul_comm |c t|, mul_assoc,hcj]) hh
      rw [mul_comm |c t| (g*j),mul_assoc,hcj] at H
      exact H.2.trans (mul_comm _ _)
    change _ = (g*c t)^p * (a+b*s t)^(m:ℝ)
    rw [hGC, show |c t|^p = |c t|^(p-1)*|c t| by
      rw [← Real.rpow_add_one (abs_ne_zero.mpr hc)]; congr 1; ring, ← hPow, ← hjc, ← hInt]
    rw [div_mul_eq_mul_div, div_eq_iff hf]
    change d^2 = 1 at hd
    linear_combination j*c t*(g*j)^p*(2:ℝ)^q*A^(m:ℝ)*w t^q*((1+d*s t)/2)^q*((a+b*s t)/A)^(m:ℝ)*f*hd
  · filter_upwards [hn] with v ⟨hv,hv'⟩
    change _ = _
    rw [hv,hv']
    rfl

end OSR.Toolkit
