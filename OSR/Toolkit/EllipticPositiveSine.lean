module

public import OSR.Heads.EllipticPi
public import OSR.Toolkit.EllipticReal

@[expose] public section
noncomputable section

/-! # Real elliptic forms through the turning point of a positive sine -/

namespace OSR.Toolkit

open Heads

/-- The signed amplitude has no fold at a maximum of the sine. -/
def positiveSineAmplitude (θ : ℝ) : ℝ := Real.arcsin (-Real.cos θ / (1 + Real.sin θ))

/-- The amplitude square, the strict arcsine domain, and its derivative. -/
theorem positive_sine_amplitude {θ : ℝ} (hs : 0 < Real.sin θ) :
    Real.sin (positiveSineAmplitude θ) ^ 2 = (1 - Real.sin θ) / (1 + Real.sin θ) ∧
    HasDerivAt positiveSineAmplitude (√(2 * Real.sin θ * (1 + Real.sin θ)))⁻¹ θ := by
  let w := fun x : ℝ => -Real.cos x / (1 + Real.sin x)
  let s := Real.sin θ
  let c := Real.cos θ
  have hp : 0 < 1 + s := by linarith [hs]
  have hs2 : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  have hq : w θ ^ 2 = (1 - s) / (1 + s) := by
    change (-c / (1 + s)) ^ 2 = _
    field_simp
    linear_combination hs2
  have hV : 1 - w θ ^ 2 = 2 * s / (1 + s) := by rw [hq]; field_simp; ring
  have hpV : 0 < 1 - w θ ^ 2 := hV ▸ div_pos (by positivity) hp
  have hw : HasDerivAt w (1 + s)⁻¹ θ := by
    refine (((Real.hasDerivAt_cos θ).neg.div ((Real.hasDerivAt_sin θ).const_add 1) hp.ne').congr_deriv ?_)
    change (-(-s) * (1 + s) - (-c) * c) / (1 + s) ^ 2 = _
    field_simp
    linear_combination hs2
  have hh := hasDerivAt_arcsin_of_sq hw rfl hpV
  have bounds := neg_one_le_and_le_one_of_sq_eq (rfl : w θ ^ 2 = w θ ^ 2) hpV.le
  refine ⟨by unfold positiveSineAmplitude; rw [show (-Real.cos θ / (1 + Real.sin θ)) = w θ from rfl,
    Real.sin_arcsin bounds.1 bounds.2, hq], hh.congr_deriv ?_⟩
  have hr : √(2 * s * (1 + s)) = (1 + s) * √(2 * s / (1 + s)) := by
    have e : 2 * s * (1 + s) = (1 + s) ^ 2 * (2 * s / (1 + s)) := by field_simp
    rw [e, Real.sqrt_mul (sq_nonneg (1 + s)), Real.sqrt_sq hp.le]
  rw [hV, hr, mul_inv_rev]

/-- The Legendre square for an affine positive-sine radicand. -/
theorem positive_sine_elliptic_square {a b θ : ℝ} (hs : 0 < Real.sin θ) (ha : 0 < a + b) :
    1 - ((b - a) / (a + b)) * Real.sin (positiveSineAmplitude θ) ^ 2 =
      2 * (a + b * Real.sin θ) / ((a + b) * (1 + Real.sin θ)) := by
  rw [(positive_sine_amplitude hs).1]
  have hp : 0 < 1 + Real.sin θ := by linarith
  field_simp
  ring

/-- On the signed amplitude the real elliptic square is positive along the whole segment. -/
theorem positive_sine_elliptic_domain {a b θ : ℝ} (hA : 0 < a + b) (hs : 0 < Real.sin θ)
    (hr : 0 < a + b * Real.sin θ) :
    RealEllipticDomain (positiveSineAmplitude θ) ((b - a) / (a + b)) := by
  apply realEllipticDomain_of_abs_le (φ := positiveSineAmplitude θ) (Real.neg_pi_div_two_le_arcsin _) (Real.arcsin_le_pi_div_two _)
  rw [positive_sine_elliptic_square hs hA]
  exact div_pos (mul_pos two_pos hr) (mul_pos hA (by linarith))

/-- The common first-kind derivative, with a signed amplitude that also works where `cos θ = 0`. -/
theorem hasDerivAt_ellipticF_positive_sine_of_anchor {a b θ : ℝ} (hA : 0 < a + b)
    (hs : 0 < Real.sin θ) (hr : 0 < a + b * Real.sin θ) :
    HasDerivAt (fun θ => realEllipticF (positiveSineAmplitude θ) ((b - a) / (a + b)))
      (√(a + b) / (2 * √(Real.sin θ) * √(a + b * Real.sin θ))) θ := by
  refine (hasDerivAt_realEllipticF_comp (positive_sine_elliptic_domain hA hs hr) (positive_sine_amplitude hs).2
    (positive_sine_elliptic_square hs hA)).congr_deriv ?_
  let s := Real.sin θ
  let R := a + b * s
  have hV : 0 < 1 + s := by linarith [hs]
  change (√(2 * R / ((a + b) * (1 + s))))⁻¹ * (√(2 * s * (1 + s)))⁻¹ = _
  rw [← mul_inv, ← Real.sqrt_mul (by positivity : 0 ≤ 2 * R / ((a + b) * (1 + s)))]
  have he : (2 * R / ((a + b) * (1 + s))) * (2 * s * (1 + s)) = (4 * s * R) / (a + b) := by
    field_simp
    ring
  have h4 : √(4 : ℝ) = 2 := by
    convert Real.sqrt_sq (show (0 : ℝ) ≤ 2 by norm_num) using 1; norm_num
  rw [he, Real.sqrt_div (by positivity : 0 ≤ 4 * s * R), Real.sqrt_mul (by positivity : 0 ≤ 4 * s),
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), h4, inv_div]

/-- First-kind derivative when the constant term of the radicand is positive. -/
theorem hasDerivAt_ellipticF_positive_sine {a b θ : ℝ} (_ha : 0 < a) (hA : 0 < a + b)
    (hs : 0 < Real.sin θ) (hr : 0 < a + b * Real.sin θ) :
    HasDerivAt (fun θ => realEllipticF (positiveSineAmplitude θ) ((b - a) / (a + b)))
      (√(a + b) / (2 * √(Real.sin θ) * √(a + b * Real.sin θ))) θ :=
  hasDerivAt_ellipticF_positive_sine_of_anchor hA hs hr

/-- Weighting the first-kind derivative by the sine is a difference of third and first kinds. -/
theorem hasDerivAt_ellipticPi_weight_positive_sine {a b θ : ℝ} (ha : 0 < a) (hA : 0 < a + b)
    (hs : 0 < Real.sin θ) (hr : 0 < a + b * Real.sin θ) :
    HasDerivAt (fun θ => 2 * realEllipticPi (-1) (positiveSineAmplitude θ) ((b - a) / (a + b)) -
      realEllipticF (positiveSineAmplitude θ) ((b - a) / (a + b)))
      (√(a + b) * √(Real.sin θ) / (2 * √(a + b * Real.sin θ))) θ := by
  let s := Real.sin θ
  have h1 : 0 < 1 + s := by linarith [hs]
  have hm : (b - a) / (a + b) < 1 := (div_lt_one hA).2 (by linarith)
  have hn : 1 - (-1) * Real.sin (positiveSineAmplitude θ) ^ 2 = 2 / (1 + s) := by
    rw [(positive_sine_amplitude hs).1]
    change 1 - (-1) * ((1 - s) / (1 + s)) = _
    field_simp
    ring
  have hd : RealEllipticPiDomain (-1) (positiveSineAmplitude θ) ((b - a) / (a + b)) :=
    ⟨realEllipticDomain_of_lt_one hm _, hn.symm ▸ div_ne_zero two_ne_zero h1.ne', by norm_num⟩
  have hf := hasDerivAt_ellipticF_positive_sine ha hA hs hr
  have hp := hasDerivAt_realEllipticPi_comp hd (positive_sine_amplitude hs).2 (positive_sine_elliptic_square hs hA) hn
  have he := (hasDerivAt_realEllipticF_comp (realEllipticDomain_of_lt_one hm _) (positive_sine_amplitude hs).2
    (positive_sine_elliptic_square hs hA)).unique hf
  rw [mul_assoc, he] at hp
  refine ((hp.const_mul 2).sub hf).congr_deriv ?_
  let K := √(a + b) / (2 * √s * √(a + b * s))
  change 2 * ((2 / (1 + s))⁻¹ * K) - K = √(a + b) * √s / (2 * √(a + b * s))
  calc
    _ = s * K := by field_simp; ring
    _ = (√s) ^ 2 * K := by rw [Real.sq_sqrt hs.le]
    _ = _ := by
      dsimp only [K]
      field_simp [(Real.sqrt_pos.2 hs).ne']

end OSR.Toolkit
