module

public import OSR.Toolkit.EllipticPositiveSine
import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section
noncomputable section

/-! # Real sine-root forms with an affine pole

Anchor the elliptic amplitude at `sin θ = 1` if `a+b > 0`; otherwise anchor it at `sin θ = 0`.
The real third-kind head permits a pole between the anchor and the endpoint; only the endpoint
must avoid the pole. The square-root radicand must stay positive along the segment.
-/

namespace OSR.Toolkit

open Heads Filter Topology

private theorem hasDerivAt_ellipticPi_ratio {φ : ℝ → ℝ} {m n θ φ' K : ℝ}
    (hφ : HasDerivAt φ φ' θ) (hF : HasDerivAt (fun θ => realEllipticF (φ θ) m) K θ)
    (hD : RealEllipticDomain (φ θ) m) (hn : n ≠ 1) (hp : 1 - n * Real.sin (φ θ) ^ 2 ≠ 0) :
    HasDerivAt (fun θ => realEllipticPi n (φ θ) m) ((1 - n * Real.sin (φ θ) ^ 2)⁻¹ * K) θ := by
  have hPi := hasDerivAt_realEllipticPi_comp ⟨hD, hp, fun h => (hn h).elim⟩ hφ rfl rfl
  have he := (hasDerivAt_realEllipticF_comp hD hφ rfl).unique hF
  rwa [mul_assoc, he] at hPi

/-- The endpoint pole factor and the real head domains for the chart anchored at the maximum. -/
theorem sine_maximum_pole_domains {a b c d θ : ℝ} (hA : 0 < a + b) (hC : c + d ≠ 0)
    (hn : (d - c) / (c + d) ≠ 1) (hs : 0 < Real.sin θ) (hr : 0 < a + b * Real.sin θ)
    (hp : c + d * Real.sin θ ≠ 0) :
    let φ := positiveSineAmplitude θ
    let m := (b - a) / (a + b)
    let n := (d - c) / (c + d)
    RealEllipticPiDomain n φ m ∧
      1 - n * Real.sin φ ^ 2 = 2 * (c + d * Real.sin θ) / ((c + d) * (1 + Real.sin θ)) := by
  have h1 : 0 < 1 + Real.sin θ := by linarith
  dsimp only
  have he : 1 - (d - c) / (c + d) * Real.sin (positiveSineAmplitude θ) ^ 2 =
      2 * (c + d * Real.sin θ) / ((c + d) * (1 + Real.sin θ)) := by
    rw [(positive_sine_amplitude hs).1]
    field_simp [hC, h1.ne']
    ring
  refine ⟨⟨positive_sine_elliptic_domain hA hs hr, ?_, fun h => (hn h).elim⟩, he⟩
  rw [he]
  exact div_ne_zero (mul_ne_zero two_ne_zero hp) (mul_ne_zero hC h1.ne')

/-- Weighted primitive using the amplitude anchored at the maximum. -/
theorem hasDerivAt_elliptic_sine_pole_maximum {a b c d θ : ℝ} (hA : 0 < a + b) (hC : c + d ≠ 0)
    (hN : d - c ≠ 0) (hn : (d - c) / (c + d) ≠ 1) (hs : 0 < Real.sin θ)
    (hr : 0 < a + b * Real.sin θ) (hp : c + d * Real.sin θ ≠ 0) :
    let m := (b - a) / (a + b)
    let n := (d - c) / (c + d)
    HasDerivAt (fun θ => (2 / (√(a + b) * (c + d))) *
      (realEllipticF (positiveSineAmplitude θ) m / n + (1 - n⁻¹) * realEllipticPi n (positiveSineAmplitude θ) m))
      (√(Real.sin θ) / (√(a + b * Real.sin θ) * (c + d * Real.sin θ))) θ := by
  let m := (b - a) / (a + b)
  let n := (d - c) / (c + d)
  let s := Real.sin θ
  let L := c + d * s
  let K := √(a + b) / (2 * √s * √(a + b * s))
  have hn0 : n ≠ 0 := div_ne_zero hN hC
  have ⟨hd, he⟩ := sine_maximum_pole_domains hA hC hn hs hr hp
  have hf := hasDerivAt_ellipticF_positive_sine_of_anchor hA hs hr
  have hPi := hasDerivAt_ellipticPi_ratio (positive_sine_amplitude hs).2 hf hd.1 hn hd.2.1
  change HasDerivAt (fun θ => realEllipticPi n (positiveSineAmplitude θ) m) _ θ at hPi
  rw [he] at hPi
  refine (((hf.div_const n).add (hPi.const_mul (1 - n⁻¹))).const_mul _).congr_deriv ?_
  change 2 / (√(a + b) * (c + d)) * (K / n + (1 - n⁻¹) * ((2 * L / ((c + d) * (1 + s)))⁻¹ * K)) = _
  have h1 : 0 < 1 + s := by linarith [hs]
  have e : K / n + (1 - n⁻¹) * ((2 * L / ((c + d) * (1 + s)))⁻¹ * K) =
      (s * (c + d) / L) * K := by
    dsimp only [n, L]
    have hp' : c + d * s ≠ 0 := hp
    field_simp [hC, hN, hp', h1.ne']
    ring
  rw [e, show s * (c + d) = √s ^ 2 * (c + d) by rw [Real.sq_sqrt hs.le]]
  change 2 / (√(a + b) * (c + d)) * ((√s ^ 2 * (c + d) / L) * K) = √s / (√(a + b * s) * L)
  have hL : L ≠ 0 := hp
  have hR : √(a + b * s) ≠ 0 := (Real.sqrt_pos.2 hr).ne'
  dsimp only [K]
  field_simp [hC, hL, (Real.sqrt_pos.2 hs).ne', hR, (Real.sqrt_pos.2 hA).ne']

/-- The zero-anchor argument is well defined between consecutive zeros of the sine. -/
def zeroSineArgument (θ : ℝ) : ℝ := √(2 * Real.sin θ / (1 + Real.sin θ))

def zeroSineAmplitude (θ : ℝ) : ℝ := Real.arcsin (zeroSineArgument θ)

private theorem zero_sine_sq {θ : ℝ} (hs : 0 < Real.sin θ) :
    zeroSineArgument θ ^ 2 = 2 * Real.sin θ / (1 + Real.sin θ) :=
  Real.sq_sqrt (div_pos (mul_pos two_pos hs) (by linarith)).le

private theorem zero_sine_complement {θ : ℝ} (hs : 0 < Real.sin θ) :
    1 - zeroSineArgument θ ^ 2 = (1 - Real.sin θ) / (1 + Real.sin θ) := by
  rw [zero_sine_sq hs]
  have hp : 0 < 1 + Real.sin θ := by linarith
  field_simp
  ring

/-- Real inverse-sine bounds for the complementary chart. -/
theorem zero_sine_argument_bounds {θ : ℝ} (hs : 0 < Real.sin θ) (hs1 : Real.sin θ < 1) :
    -1 ≤ zeroSineArgument θ ∧ zeroSineArgument θ ≤ 1 :=
  neg_one_le_and_le_one_of_sq_eq rfl (by rw [zero_sine_complement hs]; positivity)

private theorem zero_sine_elliptic_square {a b θ : ℝ} (ha : a ≠ 0) (hs : 0 < Real.sin θ)
    (hs1 : Real.sin θ < 1) :
    1 - ((a - b) / (2 * a)) * Real.sin (zeroSineAmplitude θ) ^ 2 =
      (a + b * Real.sin θ) / (a * (1 + Real.sin θ)) := by
  have hb := zero_sine_argument_bounds hs hs1
  rw [zeroSineAmplitude, Real.sin_arcsin hb.1 hb.2, zero_sine_sq hs]
  have hp : 0 < 1 + Real.sin θ := by linarith
  field_simp
  ring

/-- Domains and pole factor at the zero anchor. -/
theorem sine_zero_pole_domains {a b c d θ : ℝ} (ha : 0 < a) (hc : c ≠ 0)
    (hn : (c - d) / (2 * c) ≠ 1) (hs : 0 < Real.sin θ) (hs1 : Real.sin θ < 1)
    (hr : 0 < a + b * Real.sin θ) (hp : c + d * Real.sin θ ≠ 0) :
    let φ := zeroSineAmplitude θ
    let m := (a - b) / (2 * a)
    let n := (c - d) / (2 * c)
    RealEllipticPiDomain n φ m ∧
      1 - n * Real.sin φ ^ 2 = (c + d * Real.sin θ) / (c * (1 + Real.sin θ)) := by
  dsimp only
  have h1 : 0 < 1 + Real.sin θ := by linarith
  have he := zero_sine_elliptic_square hc (b := d) hs hs1
  refine ⟨⟨?_, he.symm ▸ div_ne_zero hp (mul_ne_zero hc h1.ne'), fun h => (hn h).elim⟩, he⟩
  apply realEllipticDomain_of_abs_le (φ := zeroSineAmplitude θ)
    (Real.neg_pi_div_two_le_arcsin _) (Real.arcsin_le_pi_div_two _)
  rw [zero_sine_elliptic_square ha.ne' hs hs1]
  exact div_pos hr (mul_pos ha h1)

private theorem hasDerivAt_zero_sine_amplitude {θ : ℝ} (hs : 0 < Real.sin θ) (hs1 : Real.sin θ < 1) :
    HasDerivAt zeroSineAmplitude
      (Real.cos θ / (√(2 * Real.sin θ) * (1 + Real.sin θ) * √(1 - Real.sin θ))) θ := by
  let s := Real.sin θ
  have h1 : 0 < 1 + s := by linarith [hs]
  have h2 : 0 < 2 * s / (1 + s) := div_pos (mul_pos two_pos hs) h1
  have hd : HasDerivAt (fun θ => 2 * Real.sin θ / (1 + Real.sin θ)) (2 * Real.cos θ / (1 + s) ^ 2) θ := by
    refine (((Real.hasDerivAt_sin θ).const_mul 2).div ((Real.hasDerivAt_sin θ).const_add 1) h1.ne').congr_deriv ?_
    ring
  have hq := (hd.sqrt h2.ne').congr_deriv (show _ = Real.cos θ / ((1 + s) ^ 2 * zeroSineArgument θ) by
    change (2 * Real.cos θ / (1 + s) ^ 2) / (2 * √(2 * s / (1 + s))) =
      Real.cos θ / ((1 + s) ^ 2 * √(2 * s / (1 + s)))
    field_simp [h1.ne', (Real.sqrt_pos.2 h2).ne'])
  have hp : 0 < 1 - zeroSineArgument θ ^ 2 := by rw [zero_sine_complement hs]; positivity
  refine (hasDerivAt_arcsin_of_sq hq rfl hp).congr_deriv ?_
  change (√(1 - zeroSineArgument θ ^ 2))⁻¹ * (Real.cos θ / ((1 + s) ^ 2 * zeroSineArgument θ)) = _
  rw [zero_sine_complement hs]
  change (√((1 - s) / (1 + s)))⁻¹ * (Real.cos θ / ((1 + s) ^ 2 * √(2 * s / (1 + s)))) = _
  rw [Real.sqrt_div (sub_nonneg.2 hs1.le), Real.sqrt_div (mul_nonneg two_pos.le hs.le)]
  have hroot := (Real.sqrt_pos.2 h1).ne'
  field_simp [h1.ne', hroot, (Real.sqrt_pos.2 (sub_pos.2 hs1)).ne', (Real.sqrt_pos.2 (mul_pos two_pos hs)).ne']
  linear_combination Real.cos θ * (1 + s) * Real.sq_sqrt h1.le

/-- Orientation is locally constant on the zero-anchor chart. -/
theorem eventually_cos_orientation {θ : ℝ} (hc : Real.cos θ ≠ 0) :
    ∀ᶠ v in 𝓝 θ, Real.cos v / |Real.cos v| = Real.cos θ / |Real.cos θ| := by
  rcases lt_or_gt_of_ne hc with h | h
  · have hz : ∀ᶠ v in 𝓝 θ, Real.cos v < 0 := Real.continuous_cos.continuousAt (eventually_lt_nhds h)
    filter_upwards [hz] with v hv
    rw [abs_of_neg hv, abs_of_neg h, div_neg, div_neg, div_self hv.ne, div_self hc]
  · have hz : ∀ᶠ v in 𝓝 θ, 0 < Real.cos v := Real.continuous_cos.continuousAt (eventually_gt_nhds h)
    filter_upwards [hz] with v hv
    rw [abs_of_pos hv, abs_of_pos h, div_self hv.ne', div_self hc]

private theorem hasDerivAt_ellipticF_sine_zero {a b θ : ℝ} (ha : 0 < a) (hs : 0 < Real.sin θ)
    (hs1 : Real.sin θ < 1) (hr : 0 < a + b * Real.sin θ) :
    let m := (a - b) / (2 * a)
    HasDerivAt (fun θ => realEllipticF (zeroSineAmplitude θ) m)
      (Real.cos θ / |Real.cos θ| * (√a / (√(2 * Real.sin θ) * √(a + b * Real.sin θ)))) θ := by
  let s := Real.sin θ
  let R := a + b * s
  have h1 : 0 < 1 + s := by linarith [hs]
  have h2 : 0 < 1 - s := sub_pos.2 hs1
  have he := zero_sine_elliptic_square ha.ne' (b := b) hs hs1
  have hd : RealEllipticDomain (zeroSineAmplitude θ) ((a - b) / (2 * a)) := by
    apply realEllipticDomain_of_abs_le (φ := zeroSineAmplitude θ)
      (Real.neg_pi_div_two_le_arcsin _) (Real.arcsin_le_pi_div_two _)
    rw [he]
    exact div_pos hr (mul_pos ha h1)
  refine (hasDerivAt_realEllipticF_comp hd (hasDerivAt_zero_sine_amplitude hs hs1) he).congr_deriv ?_
  have hcos : |Real.cos θ| = √((1 - s) * (1 + s)) := by
    rw [← Real.sqrt_sq_eq_abs]
    congr 1
    linear_combination Real.sin_sq_add_cos_sq θ
  rw [hcos, Real.sqrt_mul h2.le]
  change (√(R / (a * (1 + s))))⁻¹ * (Real.cos θ / (√(2 * s) * (1 + s) * √(1 - s))) = _
  rw [Real.sqrt_div hr.le, Real.sqrt_mul ha.le, inv_div]
  change (√a * √(1 + s) / √R) * (Real.cos θ / (√(2 * s) * (1 + s) * √(1 - s))) =
    (Real.cos θ / (√(1 - s) * √(1 + s))) * (√a / (√(2 * s) * √R))
  have hR : √R ≠ 0 := (Real.sqrt_pos.2 hr).ne'
  field_simp [hR, (Real.sqrt_pos.2 h2).ne', (Real.sqrt_pos.2 h1).ne', h1.ne',
    (Real.sqrt_pos.2 (mul_pos two_pos hs)).ne']
  linear_combination Real.cos θ * (√(s * 2))⁻¹ * Real.sq_sqrt h1.le

/-- Weighted primitive from the complementary anchor, with the local cosine orientation. -/
theorem hasDerivAt_elliptic_sine_pole_zero {a b c d θ : ℝ} (ha : 0 < a) (hc : c ≠ 0)
    (hN : c - d ≠ 0) (hn : (c - d) / (2 * c) ≠ 1) (hs : 0 < Real.sin θ) (hs1 : Real.sin θ < 1)
    (hr : 0 < a + b * Real.sin θ) (hp : c + d * Real.sin θ ≠ 0) :
    let m := (a - b) / (2 * a)
    let n := (c - d) / (2 * c)
    HasDerivAt (fun θ => (√2 / (√a * (c - d))) * (Real.cos θ / |Real.cos θ|) *
      (realEllipticPi n (zeroSineAmplitude θ) m - realEllipticF (zeroSineAmplitude θ) m))
      (√(Real.sin θ) / (√(a + b * Real.sin θ) * (c + d * Real.sin θ))) θ := by
  let s := Real.sin θ
  let L := c + d * s
  let K := √a / (√(2 * s) * √(a + b * s))
  let k := Real.cos θ / |Real.cos θ|
  have hcos : Real.cos θ ≠ 0 := by
    intro hz
    have hh := Real.sin_sq_add_cos_sq θ
    rw [hz, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero] at hh
    nlinarith [mul_pos (sub_pos.2 hs1) (show 0 < 1 + Real.sin θ by linarith)]
  have hk : k ^ 2 = 1 := by
    dsimp only [k]
    rw [div_pow, sq_abs, div_self (pow_ne_zero 2 hcos)]
  have ⟨hd, he⟩ := sine_zero_pole_domains ha hc hn hs hs1 hr hp
  have hf := hasDerivAt_ellipticF_sine_zero ha hs hs1 hr
  have hPi := hasDerivAt_ellipticPi_ratio (hasDerivAt_zero_sine_amplitude hs hs1) hf hd.1 hn hd.2.1
  rw [he] at hPi
  refine ((((hPi.sub hf).const_mul (√2 / (√a * (c - d)) * k)).congr_deriv ?_).congr_of_eventuallyEq ?_)
  · change √2 / (√a * (c - d)) * k * ((L / (c * (1 + s)))⁻¹ * (k * K) - k * K) =
      √s / (√(a + b * s) * L)
    have hL : L ≠ 0 := hp
    have he' : (L / (c * (1 + s)))⁻¹ * (k * K) - k * K = k * K * ((c - d) * s / L) := by
      rw [inv_div]; dsimp only [L]; have hL' : c + d * s ≠ 0 := hp
      have hL'' : c + s * d ≠ 0 := by simpa only [mul_comm] using hL'
      field_simp [hL', hL'']; ring
    rw [he']
    have e : √2 / (√a * (c - d)) * k * (k * K * ((c - d) * s / L)) =
        √2 / (√a * (c - d)) * k ^ 2 * K * ((c - d) * s / L) := by ring
    rw [e, hk, mul_one]
    dsimp only [K]
    rw [Real.sqrt_mul two_pos.le]
    field_simp [hN, (Real.sqrt_pos.2 ha).ne', (Real.sqrt_pos.2 hs).ne', (Real.sqrt_pos.2 hr).ne', hL]
    have he'' : √s ^ 2 = s := Real.sq_sqrt hs.le
    calc
      _ = √s ^ 2 / (√s * √(a + b * s)) := by rw [he'']
      _ = _ := by field_simp [(Real.sqrt_pos.2 hs).ne']
  · exact (eventually_cos_orientation hcos).mono fun v hv => by simp only [Pi.sub_apply, k, hv]

end OSR.Toolkit
