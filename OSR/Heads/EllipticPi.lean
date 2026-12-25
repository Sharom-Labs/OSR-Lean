module

public import OSR.Heads.EllipticF
import Mathlib.Analysis.SpecialFunctions.Sqrt
import OSR.Toolkit.SegmentPrimitive

@[expose] public section

/-!
# `EllipticPi`

`Π(n; φ | m) = ∫_0^φ dθ / ((1 - n sin² θ) √(1 - m sin² θ))`, the incomplete elliptic integral of the
third kind.  Three arguments, in Mathematica's order: the characteristic `n`, the amplitude `φ`,
then the parameter `m` (the square of the modulus `k`).

Over ℝ (`RealEllipticPiDomain`) it is defined where
`1 - m sin² θ > 0` for every `θ` between `0` and `φ`, as for `EllipticF`, and `1 - n sin² φ ≠ 0`,
and for `n = 1` only when `|φ| < π/2`.  For `n > 1` the integrand has simple poles, and past them
the function is the Cauchy principal value of the integral, as in Mathematica.  The definition
writes it without a limit, by the change of characteristic `n ↦ m/n` (DLMF 19.7.8):
`Π(n; φ | m) = F(φ | m) - Π(m/n; φ | m) + log |(Δ cos φ + p sin φ) / (Δ cos φ - p sin φ)| / (2 p)`,
`Δ = √(1 - m sin² φ)`, `p = √((n - 1) (1 - m/n))`.  (For `1 < n ≤ m` no pole is in the domain.)
The derivative in `φ` is the integrand wherever the function is defined
(`hasDerivAt_realEllipticPi`).  That the formula is the principal value is not proved here.

Over ℂ (`ComplexEllipticPiDomain`) it is the integral along the path of
`OSR.Toolkit.amplitudeIntegral`, as for `EllipticF` and `EllipticE`: along the real axis to the multiple
of `π` nearest to `Re φ`, and from there to `φ` through the points `θ` with `sin θ = t sin φ`.  It is
defined where `1 - m sin² φ` and `1 - n sin² φ` are off the cut `(-∞, 0]`.  For real `n > 1` the
integrand has poles on the real axis, and the part along it is the principal value, as over ℝ
(`ellipticPiPrincipalValue`): the limit of the integral without the points where `|1 - n sin² θ| < ε`.  The
definition uses the change of characteristic for it, except for real `m ≥ n`, where that has poles
too; both cases are this limit, which is not proved here.  The values of the definition agree with a
second method at 600 random points (`n` and `m` real or complex, `|Re φ| ≤ 7`): Carlson's `R_F` and
`R_J` for the part off the real axis and where there is no pole, and for real `n > 1` the mean of the
two paths that pass each pole above and below it.  283 of the points have real `n > 1` and lie
beyond the first strip `|Re φ| < π/2`, 21 of them with real `m ≥ n`; there the limit was compared to
5 digits, at the others the two methods agree to 9 digits or more.
That part does not exist for `n = 1`, for `m = 1`, and for real `n = m > 1`; there the function is
defined for `|Re φ| < π/2` only.  The derivative in `φ` is the integrand at every point of the
domain (`hasDerivAt_complexEllipticPi`), and the function is the real one wherever both are defined
(`complexEllipticPi_ofReal`).

**This is not Mathematica's function everywhere.**  Mathematica's `EllipticPi[n, φ, m]` has extra
jumps at points where the integrand is continuous: at `(n, φ, m) = (1.29, 1.5 + 0.4 i, -1.89)` and
`(-2.79, 0.54 + 0.99 i, 0.18 - 2.4 i)`, where neither `1 - n sin² φ` nor `1 - m sin² φ` is on
`(-∞, 0]`, it differs from the integral by the residue `π √n / √((1 - n) (n - m))`, and so it does at
13 of 120 random points with `|Re φ| < π/2`, and at some with real `n` and `m`.  RUBI's formulas fail for
Mathematica's function on those jumps.  So the function over ℂ is OSR's own convention: the integral
along the path above, with the principal value where the path meets a pole.  For real `φ`, `m = k² < 1`,
and `n = α² < 1` it is Legendre's integral `Π(φ, α², k)` (DLMF 19.2.7;
`OSR/MappingEvidence/EllipticIntegrals.lean`).

Convention: Mathematica's `EllipticPi[n, φ, m]`.  Checked numerically over ℝ with Wolfram Engine 15.0 at
90 random points of the domain with `n` in `[-3, 5]`, `m` in `[-3, 2.5]`, and `|φ| ≤ 7`, and at
`(1.7, 1.2, 0.3)`, `(1.7, -4, 0.3)`, `(1.7, π/2, 0.3)`, and `(1, 1.2, 0.3)`; at `(1, 2, 0.3)`
Mathematica gives `ComplexInfinity`.
-/

namespace OSR.Heads

open OSR.Toolkit MeasureTheory Set Filter Topology

/-- The triples `(n, φ, m)` with `1 - m sin² θ > 0` for all `θ` between `0` and `φ` and
`1 - n sin² φ ≠ 0`, without `|φ| ≥ π/2` for `n = 1`. -/
def RealEllipticPiDomain (n φ m : ℝ) : Prop :=
  RealEllipticDomain φ m ∧ 1 - n * Real.sin φ ^ 2 ≠ 0 ∧ (n = 1 → |φ| < Real.pi / 2)

/-- `∫_0^φ dθ / ((1 - n sin² θ) √(1 - m sin² θ))`. -/
noncomputable def ellipticPiIntegral (n φ m : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..φ, ((1 - n * Real.sin θ ^ 2) * √(1 - m * Real.sin θ ^ 2))⁻¹

theorem hasDerivAt_ellipticPiIntegral {n φ m : ℝ} (hn : RealEllipticDomain φ n)
    (hm : RealEllipticDomain φ m) : HasDerivAt (fun x => ellipticPiIntegral n x m)
      ((1 - n * Real.sin φ ^ 2) * √(1 - m * Real.sin φ ^ 2))⁻¹ φ := by
  have hc : ∀ x, 0 < 1 - n * Real.sin x ^ 2 → 0 < 1 - m * Real.sin x ^ 2 →
      ContinuousAt (fun θ => ((1 - n * Real.sin θ ^ 2) * √(1 - m * Real.sin θ ^ 2))⁻¹) x :=
    fun x h1 h2 => ContinuousAt.inv₀ (by fun_prop) (mul_pos h1 (Real.sqrt_pos.2 h2)).ne'
  exact hasDerivAt_integral_of_segment (hc _ hn.pos hm.pos)
    (fun t ht => hc _ (hn t ht) (hm t ht)) (by fun_prop)

/-- The elementary part of the change of characteristic.  (`Real.log x` is `log |x|`.) -/
noncomputable def ellipticPiLogarithmicPart (n φ m : ℝ) : ℝ :=
  let p := √((n - 1) * (1 - m / n))
  let Δ := √(1 - m * Real.sin φ ^ 2)
  (Real.log (Δ * Real.cos φ + p * Real.sin φ) - Real.log (Δ * Real.cos φ - p * Real.sin φ)) /
    (2 * p)

/-- `Π(n; φ | m)` over ℝ. -/
noncomputable def realEllipticPi (n φ m : ℝ) : ℝ :=
  if 1 < n ∧ m < n then realEllipticF φ m - ellipticPiIntegral (m / n) φ m + ellipticPiLogarithmicPart n φ m
  else ellipticPiIntegral n φ m

theorem hasDerivAt_ellipticPiLogarithmicPart {n φ m : ℝ} (hn : 1 < n) (hmn : m < n)
    (hm : 0 < 1 - m * Real.sin φ ^ 2) (h : 1 - n * Real.sin φ ^ 2 ≠ 0)
    (hN : 1 - m / n * Real.sin φ ^ 2 ≠ 0) :
    HasDerivAt (fun x => ellipticPiLogarithmicPart n x m)
      (((1 - m * Real.sin φ ^ 2) + m * Real.sin φ ^ 2 * Real.cos φ ^ 2) /
        (√(1 - m * Real.sin φ ^ 2) * ((1 - n * Real.sin φ ^ 2) * (1 - m / n * Real.sin φ ^ 2))))
      φ := by
  have hn0 : 0 < n := by linarith
  have hp : 0 < (n - 1) * (1 - m / n) :=
    mul_pos (by linarith) (sub_pos.2 ((div_lt_one hn0).2 hmn))
  have hp0 := (Real.sqrt_pos.2 hp).ne'
  have hp2 := Real.sq_sqrt hp.le
  have hD0 := (Real.sqrt_pos.2 hm).ne'
  have hD2 := Real.sq_sqrt hm.le
  have hs := Real.sin_sq_add_cos_sq φ
  have hDd : HasDerivAt (fun x => √(1 - m * Real.sin x ^ 2))
      (-(m * (2 * Real.sin φ * Real.cos φ)) / (2 * √(1 - m * Real.sin φ ^ 2))) φ := by
    refine HasDerivAt.sqrt ?_ hm.ne'
    simpa using (((Real.hasDerivAt_sin φ).pow 2).const_mul m).const_sub 1
  unfold ellipticPiLogarithmicPart
  dsimp only
  generalize √((n - 1) * (1 - m / n)) = p at *
  have hX := hDd.fun_mul (Real.hasDerivAt_cos φ)
  have hY := (Real.hasDerivAt_sin φ).const_mul p
  obtain ⟨D, hD⟩ : ∃ D, D = √(1 - m * Real.sin φ ^ 2) := ⟨_, rfl⟩
  rw [← hD] at hD0 hD2 hX ⊢
  have hAB : (D * Real.cos φ + p * Real.sin φ) * (D * Real.cos φ - p * Real.sin φ) =
      (1 - n * Real.sin φ ^ 2) * (1 - m / n * Real.sin φ ^ 2) := by
    have h1 : (D * Real.cos φ + p * Real.sin φ) * (D * Real.cos φ - p * Real.sin φ) =
        D ^ 2 * Real.cos φ ^ 2 - p ^ 2 * Real.sin φ ^ 2 := by ring
    rw [h1, hD2, hp2, Real.cos_sq']
    field_simp
    ring
  have hAB0 := hAB ▸ mul_ne_zero h hN
  have hA := left_ne_zero_of_mul hAB0
  have hB := right_ne_zero_of_mul hAB0
  refine ((((hX.fun_add hY).log (by simpa only [← hD] using hA)).fun_sub
    ((hX.fun_sub hY).log (by simpa only [← hD] using hB))).div_const
    (2 * p)).congr_deriv ?_
  simp only [← hD]
  rw [← hAB, ← hD2]
  clear hX hY hAB hAB0 hDd h hN hm hD hD2
  generalize Real.sin φ = s at *
  generalize Real.cos φ = c at *
  rw [div_sub_div _ _ hA hB, div_div, div_eq_div_iff
    (mul_ne_zero (mul_ne_zero hA hB) (mul_ne_zero two_ne_zero hp0))
    (mul_ne_zero hD0 (mul_ne_zero hA hB))]
  field_simp
  linear_combination (2 * p * D ^ 2 * (D ^ 2 * c ^ 2 - p ^ 2 * s ^ 2)) * hs

theorem hasDerivAt_realEllipticPi {n φ m : ℝ} (h : RealEllipticPiDomain n φ m) :
    HasDerivAt (fun x => realEllipticPi n x m)
      ((1 - n * Real.sin φ ^ 2) * √(1 - m * Real.sin φ ^ 2))⁻¹ φ := by
  obtain ⟨hm, h0, h1⟩ := h
  unfold realEllipticPi
  by_cases hn : 1 < n ∧ m < n
  · simp only [hn, and_self, ite_true]
    have hn0 : 0 < n := by linarith [hn.1]
    have hN := realEllipticDomain_of_lt_one ((div_lt_one hn0).2 hn.2) φ
    refine (((hasDerivAt_realEllipticF hm).fun_sub (hasDerivAt_ellipticPiIntegral hN hm)).fun_add
      (hasDerivAt_ellipticPiLogarithmicPart hn.1 hn.2 hm.pos h0 hN.pos.ne')).congr_deriv ?_
    have hD0 := (Real.sqrt_pos.2 hm.pos).ne'
    have hN0 := hN.pos.ne'
    generalize √(1 - m * Real.sin φ ^ 2) = D at *
    rw [Real.cos_sq']
    have hnm : m = m / n * n := by field_simp
    generalize m / n = N at *
    subst hnm
    generalize Real.sin φ = s at *
    have h0' : 1 - s ^ 2 * n ≠ 0 := by rwa [mul_comm]
    field_simp
    ring
  · simp only [hn, ite_false]
    refine hasDerivAt_ellipticPiIntegral ?_ hm
    rcases lt_trichotomy n 1 with h2 | rfl | h2
    · exact realEllipticDomain_of_lt_one h2 φ
    · have h3 := abs_lt.1 (h1 rfl)
      refine realEllipticDomain_of_abs_le h3.1.le h3.2.le (lt_of_le_of_ne ?_ (Ne.symm h0))
      linarith [Real.sin_sq_le_one φ]
    · intro t ht
      have h3 : n ≤ m := not_lt.1 fun h3 => hn ⟨h2, h3⟩
      nlinarith [hm t ht, mul_le_mul_of_nonneg_right h3 (sq_nonneg (Real.sin (t * φ)))]

/-! ### Over ℂ -/

/-- `s ↦ 1 / ((1 - n s) √(1 - m s))`. -/
noncomputable def ellipticPiKernel (n m s : ℂ) : ℂ := ((1 - n * s) * ComplexFunctions.sqrt (1 - m * s))⁻¹

theorem starShapedHolomorphicKernel_ellipticPiKernel (n m : ℂ) :
    StarShapedHolomorphicKernel (ellipticPiKernel n m) (ellipticPlane n ∩ ellipticPlane m) where
  isOpen := (isOpen_ellipticPlane n).inter (isOpen_ellipticPlane m)
  diff := (DifferentiableOn.fun_mul (by fun_prop)
    ((differentiableOn_sqrt_one_sub_mul_ellipticPlane m).mono inter_subset_right)).fun_inv fun _ hs =>
      mul_ne_zero (Complex.slitPlane_ne_zero hs.1) (sqrt_ne_zero_of_mem_slitPlane hs.2)
  radial _ hs _ ht := ⟨ofReal_mul_mem_ellipticPlane hs.1 ht, ofReal_mul_mem_ellipticPlane hs.2 ht⟩

/-- For real `n > 1` the integrand has simple poles on the real axis. -/
def HasPoleOnRealAxis (n : ℂ) : Prop := n.im = 0 ∧ 1 < n.re

open scoped Classical in
/-- The principal value of `∫_0^x dθ / ((1 - n sin² θ) √(1 - m sin² θ))` along the real axis, for
real `n > 1` and a multiple `x` of `π`: by the change of characteristic `n ↦ m/n`, and as a limit
where that has poles too. -/
noncomputable def ellipticPiPrincipalValue (n m : ℂ) (x : ℝ) : ℂ :=
  if m.im = 0 ∧ n.re ≤ m.re then
    limUnder (𝓝[>] (0 : ℝ)) fun ε => ∫ θ in (0 : ℝ)..x,
      if ε < |1 - n.re * Real.sin θ ^ 2| then ellipticPiKernel n m (Complex.sin θ ^ 2) else 0
  else realAmplitudeIntegral (fun s => (ComplexFunctions.sqrt (1 - m * s))⁻¹) x - realAmplitudeIntegral (ellipticPiKernel (m / n) m) x

open scoped Classical in
/-- `Π(n; φ | m)` over ℂ.  The second term puts the principal value in the place of the integral
along the real axis. -/
noncomputable def complexEllipticPi (n φ m : ℂ) : ℂ :=
  amplitudeIntegral (ellipticPiKernel n m) φ +
    if HasPoleOnRealAxis n then ellipticPiPrincipalValue n m (round (φ.re / Real.pi) * Real.pi) -
      realAmplitudeIntegral (ellipticPiKernel n m) (round (φ.re / Real.pi) * Real.pi)
    else 0

/-- The triples `(n, φ, m)` at which `Π(n; φ | m)` is defined. -/
def ComplexEllipticPiDomain (n φ m : ℂ) : Prop :=
  1 - m * Complex.sin φ ^ 2 ∈ Complex.slitPlane ∧ 1 - n * Complex.sin φ ^ 2 ∈ Complex.slitPlane ∧
    (n = 1 ∨ m = 1 ∨ n = m ∧ HasPoleOnRealAxis n → |φ.re| < Real.pi / 2)

theorem round_div_pi_eq_of_abs_sub_lt {x : ℝ} {k : ℤ} (h : |x - k * Real.pi| < Real.pi / 2) :
    round (x / Real.pi) = k := by
  have hpi := Real.pi_pos
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  rw [round_eq_iff, mem_Ico, le_div_iff₀ hpi, div_lt_iff₀ hpi]
  constructor <;> linarith

/-- With a pole on the real axis the lines `Re φ = π/2 + k π` are on the cut. -/
theorem HasPoleOnRealAxis.cos_factor_ne_zero {n φ : ℂ} (hn : HasPoleOnRealAxis n)
    (h : 1 - n * Complex.sin φ ^ 2 ∈ Complex.slitPlane) : Real.cos φ.re ≠ 0 := by
  intro hc
  have hn' : n = (n.re : ℂ) := Complex.ext rfl (by simpa using hn.1)
  have hs : Complex.sin φ ^ 2 = (Real.cosh φ.im ^ 2 : ℝ) := by
    have h1 : Real.sin φ.re ^ 2 = 1 := by nlinarith [Real.sin_sq_add_cos_sq φ.re]
    have h2 : Complex.sin (φ.re : ℂ) ^ 2 = 1 := by
      rw [← Complex.ofReal_sin, ← Complex.ofReal_pow, h1, Complex.ofReal_one]
    rw [Complex.sin_eq φ, ← Complex.ofReal_cos, hc, Complex.ofReal_zero, zero_mul, zero_mul,
      add_zero, mul_pow, h2, one_mul]
    push_cast
    rfl
  rw [hs, hn', ← Complex.ofReal_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    Complex.ofReal_mem_slitPlane] at h
  nlinarith [hn.2, Real.one_le_cosh φ.im]

/-- The derivative in `φ` is the integrand wherever neither `1 - n sin² φ` nor `1 - m sin² φ` is on
the cut `(-∞, 0]`. -/
theorem hasDerivAt_complexEllipticPi {n φ m : ℂ} (h : ComplexEllipticPiDomain n φ m) :
    HasDerivAt (fun z => complexEllipticPi n z m)
      ((1 - n * Complex.sin φ ^ 2) * ComplexFunctions.sqrt (1 - m * Complex.sin φ ^ 2))⁻¹ φ := by
  have h1 := (starShapedHolomorphicKernel_ellipticPiKernel n m).hasDerivAt_amplitudeIntegral (φ := φ) ⟨h.2.1, h.1⟩
  unfold complexEllipticPi
  by_cases hn : HasPoleOnRealAxis n
  · simp only [hn, ite_true]
    obtain ⟨k, hk⟩ := exists_int_abs_sub_mul_pi_lt_half_pi (hn.cos_factor_ne_zero h.2.1)
    refine (h1.add_const (ellipticPiPrincipalValue n m (k * Real.pi) -
      realAmplitudeIntegral (ellipticPiKernel n m) (k * Real.pi))).congr_of_eventuallyEq ?_
    have hU : IsOpen {z : ℂ | |z.re - k * Real.pi| < Real.pi / 2} :=
      isOpen_lt (by fun_prop) continuous_const
    filter_upwards [hU.mem_nhds hk] with z hz
    rw [round_div_pi_eq_of_abs_sub_lt hz]
  · simp only [hn, ite_false, add_zero]
    exact h1

/-! ### The complex function extends the real one -/

theorem ellipticPiKernel_ofReal {n m θ : ℝ} (h : 0 < 1 - m * Real.sin θ ^ 2) :
    ellipticPiKernel n m (Complex.sin θ ^ 2) =
      (((1 - n * Real.sin θ ^ 2) * √(1 - m * Real.sin θ ^ 2))⁻¹ : ℝ) := by
  rw [ellipticPiKernel, sqrt_one_sub_mul_sin_sq_ofReal h]
  push_cast
  rfl

/-- The integral along the real axis is the real one. -/
theorem realAmplitudeIntegral_ellipticPiKernel {n x m : ℝ} (h : RealEllipticDomain x m) :
    realAmplitudeIntegral (ellipticPiKernel n m) x = ellipticPiIntegral n x m := by
  rw [realAmplitudeIntegral, ellipticPiIntegral, ← intervalIntegral.integral_ofReal]
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [← segment_eq_uIcc, segment_eq_image'] at hs
  obtain ⟨t, ht, rfl⟩ := hs
  exact ellipticPiKernel_ofReal (by simpa using h t ht)

theorem realAmplitudeIntegral_ellipticF {x m : ℝ} (h : RealEllipticDomain x m) :
    realAmplitudeIntegral (fun s => (ComplexFunctions.sqrt (1 - m * s))⁻¹) x = realEllipticF x m := by
  rw [realAmplitudeIntegral, realEllipticF, ← intervalIntegral.integral_ofReal]
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [← segment_eq_uIcc, segment_eq_image'] at hs
  obtain ⟨t, ht, rfl⟩ := hs
  dsimp only
  rw [sqrt_one_sub_mul_sin_sq_ofReal (by simpa using h t ht), Complex.ofReal_inv]

theorem mem_elliptic_planes_ofReal {n φ m : ℝ} (hn : 0 < 1 - n * Real.sin φ ^ 2)
    (hm : 0 < 1 - m * Real.sin φ ^ 2) :
    Complex.sin φ ^ 2 ∈ ellipticPlane (n : ℂ) ∩ ellipticPlane (m : ℂ) :=
  ⟨ofReal_sin_sq_mem_ellipticPlane.2 hn, ofReal_sin_sq_mem_ellipticPlane.2 hm⟩

/-- Without poles on the way the integral over ℂ is the real one. -/
theorem amplitudeIntegral_ellipticPiKernel {n φ m : ℝ} (hn : RealEllipticDomain φ n)
    (hm : RealEllipticDomain φ m) :
    amplitudeIntegral (ellipticPiKernel n m) φ = ellipticPiIntegral n φ m := by
  rw [← realAmplitudeIntegral_ellipticPiKernel hm]
  have K := starShapedHolomorphicKernel_ellipticPiKernel n m
  by_cases h : n < 1 ∧ m < 1
  · refine K.amplitudeIntegral_ofReal ⟨?_, ?_⟩ φ
    · change 1 - (n : ℂ) * 1 ∈ Complex.slitPlane
      rw [mul_one, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.ofReal_mem_slitPlane]
      linarith [h.1]
    · change 1 - (m : ℂ) * 1 ∈ Complex.slitPlane
      rw [mul_one, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.ofReal_mem_slitPlane]
      linarith [h.2]
  · refine K.amplitudeIntegral_ofReal_of_strip ?_ (mem_elliptic_planes_ofReal hn.pos hm.pos)
    rcases not_and_or.1 h with h | h
    · exact hn.abs_lt (not_lt.1 h)
    · exact hm.abs_lt (not_lt.1 h)

theorem ellipticPiLogarithmicPart_int_mul_pi (n m : ℝ) (k : ℤ) : ellipticPiLogarithmicPart n (k * Real.pi) m = 0 := by
  simp [ellipticPiLogarithmicPart, Real.sin_int_mul_pi]

theorem sin_add_int_mul_pi_sq (x : ℝ) (k : ℤ) : Real.sin (k * Real.pi + x) ^ 2 = Real.sin x ^ 2 := by
  rw [add_comm, Real.sin_add_int_mul_pi, mul_pow, ← zpow_natCast, ← zpow_mul, mul_comm k, zpow_mul]
  simp

/-- For `n > 1` and `m < n`, from one multiple of `π` on. -/
theorem realEllipticPi_int_mul_pi_add {n m y : ℝ} {k : ℤ} (hn : 1 < n) (hmn : m < n)
    (hk : k = 0 ∨ m < 1) (h1 : RealEllipticDomain y n) (h2 : RealEllipticDomain y m) :
    realEllipticPi n (k * Real.pi + y) m =
      realEllipticF (k * Real.pi) m - ellipticPiIntegral (m / n) (k * Real.pi) m +
        ellipticPiIntegral n y m := by
  have e0 : realEllipticPi n (k * Real.pi) m =
      realEllipticF (k * Real.pi) m - ellipticPiIntegral (m / n) (k * Real.pi) m := by
    rw [realEllipticPi, ite_eq_left ⟨hn, hmn⟩, ellipticPiLogarithmicPart_int_mul_pi, add_zero]
  have hd : ∀ x ∈ uIcc 0 y, HasDerivAt (fun x => realEllipticPi n (k * Real.pi + x) m)
      ((1 - n * Real.sin x ^ 2) * √(1 - m * Real.sin x ^ 2))⁻¹ x := by
    intro x hx
    rw [← segment_eq_uIcc, segment_eq_image'] at hx
    obtain ⟨t, ht, rfl⟩ := hx
    have h3 := h1 t ht
    have hdom : RealEllipticPiDomain n (k * Real.pi + t * y) m := by
      refine ⟨?_, by rw [sin_add_int_mul_pi_sq]; exact h3.ne', fun h => absurd h hn.ne'⟩
      rcases hk with rfl | hk
      · intro u hu
        have := h2 (u * t) ⟨mul_nonneg hu.1 ht.1, (mul_le_of_le_one_left ht.1 hu.2).trans ht.2⟩
        simpa [mul_assoc] using this
      · exact realEllipticDomain_of_lt_one hk _
    have := (hasDerivAt_realEllipticPi hdom).comp_const_add (k * Real.pi) (t * y)
    rw [sin_add_int_mul_pi_sq] at this
    simpa using this
  have hc : ContinuousOn (fun x => ((1 - n * Real.sin x ^ 2) * √(1 - m * Real.sin x ^ 2))⁻¹)
      (uIcc 0 y) := fun x hx => by
    rw [← segment_eq_uIcc, segment_eq_image'] at hx
    obtain ⟨t, ht, rfl⟩ := hx
    have h3 : 0 < 1 - n * Real.sin (0 + t • (y - 0)) ^ 2 := by simpa using h1 t ht
    have h4 : 0 < 1 - m * Real.sin (0 + t • (y - 0)) ^ 2 := by simpa using h2 t ht
    exact (ContinuousAt.inv₀ (f := fun x => (1 - n * Real.sin x ^ 2) * √(1 - m * Real.sin x ^ 2))
      (by fun_prop) (mul_pos h3 (Real.sqrt_pos.2 h4)).ne').continuousWithinAt
  have e1 : ellipticPiIntegral n y m = _ :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable
  rw [e1, add_zero, e0]
  ring

/-- The complex function is the real one wherever both are defined. -/
theorem complexEllipticPi_ofReal {n φ m : ℝ} (hr : RealEllipticPiDomain n φ m)
    (hc : ComplexEllipticPiDomain n φ m) : complexEllipticPi n φ m = realEllipticPi n φ m := by
  obtain ⟨hm, h0, h1⟩ := hr
  have hn : 0 < 1 - n * Real.sin φ ^ 2 := ofReal_sin_sq_mem_ellipticPlane.1 hc.2.1
  have hp : HasPoleOnRealAxis (n : ℂ) ↔ 1 < n := by simp [HasPoleOnRealAxis]
  unfold complexEllipticPi
  rw [hp]
  by_cases hn1 : 1 < n
  · rw [ite_eq_left hn1]
    obtain ⟨k, hk⟩ := exists_int_abs_sub_mul_pi_lt_half_pi ((hp.2 hn1).cos_factor_ne_zero hc.2.1)
    rw [Complex.ofReal_re] at hk
    rw [amplitudeIntegral_eq_real_add_strip _ (φ := (φ : ℂ)) (by simpa using hk), Complex.ofReal_re,
      round_div_pi_eq_of_abs_sub_lt hk]
    obtain ⟨y, hy⟩ : ∃ y, y = φ - k * Real.pi := ⟨_, rfl⟩
    have hφ : φ = k * Real.pi + y := by rw [hy]; ring
    have hyc : (φ : ℂ) - k * Real.pi = (y : ℂ) := by rw [hy]; push_cast; rfl
    rw [← hy] at hk
    rw [hyc]
    have hs : Real.sin φ ^ 2 = Real.sin y ^ 2 := by rw [hφ, sin_add_int_mul_pi_sq]
    have hk' := abs_lt.1 hk
    have y1 : RealEllipticDomain y n := realEllipticDomain_of_abs_le hk'.1.le hk'.2.le (hs ▸ hn)
    have y2 : RealEllipticDomain y m :=
      realEllipticDomain_of_abs_le hk'.1.le hk'.2.le (hs ▸ hm.pos)
    have hk0 : k = 0 ∨ m < 1 := by
      refine (lt_or_ge m 1).symm.imp_left fun h => ?_
      have := round_div_pi_eq_of_abs_sub_lt (x := φ) (k := 0) (by simpa using hm.abs_lt h)
      rw [← this, round_div_pi_eq_of_abs_sub_lt (by rwa [← hy])]
    have hx : RealEllipticDomain (k * Real.pi) m := by
      rcases hk0 with rfl | h
      · intro t _; simp
      · exact realEllipticDomain_of_lt_one h _
    rw [(starShapedHolomorphicKernel_ellipticPiKernel n m).stripAmplitudeIntegral_ofReal hk (mem_elliptic_planes_ofReal y1.pos y2.pos),
      realAmplitudeIntegral_ellipticPiKernel y2, hφ]
    rw [show ∀ a b c : ℂ, a + b + (c - a) = c + b from fun a b c => by ring]
    by_cases hmn : m < n
    · have e : ((m : ℂ) / n) = ((m / n : ℝ) : ℂ) := by push_cast; rfl
      rw [ellipticPiPrincipalValue, ite_eq_right (by simpa using hmn), e, realAmplitudeIntegral_ellipticF hx,
        realAmplitudeIntegral_ellipticPiKernel hx, realEllipticPi_int_mul_pi_add hn1 hmn hk0 y1 y2]
      push_cast
      rfl
    · obtain rfl : k = 0 := hk0.resolve_right (by linarith)
      rw [realEllipticPi, ite_eq_right fun h => hmn h.2]
      simp only [ellipticPiPrincipalValue, Int.cast_zero, zero_mul, zero_add,
        intervalIntegral.integral_same]
      rw [ite_eq_left (by simpa using hmn), tendsto_const_nhds.limUnder_eq, zero_add]
  · rw [ite_eq_right hn1, add_zero, realEllipticPi, ite_eq_right fun h => hn1 h.1]
    refine amplitudeIntegral_ellipticPiKernel ?_ hm
    rcases lt_or_eq_of_le (not_lt.1 hn1) with h | rfl
    · exact realEllipticDomain_of_lt_one h φ
    · have h3 := abs_lt.1 (h1 rfl)
      exact realEllipticDomain_of_abs_le h3.1.le h3.2.le hn

/-- RUBI's `EllipticPi[n, φ, m]`. -/
noncomputable def ellipticPi : HeadSemantics where
  sym := ⟨"rubi1", "EllipticPi"⟩
  real := some (.point (fun xs => match xs with | [n, φ, m] => realEllipticPi n φ m | _ => 0)
    (fun xs => match xs with | [n, φ, m] => RealEllipticPiDomain n φ m | _ => False))
  complex := some (.point
    (fun xs => match xs with | [n, φ, m] => complexEllipticPi n φ m | _ => 0)
    (fun xs => match xs with | [n, φ, m] => ComplexEllipticPiDomain n φ m | _ => False))

end OSR.Heads
