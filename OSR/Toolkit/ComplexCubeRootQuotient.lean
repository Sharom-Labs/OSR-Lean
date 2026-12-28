module

public import OSR.FractionalPower.InverseFunctions
public import OSR.Toolkit.BranchCuts
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import OSR.Toolkit.BranchCutLogarithm

@[expose] public section

namespace OSR.Toolkit
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- On the branches specified by `A` and `L`, the logarithm can use either sign
of `y - 1`: the sign cancels from its derivative. -/
theorem hasDerivAt_cube_root_partial_fraction {𝕜 : Type} [NontriviallyNormedField 𝕜]
    [CharZero 𝕜] {I : FieldInterpretation 𝕜} (A : ArctanDerivativeLaws I)
    (L : ∀ w, I.lnDefined w → w ≠ 0 ∧ HasDerivAt I.ln w⁻¹ w)
    {s y k : 𝕜} (hs : s ^ 2 = 3)
    (ha : I.arctanDefined ((1 + 2 * y) * s⁻¹)) (hl : I.lnDefined (k * (y - 1))) :
    (y ^ 3 ≠ 1) ∧
      HasDerivAt (fun w => -s * I.arctan ((1 + 2 * w) * s⁻¹) - (3 * 2⁻¹) * I.ln (k * (w - 1)))
        (-(3 * 2⁻¹) * (y ^ 2 + 2 * y) * (y ^ 3 - 1)⁻¹) y := by
  have s0 : s ≠ 0 := by intro h; simp [h] at hs
  have hn := (L _ hl).1
  have k0 := left_ne_zero_of_mul hn
  have y0 := right_ne_zero_of_mul hn
  have eq : 1 + ((1 + 2 * y) * s⁻¹) ^ 2 = 4 * 3⁻¹ * (y ^ 2 + y + 1) := by
    rw [mul_pow, inv_pow, hs]
    ring
  have hy := A.ne _ ha
  rw [eq] at hy
  have y₂ := right_ne_zero_of_mul hy
  have fac : y ^ 3 - 1 = (y - 1) * (y ^ 2 + y + 1) := by ring
  have y₃ : y ^ 3 ≠ 1 := sub_ne_zero.mp (by rw [fac]; exact mul_ne_zero y0 y₂)
  have arg : HasDerivAt (fun w => (1 + 2 * w) * s⁻¹) (2 * s⁻¹) y := by
    simpa only [mul_one] using (((hasDerivAt_id' y).const_mul 2).const_add 1).mul_const s⁻¹
  have lin : HasDerivAt (fun w => k * (w - 1)) k y := by
    simpa only [mul_one] using ((hasDerivAt_id' y).sub_const 1).const_mul k
  have hA := (A.arctan _ ha).comp y arg
  have hL := (L _ hl).2.comp y lin
  refine ⟨y₃, ((hA.const_mul (-s)).sub (hL.const_mul (3 * 2⁻¹))).congr_deriv ?_⟩
  rw [eq, fac]
  field_simp [k0, s0, y0, y₂]
  ring_nf
  have h : 1 + y + y ^ 2 ≠ 0 := by convert y₂ using 1; ring
  field_simp [h]
  ring

/-- The principal third power on the slit plane is nonzero, its cube is its
base, and its derivative uses that same branch of the power. -/
theorem complex_third_power_and_derivative {U : ℂ → ℂ} {t b : ℂ}
    (hU : HasDerivAt U b t) (h : U t ∈ Complex.slitPlane) :
    let R : ℂ → ℂ := fun x => U x ^ (3⁻¹ : ℂ)
    R t ^ 3 = U t ∧ R t ≠ 0 ∧ HasDerivAt R (3⁻¹ * R t * (U t)⁻¹ * b) t := by
  have h0 := Complex.slitPlane_ne_zero h
  refine ⟨?_, (Complex.cpow_ne_zero_iff.mpr (Or.inl h0)), ?_⟩
  · rw [← Complex.cpow_nat_mul]
    norm_num
  · have d := hU.cpow_const (c := 3⁻¹) h
    refine d.congr_deriv ?_
    rw [Complex.cpow_sub _ _ h0, Complex.cpow_one]
    ring

/-- Derivative of the normalized ratio of the two principal cube roots. -/
theorem complex_third_power_quotient {U V : ℂ → ℂ} {t b d q : ℂ}
    (hU : HasDerivAt U b t) (hV : HasDerivAt V d t)
    (hu : U t ∈ Complex.slitPlane) (hv : V t ∈ Complex.slitPlane) :
    let Y : ℂ → ℂ := fun x => q * U x ^ (3⁻¹ : ℂ) * (V x ^ (3⁻¹ : ℂ))⁻¹
    Y t ^ 3 = q ^ 3 * (U t * (V t)⁻¹) ∧
      HasDerivAt Y (Y t * (3⁻¹ * (b * V t - d * U t) * (U t * V t)⁻¹)) t := by
  obtain ⟨r3, _, dr⟩ := complex_third_power_and_derivative hU hu
  obtain ⟨s3, s0, ds⟩ := complex_third_power_and_derivative hV hv
  refine ⟨?_, ((dr.const_mul q).mul (ds.inv s0)).congr_deriv ?_⟩
  · dsimp only at r3 s3 ⊢
    rw [mul_pow, mul_pow, inv_pow, r3, s3, mul_assoc]
  · dsimp only at s0 ⊢
    have u0 := Complex.slitPlane_ne_zero hu
    have v0 := Complex.slitPlane_ne_zero hv
    field_simp [u0, v0, s0]
    simp only [Pi.inv_apply]
    field_simp [s0]

    ring

/-- Closing the derivative of the partial fraction plus the logarithm of the
second linear base only uses that the normalizing cube is the slope ratio. -/
theorem cube_root_quotient_partial_fraction_value {𝕜 : Type} [Field 𝕜] [CharZero 𝕜]
    {q b d r s : 𝕜} (hq : q ^ 3 * b = d) (hd : d ≠ 0) (hr : r ≠ 0) (hs : s ≠ 0)
    (hy : (q * r * s⁻¹) ^ 3 ≠ 1) :
    let y := q * r * s⁻¹
    q * d⁻¹ * (-(3 * 2⁻¹) * (y ^ 2 + 2 * y) * (y ^ 3 - 1)⁻¹ *
      (y * (3⁻¹ * (b * s ^ 3 - d * r ^ 3) * (r ^ 3 * s ^ 3)⁻¹))) -
      q * (2 * d)⁻¹ * (d * (s ^ 3)⁻¹) = (r * s ^ 2)⁻¹ := by
  subst d
  dsimp only
  have hq0 : q ≠ 0 := fun e => hd (by simp [e])
  have hb0 := right_ne_zero_of_mul hd
  have eq : (q * r * s⁻¹) ^ 3 - 1 = (q ^ 3 * r ^ 3 - s ^ 3) / s ^ 3 := by
    field_simp [hs]
  have hnum : q ^ 3 * r ^ 3 - s ^ 3 ≠ 0 := by
    intro h
    apply hy
    exact sub_eq_zero.mp (by rw [eq, h, zero_div])
  rw [eq]
  field_simp [hq0, hb0, hr, hs, hnum]
  ring

/-- A normalized partial fraction for the two linear factors, on the cuts of
its two logarithms and its arctangent. The signed cube root `q` can normalize
either sign of the slope ratio. -/
theorem hasDerivAt_complex_cube_root_quotient {U V : ℂ → ℂ} {t b d q k s : ℂ}
    (hU : HasDerivAt U b t) (hV : HasDerivAt V d t)
    (hu : U t ∈ Complex.slitPlane) (hv : V t ∈ Complex.slitPlane)
    (hq : q ^ 3 * b = d) (hd : d ≠ 0) (hs : s ^ 2 = 3)
    (ha : 1 + ((1 + 2 * (q * U t ^ (3⁻¹ : ℂ) * (V t ^ (3⁻¹ : ℂ))⁻¹)) * s⁻¹) ^ 2 ∈ Complex.slitPlane)
    (hl : k * (q * U t ^ (3⁻¹ : ℂ) * (V t ^ (3⁻¹ : ℂ))⁻¹ - 1) ∈ Complex.slitPlane) :
    let Y : ℂ → ℂ := fun x => q * U x ^ (3⁻¹ : ℂ) * (V x ^ (3⁻¹ : ℂ))⁻¹
    HasDerivAt (fun x => q * d⁻¹ * (-s * ComplexFunctions.arctan ((1 + 2 * Y x) * s⁻¹) -
      (3 * 2⁻¹) * Complex.log (k * (Y x - 1))) - q * (2 * d)⁻¹ * Complex.log (V x))
      ((U t ^ (3⁻¹ : ℂ) * (V t ^ (3⁻¹ : ℂ)) ^ 2)⁻¹) t := by
  let E : HeadInterpretation ℂ := HeadInterpretation.none
  obtain ⟨hy, hpartial⟩ := hasDerivAt_cube_root_partial_fraction
    (ArctanDerivativeLaws.complex_away_from_log_cut E)
    (fun z hz => ⟨Complex.slitPlane_ne_zero hz, Complex.hasDerivAt_log hz⟩) hs ha hl
  have hY := (complex_third_power_quotient hU hV hu hv (q := q)).2
  obtain ⟨r3, r0, _⟩ := complex_third_power_and_derivative hU hu
  obtain ⟨s3, s0, _⟩ := complex_third_power_and_derivative hV hv
  have dL := (Complex.hasDerivAt_log hv).comp t hV
  refine ((((hpartial.comp t hY).const_mul (q * d⁻¹)).sub (dL.const_mul (q * (2 * d)⁻¹))).congr_deriv ?_)
  dsimp only at r3 s3
  rw [mul_comm (V t)⁻¹ d]
  simpa only [r3, s3] using cube_root_quotient_partial_fraction_value hq hd r0 s0 hy

/-- Nonproportional linear forms give a varying cube-root quotient. Its
arctangent test either varies or is already off the cut near the point. -/
theorem complex_cube_root_quotient_varies {a b c d q s k t : ℂ}
    (hdet : b * c ≠ a * d) (hq : q ≠ 0) (hs : s ≠ 0) (hk : k ≠ 0)
    (hU : ∀ᶠ v in 𝓝 t, a + b * v ∈ Complex.slitPlane)
    (hV : ∀ᶠ v in 𝓝 t, c + d * v ∈ Complex.slitPlane) :
    let Y : ℂ → ℂ := fun v => q * (a + b * v) ^ (3⁻¹ : ℂ) * ((c + d * v) ^ (3⁻¹ : ℂ))⁻¹
    let A : ℂ → ℂ := fun v => (1 + 2 * Y v) * s⁻¹
    HasNonzeroDerivativeNear t (fun v => k * (Y v - 1)) ∧
      (HasNonzeroDerivativeNear t (fun v => 1 + A v ^ 2) ∨
        ∀ᶠ v in 𝓝 t, 1 + A v ^ 2 ∈ Complex.slitPlane) := by
  let U (v : ℂ) := a + b * v
  let V (v : ℂ) := c + d * v
  let Y (v : ℂ) := q * U v ^ (3⁻¹ : ℂ) * (V v ^ (3⁻¹ : ℂ))⁻¹
  let A (v : ℂ) := (1 + 2 * Y v) * s⁻¹
  let D (v : ℂ) := Y v * (3⁻¹ * (b * V v - d * U v) * (U v * V v)⁻¹)
  have lin (z m v : ℂ) : HasDerivAt (fun v => z + m * v) m v := by
    simpa only [mul_one] using ((hasDerivAt_id' v).const_mul m).const_add z
  have det (v : ℂ) : b * V v - d * U v ≠ 0 := by
    dsimp only [U, V]
    rw [show b * (c + d * v) - d * (a + b * v) = b * c - a * d by ring]
    exact sub_ne_zero.mpr hdet
  have hY : ∀ᶠ v in 𝓝 t, HasDerivAt Y (D v) v ∧ D v ≠ 0 := by
    filter_upwards [hU, hV] with v hu hv
    refine ⟨(complex_third_power_quotient (lin a b v) (lin c d v) hu hv).2, ?_⟩
    have r0 := (complex_third_power_and_derivative (lin a b v) hu).2.1
    have v0 := (complex_third_power_and_derivative (lin c d v) hv).2.1
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hq r0) (inv_ne_zero v0))
      (mul_ne_zero (mul_ne_zero (by norm_num) (det v))
        (inv_ne_zero (mul_ne_zero (Complex.slitPlane_ne_zero hu) (Complex.slitPlane_ne_zero hv))))
  have hA : ∀ᶠ v in 𝓝 t, HasDerivAt A (2 * D v * s⁻¹) v ∧ 2 * D v * s⁻¹ ≠ 0 :=
    hY.mono fun _ hv => ⟨((hv.1.const_mul 2).const_add 1).mul_const s⁻¹,
      mul_ne_zero (mul_ne_zero two_ne_zero hv.2) (inv_ne_zero hs)⟩
  refine ⟨⟨fun v => k * D v, nhdsWithin_le_nhds (hY.mono fun _ hv =>
    ⟨(hv.1.sub_const 1).const_mul k, mul_ne_zero hk hv.2⟩)⟩, ?_⟩
  by_cases h0 : A t = 0
  · apply Or.inr
    have h : 1 + A t ^ 2 ∈ Complex.slitPlane := by simp [h0]
    exact ((hA.self_of_nhds.1.continuousAt.pow 2).const_add 1).eventually (Complex.isOpen_slitPlane.mem_nhds h)
  · apply Or.inl
    refine ⟨fun v => 2 * A v * (2 * D v * s⁻¹), nhdsWithin_le_nhds ?_⟩
    filter_upwards [hA, hA.self_of_nhds.1.continuousAt.eventually_ne h0] with v hv hv0
    refine ⟨?_, mul_ne_zero (mul_ne_zero two_ne_zero hv0) hv.2⟩
    simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one, Pi.pow_apply] using (hv.1.pow 2).const_add 1

end OSR.Toolkit
