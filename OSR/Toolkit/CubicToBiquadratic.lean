module

public import OSR.Toolkit.SquareRootCalc
import Mathlib.Tactic.TypeStar

@[expose] public section

/-! # Two Möbius charts from a cubic to a biquadratic radical -/

namespace OSR.Toolkit

open OSR.FractionalPower

variable {K : Type*} [Field K]

/-- The cubic factors become even quadratics in the direct chart. The homogeneous
identity does not distinguish any choices of square-root branches. -/
theorem cubic_to_biquadratic_homogeneous {s z : K} (hs : s ^ 2 = 3) :
    let H := 1 + s + z
    let N := s - 1 - z
    (H ^ 2 - N ^ 2) * ((7 - 4 * s) * H ^ 2 + N ^ 2) =
      16 * s * (2 - s) * (1 + z ^ 3) := by
  dsimp
  have h₁ : (1 + s + z) ^ 2 - (s - 1 - z) ^ 2 = 4 * s * (1 + z) := by ring
  have h₂ : (7 - 4 * s) * (1 + s + z) ^ 2 + (s - 1 - z) ^ 2 =
      4 * (2 - s) * (1 - z + z ^ 2) := by
    linear_combination (-4 * s - 8 * z) * hs
  rw [h₁, h₂]
  ring

variable [CharZero K]

/-- The transformed quartic in the chart `N/H`. The scaling puts the entire
source radical under one square root, rather than choosing roots of separate factors. -/
theorem cubic_to_biquadratic_direct {a s z : K} (hs : s ^ 2 = 3) (hh : 1 + s + z ≠ 0) :
    let y := (s - 1 - z) / (1 + s + z)
    a / (16 * s * (2 - s)) * ((1 - y ^ 2) * (7 - 4 * s + y ^ 2)) =
      a * (1 + z ^ 3) / (1 + s + z) ^ 4 := by
  have sn : s ≠ 0 := by rintro rfl; norm_num at hs
  have hn : 2 - s ≠ 0 := by
    intro h
    rw [← sub_eq_zero.mp h] at hs
    norm_num at hs
  dsimp
  field_simp
  linear_combination a * cubic_to_biquadratic_homogeneous (z := z) hs

/-- The reciprocal chart `H/N` works across the pole of the direct chart. -/
theorem cubic_to_biquadratic_reciprocal {a s z : K} (hs : s ^ 2 = 3) (hn : s - 1 - z ≠ 0) :
    let u := (1 + s + z) / (s - 1 - z)
    a / (16 * s * (2 - s)) * ((u ^ 2 - 1) * ((7 - 4 * s) * u ^ 2 + 1)) =
      a * (1 + z ^ 3) / (s - 1 - z) ^ 4 := by
  have sn : s ≠ 0 := by rintro rfl; norm_num at hs
  have ht : 2 - s ≠ 0 := by
    intro h
    rw [← sub_eq_zero.mp h] at hs
    norm_num at hs
  dsimp
  field_simp
  linear_combination a * cubic_to_biquadratic_homogeneous (z := z) hs

omit [CharZero K] in
/-- The affine pole after a Möbius substitution, in homogeneous coordinates. -/
theorem cubic_to_biquadratic_linear (s q c d x : K) :
    let A := (1 - s) * d - c * q
    let B := (1 + s) * d - c * q
    A * (1 + s + q * x) + B * (s - 1 - q * x) = -2 * s * q * (c + d * x) := by
  dsimp
  ring

variable {F : Type*} [NontriviallyNormedField F]

/-- Derivative in the direct cubic-to-biquadratic chart. -/
theorem hasStrictDerivAt_cubic_to_biquadratic_direct {s q x : F} (h : 1 + s + q * x ≠ 0) :
    HasStrictDerivAt (fun t => (s - 1 - q * t) / (1 + s + q * t))
      (-2 * s * q / (1 + s + q * x) ^ 2) x := by
  have l := (hasStrictDerivAt_id x).const_mul q
  refine (((l.const_sub (s - 1)).div (l.const_add (1 + s)) h).congr_deriv ?_)
  simp only [mul_one]
  congr 1
  ring

/-- Derivative in the reciprocal cubic-to-biquadratic chart. -/
theorem hasStrictDerivAt_cubic_to_biquadratic_reciprocal {s q x : F} (h : s - 1 - q * x ≠ 0) :
    HasStrictDerivAt (fun t => (1 + s + q * t) / (s - 1 - q * t))
      (2 * s * q / (s - 1 - q * x) ^ 2) x := by
  have l := (hasStrictDerivAt_id x).const_mul q
  refine (((l.const_add (1 + s)).div (l.const_sub (s - 1)) h).congr_deriv ?_)
  simp only [mul_one]
  congr 1
  ring


/-- Transport the local integration density in the direct chart. Only nonzero
roots are required here; their branches are handled in the local multiplier. -/
theorem cubic_to_biquadratic_direct_density {s q c d f x W S : K}
    (s0 : s ≠ 0) (q0 : q ≠ 0) (w0 : W ≠ 0) (j0 : S ≠ 0)
    (h : 1 + s + q * x ≠ 0) (hc : c + d * x ≠ 0) :
    let D := 1 + s + q * x
    let y := (s - 1 - q * x) / D
    let A := (1 - s) * d - c * q
    let B := (1 + s) * d - c * q
    A + B * y ≠ 0 ∧
    (f / q * (D ^ 2 * S / W)) * ((1 / ((A + B * y) * S)) * (-2 * s * q / D ^ 2)) =
      (f / q * D) / ((c + d * x) * W) := by
  have e := cubic_to_biquadratic_linear s q c d x
  dsimp at e ⊢
  have key : (1 - s) * d - c * q + ((1 + s) * d - c * q) * ((s - 1 - q * x) / (1 + s + q * x)) =
      -2 * s * q * (c + d * x) / (1 + s + q * x) := by
    field_simp
    linear_combination e
  rw [key]
  refine ⟨div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr two_ne_zero) s0) q0) hc) h, ?_⟩
  field_simp

/-- Transport the local integration density in the reciprocal chart. The
numerator is the new coordinate, not one; the multiplier has reversed sign. -/
theorem cubic_to_biquadratic_reciprocal_density {s q c d f x W S : K}
    (s0 : s ≠ 0) (q0 : q ≠ 0) (w0 : W ≠ 0) (j0 : S ≠ 0)
    (h : s - 1 - q * x ≠ 0) (hc : c + d * x ≠ 0) :
    let D := s - 1 - q * x
    let y := (1 + s + q * x) / D
    let A := (1 - s) * d - c * q
    let B := (1 + s) * d - c * q
    B + A * y ≠ 0 ∧
    (-f / q * (D ^ 2 * S / W)) * ((y / ((B + A * y) * S)) * (2 * s * q / D ^ 2)) =
      (f / q * (1 + s + q * x)) / ((c + d * x) * W) := by
  have e := cubic_to_biquadratic_linear s q c d x
  dsimp at e ⊢
  have key : (1 + s) * d - c * q + ((1 - s) * d - c * q) * ((1 + s + q * x) / (s - 1 - q * x)) =
      -2 * s * q * (c + d * x) / (s - 1 - q * x) := by
    field_simp
    linear_combination e
  rw [key]
  refine ⟨div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr two_ne_zero) s0) q0) hc) h, ?_⟩
  field_simp

/-- The two denominators of the Möbius charts never vanish together. -/
theorem cubic_to_biquadratic_charts_cover {s z : K} (hs : s ^ 2 = 3) :
    1 + s + z ≠ 0 ∨ s - 1 - z ≠ 0 := by
  have s0 : s ≠ 0 := by rintro rfl; norm_num at hs
  by_contra! h
  exact mul_ne_zero two_ne_zero s0 (by linear_combination h.1 + h.2)

section
variable {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜}
open Filter Topology

/-- The ratio `D² √(R/D⁴) / √R` is locally constant wherever both roots have a
nonzero value. This does not distribute either principal root over a product. -/
theorem eventually_cubic_to_biquadratic_factor (Q : SquareRootLaws I) {t : 𝕜}
    {D R J : 𝕜 → 𝕜} (hD : ∀ᶠ v in 𝓝 t, DifferentiableAt 𝕜 D v)
    (hR : ∀ᶠ v in 𝓝 t, DifferentiableAt 𝕜 R v)
    (h : ∀ᶠ v in 𝓝 t, D v ≠ 0 ∧ R v ≠ 0 ∧ I.rootDefined (R v) 2 ∧ I.rootDefined (J v) 2 ∧
      J v = R v / D v ^ 4) :
    ∀ᶠ v in 𝓝 t, D v ^ 2 * I.root (J v) 2 * (I.root (R v) 2)⁻¹ =
      D t ^ 2 * I.root (J t) 2 * (I.root (R t) 2)⁻¹ := by
  let C (v : 𝕜) := D v ^ 2 * I.root (J v) 2 * (I.root (R v) 2)⁻¹
  have square : ∀ᶠ v in 𝓝 t, C v ^ 2 = 1 := h.mono fun v ⟨d0, r0, dr, dj, e⟩ => by
    change (D v ^ 2 * I.root (J v) 2 * (I.root (R v) 2)⁻¹) ^ 2 = 1
    rw [mul_pow, mul_pow, inv_pow, Q.sq _ dr, Q.sq _ dj, e]
    field_simp
  obtain ⟨d0, r0, dr, dj, -⟩ := h.self_of_nhds
  have j0 : J t ≠ 0 := h.self_of_nhds.2.2.2.2.symm ▸ div_ne_zero r0 (pow_ne_zero 4 d0)
  have sr0 : I.root (R t) 2 ≠ 0 := fun e => r0 (by rw [← Q.sq _ dr, e, zero_pow (by decide)])
  have hJ : DifferentiableAt 𝕜 J t :=
    (hR.self_of_nhds.div (hD.self_of_nhds.pow 4) (pow_ne_zero 4 d0)).congr_of_eventuallyEq
      (h.mono fun _ hv => hv.2.2.2.2)
  have hc : ContinuousAt C t := (hD.self_of_nhds.continuousAt.pow 2 |>.mul
    ((Q.deriv _ dj j0).continuousAt.comp hJ.continuousAt)).mul
    (((Q.deriv _ dr r0).continuousAt.comp hR.self_of_nhds.continuousAt).inv₀ sr0)
  have c0 : C t + C t ≠ 0 := by
    rw [← two_mul]
    exact mul_ne_zero two_ne_zero (fun he => by have hs := square.self_of_nhds; simp [he] at hs)
  filter_upwards [square, (hc.add_const (C t)).eventually_ne c0] with v hv hne
  have eq : (C v - C t) * (C v + C t) = 0 := by linear_combination hv - square.self_of_nhds
  exact sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_right hne)

end

end OSR.Toolkit
