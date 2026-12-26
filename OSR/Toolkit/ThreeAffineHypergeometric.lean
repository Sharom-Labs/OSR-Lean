module

public import OSR.HeadSemantics
public import OSR.Toolkit.Hypergeometric2F1
import OSR.FractionalPower.WithExt
import OSR.Toolkit.BranchCuts
import OSR.Toolkit.Hypergeometric2F1Complex

@[expose] public section
noncomputable section

/-! # Complex three-affine hypergeometric chart

The normalized prefactor is differentiated using its original affine bases,
so the proof does not rearrange principal powers of different bases.
-/

namespace OSR.Toolkit

open OSR OSR.FractionalPower Filter Topology

/-- The pulled-back hypergeometric branch cut is thin. If `c*f = d*e`, the
argument is zero and the pullback is empty rather than a nonconstant map. -/
theorem frequently_one_sub_three_affine_hypergeometric_argument_mem_slitPlane
    {a b c d e f t : ℂ} (hD : b * c - a * d ≠ 0) (hΔ : b * e - a * f ≠ 0)
    (hL : e + f * t ≠ 0) :
    ∃ᶠ x in 𝓝 t, 1 - (c * f - d * e) * (a + b * x) / ((b * c - a * d) * (e + f * x)) ∈ Complex.slitPlane := by
  by_cases hk : c * f - d * e = 0
  · simp [hk, Complex.one_mem_slitPlane]
  · have dA : HasDerivAt (fun x => a + b * x) b t := by
      simpa using ((hasDerivAt_id' t).const_mul b).const_add a
    have dL : HasDerivAt (fun x => e + f * x) f t := by
      simpa using ((hasDerivAt_id' t).const_mul f).const_add e
    have h := (((dA.const_mul (c * f - d * e)).fun_div (dL.const_mul (b * c - a * d))
      (mul_ne_zero hD hL)).const_sub 1)
    refine frequently_mem_slitPlane_of_hasDerivAt h ?_
    apply neg_ne_zero.mpr
    apply div_ne_zero _ (pow_ne_zero _ (mul_ne_zero hD hL))
    convert mul_ne_zero hk (mul_ne_zero hD hΔ) using 1
    ring

/-- Derivative of the normalized three-affine formula, before dividing by the
constant `(m+1) * Δ`. The hypotheses on the affine powers permit integral
powers on the cut of their bases. The only extra point cut is `1-z`. -/
theorem hasDerivAt_three_affine_normalized_hypergeometric2F1 {E : HeadInterpretation ℂ}
    {a b c d e f m n p t : ℂ} (hmp : m + n + p + 2 = 0)
    (hm : ¬IsNonpositiveInteger (m + 1)) (hD : b * c - a * d ≠ 0)
    (hA : (PowerExtension.complexWithHeads E).powDefined (a + b * t) m)
    (hC : (PowerExtension.complexWithHeads E).powDefined (c + d * t) n)
    (hL : (PowerExtension.complexWithHeads E).powDefined (e + f * t) p)
    (hcut : 1 - (c * f - d * e) * (a + b * t) / ((b * c - a * d) * (e + f * t)) ∈ Complex.slitPlane) :
    let z := fun x => (c * f - d * e) * (a + b * x) / ((b * c - a * d) * (e + f * x))
    HasDerivAt (fun x => (a + b * x) ^ (m + 1) * (c + d * x) ^ n * (e + f * x) ^ (p + 1) *
      (1 - z x) ^ (-n) * hypergeometric2F1 (m + 1) (-n) (m + 2) (z x))
      ((m + 1) * ((b * e - a * f) * ((a + b * t) ^ m * (c + d * t) ^ n * (e + f * t) ^ p))) t := by
  dsimp only
  let A := fun x => a + b * x
  let C := fun x => c + d * x
  let L := fun x => e + f * x
  let D := b * c - a * d
  let Δ := b * e - a * f
  let N := c * f - d * e
  let z := fun x => N * A x / (D * L x)
  let y := fun x => A x ^ (m + 1) * C x ^ n * L x ^ (p + 1)
  let V := A t ^ m * C t ^ n * L t ^ p
  let zd := N * Δ / (D * L t ^ 2)
  let B := 1 - z t
  have K := PowerDerivativeLaws.complexWithHeads E
  have hA0 : A t ≠ 0 := K.ne_zero _ _ hA
  have hC0 : C t ≠ 0 := K.ne_zero _ _ hC
  have hL0 : L t ≠ 0 := K.ne_zero _ _ hL
  have hB : B ≠ 0 := Complex.slitPlane_ne_zero hcut
  have hΔ : Δ ≠ 0 := by
    intro h0
    apply hB
    change 1 - _ = 0
    rw [one_sub_three_affine_hypergeometric_argument hD hL0]
    simp [show b * e - a * f = 0 from h0]
  have eB : B = Δ * C t / (D * L t) := one_sub_three_affine_hypergeometric_argument hD hL0
  have ey : y t = V * A t * L t := by
    dsimp only [y, V]
    rw [Complex.cpow_add _ _ hA0, Complex.cpow_add _ _ hL0, Complex.cpow_one, Complex.cpow_one]
    ring
  have dA : HasDerivAt A b t := by simpa [A] using ((hasDerivAt_id' t).const_mul b).const_add a
  have dL : HasDerivAt L f t := by simpa [L] using ((hasDerivAt_id' t).const_mul f).const_add e
  have dz : HasDerivAt z zd t := by
    refine ((dA.const_mul N).fun_div (dL.const_mul D) (mul_ne_zero hD hL0)).congr_deriv ?_
    dsimp only [zd]
    field_simp [show D ≠ 0 from hD, hL0]
    dsimp only [A, L, Δ]
    ring
  have dy : HasDerivAt y ((m + 1) * (Δ * V) - n * (zd / B) * y t) t := by
    have h1 := K.hasDerivAt_affine_pow_div (K.defined_of_eq_add_int 1 hA (by simp : m + 1 = _))
    have h2 := K.hasDerivAt_affine_pow_div hC
    have h3 := K.hasDerivAt_affine_pow_div (K.defined_of_eq_add_int 1 hL (by simp : p + 1 = _))
    refine ((h1.fun_mul h2).fun_mul h3).congr_deriv ?_
    change (((m + 1) * b * A t ^ (m + 1) / A t) * C t ^ n +
      A t ^ (m + 1) * (n * d * C t ^ n / C t)) * L t ^ (p + 1) +
      A t ^ (m + 1) * C t ^ n * ((p + 1) * f * L t ^ (p + 1) / L t) = _
    rw [ey, eB, Complex.cpow_add _ _ hA0, Complex.cpow_add _ _ hL0, Complex.cpow_one, Complex.cpow_one]
    have hp : p + 1 = -(m + n + 1) := by linear_combination hmp
    rw [hp]
    dsimp only [V, zd]
    field_simp [show Δ ≠ 0 from hΔ, show D ≠ 0 from hD, hA0, hC0, hL0]
    generalize A t ^ m = u, C t ^ n = v, L t ^ p = w
    dsimp only [A, C, L, Δ, N]
    ring
  have rel : y t * zd = (Δ * V) * z t := by
    rw [ey]
    dsimp only [z, zd]
    field_simp [show D ≠ 0 from hD, hL0]
  simpa only [A, C, L, D, Δ, N, z, y, V, show m + 1 + 1 = m + 2 by ring] using
    hasDerivAt_normalized_mul_hypergeometric2F1_complex (z := z) (y := y) hm hcut dz dy rel

end OSR.Toolkit
