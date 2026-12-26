module

public import OSR.Heads.EllipticE
public import OSR.Toolkit.BranchCuts
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import OSR.SymDeriv
import OSR.Toolkit.EllipticScaledArcsine

@[expose] public section
noncomputable section

/-! The scaled arcsine coordinate for exterior quartics, and its weighted primitive. -/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.Heads Filter Topology

/-- The weighted exterior primitive uses the quotient-root prefactor without splitting
    principal roots. This also works for a nonreal quadratic coefficient. -/
theorem hasDerivAt_weighted_exterior_scaled_arcsine {α β k t : ℂ}
    (hα : α ≠ 0) (hβ : β ≠ 0) (hβ' : β - 1 ≠ 0) (hk : k ≠ 0)
    (hP : α + β * t ^ 2 ∈ Complex.slitPlane)
    (hU : (α + β * t ^ 2 - t ^ 2) / (α + β * t ^ 2) ∈ Complex.slitPlane)
    (hV : α / (α + β * t ^ 2) ∈ Complex.slitPlane)
    (hA : k * (α + β * t ^ 2) * (α + β * t ^ 2 - t ^ 2) ∈ Complex.slitPlane) :
    let P := fun x : ℂ => α + β * x ^ 2
    let Q := fun x : ℂ => P x - x ^ 2
    let A := fun x : ℂ => k * P x * Q x
    let K := fun x : ℂ => ComplexFunctions.sqrt (P x) * ComplexFunctions.sqrt (Q x / P x) /
      (ComplexFunctions.sqrt (A x) * ComplexFunctions.sqrt (α / P x))
    let φ := fun x : ℂ => ComplexFunctions.arcsin (x / ComplexFunctions.sqrt (P x))
    HasDerivAt (fun x => x * Q x / ((β - 1) * ComplexFunctions.sqrt (A x)) -
      (α / (β * (β - 1))) * (K x * complexEllipticE (φ x) β))
      ((t ^ 2 + α / β) / ComplexFunctions.sqrt (A t)) t := by
  dsimp only
  let P := fun x : ℂ => α + β * x ^ 2
  let Q := fun x : ℂ => P x - x ^ 2
  let A := fun x : ℂ => k * P x * Q x
  change A t ∈ Complex.slitPlane at hA
  obtain ⟨_, dE⟩ := hasDerivAt_elliptic_scaled_arcsine_ratio hα hk hP hU hV hA
  let u := ComplexFunctions.sqrt (A t)
  have u0 : u ≠ 0 := sqrt_ne_zero_of_mem_slitPlane hA
  have p0 : P t ≠ 0 := Complex.slitPlane_ne_zero hP
  have id' := hasDerivAt_id' t
  have dP : HasDerivAt P (2 * β * t) t :=
    (((id'.fun_pow 2).const_mul β).const_add α).congr_deriv (by simp; ring)
  have dQ : HasDerivAt Q (2 * (β - 1) * t) t :=
    (dP.sub (id'.fun_pow 2)).congr_deriv (by simp; ring)
  have dA := ((dP.const_mul k).fun_mul dQ)
  refine (((id'.fun_mul dQ).div ((dA.cpow_const (c := (2 : ℂ)⁻¹) hA).const_mul (β - 1))
    (mul_ne_zero hβ' u0)).sub (dE.const_mul (α / (β * (β - 1))))).congr_deriv ?_
  rw [show (2 : ℂ)⁻¹ - 1 = -2⁻¹ by norm_num, Complex.cpow_neg]
  change ((1 * Q t + t * (2 * (β - 1) * t)) * ((β - 1) * u) -
      t * Q t * ((β - 1) * ((2 : ℂ)⁻¹ * u⁻¹ *
      (k * (2 * β * t) * Q t + k * P t * (2 * (β - 1) * t))))) /
      ((β - 1) * u) ^ 2 - α / (β * (β - 1)) * ((α / P t) / u) =
      (t ^ 2 + α / β) / u
  have us : u ^ 2 = k * P t * Q t := SymbolicDerivative.FnC.sqrt_sq _
  generalize u = z at u0 us ⊢
  field_simp [u0, p0, hβ, hβ']
  simp only [pow_succ z 2, us]
  dsimp only [Q, P]
  ring

/-- The normalized exterior factors. No reality hypothesis on the middle coefficient is needed. -/
theorem exterior_scaled_arcsine_coefficients {a b c D : ℂ} (ha : a ≠ 0) (hc : c ≠ 0)
    (hD : D ≠ 0) (hdisc : D ^ 2 = b ^ 2 - 4 * a * c) :
    let α := a / D
    let β := (b + D) / (2 * D)
    let k := D ^ 2 / a
    α ≠ 0 ∧ β ≠ 0 ∧ β - 1 ≠ 0 ∧ k ≠ 0 ∧
      ∀ x : ℂ, a + b * x ^ 2 + c * x ^ 4 = k * (α + β * x ^ 2) * (α + β * x ^ 2 - x ^ 2) := by
  dsimp only
  have hp : b + D ≠ 0 := by
    intro h
    have hb : b = -D := by linear_combination h
    have he : 4 * a * c = 0 := by rw [hb, neg_sq] at hdisc; linear_combination hdisc
    exact mul_ne_zero (mul_ne_zero (by norm_num) ha) hc he
  have hm : b - D ≠ 0 := by
    intro h
    have hb : b = D := sub_eq_zero.mp h
    have he : 4 * a * c = 0 := by rw [hb] at hdisc; linear_combination hdisc
    exact mul_ne_zero (mul_ne_zero (by norm_num) ha) hc he
  refine ⟨div_ne_zero ha hD, div_ne_zero hp (mul_ne_zero (by norm_num) hD), ?_,
    div_ne_zero (pow_ne_zero 2 hD) ha, fun x => ?_⟩
  · have he : (b + D) / (2 * D) - 1 = (b - D) / (2 * D) := by field_simp; ring
    rw [he]
    exact div_ne_zero hm (mul_ne_zero (by norm_num) hD)
  · field_simp
    linear_combination x ^ 4 * hdisc

/-- The denominator of each normalized cut is nonzero wherever the quartic is nonzero. -/
theorem exterior_scaled_arcsine_hasNonzeroDerivativeNear {α β t : ℂ} (hα : α ≠ 0) (hβ : β ≠ 0)
    (hP : ∀ᶠ x in 𝓝 t, α + β * x ^ 2 ≠ 0) :
    HasNonzeroDerivativeNear t (fun x => α + β * x ^ 2) ∧
    HasNonzeroDerivativeNear t (fun x => (α + β * x ^ 2 - x ^ 2) * (α + β * x ^ 2)⁻¹) ∧
    HasNonzeroDerivativeNear t (fun x => α * (α + β * x ^ 2)⁻¹) := by
  refine ⟨((HasNonzeroDerivativeNear.sq t).const_mul hβ).const_add α, ?_, ?_⟩
  · have hn : (β - 1) * α + -(α * β) ≠ 0 := by
      convert neg_ne_zero.mpr hα using 1; ring
    refine (HasNonzeroDerivativeNear.quadratic_ratio hα hα hn hP).congr (fun x => ?_)
    rw [mul_inv]
    field_simp [hα]
    ring
  · have hn : (0 : ℂ) * α + -(α * β) ≠ 0 := by simpa using neg_ne_zero.mpr (mul_ne_zero hα hβ)
    refine (HasNonzeroDerivativeNear.quadratic_ratio hα hα hn hP).congr (fun x => ?_)
    rw [mul_inv]
    field_simp [hα]
    simp

end OSR.Toolkit
