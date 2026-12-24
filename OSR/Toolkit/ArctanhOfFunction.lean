module

public import OSR.Toolkit.WeightedArccosh

@[expose] public section

/-! # Derivatives of `arctanh u` and `arccoth u`

Both are `u' / (1 - u²)`, over ℝ and over ℂ, wherever the function has a value. The rules write `arccoth u` as
`arctanh u⁻¹`. -/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜}

theorem one_sub_sq_ne (ic : InvCalc I) {u : 𝕜} (h : I.fnDefined .arctanh u) : ¬1 + -1 * u ^ 2 = 0 := fun e =>
  ic.arctanh_ne _ h (by linear_combination e)

theorem one_sub_sq_ne_inv (ic : InvCalc I) {u : 𝕜} (h : I.fnDefined .arctanh u⁻¹) (h0 : ¬u = 0) : ¬1 + -1 * u ^ 2 = 0 := fun e =>
  ic.arctanh_ne _ h (by field_simp; linear_combination -e)

theorem hasDerivAt_arctanh_of (ic : InvCalc I) {u : 𝕜 → 𝕜} {u' t : 𝕜} (hu : HasDerivAt u u' t)
    (h : I.fnDefined .arctanh (u t)) :
    HasDerivAt (fun v => I.fn .arctanh (u v)) (u' * (1 + -1 * u t ^ 2)⁻¹) t := by
  have h1 := one_sub_sq_ne ic h
  refine ((ic.arctanh_at _ h).comp t hu).congr_deriv ?_
  have e : (1 : 𝕜) - u t ^ 2 = 1 + -1 * u t ^ 2 := by ring
  first
    | (rw [e]; ring)
    | (rw [← sub_eq_add_neg, e]; ring)
    | ring

theorem hasDerivAt_arccoth_of (ic : InvCalc I) {u : 𝕜 → 𝕜} {u' t : 𝕜} (hu : HasDerivAt u u' t) (h0 : ¬u t = 0)
    (h : I.fnDefined .arctanh (u t)⁻¹) :
    HasDerivAt (fun v => I.fn .arctanh (u v)⁻¹) (u' * (1 + -1 * u t ^ 2)⁻¹) t := by
  have h1 := one_sub_sq_ne_inv ic h h0
  refine (hasDerivAt_arctanh_of ic (hu.fun_inv h0) h).congr_deriv ?_
  have e : 1 + -1 * (u t)⁻¹ ^ 2 = -(1 + -1 * u t ^ 2) * (u t ^ 2)⁻¹ := by field_simp; ring
  rw [e]
  generalize 1 + -1 * u t ^ 2 = w at *
  field_simp

end OSR.Toolkit
