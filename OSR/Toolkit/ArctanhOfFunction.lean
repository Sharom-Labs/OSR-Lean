module

public import OSR.FractionalPower.InverseFunctions
import OSR.Toolkit.ArctanhByParts

@[expose] public section

/-! # Derivatives of `arctanh u` and `arccoth u`, as the rules write them

`hasDerivAt_arctanh_comp_and_arctanh_inv_comp` with `1 + -1 * u ^ 2` for `1 - u ^ 2`. The rules write `arccoth u` as `arctanh u⁻¹`. -/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜}

theorem one_sub_sq_ne_zero_of_arctanh_defined (ic : InverseFunctionDerivativeLaws I) {u : 𝕜} (h : I.fnDefined .arctanh u) : ¬1 + -1 * u ^ 2 = 0 := fun e =>
  ((hasDerivAt_arctanh_comp_and_arctanh_inv_comp ic (hasDerivAt_id' u)).1 h).1 (by linear_combination e)

theorem one_sub_sq_ne_zero_of_arctanh_inv_defined (ic : InverseFunctionDerivativeLaws I) {u : 𝕜} (h : I.fnDefined .arctanh u⁻¹) (h0 : ¬u = 0) : ¬1 + -1 * u ^ 2 = 0 := fun e =>
  ((hasDerivAt_arctanh_comp_and_arctanh_inv_comp ic (hasDerivAt_id' u)).2 h0 h).1 (by linear_combination e)

theorem hasDerivAt_arctanh_comp (ic : InverseFunctionDerivativeLaws I) {u : 𝕜 → 𝕜} {u' t : 𝕜} (hu : HasDerivAt u u' t)
    (h : I.fnDefined .arctanh (u t)) :
    HasDerivAt (fun v => I.fn .arctanh (u v)) (u' * (1 + -1 * u t ^ 2)⁻¹) t :=
  ((hasDerivAt_arctanh_comp_and_arctanh_inv_comp ic hu).1 h).2.congr_deriv (by rw [show 1 + -1 * u t ^ 2 = 1 - u t ^ 2 by ring])

theorem hasDerivAt_arccoth_comp (ic : InverseFunctionDerivativeLaws I) {u : 𝕜 → 𝕜} {u' t : 𝕜} (hu : HasDerivAt u u' t) (h0 : ¬u t = 0)
    (h : I.fnDefined .arctanh (u t)⁻¹) :
    HasDerivAt (fun v => I.fn .arctanh (u v)⁻¹) (u' * (1 + -1 * u t ^ 2)⁻¹) t :=
  ((hasDerivAt_arctanh_comp_and_arctanh_inv_comp ic hu).2 h0 h).2.congr_deriv (by rw [show 1 + -1 * u t ^ 2 = 1 - u t ^ 2 by ring])

end OSR.Toolkit
