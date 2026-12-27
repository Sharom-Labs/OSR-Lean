module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.InverseFunctions

@[expose] public section

/-! # The common linked quadratic derivative for arctanh and arccoth -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜}

/-- The quadratic with coefficients linked by `e = -c²d`. -/
def linkedBase (c d x : 𝕜) : 𝕜 := d + (-(c ^ 2 * d)) * x ^ 2

/-- The derivative for the direct arctanh argument, expressed through the linked quadratic. -/
theorem linked_direct_derivative (ic : InverseFunctionDerivativeLaws I) {a b c d t : 𝕜}
    (hA : I.fnDefined .arctanh (c * t)) (hB : linkedBase c d t ≠ 0) :
    HasDerivAt (fun x => a + b * I.fn .arctanh (c * x)) (b * c * d / linkedBase c d t) t := by
  refine (((hasDerivAt_fun_comp (f := fun x => c * x) (ic.hasDerivAt_arctanh _ hA)
    ((hasDerivAt_id' t).const_mul c)).const_mul b).const_add a).congr_deriv ?_
  have hlink : linkedBase c d t = d * (1 + -(c * t) ^ 2) := by unfold linkedBase; ring
  have hd := left_ne_zero_of_mul (hlink ▸ hB)
  have h0 := right_ne_zero_of_mul (hlink ▸ hB)
  rw [hlink]
  field_simp

/-- The same derivative for the reciprocal arctanh argument (arccoth). -/
theorem linked_reciprocal_derivative (ic : InverseFunctionDerivativeLaws I) {a b c d t : 𝕜}
    (hA : I.fnDefined .arctanh (c * t)⁻¹) (hct : c * t ≠ 0) (hB : linkedBase c d t ≠ 0) :
    HasDerivAt (fun x => a + b * I.fn .arctanh (c * x)⁻¹) (b * c * d / linkedBase c d t) t := by
  refine (((hasDerivAt_fun_comp (f := fun x => (c * x)⁻¹) (ic.hasDerivAt_arctanh _ hA)
    (((hasDerivAt_id' t).const_mul c).fun_inv hct)).const_mul b).const_add a).congr_deriv ?_
  have hlink : linkedBase c d t = d * (1 + -(c * t) ^ 2) := by unfold linkedBase; ring
  have hd := left_ne_zero_of_mul (hlink ▸ hB)
  have h0 := right_ne_zero_of_mul (hlink ▸ hB)
  have hc := left_ne_zero_of_mul hct
  have ht := right_ne_zero_of_mul hct
  have hr : 1 + -((c * t)⁻¹) ^ 2 = -(1 + -(c * t) ^ 2) / (c * t) ^ 2 := by
    field_simp
    ring
  rw [hlink, hr]
  generalize 1 + -(c * t) ^ 2 = D at *
  field_simp

end OSR.Rubi
