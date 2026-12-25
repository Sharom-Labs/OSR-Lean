module

public import OSR.FractionalPower.Functions

@[expose] public section
noncomputable section

/-! # Derivatives of the hyperbolic functions -/

namespace OSR.Toolkit

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem hasDerivAt_tanh_of_cosh_ne_zero {I : FieldInterpretation 𝕜} (C : TrigAndExpLaws I) {u : 𝕜} (h : I.fn .cosh u ≠ 0) :
    HasDerivAt (I.fn .tanh) ((I.fn .cosh u ^ 2)⁻¹) u := by
  have e : I.fn .tanh = fun v => I.fn .sinh v * (I.fn .cosh v)⁻¹ := funext C.tanh_eq
  rw [e]
  refine ((C.sinh u).fun_mul ((C.cosh u).fun_inv h)).congr_deriv ?_
  field_simp
  linear_combination C.hsq u

theorem hasDerivAt_coth_of_sinh_ne_zero {I : FieldInterpretation 𝕜} (C : TrigAndExpLaws I) {u : 𝕜} (h : I.fn .sinh u ≠ 0) :
    HasDerivAt (I.fn .coth) (-(I.fn .sinh u ^ 2)⁻¹) u := by
  have e : I.fn .coth = fun v => I.fn .cosh v * (I.fn .sinh v)⁻¹ := funext C.coth_eq
  rw [e]
  refine ((C.cosh u).fun_mul ((C.sinh u).fun_inv h)).congr_deriv ?_
  field_simp
  linear_combination -C.hsq u

theorem hasDerivAt_fieldInterpretation_sech {I : FieldInterpretation 𝕜} (C : TrigAndExpLaws I) {u : 𝕜} (h : I.fn .cosh u ≠ 0) :
    HasDerivAt (I.fn .sech) (-(I.fn .sinh u * (I.fn .cosh u ^ 2)⁻¹)) u := by
  have e : I.fn .sech = fun v => (I.fn .cosh v)⁻¹ := funext C.sech_eq
  rw [e]
  refine ((C.cosh u).fun_inv h).congr_deriv ?_
  field_simp

theorem hasDerivAt_fieldInterpretation_csch {I : FieldInterpretation 𝕜} (C : TrigAndExpLaws I) {u : 𝕜} (h : I.fn .sinh u ≠ 0) :
    HasDerivAt (I.fn .csch) (-(I.fn .cosh u * (I.fn .sinh u ^ 2)⁻¹)) u := by
  have e : I.fn .csch = fun v => (I.fn .sinh v)⁻¹ := funext C.csch_eq
  rw [e]
  refine ((C.sinh u).fun_inv h).congr_deriv ?_
  field_simp

end

end OSR.Toolkit
