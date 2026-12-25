module

public import OSR.Interp
import OSR.Toolkit.Tangent
import OSR.Toolkit.Trigonometric

@[expose] public section
noncomputable section

/-! # Section 4.3: integer exponents, and squares of tangent and cotangent -/

namespace OSR.Rubi.Section04_03

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp]
  _root_.OSR.Toolkit.conditionBCPlusADNonzero
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem exists_intValue_two : ∃ n, intValue? (2 : ℂ) = some n := Toolkit.exists_intValue_of_eq_intCast _ 2 (by norm_num)

theorem neg_one_not_nonneg_integer : ¬∃ n, intValue? (-1 : ℂ) = some n ∧ 0 ≤ n := by
  rintro ⟨n, hn, h0⟩
  have h1 := (intValue?_eq_some_iff _ _).1 hn
  have h2 : n = -1 := by exact_mod_cast h1.symm
  omega

theorem eq_zero_of_sq_add_sq_eq_zero (a b : ℝ) (h : a ^ 2 + b ^ 2 = 0) : a = 0 ∧ b = 0 := by
  constructor <;> nlinarith [sq_nonneg a, sq_nonneg b]

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp]
  _root_.OSR.Toolkit.conditionBCPlusADNonzero
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

theorem hasDerivAt_real_cot_linear (a b t : ℝ) (h : FieldInterpretation.real.fnDefined .cot (a + b * t)) :
    HasDerivAt (fun v => FieldInterpretation.real.fn .cot (a + b * v))
      (-(1 + FieldInterpretation.real.fn .cot (a + b * t) ^ 2) * b) t :=
  (Toolkit.hasDerivAt_real_csc_linear_and_cot_linear a b t h).2.congr_deriv (by rw [Toolkit.real_csc_sq_eq_one_add_cot_sq _ h])

theorem real_sec_sq_eq_one_add_tan_sq (z : ℝ) (h : FieldInterpretation.real.tanDefined z) :
    1 + FieldInterpretation.real.tan z ^ 2 ≠ 0 ∧ FieldInterpretation.real.fn .sec z ^ 2 = 1 + FieldInterpretation.real.tan z ^ 2 := by
  have h1 := Toolkit.real_trig_derivatives.2.2 z
  have h2 : FieldInterpretation.real.cos z ≠ 0 := h
  have h3 : FieldInterpretation.real.fn .sec z ^ 2 = 1 + FieldInterpretation.real.tan z ^ 2 := by
    rw [Toolkit.real_trig_quotients.1, Toolkit.real_trig_quotients.2.1]
    field_simp
    linear_combination -h1
  refine ⟨?_, h3⟩
  rw [← h3, Toolkit.real_trig_quotients.2.1]
  exact pow_ne_zero 2 (inv_ne_zero h2)

theorem hasDerivAt_complex_cot_linear (a b t : ℂ) (h : FieldInterpretation.complex.fnDefined .cot (a + b * t)) :
    HasDerivAt (fun v => FieldInterpretation.complex.fn .cot (a + b * v))
      (-(1 + FieldInterpretation.complex.fn .cot (a + b * t) ^ 2) * b) t :=
  (Toolkit.hasDerivAt_complex_csc_linear_and_cot_linear a b t h).2.congr_deriv (by rw [Toolkit.complex_csc_sq_eq_one_add_cot_sq _ h])

theorem complex_sec_sq_eq_one_add_tan_sq (z : ℂ) (h : FieldInterpretation.complex.tanDefined z) :
    1 + FieldInterpretation.complex.tan z ^ 2 ≠ 0 ∧ FieldInterpretation.complex.fn .sec z ^ 2 = 1 + FieldInterpretation.complex.tan z ^ 2 := by
  have h1 := Toolkit.complex_trig_derivatives.2.2 z
  have h2 : FieldInterpretation.complex.cos z ≠ 0 := h
  have h3 : FieldInterpretation.complex.fn .sec z ^ 2 = 1 + FieldInterpretation.complex.tan z ^ 2 := by
    rw [Toolkit.complex_trig_quotients.1, Toolkit.complex_trig_quotients.2.1]
    field_simp
    linear_combination -h1
  refine ⟨?_, h3⟩
  rw [← h3, Toolkit.complex_trig_quotients.2.1]
  exact pow_ne_zero 2 (inv_ne_zero h2)

end

end OSR.Rubi.Section04_03
