module

public import OSR.HeadSemantics
import OSR.Toolkit.LinearCombination

@[expose] public section
noncomputable section

/-! # Section 4.7.4: powers and the logarithmic derivative at a double angle, `d / b = 2`. -/

/-! ## Rules proved by a record with the same or weaker conditions -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem complex_power_defined_add {E : HeadInterpretation ℂ} {u m p : ℂ}
    (hm : (PowerExtension.complexWithHeads E).powDefined u m)
    (hp : (PowerExtension.complexWithHeads E).powDefined u p) :
    (PowerExtension.complexWithHeads E).powDefined u (m + p) := by
  rcases hm with hm | ⟨hu, k, rfl⟩
  · exact Or.inl hm
  rcases hp with hp | ⟨_, j, rfl⟩
  · exact Or.inl hp
  exact Or.inr ⟨hu, k + j, by push_cast; rfl⟩

theorem double_angle_logarithmic_derivative {E : HeadInterpretation ℂ} {a b c d x : ℂ}
    (h : b * c + -1 * a * d = 0) (hb : b ≠ 0) (hd : d * b⁻¹ = 2)
    (hs : (FieldInterpretation.complex.withHeadInterpretation E).sin (a + b * x) ≠ 0)
    (hc : (FieldInterpretation.complex.withHeadInterpretation E).cos (a + b * x) ≠ 0) :
    (FieldInterpretation.complex.withHeadInterpretation E).cos (c + d * x) * d *
        ((FieldInterpretation.complex.withHeadInterpretation E).sin (c + d * x))⁻¹ =
      -(FieldInterpretation.complex.withHeadInterpretation E).sin (a + b * x) * b *
        ((FieldInterpretation.complex.withHeadInterpretation E).cos (a + b * x))⁻¹ +
      (FieldInterpretation.complex.withHeadInterpretation E).cos (a + b * x) * b *
        ((FieldInterpretation.complex.withHeadInterpretation E).sin (a + b * x))⁻¹ := by
  have D : d = 2 * b := (mul_inv_eq_iff_eq_mul₀ hb).mp hd
  have A : c + d * x = 2 * (a + b * x) := by
    apply mul_left_cancel₀ hb
    linear_combination h + (a + b * x) * D
  have L := InterpretationLaws.complexWithHeads E
  have hsq := L.fn.sq (a + b * x)
  rw [A, L.fn.sin_two, L.fn.cos_two, D]
  generalize (FieldInterpretation.complex.withHeadInterpretation E).sin (a + b * x) = S at hs hsq ⊢
  generalize (FieldInterpretation.complex.withHeadInterpretation E).cos (a + b * x) = C at hc hsq ⊢
  field_simp
  linear_combination -hsq

end OSR.Rubi
