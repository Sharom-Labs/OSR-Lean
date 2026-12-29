module

public import OSR.FractionalPower.Semantics
public import OSR.Toolkit.MonomialPower

@[expose] public section
noncomputable section

/-! Normalize a reciprocal polynomial by a positive square. -/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower

/-- The square scale stays positive on both signed real components. -/
theorem real_reciprocal_trinomial_at {a b c y p : ℝ} (hy : y ≠ 0)
    (h : PowerExtension.real.powDefined (a + b * y⁻¹ + c * (y⁻¹)^2) p) :
    PowerExtension.real.powDefined (c + b * y + a * y^2) p ∧
      (y^2) ^ (-p) * (c + b * y + a * y^2) ^ p = (a + b * y⁻¹ + c * (y⁻¹)^2) ^ p := by
  have hpos := sq_pos_of_ne_zero hy
  have e : a + b * y⁻¹ + c * (y⁻¹)^2 = (y^2)⁻¹ * (c + b * y + a * y^2) := by field_simp; ring
  rw [e] at h ⊢
  have hp := inv_pos.mpr hpos
  have h' : PowerExtension.real.powDefined (c + b * y + a * y^2) p :=
    h.imp (pos_of_mul_pos_right · hp.le) (fun h => ⟨right_ne_zero_of_mul h.1, h.2⟩)
  refine ⟨h', ?_⟩
  have eqp := ((MonomialLaws.realWithHeads HeadInterpretation.none).mul
    (u := (y^2)⁻¹) (v := c + b * y + a * y^2) (p := p) ⟨.inl hp, rfl⟩ ⟨h', rfl⟩).2
  change ((y^2)⁻¹ * (c + b * y + a * y^2)) ^ p = ((y^2)⁻¹) ^ p * (c + b * y + a * y^2) ^ p at eqp
  rw [eqp, Real.inv_rpow hpos.le, Real.rpow_neg hpos.le]

end OSR.Toolkit
