module

public import OSR.Interp
import OSR.SymbolicDerivative.IntervalBounds

@[expose] public section
noncomputable section

/-! # Inverse sine and cosine over ℝ as other inverse functions -/

namespace OSR.Toolkit

section
open OSR OSR.SymbolicDerivative Filter Topology

theorem sqrt_one_sub_mul_sq_eq_sqrt_one_add_neg (c t : ℝ) :
    Real.sqrt (1-(c*t)^2) = Real.sqrt (1 + -(c^2*t^2)) := by congr 1; ring

end

end OSR.Toolkit

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology

theorem real_arccos_eq (u : ℝ) : FieldInterpretation.real.fn .arccos u = Real.arccos u := rfl

theorem real_arcsin_eq (u : ℝ) : FieldInterpretation.real.fn .arcsin u = Real.arcsin u := rfl

end

end OSR.Toolkit
