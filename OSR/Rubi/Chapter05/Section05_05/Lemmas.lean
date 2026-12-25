module

public import OSR.Interp
import OSR.Core.FractionalEntry

@[expose] public section
noncomputable section

/-! # Section 5.5: where arcsine and arccosine are defined over ℝ -/

namespace OSR.Rubi.Section05_05

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

theorem real_arccos_defined_iff (u : ℝ) : FieldInterpretation.real.fnDefined .arccos u ↔ -1 ≤ u ∧ u ≤ 1 := Iff.rfl

theorem real_arcsin_defined_iff (u : ℝ) : FieldInterpretation.real.fnDefined .arcsin u ↔ -1 ≤ u ∧ u ≤ 1 := Iff.rfl

end

end OSR.Rubi.Section05_05
