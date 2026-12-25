module

public import OSR.Interp
import OSR.Core.FractionalEntry

@[expose] public section
noncomputable section

/-! # Section 5.5: where arcsine and arccosine are defined over ℝ -/

namespace OSR.Rubi.S5_5

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

theorem acosD_r (u : ℝ) : Interp.real.fnDefined .arccos u ↔ -1 ≤ u ∧ u ≤ 1 := Iff.rfl

theorem asinD_r (u : ℝ) : Interp.real.fnDefined .arcsin u ↔ -1 ≤ u ∧ u ≤ 1 := Iff.rfl

end

end OSR.Rubi.S5_5
