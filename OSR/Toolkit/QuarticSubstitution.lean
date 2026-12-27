module

public import Mathlib.Analysis.Real.Sqrt
import OSR.Core.Calculus

@[expose] public section
noncomputable section

/-! # The substitution of the variable over the root of a quartic binomial. -/

set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology

def quarticBinomialValue (b c x : ℝ) := b*x^2+c*x^4

noncomputable def sqrtOfQuarticBinomialValue (b c x : ℝ) := Real.sqrt (quarticBinomialValue b c x)

noncomputable def xOverSqrtOfQuarticBinomialValue (b c x : ℝ) := x*(sqrtOfQuarticBinomialValue b c x)⁻¹

theorem quartic_substitution_identity (b c x:ℝ) (pos:0<quarticBinomialValue b c x) :
    (1-b*xOverSqrtOfQuarticBinomialValue b c x^2)*(sqrtOfQuarticBinomialValue b c x)^2=c*x^4 := by
  have sq : sqrtOfQuarticBinomialValue b c x ^ 2 = quarticBinomialValue b c x := Real.sq_sqrt pos.le
  have s0 : sqrtOfQuarticBinomialValue b c x≠0 := (Real.sqrt_pos.mpr pos).ne'
  dsimp only [xOverSqrtOfQuarticBinomialValue]
  field_simp
  unfold quarticBinomialValue at sq
  linarith

end

end OSR.Toolkit
