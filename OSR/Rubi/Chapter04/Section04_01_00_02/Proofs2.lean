module

import OSR.Calculus
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.TrigonometricValues

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.0.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.Section04_01_00_02

section
attribute [local simp] _root_.OSR.Toolkit.real_sin_one_pos _root_.OSR.Toolkit.intValue_real_nine _root_.OSR.Toolkit.intValue_real_eight _root_.OSR.Toolkit.intValue_real_seven _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_five _root_.OSR.Toolkit.intValue_real_four _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_neg_eight _root_.OSR.Toolkit.intValue_real_neg_seven _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_five _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.real_cos_one_pos
open OSR OSR.Calculus Filter Topology
set_option maxErrors 400
local macro "finish_source" : tactic =>
  `(tactic| first
    | assumption
    | positivity
    | (apply (Real.sqrt_pos.mpr _).ne'; first | positivity | linarith)
    | linarith [_root_.OSR.Toolkit.real_sin_one_pos,_root_.OSR.Toolkit.real_cos_one_pos,Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<3)]
    | nlinarith)
local macro "source_norm" r:ident e:ident : tactic =>
  `(tactic| norm_num [$r:ident, $e:ident, _root_.OSR.Condition.Holds, _root_.OSR.Defined, _root_.OSR.eval, _root_.OSR.FieldInterpretation.real, assignmentWithIntegralValues, assignmentWithSubstitutedIntegralValues,
    substitutedValueAt, List.lookup, _root_.OSR.RealFunctions.sec, _root_.OSR.RealFunctions.csc, _root_.OSR.RealFunctions.coth, _root_.OSR.RealFunctions.csch, _root_.OSR.RealFunctions.sech, Real.sin_pi_div_six,
    Real.cos_pi_div_six, Real.cos_pi_div_three, Real.sin_pi_div_three, Real.sin_two_mul,
    Real.sqrt_pos, Real.cot_eq_cos_div_sin, Real.tan_eq_sin_div_cos, neg_div, neg_neg, div_neg] )
local macro "on_source" r:ident e:ident : tactic =>
  `(tactic| (source_norm $r:ident $e:ident <;> (repeat' constructor) <;> finish_source))

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

end OSR.Rubi.Section04_01_00_02
