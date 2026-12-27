module

public import OSR.Rubi.Chapter01.Section01_02_02_01.StatedRules002To042AndVersion4_16Rules001To004
public import OSR.Toolkit.QuarticSubstitution
import OSR.Toolkit.IntegerLiterals

@[expose] public section
noncomputable section

/-! # Section 1.2.2.1, about the statements of its rules: where rule 24 is defined

Lemmas that other sections can use go in `OSR/Toolkit`, stated without a rule. -/

namespace OSR.Toolkit

section
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
open OSR OSR.Calculus Filter Topology

theorem integrand_defined_iff_quartic_binomial_pos (env : String → ℝ) (x : ℝ) :
    Defined FieldInterpretation.real (Function.update env "x" x) Rubi.rubi01_02_02_01Rule024OneOverSqrtQuarticSubstitution.body ↔ 0<quarticBinomialValue (env "b") (env "c") x := by
  simp [Rubi.rubi01_02_02_01Rule024OneOverSqrtQuarticSubstitution,Defined,eval,FieldInterpretation.real,intValue_real_two,intValue_real_four,intValue_real_neg_one,quarticBinomialValue,Real.sqrt_eq_zero']
  exact le_of_lt

end

end OSR.Toolkit
