module

public import OSR.Rubi.Chapter04.Section04_01_01_01.StatedRules001To036
import OSR.Toolkit.IntegerLiterals

@[expose] public section
noncomputable section

/-! # Section 4.1.1.1, about the statements of its rules: where rule 5 is defined

Lemmas that other sections can use go in `OSR/Toolkit`, stated without a rule. -/

namespace OSR.Toolkit

section
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]

theorem result_defined_iff_d_ne_zero (I : FieldInterpretation K) (env : String → K) (t : K) :
    Defined I (Function.update env "x" t) Rubi.rubi04_01_01_01Rule005SinClosedForm.result ↔ env "d" ≠ 0 := by
  simp [Rubi.rubi04_01_01_01Rule005SinClosedForm,Defined,eval,toInt_neg_one]

theorem sin_rule_integrand_defined_everywhere (I : FieldInterpretation K) [CharZero K] (env : String → K) (t : K) :
    Defined I (Function.update env "x" t) Rubi.rubi04_01_01_01Rule005SinClosedForm.body := by
  simp [Rubi.rubi04_01_01_01Rule005SinClosedForm, Defined, eval, toInt_neg_one]

end

end OSR.Toolkit
