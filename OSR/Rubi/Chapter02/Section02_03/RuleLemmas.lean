module

public import OSR.Rubi.Chapter02.Section02_03.StatedRules001To111AndUnreleasedRule090AndVersion4_16Rules001To061
public import OSR.Toolkit.Exponential
import OSR.Toolkit.General

@[expose] public section
noncomputable section

/-! # Section 2.3, about the statements of its rules: the corrected form of rule 83

Lemmas that other sections can use go in `OSR/Toolkit`, stated without a rule. -/

namespace OSR.Toolkit

section
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
open OSR OSR.Calculus OSR.Toolkit

def exponentialSplitRepairedRule := {Rubi.rubi02_03Rule083FunctionTimesExpOfLinearInFunctionRewriting with id:="integration.exponentialSplitRepairedRule",conditions:=[conditionATimesVIsInteger,conditionATimesBTimesLogarithmIsInteger]}

end

end OSR.Toolkit
