module

public import OSR.Rubi.Chapter03.Section03_05.StatedRules003To045
import OSR.Toolkit.General

@[expose] public section
noncomputable section

/-! # Section 3.5, about the statements of its rules: the corrected form of rule 41

Lemmas that other sections can use go in `OSR/Toolkit`, stated without a rule. -/

namespace OSR.Toolkit

section
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
open OSR OSR.Calculus OSR.Toolkit Filter Topology

def logarithmSwapRepairedRule := {Rubi.rubi03_05Rule041ExpOfLogOfFunctionRewriting with id:="integration.logarithmSwapRepairedRule",conditions:=[.int (aTimesLogarithmOfVariable "f")]}

end

end OSR.Toolkit
