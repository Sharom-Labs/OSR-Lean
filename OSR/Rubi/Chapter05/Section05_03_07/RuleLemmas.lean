module

public import OSR.Rubi.Chapter05.Section05_03_07.StatedRules001To064
public import OSR.Toolkit.MiscellaneousHyperbolic

@[expose] public section
noncomputable section

/-! # Section 5.3.7, about the statements of its rules: the corrected forms of rules 50 and 52

Lemmas that other sections can use go in `OSR/Toolkit`, stated without a rule. -/

namespace OSR.Toolkit

section
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
open OSR OSR.Calculus

def linearPowerTimesArccotOfTanhNondegenerateRule := ruleWithConditionFNonzero Rubi.rubi05_03_07Rule050LinearPowerTimesArccotOfTanhReduction

def linearPowerTimesArccotOfCothNondegenerateRule := ruleWithConditionFNonzero Rubi.rubi05_03_07Rule052LinearPowerTimesArccotOfCothReduction

end

end OSR.Toolkit
