module

public import OSR.Toolkit.Statements
import OSR.LinearCombinationOfIntegrals

@[expose] public section
noncomputable section

/-! # Section 1.1.1.3: the conditions of the rules that lower an exponent. -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

def Section01_01_01_03.conditionsForLoweringWithNegativeM : List Condition := [.gt (.int (-1)) (.var "m"), .gt (.var "n") (.int 0)] ++ Toolkit.conditionsTwiceExponentOrExponentSumsAreIntegers

def Section01_01_01_03.conditionsForLoweringWithPositiveM : List Condition := [.gt (.var "m") (.int 0), .gt (.var "n") (.int 0),
  .ne (.app2 .add (.app2 .add (.app2 .add (.var "m") (.var "n")) (.var "p")) (.int 1)) (.int 0)] ++ Toolkit.conditionsTwiceExponentOrExponentSumsAreIntegers

end

end OSR.Rubi
