module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter09.Section09_03.StatedRules048To064
public import OSR.Toolkit.AbsoluteSquareFactor

@[expose] public section

/-! Use the magnitude of the signed square factor in the real residual. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- The absolute factor handles both real components without changing the source. -/
def rubi09_03Rule048FunctionTimesTrinomialPowerRewritingWithAbsoluteSquareFactor : CalculusRule := { rubi09_03Rule048FunctionTimesTrinomialPowerRewriting with
  id := "integration.rubi09_03Rule048FunctionTimesTrinomialPowerRewritingWithAbsoluteSquareFactor"
  legacyId := some "rubi:9 Miscellaneous/9.4 Miscellaneous integration rules:15"
  conditions := absoluteSquareConditions
  result := .app2 .mul (writtenSquarePrefactor false) (.var "I1")
  integrals := [("I1", absoluteSquareResidual (.fn "u" (.args [.var "x"])))]
  offCutComplex := [] }

def rubi09_03Rule048FunctionTimesTrinomialPowerRewritingWithAbsoluteSquareFactor.heads : List HeadSemantics := []

theorem rubi09_03Rule048FunctionTimesTrinomialPowerRewritingWithAbsoluteSquareFactor_holds_real :
    rubi09_03Rule048FunctionTimesTrinomialPowerRewritingWithAbsoluteSquareFactor.HoldsForAllExponentsWithHeads rubi09_03Rule048FunctionTimesTrinomialPowerRewritingWithAbsoluteSquareFactor.heads .real :=
  ⟨by simp [rubi09_03Rule048FunctionTimesTrinomialPowerRewritingWithAbsoluteSquareFactor.heads, AllHeadsHaveMeaning], fun E _ => real_absolute_square_reduction E _⟩

end OSR.Rubi
