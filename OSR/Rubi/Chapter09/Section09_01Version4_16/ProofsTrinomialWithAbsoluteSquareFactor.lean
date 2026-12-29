module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter09.Section09_01Version4_16.StatedVersion4_16Rules009To027
public import OSR.Toolkit.AbsoluteSquareFactor

@[expose] public section

/-! Use the magnitude of the signed square factor in the real residual. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- The absolute factor handles both real components without changing the source. -/
def rubi09_01Version4_16Rule027FunctionTimesTrinomialPowerRewritingWithAbsoluteSquareFactor : CalculusRule := { rubi09_01Version4_16Rule027FunctionTimesTrinomialPowerRewriting with
  id := "integration.rubi09_01Version4_16Rule027FunctionTimesTrinomialPowerRewritingWithAbsoluteSquareFactor"
  legacyId := some "rubi:9 Miscellaneous/9.1 Integrand simplification rules:27"
  conditions := absoluteSquareConditions
  result := .app2 .mul (writtenSquarePrefactor false) (.var "I1")
  integrals := [("I1", absoluteSquareResidual (.var "u"))]
  offCutComplex := [] }

def rubi09_01Version4_16Rule027FunctionTimesTrinomialPowerRewritingWithAbsoluteSquareFactor.heads : List HeadSemantics := []

theorem rubi09_01Version4_16Rule027FunctionTimesTrinomialPowerRewritingWithAbsoluteSquareFactor_holds_real :
    rubi09_01Version4_16Rule027FunctionTimesTrinomialPowerRewritingWithAbsoluteSquareFactor.HoldsForAllExponentsWithHeads rubi09_01Version4_16Rule027FunctionTimesTrinomialPowerRewritingWithAbsoluteSquareFactor.heads .real :=
  ⟨by simp [rubi09_01Version4_16Rule027FunctionTimesTrinomialPowerRewritingWithAbsoluteSquareFactor.heads, AllHeadsHaveMeaning], fun E _ => real_absolute_square_reduction E _⟩

end OSR.Rubi
