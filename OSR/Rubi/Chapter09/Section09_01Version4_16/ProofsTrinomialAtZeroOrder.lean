module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter09.Section09_01Version4_16.StatedVersion4_16Rules009To027
import OSR.FractionalPower.PrincipalValues.Transfer

import OSR.Toolkit.ZeroOrderFactor

@[expose] public section

/-! The outer trinomial power disappears at order zero, without factoring the base. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- Keep the original integrand. At zero order integrate only the remaining weight. -/
def rubi09_01Version4_16Rule027FunctionTimesTrinomialPowerRewritingAtZeroOrder : CalculusRule := { rubi09_01Version4_16Rule027FunctionTimesTrinomialPowerRewriting with
  id := "integration.rubi09_01Version4_16Rule027FunctionTimesTrinomialPowerRewritingAtZeroOrder"
  legacyId := some "rubi:9 Miscellaneous/9.1 Integrand simplification rules:27"
  conditions := [.eq (.var "p") (.int 0)]
  result := .var "I1"
  integrals := [("I1", (.var "u"))]
  offCutComplex := [] }

def rubi09_01Version4_16Rule027FunctionTimesTrinomialPowerRewritingAtZeroOrder.heads : List HeadSemantics := []

theorem rubi09_01Version4_16Rule027FunctionTimesTrinomialPowerRewritingAtZeroOrder_holds_real :
    rubi09_01Version4_16Rule027FunctionTimesTrinomialPowerRewritingAtZeroOrder.HoldsForAllExponentsWithHeads rubi09_01Version4_16Rule027FunctionTimesTrinomialPowerRewritingAtZeroOrder.heads .real := by
  refine ⟨by simp [rubi09_01Version4_16Rule027FunctionTimesTrinomialPowerRewritingAtZeroOrder.heads, AllHeadsHaveMeaning], fun E _ => ?_⟩
  exact (InterpretationLaws.realWithHeads E).reduction_holds_of_zero_order _ _

theorem rubi09_01Version4_16Rule027FunctionTimesTrinomialPowerRewritingAtZeroOrder_holds_complex :
    rubi09_01Version4_16Rule027FunctionTimesTrinomialPowerRewritingAtZeroOrder.HoldsForAllExponentsWithHeads rubi09_01Version4_16Rule027FunctionTimesTrinomialPowerRewritingAtZeroOrder.heads .complex := by
  apply CalculusRule.HoldsForAllExponentsWithHeads.of_off_all_cuts (by decide)
  refine ⟨by simp [rubi09_01Version4_16Rule027FunctionTimesTrinomialPowerRewritingAtZeroOrder.heads, AllHeadsHaveMeaning], fun E _ => ?_⟩
  exact (InterpretationLaws.complexWithHeads E).reduction_holds_of_zero_order _ _

end OSR.Rubi
