module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter09.Section09_03.StatedRules048To064
import OSR.FractionalPower.PrincipalValues.Transfer

import OSR.Toolkit.ZeroOrderFactor

@[expose] public section

/-! The outer trinomial power disappears at order zero, without factoring the base. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- Keep the original integrand. At zero order integrate only the remaining weight. -/
def rubi09_03Rule048FunctionTimesTrinomialPowerRewritingAtZeroOrder : CalculusRule := { rubi09_03Rule048FunctionTimesTrinomialPowerRewriting with
  id := "integration.rubi09_03Rule048FunctionTimesTrinomialPowerRewritingAtZeroOrder"
  legacyId := some "rubi:9 Miscellaneous/9.4 Miscellaneous integration rules:15"
  result := .var "I1"
  integrals := [("I1", (.fn "u" (.args [.var "x"])))]
  offCutComplex := []
  conditions := [.eq (.var "p") (.int 0)] }

def rubi09_03Rule048FunctionTimesTrinomialPowerRewritingAtZeroOrder.heads : List HeadSemantics := []

theorem rubi09_03Rule048FunctionTimesTrinomialPowerRewritingAtZeroOrder_holds_real :
    rubi09_03Rule048FunctionTimesTrinomialPowerRewritingAtZeroOrder.HoldsForAllExponentsWithHeads rubi09_03Rule048FunctionTimesTrinomialPowerRewritingAtZeroOrder.heads .real := by
  refine ⟨by simp [rubi09_03Rule048FunctionTimesTrinomialPowerRewritingAtZeroOrder.heads, AllHeadsHaveMeaning], fun E _ => ?_⟩
  exact (InterpretationLaws.realWithHeads E).reduction_holds_of_zero_order _ _

theorem rubi09_03Rule048FunctionTimesTrinomialPowerRewritingAtZeroOrder_holds_complex :
    rubi09_03Rule048FunctionTimesTrinomialPowerRewritingAtZeroOrder.HoldsForAllExponentsWithHeads rubi09_03Rule048FunctionTimesTrinomialPowerRewritingAtZeroOrder.heads .complex := by
  apply CalculusRule.HoldsForAllExponentsWithHeads.of_off_all_cuts (by decide)
  refine ⟨by simp [rubi09_03Rule048FunctionTimesTrinomialPowerRewritingAtZeroOrder.heads, AllHeadsHaveMeaning], fun E _ => ?_⟩
  exact (InterpretationLaws.complexWithHeads E).reduction_holds_of_zero_order _ _

end OSR.Rubi
