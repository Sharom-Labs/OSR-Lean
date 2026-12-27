module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_02.StatedRules009To039AndVersion4_16Rules004To007
public import OSR.Toolkit.LocallyConstantScale
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantOffCut

@[expose] public section

/-!
# Rubi section 1.2.3.2: a constant taken out of a power

Over ℂ off the branch cut of the new base.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi01_02_03_02Rule039XPowerTimesPowerOfXPowerSumRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (S : PowerOfProductSplitLaws P) {G : Expr}
    (hG : EqualValuesAwayFromCut P S rubi01_02_03_02Rule039XPowerTimesPowerOfXPowerSumRewriting.body G (.var "x")) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_02Rule039XPowerTimesPowerOfXPowerSumRewriting.conditions G rubi01_02_03_02Rule039XPowerTimesPowerOfXPowerSumRewriting.result rubi01_02_03_02Rule039XPowerTimesPowerOfXPowerSumRewriting.integrals :=
  S.rewriting_holds_of_split_powers L (.app2 .mul (.var "d") (.var "x"))
      (.app2 .mul (.var "d") (.var "x"))
      (.var "x")
      (.var "x")
      (.var "d")
      (.var "m") "k" [("mn", .app2 .mul (.int (-1)) (.var "n"))]
    (by decide) (by decide) (by decide) hG (S.term_continuousIn L (by decide))
    (powerOfProductSplits_mul_var (by decide))

theorem rubi01_02_03_02Rule039XPowerTimesPowerOfXPowerSumRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_02Rule039XPowerTimesPowerOfXPowerSumRewriting.heads rubi01_02_03_02Rule039XPowerTimesPowerOfXPowerSumRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_02Rule039XPowerTimesPowerOfXPowerSumRewriting.heads], fun E _ =>
    rubi01_02_03_02Rule039XPowerTimesPowerOfXPowerSumRewriting_holds_of_laws (InterpretationLaws.realWithHeads E) (.ofMonomial (.realWithHeads E) (.realWithHeads E) (powDefined_of_ln_defined_realWithHeads E))
      (equalValuesAwayFromCut_monomial _ _ _ _ _)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_02_03_02Rule039XPowerTimesPowerOfXPowerSumRewriting_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_02_03_02Rule039XPowerTimesPowerOfXPowerSumRewriting.heads rubi01_02_03_02Rule039XPowerTimesPowerOfXPowerSumRewriting .complex :=
  holdsOffAllCutsWithHeads_off_cut_of_powerOfProductSplits (.app2 .mul (.var "d") (.var "x"))
      (.app2 .mul (.var "d") (.var "x"))
      (.var "x")
      (.var "x")
      (.var "d")
      (.var "m")
    (by decide) (by simp [AllHeadsHaveMeaning, rubi01_02_03_02Rule039XPowerTimesPowerOfXPowerSumRewriting.heads]) (fun E => powerOfProductSplits_mul_var (by decide))
    fun E => rubi01_02_03_02Rule039XPowerTimesPowerOfXPowerSumRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (.complex E) (equalValuesAwayFromCut_complex E _ _)

theorem rubi01_02_03_02Rule039XPowerTimesPowerOfXPowerSumRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_02Rule039XPowerTimesPowerOfXPowerSumRewriting.heads rubi01_02_03_02Rule039XPowerTimesPowerOfXPowerSumRewriting .complex := .of_off_all_cuts (by decide) rubi01_02_03_02Rule039XPowerTimesPowerOfXPowerSumRewriting_holds_off_all_cuts

end OSR.Rubi
