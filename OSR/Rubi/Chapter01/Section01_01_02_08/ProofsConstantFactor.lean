module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_08.StatedConstantFactor
public import OSR.Toolkit.LocallyConstantScale
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantOffCut

@[expose] public section

/-!
# Rubi section 1.1.2.8: a constant taken out of a power

Over ℂ off the branch cut of the new base.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi01_01_02_08Rule111XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (S : PowerOfProductSplitLaws P) {G : Expr}
    (hG : EqualValuesAwayFromCut P S rubi01_01_02_08Rule111XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting.body G (.var "x")) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule111XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting.conditions G rubi01_01_02_08Rule111XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting.result rubi01_01_02_08Rule111XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting.integrals :=
  S.reductionHolds_power_quotient L (.app2 .mul (.var "e") (.var "x"))
      (.app2 .mul (.var "e") (.var "x"))
      (.var "x")
      (.var "x")
      (.var "e")
      (.var "m") []
    (by decide) (by decide) hG (S.term_continuousIn L (by decide))
    (powerOfProductSplits_mul_var (by decide))

theorem rubi01_01_02_08Rule111XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_08Rule111XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting.heads rubi01_01_02_08Rule111XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_08Rule111XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting.heads], fun E _ =>
    rubi01_01_02_08Rule111XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting_holds_of_laws (InterpretationLaws.realWithHeads E) (.ofMonomial (.realWithHeads E) (.realWithHeads E)
      (powDefined_of_ln_defined_realWithHeads E))
      (equalValuesAwayFromCut_monomial _ _ _ _ _)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_01_02_08Rule111XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_01_02_08Rule111XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting.heads rubi01_01_02_08Rule111XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting .complex :=
  holdsOffAllCutsWithHeads_off_cut_of_powerOfProductSplits (.app2 .mul (.var "e") (.var "x"))
      (.app2 .mul (.var "e") (.var "x"))
      (.var "x")
      (.var "x")
      (.var "e")
      (.var "m")
    (by decide) (by simp [AllHeadsHaveMeaning, rubi01_01_02_08Rule111XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting.heads]) (fun E => powerOfProductSplits_mul_var (by decide))
    fun E => rubi01_01_02_08Rule111XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (.complex E) (equalValuesAwayFromCut_complex E _ _)

theorem rubi01_01_02_08Rule111XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_08Rule111XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting.heads rubi01_01_02_08Rule111XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting .complex := .of_off_all_cuts (by decide) rubi01_01_02_08Rule111XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting_holds_off_all_cuts

end OSR.Rubi
