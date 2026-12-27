module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_01_04.StatedConstantFactor
public import OSR.Toolkit.LocallyConstantScale
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantOffCut

@[expose] public section

/-!
# Rubi section 3.1.4: a constant taken out of a power

Over ℂ off the branch cut of the new base.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi03_01_04Rule008XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (S : PowerOfProductSplitLaws P) {G : Expr}
    (hG : EqualValuesAwayFromCut P S rubi03_01_04Rule008XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewriting.body G (.var "x")) :
    ReductionHoldsForAllExponents I P "x" rubi03_01_04Rule008XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewriting.conditions G rubi03_01_04Rule008XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewriting.result rubi03_01_04Rule008XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewriting.integrals :=
  S.reductionHolds_power_quotient L (.app2 .mul (.var "f") (.var "x"))
      (.app2 .mul (.var "f") (.var "x"))
      (.var "x")
      (.var "x")
      (.var "f")
      (.var "m") []
    (by decide) (by decide) hG (S.term_continuousIn L (by decide))
    (powerOfProductSplits_mul_var (by decide))

theorem rubi03_01_04Rule008XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_04Rule008XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewriting.heads rubi03_01_04Rule008XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_01_04Rule008XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewriting.heads], fun E _ =>
    rubi03_01_04Rule008XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewriting_holds_of_laws (InterpretationLaws.realWithHeads E) (.ofMonomial (.realWithHeads E) (.realWithHeads E) (powDefined_of_ln_defined_realWithHeads E))
      (equalValuesAwayFromCut_monomial _ _ _ _ _)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi03_01_04Rule008XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewriting_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi03_01_04Rule008XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewriting.heads rubi03_01_04Rule008XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewriting .complex :=
  holdsOffAllCutsWithHeads_off_cut_of_powerOfProductSplits (.app2 .mul (.var "f") (.var "x"))
      (.app2 .mul (.var "f") (.var "x"))
      (.var "x")
      (.var "x")
      (.var "f")
      (.var "m")
    (by decide) (by simp [AllHeadsHaveMeaning, rubi03_01_04Rule008XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewriting.heads]) (fun E => powerOfProductSplits_mul_var (by decide))
    fun E => rubi03_01_04Rule008XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (.complex E) (equalValuesAwayFromCut_complex E _ _)

theorem rubi03_01_04Rule008XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_04Rule008XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewriting.heads rubi03_01_04Rule008XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewriting .complex := .of_off_all_cuts (by decide) rubi03_01_04Rule008XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewriting_holds_off_all_cuts

end OSR.Rubi
