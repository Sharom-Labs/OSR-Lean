module

public import OSR.Rubi.Chapter01.Section01_01_04_03.StatedRules002To008
public import OSR.Toolkit.LocallyConstantScale
import OSR.Toolkit.LocallyConstantOffCut

@[expose] public section

/-!
# Rubi section 1.1.4.3: a constant taken out of a power

Over ℂ off the branch cut of the new base.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi01_01_04_03Rule008XPowerTimesPowerOfXPowerSumTimesBinomialPowerRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (S : PowerOfProductSplitLaws P) {G : Expr}
    (hG : EqualValuesAwayFromCut P S rubi01_01_04_03Rule008XPowerTimesPowerOfXPowerSumTimesBinomialPowerRewriting.body G (.var "x")) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_04_03Rule008XPowerTimesPowerOfXPowerSumTimesBinomialPowerRewriting.conditions G rubi01_01_04_03Rule008XPowerTimesPowerOfXPowerSumTimesBinomialPowerRewriting.result rubi01_01_04_03Rule008XPowerTimesPowerOfXPowerSumTimesBinomialPowerRewriting.integrals :=
  S.rewriting_holds_of_split_powers L (.app2 .mul (.var "e") (.var "x"))
      (.app2 .mul (.var "e") (.var "x"))
      (.var "x")
      (.var "x")
      (.var "e")
      (.var "m") "k1" []
    (by decide) (by decide) (by decide) hG (S.term_continuousIn L (by decide))
    (powerOfProductSplits_mul_var (by decide))

theorem rubi01_01_04_03Rule008XPowerTimesPowerOfXPowerSumTimesBinomialPowerRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_04_03Rule008XPowerTimesPowerOfXPowerSumTimesBinomialPowerRewriting.heads rubi01_01_04_03Rule008XPowerTimesPowerOfXPowerSumTimesBinomialPowerRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_04_03Rule008XPowerTimesPowerOfXPowerSumTimesBinomialPowerRewriting.heads], fun E _ =>
    rubi01_01_04_03Rule008XPowerTimesPowerOfXPowerSumTimesBinomialPowerRewriting_holds_of_laws (InterpretationLaws.realWithHeads E) (.ofMonomial (.realWithHeads E) (.realWithHeads E) (powDefined_of_ln_defined_realWithHeads E))
      (equalValuesAwayFromCut_monomial _ _ _ _ _)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_01_04_03Rule008XPowerTimesPowerOfXPowerSumTimesBinomialPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_04_03Rule008XPowerTimesPowerOfXPowerSumTimesBinomialPowerRewriting.heads rubi01_01_04_03Rule008XPowerTimesPowerOfXPowerSumTimesBinomialPowerRewriting .complex :=
  holdsForAllExponentsWithHeads_off_cut_of_powerOfProductSplits (.app2 .mul (.var "e") (.var "x"))
      (.app2 .mul (.var "e") (.var "x"))
      (.var "x")
      (.var "x")
      (.var "e")
      (.var "m")
    (by decide) (by simp [AllHeadsHaveMeaning, rubi01_01_04_03Rule008XPowerTimesPowerOfXPowerSumTimesBinomialPowerRewriting.heads]) (fun E => powerOfProductSplits_mul_var (by decide))
    fun E => rubi01_01_04_03Rule008XPowerTimesPowerOfXPowerSumTimesBinomialPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (.complex E) (equalValuesAwayFromCut_complex E _ _)

end OSR.Rubi
