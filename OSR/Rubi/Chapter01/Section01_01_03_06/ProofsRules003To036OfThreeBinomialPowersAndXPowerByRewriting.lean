module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_06.StatedRules003To036
public import OSR.Toolkit.LocallyConstantScale
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantOffCut

@[expose] public section

/-!
# Rubi section 1.1.3.6: a constant taken out of a power

Over ℂ off the branch cut of the new base.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi01_01_03_06Rule003TwoXPowersTimesTwoBinomialPowersRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (S : PowerOfProductSplitLaws P) {G : Expr}
    (hG : EqualValuesAwayFromCut P S rubi01_01_03_06Rule003TwoXPowersTimesTwoBinomialPowersRewriting.body G (.var "x")) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_06Rule003TwoXPowersTimesTwoBinomialPowersRewriting.conditions G rubi01_01_03_06Rule003TwoXPowersTimesTwoBinomialPowersRewriting.result rubi01_01_03_06Rule003TwoXPowersTimesTwoBinomialPowersRewriting.integrals :=
  S.rewriting_holds_of_split_powers L (.app2 .mul (.var "g") (.var "x"))
      (.app2 .mul (.var "g") (.var "x"))
      (.var "x")
      (.var "x")
      (.var "g")
      (.var "m") "k" []
    (by decide) (by decide) (by decide) hG (S.term_continuousIn L (by decide))
    (powerOfProductSplits_mul_var (by decide))

theorem rubi01_01_03_06Rule003TwoXPowersTimesTwoBinomialPowersRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_06Rule003TwoXPowersTimesTwoBinomialPowersRewriting.heads rubi01_01_03_06Rule003TwoXPowersTimesTwoBinomialPowersRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_06Rule003TwoXPowersTimesTwoBinomialPowersRewriting.heads], fun E _ =>
    rubi01_01_03_06Rule003TwoXPowersTimesTwoBinomialPowersRewriting_holds_of_laws (InterpretationLaws.realWithHeads E) (.ofMonomial (.realWithHeads E) (.realWithHeads E) (powDefined_of_ln_defined_realWithHeads E))
      (equalValuesAwayFromCut_monomial _ _ _ _ _)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_01_03_06Rule003TwoXPowersTimesTwoBinomialPowersRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_06Rule003TwoXPowersTimesTwoBinomialPowersRewriting.heads rubi01_01_03_06Rule003TwoXPowersTimesTwoBinomialPowersRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_off_cut_of_powerOfProductSplits (.app2 .mul (.var "g") (.var "x"))
      (.app2 .mul (.var "g") (.var "x"))
      (.var "x")
      (.var "x")
      (.var "g")
      (.var "m")
    (by decide) (by simp [AllHeadsHaveMeaning, rubi01_01_03_06Rule003TwoXPowersTimesTwoBinomialPowersRewriting.heads]) (fun E => powerOfProductSplits_mul_var (by decide))
    fun E => rubi01_01_03_06Rule003TwoXPowersTimesTwoBinomialPowersRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (.complex E) (equalValuesAwayFromCut_complex E _ _)

theorem rubi01_01_03_06Rule027XPowerTimesThreeBinomialPowersRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (S : PowerOfProductSplitLaws P) {G : Expr}
    (hG : EqualValuesAwayFromCut P S rubi01_01_03_06Rule027XPowerTimesThreeBinomialPowersRewriting.body G (.var "x")) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_06Rule027XPowerTimesThreeBinomialPowersRewriting.conditions G rubi01_01_03_06Rule027XPowerTimesThreeBinomialPowersRewriting.result rubi01_01_03_06Rule027XPowerTimesThreeBinomialPowersRewriting.integrals :=
  S.rewriting_holds_of_split_powers L (.app2 .mul (.var "g") (.var "x"))
      (.app2 .mul (.var "g") (.var "x"))
      (.var "x")
      (.var "x")
      (.var "g")
      (.var "m") "k" []
    (by decide) (by decide) (by decide) hG (S.term_continuousIn L (by decide))
    (powerOfProductSplits_mul_var (by decide))

theorem rubi01_01_03_06Rule027XPowerTimesThreeBinomialPowersRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_06Rule027XPowerTimesThreeBinomialPowersRewriting.heads rubi01_01_03_06Rule027XPowerTimesThreeBinomialPowersRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_06Rule027XPowerTimesThreeBinomialPowersRewriting.heads], fun E _ =>
    rubi01_01_03_06Rule027XPowerTimesThreeBinomialPowersRewriting_holds_of_laws (InterpretationLaws.realWithHeads E) (.ofMonomial (.realWithHeads E) (.realWithHeads E) (powDefined_of_ln_defined_realWithHeads E))
      (equalValuesAwayFromCut_monomial _ _ _ _ _)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_01_03_06Rule027XPowerTimesThreeBinomialPowersRewriting_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_01_03_06Rule027XPowerTimesThreeBinomialPowersRewriting.heads rubi01_01_03_06Rule027XPowerTimesThreeBinomialPowersRewriting .complex :=
  holdsOffAllCutsWithHeads_off_cut_of_powerOfProductSplits (.app2 .mul (.var "g") (.var "x"))
      (.app2 .mul (.var "g") (.var "x"))
      (.var "x")
      (.var "x")
      (.var "g")
      (.var "m")
    (by decide) (by simp [AllHeadsHaveMeaning, rubi01_01_03_06Rule027XPowerTimesThreeBinomialPowersRewriting.heads]) (fun E => powerOfProductSplits_mul_var (by decide))
    fun E => rubi01_01_03_06Rule027XPowerTimesThreeBinomialPowersRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (.complex E) (equalValuesAwayFromCut_complex E _ _)

theorem rubi01_01_03_06Rule027XPowerTimesThreeBinomialPowersRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_06Rule027XPowerTimesThreeBinomialPowersRewriting.heads rubi01_01_03_06Rule027XPowerTimesThreeBinomialPowersRewriting .complex := .of_off_all_cuts (by decide) rubi01_01_03_06Rule027XPowerTimesThreeBinomialPowersRewriting_holds_off_all_cuts

theorem rubi01_01_03_06Rule036XPowerTimesThreeBinomialPowersRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (S : PowerOfProductSplitLaws P) {G : Expr}
    (hG : EqualValuesAwayFromCut P S rubi01_01_03_06Rule036XPowerTimesThreeBinomialPowersRewriting.body G (.var "x")) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_06Rule036XPowerTimesThreeBinomialPowersRewriting.conditions G rubi01_01_03_06Rule036XPowerTimesThreeBinomialPowersRewriting.result rubi01_01_03_06Rule036XPowerTimesThreeBinomialPowersRewriting.integrals :=
  S.rewriting_holds_of_split_powers L (.app2 .mul (.var "g") (.var "x"))
      (.app2 .mul (.var "g") (.var "x"))
      (.var "x")
      (.var "x")
      (.var "g")
      (.var "m") "k" [("mn", .app2 .mul (.int (-1)) (.var "n"))]
    (by decide) (by decide) (by decide) hG (S.term_continuousIn L (by decide))
    (powerOfProductSplits_mul_var (by decide))

theorem rubi01_01_03_06Rule036XPowerTimesThreeBinomialPowersRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_06Rule036XPowerTimesThreeBinomialPowersRewriting.heads rubi01_01_03_06Rule036XPowerTimesThreeBinomialPowersRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_06Rule036XPowerTimesThreeBinomialPowersRewriting.heads], fun E _ =>
    rubi01_01_03_06Rule036XPowerTimesThreeBinomialPowersRewriting_holds_of_laws (InterpretationLaws.realWithHeads E) (.ofMonomial (.realWithHeads E) (.realWithHeads E) (powDefined_of_ln_defined_realWithHeads E))
      (equalValuesAwayFromCut_monomial _ _ _ _ _)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_01_03_06Rule036XPowerTimesThreeBinomialPowersRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_06Rule036XPowerTimesThreeBinomialPowersRewriting.heads rubi01_01_03_06Rule036XPowerTimesThreeBinomialPowersRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_off_cut_of_powerOfProductSplits (.app2 .mul (.var "g") (.var "x"))
      (.app2 .mul (.var "g") (.var "x"))
      (.var "x")
      (.var "x")
      (.var "g")
      (.var "m")
    (by decide) (by simp [AllHeadsHaveMeaning, rubi01_01_03_06Rule036XPowerTimesThreeBinomialPowersRewriting.heads]) (fun E => powerOfProductSplits_mul_var (by decide))
    fun E => rubi01_01_03_06Rule036XPowerTimesThreeBinomialPowersRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (.complex E) (equalValuesAwayFromCut_complex E _ _)

end OSR.Rubi
