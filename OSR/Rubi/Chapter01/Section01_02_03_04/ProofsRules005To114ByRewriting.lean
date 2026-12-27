module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_04.StatedRules003To114AndVersion4_16Rules079To080
public import OSR.Toolkit.LocallyConstantScale
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantOffCut

@[expose] public section

/-!
# Rubi section 1.2.3.4: a constant taken out of a power

Over ℂ off the branch cut of the new base.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi01_02_03_04Rule005TwoXPowersTimesTrinomialPowerRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (S : PowerOfProductSplitLaws P) {G : Expr}
    (hG : EqualValuesAwayFromCut P S rubi01_02_03_04Rule005TwoXPowersTimesTrinomialPowerRewriting.body G (.var "x")) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_04Rule005TwoXPowersTimesTrinomialPowerRewriting.conditions G rubi01_02_03_04Rule005TwoXPowersTimesTrinomialPowerRewriting.result rubi01_02_03_04Rule005TwoXPowersTimesTrinomialPowerRewriting.integrals :=
  S.rewriting_holds_of_split_powers L (.app2 .mul (.var "f") (.var "x"))
      (.app2 .mul (.var "f") (.var "x"))
      (.var "x")
      (.var "x")
      (.var "f")
      (.var "m") "k" [("n2", .app2 .mul (.int 2) (.var "n"))]
    (by decide) (by decide) (by decide) hG (S.term_continuousIn L (by decide))
    (powerOfProductSplits_mul_var (by decide))

theorem rubi01_02_03_04Rule005TwoXPowersTimesTrinomialPowerRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule005TwoXPowersTimesTrinomialPowerRewriting.heads rubi01_02_03_04Rule005TwoXPowersTimesTrinomialPowerRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_04Rule005TwoXPowersTimesTrinomialPowerRewriting.heads], fun E _ =>
    rubi01_02_03_04Rule005TwoXPowersTimesTrinomialPowerRewriting_holds_of_laws (InterpretationLaws.realWithHeads E) (.ofMonomial (.realWithHeads E) (.realWithHeads E) (powDefined_of_ln_defined_realWithHeads E))
      (equalValuesAwayFromCut_monomial _ _ _ _ _)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_02_03_04Rule005TwoXPowersTimesTrinomialPowerRewriting_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_02_03_04Rule005TwoXPowersTimesTrinomialPowerRewriting.heads rubi01_02_03_04Rule005TwoXPowersTimesTrinomialPowerRewriting .complex :=
  holdsOffAllCutsWithHeads_off_cut_of_powerOfProductSplits (.app2 .mul (.var "f") (.var "x"))
      (.app2 .mul (.var "f") (.var "x"))
      (.var "x")
      (.var "x")
      (.var "f")
      (.var "m")
    (by decide) (by simp [AllHeadsHaveMeaning, rubi01_02_03_04Rule005TwoXPowersTimesTrinomialPowerRewriting.heads]) (fun E => powerOfProductSplits_mul_var (by decide))
    fun E => rubi01_02_03_04Rule005TwoXPowersTimesTrinomialPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (.complex E) (equalValuesAwayFromCut_complex E _ _)

theorem rubi01_02_03_04Rule005TwoXPowersTimesTrinomialPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule005TwoXPowersTimesTrinomialPowerRewriting.heads rubi01_02_03_04Rule005TwoXPowersTimesTrinomialPowerRewriting .complex := .of_off_all_cuts (by decide) rubi01_02_03_04Rule005TwoXPowersTimesTrinomialPowerRewriting_holds_off_all_cuts

theorem rubi01_02_03_04Rule006TwoXPowersTimesBinomialPowerRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (S : PowerOfProductSplitLaws P) {G : Expr}
    (hG : EqualValuesAwayFromCut P S rubi01_02_03_04Rule006TwoXPowersTimesBinomialPowerRewriting.body G (.var "x")) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_04Rule006TwoXPowersTimesBinomialPowerRewriting.conditions G rubi01_02_03_04Rule006TwoXPowersTimesBinomialPowerRewriting.result rubi01_02_03_04Rule006TwoXPowersTimesBinomialPowerRewriting.integrals :=
  S.rewriting_holds_of_split_powers L (.app2 .mul (.var "f") (.var "x"))
      (.app2 .mul (.var "f") (.var "x"))
      (.var "x")
      (.var "x")
      (.var "f")
      (.var "m") "k" [("n2", .app2 .mul (.int 2) (.var "n"))]
    (by decide) (by decide) (by decide) hG (S.term_continuousIn L (by decide))
    (powerOfProductSplits_mul_var (by decide))

theorem rubi01_02_03_04Rule006TwoXPowersTimesBinomialPowerRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule006TwoXPowersTimesBinomialPowerRewriting.heads rubi01_02_03_04Rule006TwoXPowersTimesBinomialPowerRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_04Rule006TwoXPowersTimesBinomialPowerRewriting.heads], fun E _ =>
    rubi01_02_03_04Rule006TwoXPowersTimesBinomialPowerRewriting_holds_of_laws (InterpretationLaws.realWithHeads E) (.ofMonomial (.realWithHeads E) (.realWithHeads E) (powDefined_of_ln_defined_realWithHeads E))
      (equalValuesAwayFromCut_monomial _ _ _ _ _)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_02_03_04Rule006TwoXPowersTimesBinomialPowerRewriting_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_02_03_04Rule006TwoXPowersTimesBinomialPowerRewriting.heads rubi01_02_03_04Rule006TwoXPowersTimesBinomialPowerRewriting .complex :=
  holdsOffAllCutsWithHeads_off_cut_of_powerOfProductSplits (.app2 .mul (.var "f") (.var "x"))
      (.app2 .mul (.var "f") (.var "x"))
      (.var "x")
      (.var "x")
      (.var "f")
      (.var "m")
    (by decide) (by simp [AllHeadsHaveMeaning, rubi01_02_03_04Rule006TwoXPowersTimesBinomialPowerRewriting.heads]) (fun E => powerOfProductSplits_mul_var (by decide))
    fun E => rubi01_02_03_04Rule006TwoXPowersTimesBinomialPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (.complex E) (equalValuesAwayFromCut_complex E _ _)

theorem rubi01_02_03_04Rule006TwoXPowersTimesBinomialPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule006TwoXPowersTimesBinomialPowerRewriting.heads rubi01_02_03_04Rule006TwoXPowersTimesBinomialPowerRewriting .complex := .of_off_all_cuts (by decide) rubi01_02_03_04Rule006TwoXPowersTimesBinomialPowerRewriting_holds_off_all_cuts

theorem rubi01_02_03_04Rule111XPowerTimesTwoBinomialPowersRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (S : PowerOfProductSplitLaws P) {G : Expr}
    (hG : EqualValuesAwayFromCut P S rubi01_02_03_04Rule111XPowerTimesTwoBinomialPowersRewriting.body G (.var "x")) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_04Rule111XPowerTimesTwoBinomialPowersRewriting.conditions G rubi01_02_03_04Rule111XPowerTimesTwoBinomialPowersRewriting.result rubi01_02_03_04Rule111XPowerTimesTwoBinomialPowersRewriting.integrals :=
  S.rewriting_holds_of_split_powers L (.app2 .mul (.var "f") (.var "x"))
      (.app2 .mul (.var "f") (.var "x"))
      (.var "x")
      (.var "x")
      (.var "f")
      (.var "m") "k" []
    (by decide) (by decide) (by decide) hG (S.term_continuousIn L (by decide))
    (powerOfProductSplits_mul_var (by decide))

theorem rubi01_02_03_04Rule111XPowerTimesTwoBinomialPowersRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule111XPowerTimesTwoBinomialPowersRewriting.heads rubi01_02_03_04Rule111XPowerTimesTwoBinomialPowersRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_04Rule111XPowerTimesTwoBinomialPowersRewriting.heads], fun E _ =>
    rubi01_02_03_04Rule111XPowerTimesTwoBinomialPowersRewriting_holds_of_laws (InterpretationLaws.realWithHeads E) (.ofMonomial (.realWithHeads E) (.realWithHeads E)
      (powDefined_of_ln_defined_realWithHeads E))
      (equalValuesAwayFromCut_monomial _ _ _ _ _)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_02_03_04Rule111XPowerTimesTwoBinomialPowersRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule111XPowerTimesTwoBinomialPowersRewriting.heads rubi01_02_03_04Rule111XPowerTimesTwoBinomialPowersRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_off_cut_of_powerOfProductSplits (.app2 .mul (.var "f") (.var "x"))
      (.app2 .mul (.var "f") (.var "x"))
      (.var "x")
      (.var "x")
      (.var "f")
      (.var "m")
    (by decide) (by simp [AllHeadsHaveMeaning, rubi01_02_03_04Rule111XPowerTimesTwoBinomialPowersRewriting.heads]) (fun E => powerOfProductSplits_mul_var (by decide))
    fun E => rubi01_02_03_04Rule111XPowerTimesTwoBinomialPowersRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (.complex E) (equalValuesAwayFromCut_complex E _ _)

theorem rubi01_02_03_04Rule114XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (S : PowerOfProductSplitLaws P) {G : Expr}
    (hG : EqualValuesAwayFromCut P S rubi01_02_03_04Rule114XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting.body G (.var "x")) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_04Rule114XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting.conditions G rubi01_02_03_04Rule114XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting.result rubi01_02_03_04Rule114XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting.integrals :=
  S.rewriting_holds_of_split_powers L (.app2 .mul (.var "f") (.var "x"))
      (.app2 .mul (.var "f") (.var "x"))
      (.var "x")
      (.var "x")
      (.var "f")
      (.var "m") "k" [("mn", .app2 .mul (.int (-1)) (.var "n"))]
    (by decide) (by decide) (by decide) hG (S.term_continuousIn L (by decide))
    (powerOfProductSplits_mul_var (by decide))

theorem rubi01_02_03_04Rule114XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule114XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting.heads rubi01_02_03_04Rule114XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_04Rule114XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting.heads], fun E _ =>
    rubi01_02_03_04Rule114XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting_holds_of_laws (InterpretationLaws.realWithHeads E) (.ofMonomial (.realWithHeads E) (.realWithHeads E)
      (powDefined_of_ln_defined_realWithHeads E))
      (equalValuesAwayFromCut_monomial _ _ _ _ _)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_02_03_04Rule114XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_02_03_04Rule114XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting.heads rubi01_02_03_04Rule114XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting .complex :=
  holdsOffAllCutsWithHeads_off_cut_of_powerOfProductSplits (.app2 .mul (.var "f") (.var "x"))
      (.app2 .mul (.var "f") (.var "x"))
      (.var "x")
      (.var "x")
      (.var "f")
      (.var "m")
    (by decide) (by simp [AllHeadsHaveMeaning, rubi01_02_03_04Rule114XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting.heads]) (fun E => powerOfProductSplits_mul_var (by decide))
    fun E => rubi01_02_03_04Rule114XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (.complex E) (equalValuesAwayFromCut_complex E _ _)

theorem rubi01_02_03_04Rule114XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule114XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting.heads rubi01_02_03_04Rule114XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting .complex := .of_off_all_cuts (by decide) rubi01_02_03_04Rule114XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting_holds_off_all_cuts

end OSR.Rubi
