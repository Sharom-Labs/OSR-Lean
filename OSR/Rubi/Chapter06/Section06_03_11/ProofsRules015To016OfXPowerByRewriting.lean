module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter06.Section06_03_11.StatedRules015To016
public import OSR.Toolkit.LocallyConstantScale
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantOffCut

@[expose] public section

/-!
# Rubi section 6.3.11: a constant taken out of a power

Over ℂ off the branch cut of the new base.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi06_03_11Rule015XPowerTimesPowerOfLinearInTanhOfBinomialRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (S : PowerOfProductSplitLaws P) {G : Expr}
    (hG : EqualValuesAwayFromCut P S rubi06_03_11Rule015XPowerTimesPowerOfLinearInTanhOfBinomialRewriting.body G (.var "x")) :
    ReductionHoldsForAllExponents I P "x" rubi06_03_11Rule015XPowerTimesPowerOfLinearInTanhOfBinomialRewriting.conditions G rubi06_03_11Rule015XPowerTimesPowerOfLinearInTanhOfBinomialRewriting.result rubi06_03_11Rule015XPowerTimesPowerOfLinearInTanhOfBinomialRewriting.integrals :=
  S.rewriting_holds_of_split_powers L (.app2 .mul (.var "e") (.var "x"))
      (.app2 .mul (.var "e") (.var "x"))
      (.var "x")
      (.var "x")
      (.var "e")
      (.var "m") "k" []
    (by decide) (by decide) (by decide) hG (S.term_continuousIn L (by decide))
    (powerOfProductSplits_mul_var (by decide))

theorem rubi06_03_11Rule015XPowerTimesPowerOfLinearInTanhOfBinomialRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_03_11Rule015XPowerTimesPowerOfLinearInTanhOfBinomialRewriting.heads rubi06_03_11Rule015XPowerTimesPowerOfLinearInTanhOfBinomialRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_03_11Rule015XPowerTimesPowerOfLinearInTanhOfBinomialRewriting.heads], fun E _ =>
    rubi06_03_11Rule015XPowerTimesPowerOfLinearInTanhOfBinomialRewriting_holds_of_laws (InterpretationLaws.realWithHeads E) (.ofMonomial (.realWithHeads E) (.realWithHeads E) (powDefined_of_ln_defined_realWithHeads E))
      (equalValuesAwayFromCut_monomial _ _ _ _ _)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi06_03_11Rule015XPowerTimesPowerOfLinearInTanhOfBinomialRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_03_11Rule015XPowerTimesPowerOfLinearInTanhOfBinomialRewriting.heads rubi06_03_11Rule015XPowerTimesPowerOfLinearInTanhOfBinomialRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_off_cut_of_powerOfProductSplits (.app2 .mul (.var "e") (.var "x"))
      (.app2 .mul (.var "e") (.var "x"))
      (.var "x")
      (.var "x")
      (.var "e")
      (.var "m")
    (by decide) (by simp [AllHeadsHaveMeaning, rubi06_03_11Rule015XPowerTimesPowerOfLinearInTanhOfBinomialRewriting.heads]) (fun E => powerOfProductSplits_mul_var (by decide))
    fun E => rubi06_03_11Rule015XPowerTimesPowerOfLinearInTanhOfBinomialRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (.complex E) (equalValuesAwayFromCut_complex E _ _)

theorem rubi06_03_11Rule016XPowerTimesPowerOfLinearInCothOfBinomialRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (S : PowerOfProductSplitLaws P) {G : Expr}
    (hG : EqualValuesAwayFromCut P S rubi06_03_11Rule016XPowerTimesPowerOfLinearInCothOfBinomialRewriting.body G (.var "x")) :
    ReductionHoldsForAllExponents I P "x" rubi06_03_11Rule016XPowerTimesPowerOfLinearInCothOfBinomialRewriting.conditions G rubi06_03_11Rule016XPowerTimesPowerOfLinearInCothOfBinomialRewriting.result rubi06_03_11Rule016XPowerTimesPowerOfLinearInCothOfBinomialRewriting.integrals :=
  S.rewriting_holds_of_split_powers L (.app2 .mul (.var "e") (.var "x"))
      (.app2 .mul (.var "e") (.var "x"))
      (.var "x")
      (.var "x")
      (.var "e")
      (.var "m") "k" []
    (by decide) (by decide) (by decide) hG (S.term_continuousIn L (by decide))
    (powerOfProductSplits_mul_var (by decide))

theorem rubi06_03_11Rule016XPowerTimesPowerOfLinearInCothOfBinomialRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_03_11Rule016XPowerTimesPowerOfLinearInCothOfBinomialRewriting.heads rubi06_03_11Rule016XPowerTimesPowerOfLinearInCothOfBinomialRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_03_11Rule016XPowerTimesPowerOfLinearInCothOfBinomialRewriting.heads], fun E _ =>
    rubi06_03_11Rule016XPowerTimesPowerOfLinearInCothOfBinomialRewriting_holds_of_laws (InterpretationLaws.realWithHeads E) (.ofMonomial (.realWithHeads E) (.realWithHeads E) (powDefined_of_ln_defined_realWithHeads E))
      (equalValuesAwayFromCut_monomial _ _ _ _ _)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi06_03_11Rule016XPowerTimesPowerOfLinearInCothOfBinomialRewriting_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi06_03_11Rule016XPowerTimesPowerOfLinearInCothOfBinomialRewriting.heads rubi06_03_11Rule016XPowerTimesPowerOfLinearInCothOfBinomialRewriting .complex :=
  holdsOffAllCutsWithHeads_off_cut_of_powerOfProductSplits (.app2 .mul (.var "e") (.var "x"))
      (.app2 .mul (.var "e") (.var "x"))
      (.var "x")
      (.var "x")
      (.var "e")
      (.var "m")
    (by decide) (by simp [AllHeadsHaveMeaning, rubi06_03_11Rule016XPowerTimesPowerOfLinearInCothOfBinomialRewriting.heads]) (fun E => powerOfProductSplits_mul_var (by decide))
    fun E => rubi06_03_11Rule016XPowerTimesPowerOfLinearInCothOfBinomialRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (.complex E) (equalValuesAwayFromCut_complex E _ _)

theorem rubi06_03_11Rule016XPowerTimesPowerOfLinearInCothOfBinomialRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_03_11Rule016XPowerTimesPowerOfLinearInCothOfBinomialRewriting.heads rubi06_03_11Rule016XPowerTimesPowerOfLinearInCothOfBinomialRewriting .complex := .of_off_all_cuts (by decide) rubi06_03_11Rule016XPowerTimesPowerOfLinearInCothOfBinomialRewriting_holds_off_all_cuts

end OSR.Rubi
