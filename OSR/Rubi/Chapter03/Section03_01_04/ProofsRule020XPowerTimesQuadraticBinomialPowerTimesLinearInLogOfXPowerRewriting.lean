module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_01_04.StatedRules002To029AndUnreleasedRules024To027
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

theorem rubi03_01_04Rule020XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerRewriting_integrand_splits {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    PowerOfProductSplits I P rubi03_01_04Rule020XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerRewriting.conditions
      (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2))))
      (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "e") (.pow (.var "d") (.int (-1))))
        (.pow (.var "x") (.int 2))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "e") (.pow (.var "d") (.int (-1))))
        (.pow (.var "x") (.int 2))))
      (.var "d") := by
  intro env hcs c1 c0 y hu
  read_values at c1 c0 hu ⊢
  split_bases L

theorem rubi03_01_04Rule020XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (S : PowerOfProductSplitLaws P) {G : Expr}
    (hG : EqualValuesAwayFromCut P S rubi03_01_04Rule020XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerRewriting.body G (.app2 .add (.int 1) (.app2 .mul
      (.app2 .mul (.var "e") (.pow (.var "d") (.int (-1)))) (.pow (.var "x") (.int 2))))) :
    ReductionHoldsForAllExponents I P "x" rubi03_01_04Rule020XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerRewriting.conditions G rubi03_01_04Rule020XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerRewriting.result rubi03_01_04Rule020XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerRewriting.integrals :=
  S.rewriting_holds_of_split_powers L (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2))))
      (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "e") (.pow (.var "d") (.int (-1))))
        (.pow (.var "x") (.int 2))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "e") (.pow (.var "d") (.int (-1))))
        (.pow (.var "x") (.int 2))))
      (.var "d")
      (.var "q") "k" []
    (by decide) (by decide) (by decide) hG (S.term_continuousIn L (by decide))
    (rubi03_01_04Rule020XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerRewriting_integrand_splits L)

theorem rubi03_01_04Rule020XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_04Rule020XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerRewriting.heads rubi03_01_04Rule020XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_01_04Rule020XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerRewriting.heads], fun E _ =>
    rubi03_01_04Rule020XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerRewriting_holds_of_laws (InterpretationLaws.realWithHeads E) (.ofMonomial (.realWithHeads E) (.realWithHeads E) (powDefined_of_ln_defined_realWithHeads E))
      (equalValuesAwayFromCut_monomial _ _ _ _ _)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi03_01_04Rule020XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerRewriting_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi03_01_04Rule020XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerRewriting.heads rubi03_01_04Rule020XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerRewriting .complex :=
  holdsOffAllCutsWithHeads_off_cut_of_powerOfProductSplits (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2))))
      (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "e") (.pow (.var "d") (.int (-1))))
        (.pow (.var "x") (.int 2))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "e") (.pow (.var "d") (.int (-1))))
        (.pow (.var "x") (.int 2))))
      (.var "d")
      (.var "q")
    (by decide) (by simp [AllHeadsHaveMeaning, rubi03_01_04Rule020XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerRewriting.heads]) (fun E => rubi03_01_04Rule020XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerRewriting_integrand_splits (InterpretationLaws.complexWithHeads E))
    fun E => rubi03_01_04Rule020XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (.complex E) (equalValuesAwayFromCut_complex E _ _)

theorem rubi03_01_04Rule020XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_04Rule020XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerRewriting.heads rubi03_01_04Rule020XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerRewriting .complex := .of_off_all_cuts (by decide) rubi03_01_04Rule020XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerRewriting_holds_off_all_cuts

end OSR.Rubi
