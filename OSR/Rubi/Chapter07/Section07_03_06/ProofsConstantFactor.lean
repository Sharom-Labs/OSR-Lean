module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_03_06.StatedConstantFactor
public import OSR.Toolkit.LocallyConstantScale
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantOffCut

@[expose] public section

/-!
# Rubi section 7.3.6: a constant taken out of a power

Over ℂ off the branch cut of the new base.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi07_03_06Rule066FunctionTimesBinomialPowerTimesExpOfArccothRewriting_integrand_splits {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    PowerOfProductSplits I P rubi07_03_06Rule066FunctionTimesBinomialPowerTimesExpOfArccothRewriting.conditions
      (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int (-1)))))
      (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int (-1)))))
      (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.app2 .mul (.var "c") (.var "x"))
        (.int (-1)))))
      (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.app2 .mul (.var "c") (.var "x"))
        (.int (-1)))))
      (.var "c") := by
  intro env hcs c1 c0 y hu
  read_values at c1 c0 hu ⊢
  split_bases L

theorem rubi07_03_06Rule066FunctionTimesBinomialPowerTimesExpOfArccothRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (S : PowerOfProductSplitLaws P) {G : Expr}
    (hG : EqualValuesAwayFromCut P S rubi07_03_06Rule066FunctionTimesBinomialPowerTimesExpOfArccothRewriting.body G (.app2 .add (.int 1) (.app2 .mul (.var "d")
      (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_06Rule066FunctionTimesBinomialPowerTimesExpOfArccothRewriting.conditions G rubi07_03_06Rule066FunctionTimesBinomialPowerTimesExpOfArccothRewriting.result rubi07_03_06Rule066FunctionTimesBinomialPowerTimesExpOfArccothRewriting.integrals :=
  S.reductionHolds_power_quotient L (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int (-1)))))
      (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int (-1)))))
      (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.app2 .mul (.var "c") (.var "x"))
        (.int (-1)))))
      (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.app2 .mul (.var "c") (.var "x"))
        (.int (-1)))))
      (.var "c")
      (.var "p") []
    (by decide) (by decide) hG (S.term_continuousIn L (by decide))
    (rubi07_03_06Rule066FunctionTimesBinomialPowerTimesExpOfArccothRewriting_integrand_splits L)

theorem rubi07_03_06Rule066FunctionTimesBinomialPowerTimesExpOfArccothRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_06Rule066FunctionTimesBinomialPowerTimesExpOfArccothRewriting.heads rubi07_03_06Rule066FunctionTimesBinomialPowerTimesExpOfArccothRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_06Rule066FunctionTimesBinomialPowerTimesExpOfArccothRewriting.heads], fun E _ =>
    rubi07_03_06Rule066FunctionTimesBinomialPowerTimesExpOfArccothRewriting_holds_of_laws (InterpretationLaws.realWithHeads E) (.ofMonomial (.realWithHeads E) (.realWithHeads E) (powDefined_of_ln_defined_realWithHeads E))
      (equalValuesAwayFromCut_monomial _ _ _ _ _)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi07_03_06Rule066FunctionTimesBinomialPowerTimesExpOfArccothRewriting_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi07_03_06Rule066FunctionTimesBinomialPowerTimesExpOfArccothRewriting.heads rubi07_03_06Rule066FunctionTimesBinomialPowerTimesExpOfArccothRewriting .complex :=
  holdsOffAllCutsWithHeads_off_cut_of_powerOfProductSplits (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int (-1)))))
      (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int (-1)))))
      (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.app2 .mul (.var "c") (.var "x"))
        (.int (-1)))))
      (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.app2 .mul (.var "c") (.var "x"))
        (.int (-1)))))
      (.var "c")
      (.var "p")
    (by decide) (by simp [AllHeadsHaveMeaning, rubi07_03_06Rule066FunctionTimesBinomialPowerTimesExpOfArccothRewriting.heads]) (fun E => rubi07_03_06Rule066FunctionTimesBinomialPowerTimesExpOfArccothRewriting_integrand_splits (InterpretationLaws.complexWithHeads E))
    fun E => rubi07_03_06Rule066FunctionTimesBinomialPowerTimesExpOfArccothRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (.complex E) (equalValuesAwayFromCut_complex E _ _)

theorem rubi07_03_06Rule066FunctionTimesBinomialPowerTimesExpOfArccothRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_06Rule066FunctionTimesBinomialPowerTimesExpOfArccothRewriting.heads rubi07_03_06Rule066FunctionTimesBinomialPowerTimesExpOfArccothRewriting .complex := .of_off_all_cuts (by decide) rubi07_03_06Rule066FunctionTimesBinomialPowerTimesExpOfArccothRewriting_holds_off_all_cuts

end OSR.Rubi
