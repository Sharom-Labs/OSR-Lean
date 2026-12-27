module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_07.StatedRules024To048
public import OSR.Toolkit.LocallyConstantScale
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantOffCut

@[expose] public section

/-!
# Rubi section 1.1.2.7: a constant taken out of a power

Over ℂ off the branch cut of the new base.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi01_01_02_07Rule024LinearPowerTimesQuadraticBinomialPowerRewriting_integrand_splits {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    PowerOfProductSplits I P rubi01_01_02_07Rule024LinearPowerTimesQuadraticBinomialPowerRewriting.conditions
      (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))
      (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "d") (.var "x"))
        (.pow (.var "c") (.int (-1)))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "d") (.var "x"))
        (.pow (.var "c") (.int (-1)))))
      (.var "c") := by
  intro env hcs c1 c0 y hu
  read_values at c1 c0 hu ⊢
  split_bases L

theorem rubi01_01_02_07Rule024LinearPowerTimesQuadraticBinomialPowerRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (S : PowerOfProductSplitLaws P) {G : Expr}
    (hG : EqualValuesAwayFromCut P S rubi01_01_02_07Rule024LinearPowerTimesQuadraticBinomialPowerRewriting.body G (.app2 .add (.int 1) (.app2 .mul
      (.app2 .mul (.var "d") (.var "x")) (.pow (.var "c") (.int (-1)))))) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_07Rule024LinearPowerTimesQuadraticBinomialPowerRewriting.conditions G rubi01_01_02_07Rule024LinearPowerTimesQuadraticBinomialPowerRewriting.result rubi01_01_02_07Rule024LinearPowerTimesQuadraticBinomialPowerRewriting.integrals :=
  S.rewriting_holds_of_split_powers L (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))
      (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "d") (.var "x"))
        (.pow (.var "c") (.int (-1)))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "d") (.var "x"))
        (.pow (.var "c") (.int (-1)))))
      (.var "c")
      (.var "n") "k" []
    (by decide) (by decide) (by decide) hG (S.term_continuousIn L (by decide))
    (rubi01_01_02_07Rule024LinearPowerTimesQuadraticBinomialPowerRewriting_integrand_splits L)

theorem rubi01_01_02_07Rule024LinearPowerTimesQuadraticBinomialPowerRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_07Rule024LinearPowerTimesQuadraticBinomialPowerRewriting.heads rubi01_01_02_07Rule024LinearPowerTimesQuadraticBinomialPowerRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_07Rule024LinearPowerTimesQuadraticBinomialPowerRewriting.heads], fun E _ =>
    rubi01_01_02_07Rule024LinearPowerTimesQuadraticBinomialPowerRewriting_holds_of_laws (InterpretationLaws.realWithHeads E) (.ofMonomial (.realWithHeads E) (.realWithHeads E) (powDefined_of_ln_defined_realWithHeads E))
      (equalValuesAwayFromCut_monomial _ _ _ _ _)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_01_02_07Rule024LinearPowerTimesQuadraticBinomialPowerRewriting_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_01_02_07Rule024LinearPowerTimesQuadraticBinomialPowerRewriting.heads rubi01_01_02_07Rule024LinearPowerTimesQuadraticBinomialPowerRewriting .complex :=
  holdsOffAllCutsWithHeads_off_cut_of_powerOfProductSplits (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))
      (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "d") (.var "x"))
        (.pow (.var "c") (.int (-1)))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "d") (.var "x"))
        (.pow (.var "c") (.int (-1)))))
      (.var "c")
      (.var "n")
    (by decide) (by simp [AllHeadsHaveMeaning, rubi01_01_02_07Rule024LinearPowerTimesQuadraticBinomialPowerRewriting.heads]) (fun E => rubi01_01_02_07Rule024LinearPowerTimesQuadraticBinomialPowerRewriting_integrand_splits (InterpretationLaws.complexWithHeads E))
    fun E => rubi01_01_02_07Rule024LinearPowerTimesQuadraticBinomialPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (.complex E) (equalValuesAwayFromCut_complex E _ _)

theorem rubi01_01_02_07Rule024LinearPowerTimesQuadraticBinomialPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_07Rule024LinearPowerTimesQuadraticBinomialPowerRewriting.heads rubi01_01_02_07Rule024LinearPowerTimesQuadraticBinomialPowerRewriting .complex := .of_off_all_cuts (by decide) rubi01_01_02_07Rule024LinearPowerTimesQuadraticBinomialPowerRewriting_holds_off_all_cuts

end OSR.Rubi
