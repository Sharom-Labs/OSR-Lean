module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedRules004To075AndVersion4_16Rules018To118
public import OSR.Toolkit.LocallyConstantScale
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantOffCut

@[expose] public section

/-!
# Rubi section 1.2.1.2: a constant taken out of a power

Over ℂ off the branch cut of the new base.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi01_02_01_02Rule043LinearPowerTimesQuadraticPowerRewriting_integrand_splits {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    PowerOfProductSplits I P rubi01_02_01_02Rule043LinearPowerTimesQuadraticPowerRewriting.conditions
      (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))
      (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "e") (.var "x"))
        (.pow (.var "d") (.int (-1)))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "e") (.var "x"))
        (.pow (.var "d") (.int (-1)))))
      (.var "d") := by
  intro env hcs c1 c0 y hu
  read_values at c1 c0 hu ⊢
  split_bases L

theorem rubi01_02_01_02Rule043LinearPowerTimesQuadraticPowerRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (S : PowerOfProductSplitLaws P) {G : Expr}
    (hG : EqualValuesAwayFromCut P S rubi01_02_01_02Rule043LinearPowerTimesQuadraticPowerRewriting.body G (.app2 .add (.int 1) (.app2 .mul
      (.app2 .mul (.var "e") (.var "x")) (.pow (.var "d") (.int (-1)))))) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_02Rule043LinearPowerTimesQuadraticPowerRewriting.conditions G rubi01_02_01_02Rule043LinearPowerTimesQuadraticPowerRewriting.result rubi01_02_01_02Rule043LinearPowerTimesQuadraticPowerRewriting.integrals :=
  S.rewriting_holds_of_split_powers L (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))
      (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "e") (.var "x"))
        (.pow (.var "d") (.int (-1)))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "e") (.var "x"))
        (.pow (.var "d") (.int (-1)))))
      (.var "d")
      (.var "m") "k" []
    (by decide) (by decide) (by decide) hG (S.term_continuousIn L (by decide))
    (rubi01_02_01_02Rule043LinearPowerTimesQuadraticPowerRewriting_integrand_splits L)

theorem rubi01_02_01_02Rule043LinearPowerTimesQuadraticPowerRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Rule043LinearPowerTimesQuadraticPowerRewriting.heads rubi01_02_01_02Rule043LinearPowerTimesQuadraticPowerRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_02Rule043LinearPowerTimesQuadraticPowerRewriting.heads], fun E _ =>
    rubi01_02_01_02Rule043LinearPowerTimesQuadraticPowerRewriting_holds_of_laws (InterpretationLaws.realWithHeads E) (.ofMonomial (.realWithHeads E) (.realWithHeads E) (powDefined_of_ln_defined_realWithHeads E))
      (equalValuesAwayFromCut_monomial _ _ _ _ _)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_02_01_02Rule043LinearPowerTimesQuadraticPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Rule043LinearPowerTimesQuadraticPowerRewriting.heads rubi01_02_01_02Rule043LinearPowerTimesQuadraticPowerRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_off_cut_of_powerOfProductSplits (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))
      (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "e") (.var "x"))
        (.pow (.var "d") (.int (-1)))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "e") (.var "x"))
        (.pow (.var "d") (.int (-1)))))
      (.var "d")
      (.var "m")
    (by decide) (by simp [AllHeadsHaveMeaning, rubi01_02_01_02Rule043LinearPowerTimesQuadraticPowerRewriting.heads]) (fun E => rubi01_02_01_02Rule043LinearPowerTimesQuadraticPowerRewriting_integrand_splits (InterpretationLaws.complexWithHeads E))
    fun E => rubi01_02_01_02Rule043LinearPowerTimesQuadraticPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (.complex E) (equalValuesAwayFromCut_complex E _ _)

theorem rubi01_02_01_02Version4_16Rule052LinearPowerTimesQuadraticPowerRewriting_integrand_splits {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    PowerOfProductSplits I P rubi01_02_01_02Version4_16Rule052LinearPowerTimesQuadraticPowerRewriting.conditions
      (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))
      (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "e") (.var "x"))
        (.pow (.var "d") (.int (-1)))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "e") (.var "x"))
        (.pow (.var "d") (.int (-1)))))
      (.var "d") := by
  intro env hcs c1 c0 y hu
  read_values at c1 c0 hu ⊢
  split_bases L

theorem rubi01_02_01_02Version4_16Rule052LinearPowerTimesQuadraticPowerRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (S : PowerOfProductSplitLaws P) {G : Expr}
    (hG : EqualValuesAwayFromCut P S rubi01_02_01_02Version4_16Rule052LinearPowerTimesQuadraticPowerRewriting.body G (.app2 .add (.int 1)
      (.app2 .mul (.app2 .mul (.var "e") (.var "x")) (.pow (.var "d") (.int (-1)))))) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_02Version4_16Rule052LinearPowerTimesQuadraticPowerRewriting.conditions G rubi01_02_01_02Version4_16Rule052LinearPowerTimesQuadraticPowerRewriting.result rubi01_02_01_02Version4_16Rule052LinearPowerTimesQuadraticPowerRewriting.integrals :=
  S.rewriting_holds_of_split_powers L (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))
      (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "e") (.var "x"))
        (.pow (.var "d") (.int (-1)))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "e") (.var "x"))
        (.pow (.var "d") (.int (-1)))))
      (.var "d")
      (.var "m") "k" []
    (by decide) (by decide) (by decide) hG (S.term_continuousIn L (by decide))
    (rubi01_02_01_02Version4_16Rule052LinearPowerTimesQuadraticPowerRewriting_integrand_splits L)

theorem rubi01_02_01_02Version4_16Rule052LinearPowerTimesQuadraticPowerRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Version4_16Rule052LinearPowerTimesQuadraticPowerRewriting.heads rubi01_02_01_02Version4_16Rule052LinearPowerTimesQuadraticPowerRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_02Version4_16Rule052LinearPowerTimesQuadraticPowerRewriting.heads], fun E _ =>
    rubi01_02_01_02Version4_16Rule052LinearPowerTimesQuadraticPowerRewriting_holds_of_laws (InterpretationLaws.realWithHeads E) (.ofMonomial (.realWithHeads E) (.realWithHeads E)
      (powDefined_of_ln_defined_realWithHeads E))
      (equalValuesAwayFromCut_monomial _ _ _ _ _)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_02_01_02Version4_16Rule052LinearPowerTimesQuadraticPowerRewriting_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_02_01_02Version4_16Rule052LinearPowerTimesQuadraticPowerRewriting.heads rubi01_02_01_02Version4_16Rule052LinearPowerTimesQuadraticPowerRewriting .complex :=
  holdsOffAllCutsWithHeads_off_cut_of_powerOfProductSplits (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))
      (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "e") (.var "x"))
        (.pow (.var "d") (.int (-1)))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "e") (.var "x"))
        (.pow (.var "d") (.int (-1)))))
      (.var "d")
      (.var "m")
    (by decide) (by simp [AllHeadsHaveMeaning, rubi01_02_01_02Version4_16Rule052LinearPowerTimesQuadraticPowerRewriting.heads]) (fun E => rubi01_02_01_02Version4_16Rule052LinearPowerTimesQuadraticPowerRewriting_integrand_splits
      (InterpretationLaws.complexWithHeads E))
    fun E => rubi01_02_01_02Version4_16Rule052LinearPowerTimesQuadraticPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (.complex E) (equalValuesAwayFromCut_complex E _ _)

theorem rubi01_02_01_02Version4_16Rule052LinearPowerTimesQuadraticPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Version4_16Rule052LinearPowerTimesQuadraticPowerRewriting.heads rubi01_02_01_02Version4_16Rule052LinearPowerTimesQuadraticPowerRewriting .complex := .of_off_all_cuts (by decide) rubi01_02_01_02Version4_16Rule052LinearPowerTimesQuadraticPowerRewriting_holds_off_all_cuts

theorem rubi01_02_01_02Version4_16Rule053LinearPowerTimesQuadraticBinomialPowerRewriting_integrand_splits {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    PowerOfProductSplits I P rubi01_02_01_02Version4_16Rule053LinearPowerTimesQuadraticBinomialPowerRewriting.conditions
      (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))
      (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "e") (.var "x"))
        (.pow (.var "d") (.int (-1)))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "e") (.var "x"))
        (.pow (.var "d") (.int (-1)))))
      (.var "d") := by
  intro env hcs c1 c0 y hu
  read_values at c1 c0 hu ⊢
  split_bases L

theorem rubi01_02_01_02Version4_16Rule053LinearPowerTimesQuadraticBinomialPowerRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (S : PowerOfProductSplitLaws P) {G : Expr}
    (hG : EqualValuesAwayFromCut P S rubi01_02_01_02Version4_16Rule053LinearPowerTimesQuadraticBinomialPowerRewriting.body G (.app2 .add (.int 1)
      (.app2 .mul (.app2 .mul (.var "e") (.var "x")) (.pow (.var "d") (.int (-1)))))) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_02Version4_16Rule053LinearPowerTimesQuadraticBinomialPowerRewriting.conditions G rubi01_02_01_02Version4_16Rule053LinearPowerTimesQuadraticBinomialPowerRewriting.result rubi01_02_01_02Version4_16Rule053LinearPowerTimesQuadraticBinomialPowerRewriting.integrals :=
  S.rewriting_holds_of_split_powers L (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))
      (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "e") (.var "x"))
        (.pow (.var "d") (.int (-1)))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "e") (.var "x"))
        (.pow (.var "d") (.int (-1)))))
      (.var "d")
      (.var "m") "k" []
    (by decide) (by decide) (by decide) hG (S.term_continuousIn L (by decide))
    (rubi01_02_01_02Version4_16Rule053LinearPowerTimesQuadraticBinomialPowerRewriting_integrand_splits L)

theorem rubi01_02_01_02Version4_16Rule053LinearPowerTimesQuadraticBinomialPowerRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Version4_16Rule053LinearPowerTimesQuadraticBinomialPowerRewriting.heads rubi01_02_01_02Version4_16Rule053LinearPowerTimesQuadraticBinomialPowerRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_02Version4_16Rule053LinearPowerTimesQuadraticBinomialPowerRewriting.heads], fun E _ =>
    rubi01_02_01_02Version4_16Rule053LinearPowerTimesQuadraticBinomialPowerRewriting_holds_of_laws (InterpretationLaws.realWithHeads E) (.ofMonomial (.realWithHeads E) (.realWithHeads E)
      (powDefined_of_ln_defined_realWithHeads E))
      (equalValuesAwayFromCut_monomial _ _ _ _ _)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_02_01_02Version4_16Rule053LinearPowerTimesQuadraticBinomialPowerRewriting_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_02_01_02Version4_16Rule053LinearPowerTimesQuadraticBinomialPowerRewriting.heads rubi01_02_01_02Version4_16Rule053LinearPowerTimesQuadraticBinomialPowerRewriting .complex :=
  holdsOffAllCutsWithHeads_off_cut_of_powerOfProductSplits (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))
      (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "e") (.var "x"))
        (.pow (.var "d") (.int (-1)))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "e") (.var "x"))
        (.pow (.var "d") (.int (-1)))))
      (.var "d")
      (.var "m")
    (by decide) (by simp [AllHeadsHaveMeaning, rubi01_02_01_02Version4_16Rule053LinearPowerTimesQuadraticBinomialPowerRewriting.heads]) (fun E => rubi01_02_01_02Version4_16Rule053LinearPowerTimesQuadraticBinomialPowerRewriting_integrand_splits
      (InterpretationLaws.complexWithHeads E))
    fun E => rubi01_02_01_02Version4_16Rule053LinearPowerTimesQuadraticBinomialPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (.complex E) (equalValuesAwayFromCut_complex E _ _)

theorem rubi01_02_01_02Version4_16Rule053LinearPowerTimesQuadraticBinomialPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Version4_16Rule053LinearPowerTimesQuadraticBinomialPowerRewriting.heads rubi01_02_01_02Version4_16Rule053LinearPowerTimesQuadraticBinomialPowerRewriting .complex := .of_off_all_cuts (by decide) rubi01_02_01_02Version4_16Rule053LinearPowerTimesQuadraticBinomialPowerRewriting_holds_off_all_cuts

end OSR.Rubi
