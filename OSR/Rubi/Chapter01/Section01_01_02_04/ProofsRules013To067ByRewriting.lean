module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_04.StatedRule013
public import OSR.Rubi.Chapter01.Section01_01_02_04.StatedRules028To067
public import OSR.Toolkit.LocallyConstantScale
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantOffCut

@[expose] public section

/-!
# Rubi section 1.1.2.4: a constant taken out of a power

Over ℂ off the branch cut of the new base.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi01_01_02_04Rule013TwoXPowersTimesQuadraticBinomialPowerRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (S : PowerOfProductSplitLaws P) {G : Expr}
    (hG : EqualValuesAwayFromCut P S rubi01_01_02_04Rule013TwoXPowersTimesQuadraticBinomialPowerRewriting.body G (.var "x")) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_04Rule013TwoXPowersTimesQuadraticBinomialPowerRewriting.conditions G rubi01_01_02_04Rule013TwoXPowersTimesQuadraticBinomialPowerRewriting.result rubi01_01_02_04Rule013TwoXPowersTimesQuadraticBinomialPowerRewriting.integrals :=
  S.rewriting_holds_of_split_powers L (.app2 .mul (.var "e") (.var "x"))
      (.app2 .mul (.var "e") (.var "x"))
      (.var "x")
      (.var "x")
      (.var "e")
      (.var "m") "k" []
    (by decide) (by decide) (by decide) hG (S.term_continuousIn L (by decide))
    (powerOfProductSplits_mul_var (by decide))

theorem rubi01_01_02_04Rule013TwoXPowersTimesQuadraticBinomialPowerRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_04Rule013TwoXPowersTimesQuadraticBinomialPowerRewriting.heads rubi01_01_02_04Rule013TwoXPowersTimesQuadraticBinomialPowerRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_04Rule013TwoXPowersTimesQuadraticBinomialPowerRewriting.heads], fun E _ =>
    rubi01_01_02_04Rule013TwoXPowersTimesQuadraticBinomialPowerRewriting_holds_of_laws (InterpretationLaws.realWithHeads E) (.ofMonomial (.realWithHeads E) (.realWithHeads E) (powDefined_of_ln_defined_realWithHeads E))
      (equalValuesAwayFromCut_monomial _ _ _ _ _)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_01_02_04Rule013TwoXPowersTimesQuadraticBinomialPowerRewriting_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_01_02_04Rule013TwoXPowersTimesQuadraticBinomialPowerRewriting.heads rubi01_01_02_04Rule013TwoXPowersTimesQuadraticBinomialPowerRewriting .complex :=
  holdsOffAllCutsWithHeads_off_cut_of_powerOfProductSplits (.app2 .mul (.var "e") (.var "x"))
      (.app2 .mul (.var "e") (.var "x"))
      (.var "x")
      (.var "x")
      (.var "e")
      (.var "m")
    (by decide) (by simp [AllHeadsHaveMeaning, rubi01_01_02_04Rule013TwoXPowersTimesQuadraticBinomialPowerRewriting.heads]) (fun E => powerOfProductSplits_mul_var (by decide))
    fun E => rubi01_01_02_04Rule013TwoXPowersTimesQuadraticBinomialPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (.complex E) (equalValuesAwayFromCut_complex E _ _)

theorem rubi01_01_02_04Rule013TwoXPowersTimesQuadraticBinomialPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_04Rule013TwoXPowersTimesQuadraticBinomialPowerRewriting.heads rubi01_01_02_04Rule013TwoXPowersTimesQuadraticBinomialPowerRewriting .complex := .of_off_all_cuts (by decide) rubi01_01_02_04Rule013TwoXPowersTimesQuadraticBinomialPowerRewriting_holds_off_all_cuts

theorem rubi01_01_02_04Rule067XPowerTimesTwoQuadraticBinomialPowersRewriting_integrand_splits {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    PowerOfProductSplits I P rubi01_01_02_04Rule067XPowerTimesTwoQuadraticBinomialPowersRewriting.conditions
      (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))))
      (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))
        (.pow (.var "a") (.int (-1)))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))
        (.pow (.var "a") (.int (-1)))))
      (.var "a") := by
  intro env hcs c1 c0 y hu
  read_values at c1 c0 hu ⊢
  split_bases L

theorem rubi01_01_02_04Rule067XPowerTimesTwoQuadraticBinomialPowersRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (S : PowerOfProductSplitLaws P) {G : Expr}
    (hG : EqualValuesAwayFromCut P S rubi01_01_02_04Rule067XPowerTimesTwoQuadraticBinomialPowersRewriting.body G (.app2 .add (.int 1) (.app2 .mul
      (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))) (.pow (.var "a") (.int (-1)))))) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_04Rule067XPowerTimesTwoQuadraticBinomialPowersRewriting.conditions G rubi01_01_02_04Rule067XPowerTimesTwoQuadraticBinomialPowersRewriting.result rubi01_01_02_04Rule067XPowerTimesTwoQuadraticBinomialPowersRewriting.integrals :=
  S.rewriting_holds_of_split_powers L (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))))
      (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))
        (.pow (.var "a") (.int (-1)))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))
        (.pow (.var "a") (.int (-1)))))
      (.var "a")
      (.var "p") "k" []
    (by decide) (by decide) (by decide) hG (S.term_continuousIn L (by decide))
    (rubi01_01_02_04Rule067XPowerTimesTwoQuadraticBinomialPowersRewriting_integrand_splits L)

theorem rubi01_01_02_04Rule067XPowerTimesTwoQuadraticBinomialPowersRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_04Rule067XPowerTimesTwoQuadraticBinomialPowersRewriting.heads rubi01_01_02_04Rule067XPowerTimesTwoQuadraticBinomialPowersRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_04Rule067XPowerTimesTwoQuadraticBinomialPowersRewriting.heads], fun E _ =>
    rubi01_01_02_04Rule067XPowerTimesTwoQuadraticBinomialPowersRewriting_holds_of_laws (InterpretationLaws.realWithHeads E) (.ofMonomial (.realWithHeads E) (.realWithHeads E) (powDefined_of_ln_defined_realWithHeads E))
      (equalValuesAwayFromCut_monomial _ _ _ _ _)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_01_02_04Rule067XPowerTimesTwoQuadraticBinomialPowersRewriting_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_01_02_04Rule067XPowerTimesTwoQuadraticBinomialPowersRewriting.heads rubi01_01_02_04Rule067XPowerTimesTwoQuadraticBinomialPowersRewriting .complex :=
  holdsOffAllCutsWithHeads_off_cut_of_powerOfProductSplits (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))))
      (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))
        (.pow (.var "a") (.int (-1)))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))
        (.pow (.var "a") (.int (-1)))))
      (.var "a")
      (.var "p")
    (by decide) (by simp [AllHeadsHaveMeaning, rubi01_01_02_04Rule067XPowerTimesTwoQuadraticBinomialPowersRewriting.heads]) (fun E => rubi01_01_02_04Rule067XPowerTimesTwoQuadraticBinomialPowersRewriting_integrand_splits (InterpretationLaws.complexWithHeads E))
    fun E => rubi01_01_02_04Rule067XPowerTimesTwoQuadraticBinomialPowersRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (.complex E) (equalValuesAwayFromCut_complex E _ _)

theorem rubi01_01_02_04Rule067XPowerTimesTwoQuadraticBinomialPowersRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_04Rule067XPowerTimesTwoQuadraticBinomialPowersRewriting.heads rubi01_01_02_04Rule067XPowerTimesTwoQuadraticBinomialPowersRewriting .complex := .of_off_all_cuts (by decide) rubi01_01_02_04Rule067XPowerTimesTwoQuadraticBinomialPowersRewriting_holds_off_all_cuts

end OSR.Rubi
