module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_06.StatedRules001To018OfExpOfArctanAndPowersOfQuadraticBinomial
public import OSR.Rubi.Chapter05.Section05_03_06.StatedRules019To040OfExpOfArctanTimesXPowersOrOfLinear
public import OSR.Toolkit.LocallyConstantScale
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantOffCut

@[expose] public section

/-!
# Rubi section 5.3.6: a constant taken out of a power

Over ℂ off the branch cut of the new base.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi05_03_06Rule018QuadraticBinomialPowerTimesExpOfArctanRewriting_integrand_splits {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    PowerOfProductSplits I P rubi05_03_06Rule018QuadraticBinomialPowerTimesExpOfArctanRewriting.conditions
      (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))
      (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))
      (.app2 .add (.int 1) (.app2 .mul (.pow (.var "a") (.int 2)) (.pow (.var "x") (.int 2))))
      (.app2 .add (.int 1) (.app2 .mul (.pow (.var "a") (.int 2)) (.pow (.var "x") (.int 2))))
      (.var "c") := by
  intro env hcs c1 c0 y hu
  have h1 := (hcs.conditionHolds_of_mem 1 rfl).2.2
  read_values at c1 c0 hu h1 ⊢
  split_bases L

theorem rubi05_03_06Rule018QuadraticBinomialPowerTimesExpOfArctanRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (S : PowerOfProductSplitLaws P) {G : Expr}
    (hG : EqualValuesAwayFromCut P S rubi05_03_06Rule018QuadraticBinomialPowerTimesExpOfArctanRewriting.body G (.app2 .add (.int 1) (.app2 .mul (.pow (.var "a") (.int 2))
      (.pow (.var "x") (.int 2))))) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_06Rule018QuadraticBinomialPowerTimesExpOfArctanRewriting.conditions G rubi05_03_06Rule018QuadraticBinomialPowerTimesExpOfArctanRewriting.result rubi05_03_06Rule018QuadraticBinomialPowerTimesExpOfArctanRewriting.integrals :=
  S.rewriting_holds_of_split_powers L (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))
      (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))
      (.app2 .add (.int 1) (.app2 .mul (.pow (.var "a") (.int 2)) (.pow (.var "x") (.int 2))))
      (.app2 .add (.int 1) (.app2 .mul (.pow (.var "a") (.int 2)) (.pow (.var "x") (.int 2))))
      (.var "c")
      (.var "p") "k" []
    (by decide) (by decide) (by decide) hG (S.term_continuousIn L (by decide))
    (rubi05_03_06Rule018QuadraticBinomialPowerTimesExpOfArctanRewriting_integrand_splits L)

theorem rubi05_03_06Rule018QuadraticBinomialPowerTimesExpOfArctanRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_06Rule018QuadraticBinomialPowerTimesExpOfArctanRewriting.heads rubi05_03_06Rule018QuadraticBinomialPowerTimesExpOfArctanRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_06Rule018QuadraticBinomialPowerTimesExpOfArctanRewriting.heads], fun E _ =>
    rubi05_03_06Rule018QuadraticBinomialPowerTimesExpOfArctanRewriting_holds_of_laws (InterpretationLaws.realWithHeads E) (.ofMonomial (.realWithHeads E) (.realWithHeads E) (powDefined_of_ln_defined_realWithHeads E))
      (equalValuesAwayFromCut_monomial _ _ _ _ _)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi05_03_06Rule018QuadraticBinomialPowerTimesExpOfArctanRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_06Rule018QuadraticBinomialPowerTimesExpOfArctanRewriting.heads rubi05_03_06Rule018QuadraticBinomialPowerTimesExpOfArctanRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_off_cut_of_powerOfProductSplits (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))
      (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))
      (.app2 .add (.int 1) (.app2 .mul (.pow (.var "a") (.int 2)) (.pow (.var "x") (.int 2))))
      (.app2 .add (.int 1) (.app2 .mul (.pow (.var "a") (.int 2)) (.pow (.var "x") (.int 2))))
      (.var "c")
      (.var "p")
    (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_06Rule018QuadraticBinomialPowerTimesExpOfArctanRewriting.heads]) (fun E => rubi05_03_06Rule018QuadraticBinomialPowerTimesExpOfArctanRewriting_integrand_splits (InterpretationLaws.complexWithHeads E))
    fun E => rubi05_03_06Rule018QuadraticBinomialPowerTimesExpOfArctanRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (.complex E) (equalValuesAwayFromCut_complex E _ _)

theorem rubi05_03_06Rule028XPowerTimesQuadraticBinomialPowerTimesExpOfArctanRewriting_integrand_splits {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    PowerOfProductSplits I P rubi05_03_06Rule028XPowerTimesQuadraticBinomialPowerTimesExpOfArctanRewriting.conditions
      (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))
      (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))
      (.app2 .add (.int 1) (.app2 .mul (.pow (.var "a") (.int 2)) (.pow (.var "x") (.int 2))))
      (.app2 .add (.int 1) (.app2 .mul (.pow (.var "a") (.int 2)) (.pow (.var "x") (.int 2))))
      (.var "c") := by
  intro env hcs c1 c0 y hu
  have h1 := (hcs.conditionHolds_of_mem 1 rfl).2.2
  read_values at c1 c0 hu h1 ⊢
  split_bases L

theorem rubi05_03_06Rule028XPowerTimesQuadraticBinomialPowerTimesExpOfArctanRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (S : PowerOfProductSplitLaws P) {G : Expr}
    (hG : EqualValuesAwayFromCut P S rubi05_03_06Rule028XPowerTimesQuadraticBinomialPowerTimesExpOfArctanRewriting.body G (.app2 .add (.int 1) (.app2 .mul (.pow (.var "a") (.int 2))
      (.pow (.var "x") (.int 2))))) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_06Rule028XPowerTimesQuadraticBinomialPowerTimesExpOfArctanRewriting.conditions G rubi05_03_06Rule028XPowerTimesQuadraticBinomialPowerTimesExpOfArctanRewriting.result rubi05_03_06Rule028XPowerTimesQuadraticBinomialPowerTimesExpOfArctanRewriting.integrals :=
  S.rewriting_holds_of_split_powers L (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))
      (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))
      (.app2 .add (.int 1) (.app2 .mul (.pow (.var "a") (.int 2)) (.pow (.var "x") (.int 2))))
      (.app2 .add (.int 1) (.app2 .mul (.pow (.var "a") (.int 2)) (.pow (.var "x") (.int 2))))
      (.var "c")
      (.var "p") "k" []
    (by decide) (by decide) (by decide) hG (S.term_continuousIn L (by decide))
    (rubi05_03_06Rule028XPowerTimesQuadraticBinomialPowerTimesExpOfArctanRewriting_integrand_splits L)

theorem rubi05_03_06Rule028XPowerTimesQuadraticBinomialPowerTimesExpOfArctanRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_06Rule028XPowerTimesQuadraticBinomialPowerTimesExpOfArctanRewriting.heads rubi05_03_06Rule028XPowerTimesQuadraticBinomialPowerTimesExpOfArctanRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_06Rule028XPowerTimesQuadraticBinomialPowerTimesExpOfArctanRewriting.heads], fun E _ =>
    rubi05_03_06Rule028XPowerTimesQuadraticBinomialPowerTimesExpOfArctanRewriting_holds_of_laws (InterpretationLaws.realWithHeads E) (.ofMonomial (.realWithHeads E) (.realWithHeads E) (powDefined_of_ln_defined_realWithHeads E))
      (equalValuesAwayFromCut_monomial _ _ _ _ _)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi05_03_06Rule028XPowerTimesQuadraticBinomialPowerTimesExpOfArctanRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_06Rule028XPowerTimesQuadraticBinomialPowerTimesExpOfArctanRewriting.heads rubi05_03_06Rule028XPowerTimesQuadraticBinomialPowerTimesExpOfArctanRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_off_cut_of_powerOfProductSplits (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))
      (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))
      (.app2 .add (.int 1) (.app2 .mul (.pow (.var "a") (.int 2)) (.pow (.var "x") (.int 2))))
      (.app2 .add (.int 1) (.app2 .mul (.pow (.var "a") (.int 2)) (.pow (.var "x") (.int 2))))
      (.var "c")
      (.var "p")
    (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_06Rule028XPowerTimesQuadraticBinomialPowerTimesExpOfArctanRewriting.heads]) (fun E => rubi05_03_06Rule028XPowerTimesQuadraticBinomialPowerTimesExpOfArctanRewriting_integrand_splits (InterpretationLaws.complexWithHeads E))
    fun E => rubi05_03_06Rule028XPowerTimesQuadraticBinomialPowerTimesExpOfArctanRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (.complex E) (equalValuesAwayFromCut_complex E _ _)

end OSR.Rubi
