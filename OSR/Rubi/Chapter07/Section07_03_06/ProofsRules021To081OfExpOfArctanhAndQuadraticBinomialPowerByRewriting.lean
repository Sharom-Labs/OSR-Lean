module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_03_06.StatedRules021To081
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

theorem rubi07_03_06Rule021QuadraticBinomialPowerTimesExpOfArctanhRewriting_integrand_splits {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    PowerOfProductSplits I P rubi07_03_06Rule021QuadraticBinomialPowerTimesExpOfArctanhRewriting.conditions
      (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))
      (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2)))
        (.pow (.var "x") (.int 2))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2)))
        (.pow (.var "x") (.int 2))))
      (.var "c") := by
  intro env hcs c1 c0 y hu
  have h1 := (hcs.conditionHolds_of_mem 1 rfl).2.2
  read_values at c1 c0 hu h1 ⊢
  split_bases L

theorem rubi07_03_06Rule021QuadraticBinomialPowerTimesExpOfArctanhRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (S : PowerOfProductSplitLaws P) {G : Expr}
    (hG : EqualValuesAwayFromCut P S rubi07_03_06Rule021QuadraticBinomialPowerTimesExpOfArctanhRewriting.body G (.app2 .add (.int 1) (.app2 .mul
      (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2))) (.pow (.var "x") (.int 2))))) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_06Rule021QuadraticBinomialPowerTimesExpOfArctanhRewriting.conditions G rubi07_03_06Rule021QuadraticBinomialPowerTimesExpOfArctanhRewriting.result rubi07_03_06Rule021QuadraticBinomialPowerTimesExpOfArctanhRewriting.integrals :=
  S.rewriting_holds_of_split_powers L (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))
      (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2)))
        (.pow (.var "x") (.int 2))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2)))
        (.pow (.var "x") (.int 2))))
      (.var "c")
      (.var "p") "k" []
    (by decide) (by decide) (by decide) hG (S.term_continuousIn L (by decide))
    (rubi07_03_06Rule021QuadraticBinomialPowerTimesExpOfArctanhRewriting_integrand_splits L)

theorem rubi07_03_06Rule021QuadraticBinomialPowerTimesExpOfArctanhRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_06Rule021QuadraticBinomialPowerTimesExpOfArctanhRewriting.heads rubi07_03_06Rule021QuadraticBinomialPowerTimesExpOfArctanhRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_06Rule021QuadraticBinomialPowerTimesExpOfArctanhRewriting.heads], fun E _ =>
    rubi07_03_06Rule021QuadraticBinomialPowerTimesExpOfArctanhRewriting_holds_of_laws (InterpretationLaws.realWithHeads E) (.ofMonomial (.realWithHeads E) (.realWithHeads E) (powDefined_of_ln_defined_realWithHeads E))
      (equalValuesAwayFromCut_monomial _ _ _ _ _)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi07_03_06Rule021QuadraticBinomialPowerTimesExpOfArctanhRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_06Rule021QuadraticBinomialPowerTimesExpOfArctanhRewriting.heads rubi07_03_06Rule021QuadraticBinomialPowerTimesExpOfArctanhRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_off_cut_of_powerOfProductSplits (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))
      (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2)))
        (.pow (.var "x") (.int 2))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2)))
        (.pow (.var "x") (.int 2))))
      (.var "c")
      (.var "p")
    (by decide) (by simp [AllHeadsHaveMeaning, rubi07_03_06Rule021QuadraticBinomialPowerTimesExpOfArctanhRewriting.heads]) (fun E => rubi07_03_06Rule021QuadraticBinomialPowerTimesExpOfArctanhRewriting_integrand_splits (InterpretationLaws.complexWithHeads E))
    fun E => rubi07_03_06Rule021QuadraticBinomialPowerTimesExpOfArctanhRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (.complex E) (equalValuesAwayFromCut_complex E _ _)

theorem rubi07_03_06Rule032XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting_integrand_splits {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    PowerOfProductSplits I P rubi07_03_06Rule032XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting.conditions
      (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))
      (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2)))
        (.pow (.var "x") (.int 2))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2)))
        (.pow (.var "x") (.int 2))))
      (.var "c") := by
  intro env hcs c1 c0 y hu
  have h1 := (hcs.conditionHolds_of_mem 1 rfl).2.2
  read_values at c1 c0 hu h1 ⊢
  split_bases L

theorem rubi07_03_06Rule032XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (S : PowerOfProductSplitLaws P) {G : Expr}
    (hG : EqualValuesAwayFromCut P S rubi07_03_06Rule032XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting.body G (.app2 .add (.int 1) (.app2 .mul
      (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2))) (.pow (.var "x") (.int 2))))) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_06Rule032XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting.conditions G rubi07_03_06Rule032XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting.result rubi07_03_06Rule032XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting.integrals :=
  S.rewriting_holds_of_split_powers L (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))
      (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2)))
        (.pow (.var "x") (.int 2))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2)))
        (.pow (.var "x") (.int 2))))
      (.var "c")
      (.var "p") "k" []
    (by decide) (by decide) (by decide) hG (S.term_continuousIn L (by decide))
    (rubi07_03_06Rule032XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting_integrand_splits L)

theorem rubi07_03_06Rule032XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_06Rule032XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting.heads rubi07_03_06Rule032XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_06Rule032XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting.heads], fun E _ =>
    rubi07_03_06Rule032XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting_holds_of_laws (InterpretationLaws.realWithHeads E) (.ofMonomial (.realWithHeads E) (.realWithHeads E) (powDefined_of_ln_defined_realWithHeads E))
      (equalValuesAwayFromCut_monomial _ _ _ _ _)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi07_03_06Rule032XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_06Rule032XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting.heads rubi07_03_06Rule032XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_off_cut_of_powerOfProductSplits (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))
      (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2)))
        (.pow (.var "x") (.int 2))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2)))
        (.pow (.var "x") (.int 2))))
      (.var "c")
      (.var "p")
    (by decide) (by simp [AllHeadsHaveMeaning, rubi07_03_06Rule032XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting.heads]) (fun E => rubi07_03_06Rule032XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting_integrand_splits (InterpretationLaws.complexWithHeads E))
    fun E => rubi07_03_06Rule032XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (.complex E) (equalValuesAwayFromCut_complex E _ _)

theorem rubi07_03_06Rule035FunctionTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting_integrand_splits {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    PowerOfProductSplits I P rubi07_03_06Rule035FunctionTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting.conditions
      (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))
      (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2)))
        (.pow (.var "x") (.int 2))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2)))
        (.pow (.var "x") (.int 2))))
      (.var "c") := by
  intro env hcs c1 c0 y hu
  have h1 := (hcs.conditionHolds_of_mem 1 rfl).2.2
  read_values at c1 c0 hu h1 ⊢
  split_bases L

theorem rubi07_03_06Rule035FunctionTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (S : PowerOfProductSplitLaws P) {G : Expr}
    (hG : EqualValuesAwayFromCut P S rubi07_03_06Rule035FunctionTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting.body G (.app2 .add (.int 1) (.app2 .mul
      (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2))) (.pow (.var "x") (.int 2))))) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_06Rule035FunctionTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting.conditions G rubi07_03_06Rule035FunctionTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting.result rubi07_03_06Rule035FunctionTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting.integrals :=
  S.rewriting_holds_of_split_powers L (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))
      (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2)))
        (.pow (.var "x") (.int 2))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2)))
        (.pow (.var "x") (.int 2))))
      (.var "c")
      (.var "p") "k" []
    (by decide) (by decide) (by decide) hG (S.term_continuousIn L (by decide))
    (rubi07_03_06Rule035FunctionTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting_integrand_splits L)

theorem rubi07_03_06Rule035FunctionTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_06Rule035FunctionTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting.heads rubi07_03_06Rule035FunctionTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_06Rule035FunctionTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting.heads], fun E _ =>
    rubi07_03_06Rule035FunctionTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting_holds_of_laws (InterpretationLaws.realWithHeads E) (.ofMonomial (.realWithHeads E) (.realWithHeads E) (powDefined_of_ln_defined_realWithHeads E))
      (equalValuesAwayFromCut_monomial _ _ _ _ _)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi07_03_06Rule035FunctionTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_06Rule035FunctionTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting.heads rubi07_03_06Rule035FunctionTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_off_cut_of_powerOfProductSplits (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))
      (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2)))
        (.pow (.var "x") (.int 2))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2)))
        (.pow (.var "x") (.int 2))))
      (.var "c")
      (.var "p")
    (by decide) (by simp [AllHeadsHaveMeaning, rubi07_03_06Rule035FunctionTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting.heads]) (fun E => rubi07_03_06Rule035FunctionTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting_integrand_splits (InterpretationLaws.complexWithHeads E))
    fun E => rubi07_03_06Rule035FunctionTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (.complex E) (equalValuesAwayFromCut_complex E _ _)

theorem rubi07_03_06Rule081FunctionTimesBinomialPowerTimesExpOfArccothRewriting_integrand_splits {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    PowerOfProductSplits I P rubi07_03_06Rule081FunctionTimesBinomialPowerTimesExpOfArccothRewriting.conditions
      (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.pow (.var "x") (.int 2)) (.int (-1)))))
      (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.pow (.var "x") (.int 2)) (.int (-1)))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.int 1))
        (.pow (.app2 .mul (.pow (.var "a") (.int 2)) (.pow (.var "x") (.int 2))) (.int (-1)))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.int 1))
        (.pow (.app2 .mul (.pow (.var "a") (.int 2)) (.pow (.var "x") (.int 2))) (.int (-1)))))
      (.var "c") := by
  intro env hcs c1 c0 y hu
  have h1 := (hcs.conditionHolds_of_mem 1 rfl).2.2
  read_values at c1 c0 hu h1 ⊢
  split_bases L

theorem rubi07_03_06Rule081FunctionTimesBinomialPowerTimesExpOfArccothRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (S : PowerOfProductSplitLaws P) {G : Expr}
    (hG : EqualValuesAwayFromCut P S rubi07_03_06Rule081FunctionTimesBinomialPowerTimesExpOfArccothRewriting.body G (.app2 .add (.int 1) (.app2 .mul
      (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.pow (.var "a") (.int 2))
      (.pow (.var "x") (.int 2))) (.int (-1)))))) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_06Rule081FunctionTimesBinomialPowerTimesExpOfArccothRewriting.conditions G rubi07_03_06Rule081FunctionTimesBinomialPowerTimesExpOfArccothRewriting.result rubi07_03_06Rule081FunctionTimesBinomialPowerTimesExpOfArccothRewriting.integrals :=
  S.rewriting_holds_of_split_powers L (.app2 .add (.var "c") (.app2 .mul (.var "d")
      (.pow (.pow (.var "x") (.int 2)) (.int (-1)))))
      (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.pow (.var "x") (.int 2)) (.int (-1)))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.int 1))
        (.pow (.app2 .mul (.pow (.var "a") (.int 2)) (.pow (.var "x") (.int 2))) (.int (-1)))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.int 1))
        (.pow (.app2 .mul (.pow (.var "a") (.int 2)) (.pow (.var "x") (.int 2))) (.int (-1)))))
      (.var "c")
      (.var "p") "k" []
    (by decide) (by decide) (by decide) hG (S.term_continuousIn L (by decide))
    (rubi07_03_06Rule081FunctionTimesBinomialPowerTimesExpOfArccothRewriting_integrand_splits L)

theorem rubi07_03_06Rule081FunctionTimesBinomialPowerTimesExpOfArccothRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_06Rule081FunctionTimesBinomialPowerTimesExpOfArccothRewriting.heads rubi07_03_06Rule081FunctionTimesBinomialPowerTimesExpOfArccothRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_06Rule081FunctionTimesBinomialPowerTimesExpOfArccothRewriting.heads], fun E _ =>
    rubi07_03_06Rule081FunctionTimesBinomialPowerTimesExpOfArccothRewriting_holds_of_laws (InterpretationLaws.realWithHeads E) (.ofMonomial (.realWithHeads E) (.realWithHeads E) (powDefined_of_ln_defined_realWithHeads E))
      (equalValuesAwayFromCut_monomial _ _ _ _ _)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi07_03_06Rule081FunctionTimesBinomialPowerTimesExpOfArccothRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_06Rule081FunctionTimesBinomialPowerTimesExpOfArccothRewriting.heads rubi07_03_06Rule081FunctionTimesBinomialPowerTimesExpOfArccothRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_off_cut_of_powerOfProductSplits (.app2 .add (.var "c") (.app2 .mul (.var "d")
      (.pow (.pow (.var "x") (.int 2)) (.int (-1)))))
      (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.pow (.var "x") (.int 2)) (.int (-1)))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.int 1))
        (.pow (.app2 .mul (.pow (.var "a") (.int 2)) (.pow (.var "x") (.int 2))) (.int (-1)))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.int 1))
        (.pow (.app2 .mul (.pow (.var "a") (.int 2)) (.pow (.var "x") (.int 2))) (.int (-1)))))
      (.var "c")
      (.var "p")
    (by decide) (by simp [AllHeadsHaveMeaning, rubi07_03_06Rule081FunctionTimesBinomialPowerTimesExpOfArccothRewriting.heads]) (fun E => rubi07_03_06Rule081FunctionTimesBinomialPowerTimesExpOfArccothRewriting_integrand_splits (InterpretationLaws.complexWithHeads E))
    fun E => rubi07_03_06Rule081FunctionTimesBinomialPowerTimesExpOfArccothRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (.complex E) (equalValuesAwayFromCut_complex E _ _)

end OSR.Rubi
