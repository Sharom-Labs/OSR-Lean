module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_02.StatedRules010To105AndVersion4_16Rules074To075
public import OSR.Toolkit.LocallyConstantScale
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantOffCut

@[expose] public section

/-!
# Rubi section 1.1.3.2: a constant taken out of a power

Over ℂ off the branch cut of the new base.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi01_01_03_02Rule089XPowerTimesBinomialPowerRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (S : PowerOfProductSplitLaws P) {G : Expr}
    (hG : EqualValuesAwayFromCut P S rubi01_01_03_02Rule089XPowerTimesBinomialPowerRewriting.body G (.var "x")) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_02Rule089XPowerTimesBinomialPowerRewriting.conditions G rubi01_01_03_02Rule089XPowerTimesBinomialPowerRewriting.result rubi01_01_03_02Rule089XPowerTimesBinomialPowerRewriting.integrals :=
  S.rewriting_holds_of_split_powers L (.app2 .mul (.var "c") (.var "x"))
      (.app2 .mul (.var "c") (.var "x"))
      (.var "x")
      (.var "x")
      (.var "c")
      (.var "m") "k" []
    (by decide) (by decide) (by decide) hG (S.term_continuousIn L (by decide))
    (powerOfProductSplits_mul_var (by decide))

theorem rubi01_01_03_02Rule089XPowerTimesBinomialPowerRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule089XPowerTimesBinomialPowerRewriting.heads rubi01_01_03_02Rule089XPowerTimesBinomialPowerRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule089XPowerTimesBinomialPowerRewriting.heads], fun E _ =>
    rubi01_01_03_02Rule089XPowerTimesBinomialPowerRewriting_holds_of_laws (InterpretationLaws.realWithHeads E) (.ofMonomial (.realWithHeads E) (.realWithHeads E) (powDefined_of_ln_defined_realWithHeads E))
      (equalValuesAwayFromCut_monomial _ _ _ _ _)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_01_03_02Rule089XPowerTimesBinomialPowerRewriting_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_01_03_02Rule089XPowerTimesBinomialPowerRewriting.heads rubi01_01_03_02Rule089XPowerTimesBinomialPowerRewriting .complex :=
  holdsOffAllCutsWithHeads_off_cut_of_powerOfProductSplits (.app2 .mul (.var "c") (.var "x"))
      (.app2 .mul (.var "c") (.var "x"))
      (.var "x")
      (.var "x")
      (.var "c")
      (.var "m")
    (by decide) (by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule089XPowerTimesBinomialPowerRewriting.heads]) (fun E => powerOfProductSplits_mul_var (by decide))
    fun E => rubi01_01_03_02Rule089XPowerTimesBinomialPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (.complex E) (equalValuesAwayFromCut_complex E _ _)

theorem rubi01_01_03_02Rule089XPowerTimesBinomialPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule089XPowerTimesBinomialPowerRewriting.heads rubi01_01_03_02Rule089XPowerTimesBinomialPowerRewriting .complex := .of_off_all_cuts (by decide) rubi01_01_03_02Rule089XPowerTimesBinomialPowerRewriting_holds_off_all_cuts

theorem rubi01_01_03_02Rule090XPowerTimesTwoBinomialPowersRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (S : PowerOfProductSplitLaws P) {G : Expr}
    (hG : EqualValuesAwayFromCut P S rubi01_01_03_02Rule090XPowerTimesTwoBinomialPowersRewriting.body G (.var "x")) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_02Rule090XPowerTimesTwoBinomialPowersRewriting.conditions G rubi01_01_03_02Rule090XPowerTimesTwoBinomialPowersRewriting.result rubi01_01_03_02Rule090XPowerTimesTwoBinomialPowersRewriting.integrals :=
  S.rewriting_holds_of_split_powers L (.app2 .mul (.var "c") (.var "x"))
      (.app2 .mul (.var "c") (.var "x"))
      (.var "x")
      (.var "x")
      (.var "c")
      (.var "m") "k" []
    (by decide) (by decide) (by decide) hG (S.term_continuousIn L (by decide))
    (powerOfProductSplits_mul_var (by decide))

theorem rubi01_01_03_02Rule090XPowerTimesTwoBinomialPowersRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule090XPowerTimesTwoBinomialPowersRewriting.heads rubi01_01_03_02Rule090XPowerTimesTwoBinomialPowersRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule090XPowerTimesTwoBinomialPowersRewriting.heads], fun E _ =>
    rubi01_01_03_02Rule090XPowerTimesTwoBinomialPowersRewriting_holds_of_laws (InterpretationLaws.realWithHeads E) (.ofMonomial (.realWithHeads E) (.realWithHeads E) (powDefined_of_ln_defined_realWithHeads E))
      (equalValuesAwayFromCut_monomial _ _ _ _ _)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_01_03_02Rule090XPowerTimesTwoBinomialPowersRewriting_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_01_03_02Rule090XPowerTimesTwoBinomialPowersRewriting.heads rubi01_01_03_02Rule090XPowerTimesTwoBinomialPowersRewriting .complex :=
  holdsOffAllCutsWithHeads_off_cut_of_powerOfProductSplits (.app2 .mul (.var "c") (.var "x"))
      (.app2 .mul (.var "c") (.var "x"))
      (.var "x")
      (.var "x")
      (.var "c")
      (.var "m")
    (by decide) (by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule090XPowerTimesTwoBinomialPowersRewriting.heads]) (fun E => powerOfProductSplits_mul_var (by decide))
    fun E => rubi01_01_03_02Rule090XPowerTimesTwoBinomialPowersRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (.complex E) (equalValuesAwayFromCut_complex E _ _)

theorem rubi01_01_03_02Rule090XPowerTimesTwoBinomialPowersRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule090XPowerTimesTwoBinomialPowersRewriting.heads rubi01_01_03_02Rule090XPowerTimesTwoBinomialPowersRewriting .complex := .of_off_all_cuts (by decide) rubi01_01_03_02Rule090XPowerTimesTwoBinomialPowersRewriting_holds_off_all_cuts

theorem rubi01_01_03_02Rule098XPowerTimesBinomialPowerRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (S : PowerOfProductSplitLaws P) {G : Expr}
    (hG : EqualValuesAwayFromCut P S rubi01_01_03_02Rule098XPowerTimesBinomialPowerRewriting.body G (.var "x")) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_02Rule098XPowerTimesBinomialPowerRewriting.conditions G rubi01_01_03_02Rule098XPowerTimesBinomialPowerRewriting.result rubi01_01_03_02Rule098XPowerTimesBinomialPowerRewriting.integrals :=
  S.rewriting_holds_of_split_powers L (.app2 .mul (.var "c") (.var "x"))
      (.app2 .mul (.var "c") (.var "x"))
      (.var "x")
      (.var "x")
      (.var "c")
      (.var "m") "k" []
    (by decide) (by decide) (by decide) hG (S.term_continuousIn L (by decide))
    (powerOfProductSplits_mul_var (by decide))

theorem rubi01_01_03_02Rule098XPowerTimesBinomialPowerRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule098XPowerTimesBinomialPowerRewriting.heads rubi01_01_03_02Rule098XPowerTimesBinomialPowerRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule098XPowerTimesBinomialPowerRewriting.heads], fun E _ =>
    rubi01_01_03_02Rule098XPowerTimesBinomialPowerRewriting_holds_of_laws (InterpretationLaws.realWithHeads E) (.ofMonomial (.realWithHeads E) (.realWithHeads E) (powDefined_of_ln_defined_realWithHeads E))
      (equalValuesAwayFromCut_monomial _ _ _ _ _)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_01_03_02Rule098XPowerTimesBinomialPowerRewriting_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_01_03_02Rule098XPowerTimesBinomialPowerRewriting.heads rubi01_01_03_02Rule098XPowerTimesBinomialPowerRewriting .complex :=
  holdsOffAllCutsWithHeads_off_cut_of_powerOfProductSplits (.app2 .mul (.var "c") (.var "x"))
      (.app2 .mul (.var "c") (.var "x"))
      (.var "x")
      (.var "x")
      (.var "c")
      (.var "m")
    (by decide) (by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule098XPowerTimesBinomialPowerRewriting.heads]) (fun E => powerOfProductSplits_mul_var (by decide))
    fun E => rubi01_01_03_02Rule098XPowerTimesBinomialPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (.complex E) (equalValuesAwayFromCut_complex E _ _)

theorem rubi01_01_03_02Rule098XPowerTimesBinomialPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule098XPowerTimesBinomialPowerRewriting.heads rubi01_01_03_02Rule098XPowerTimesBinomialPowerRewriting .complex := .of_off_all_cuts (by decide) rubi01_01_03_02Rule098XPowerTimesBinomialPowerRewriting_holds_off_all_cuts

theorem rubi01_01_03_02Rule099XPowerTimesTwoBinomialPowersRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (S : PowerOfProductSplitLaws P) {G : Expr}
    (hG : EqualValuesAwayFromCut P S rubi01_01_03_02Rule099XPowerTimesTwoBinomialPowersRewriting.body G (.var "x")) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_02Rule099XPowerTimesTwoBinomialPowersRewriting.conditions G rubi01_01_03_02Rule099XPowerTimesTwoBinomialPowersRewriting.result rubi01_01_03_02Rule099XPowerTimesTwoBinomialPowersRewriting.integrals :=
  S.rewriting_holds_of_split_powers L (.app2 .mul (.var "c") (.var "x"))
      (.app2 .mul (.var "c") (.var "x"))
      (.var "x")
      (.var "x")
      (.var "c")
      (.var "m") "k" []
    (by decide) (by decide) (by decide) hG (S.term_continuousIn L (by decide))
    (powerOfProductSplits_mul_var (by decide))

theorem rubi01_01_03_02Rule099XPowerTimesTwoBinomialPowersRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule099XPowerTimesTwoBinomialPowersRewriting.heads rubi01_01_03_02Rule099XPowerTimesTwoBinomialPowersRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule099XPowerTimesTwoBinomialPowersRewriting.heads], fun E _ =>
    rubi01_01_03_02Rule099XPowerTimesTwoBinomialPowersRewriting_holds_of_laws (InterpretationLaws.realWithHeads E) (.ofMonomial (.realWithHeads E) (.realWithHeads E) (powDefined_of_ln_defined_realWithHeads E))
      (equalValuesAwayFromCut_monomial _ _ _ _ _)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_01_03_02Rule099XPowerTimesTwoBinomialPowersRewriting_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_01_03_02Rule099XPowerTimesTwoBinomialPowersRewriting.heads rubi01_01_03_02Rule099XPowerTimesTwoBinomialPowersRewriting .complex :=
  holdsOffAllCutsWithHeads_off_cut_of_powerOfProductSplits (.app2 .mul (.var "c") (.var "x"))
      (.app2 .mul (.var "c") (.var "x"))
      (.var "x")
      (.var "x")
      (.var "c")
      (.var "m")
    (by decide) (by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule099XPowerTimesTwoBinomialPowersRewriting.heads]) (fun E => powerOfProductSplits_mul_var (by decide))
    fun E => rubi01_01_03_02Rule099XPowerTimesTwoBinomialPowersRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (.complex E) (equalValuesAwayFromCut_complex E _ _)

theorem rubi01_01_03_02Rule099XPowerTimesTwoBinomialPowersRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule099XPowerTimesTwoBinomialPowersRewriting.heads rubi01_01_03_02Rule099XPowerTimesTwoBinomialPowersRewriting .complex := .of_off_all_cuts (by decide) rubi01_01_03_02Rule099XPowerTimesTwoBinomialPowersRewriting_holds_off_all_cuts

theorem rubi01_01_03_02Rule102XPowerOverBinomialRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (S : PowerOfProductSplitLaws P) {G : Expr}
    (hG : EqualValuesAwayFromCut P S rubi01_01_03_02Rule102XPowerOverBinomialRewriting.body G (.var "x")) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_02Rule102XPowerOverBinomialRewriting.conditions G rubi01_01_03_02Rule102XPowerOverBinomialRewriting.result rubi01_01_03_02Rule102XPowerOverBinomialRewriting.integrals :=
  S.rewriting_holds_of_split_powers L (.app2 .mul (.var "c") (.var "x"))
      (.app2 .mul (.var "c") (.var "x"))
      (.var "x")
      (.var "x")
      (.var "c")
      (.var "m") "k" []
    (by decide) (by decide) (by decide) hG (S.term_continuousIn L (by decide))
    (powerOfProductSplits_mul_var (by decide))

theorem rubi01_01_03_02Rule102XPowerOverBinomialRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule102XPowerOverBinomialRewriting.heads rubi01_01_03_02Rule102XPowerOverBinomialRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule102XPowerOverBinomialRewriting.heads], fun E _ =>
    rubi01_01_03_02Rule102XPowerOverBinomialRewriting_holds_of_laws (InterpretationLaws.realWithHeads E) (.ofMonomial (.realWithHeads E) (.realWithHeads E)
      (powDefined_of_ln_defined_realWithHeads E))
      (equalValuesAwayFromCut_monomial _ _ _ _ _)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_01_03_02Rule102XPowerOverBinomialRewriting_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_01_03_02Rule102XPowerOverBinomialRewriting.heads rubi01_01_03_02Rule102XPowerOverBinomialRewriting .complex :=
  holdsOffAllCutsWithHeads_off_cut_of_powerOfProductSplits (.app2 .mul (.var "c") (.var "x"))
      (.app2 .mul (.var "c") (.var "x"))
      (.var "x")
      (.var "x")
      (.var "c")
      (.var "m")
    (by decide) (by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule102XPowerOverBinomialRewriting.heads]) (fun E => powerOfProductSplits_mul_var (by decide))
    fun E => rubi01_01_03_02Rule102XPowerOverBinomialRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (.complex E) (equalValuesAwayFromCut_complex E _ _)

theorem rubi01_01_03_02Rule102XPowerOverBinomialRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule102XPowerOverBinomialRewriting.heads rubi01_01_03_02Rule102XPowerOverBinomialRewriting .complex := .of_off_all_cuts (by decide) rubi01_01_03_02Rule102XPowerOverBinomialRewriting_holds_off_all_cuts

theorem rubi01_01_03_02Rule105XPowerTimesBinomialPowerRewriting_integrand_splits {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    PowerOfProductSplits I P rubi01_01_03_02Rule105XPowerTimesBinomialPowerRewriting.conditions
      (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))
      (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))
        (.pow (.var "a") (.int (-1)))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))
        (.pow (.var "a") (.int (-1)))))
      (.var "a") := by
  intro env hcs c1 c0 y hu
  read_values at c1 c0 hu ⊢
  split_bases L

theorem rubi01_01_03_02Rule105XPowerTimesBinomialPowerRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (S : PowerOfProductSplitLaws P) {G : Expr}
    (hG : EqualValuesAwayFromCut P S rubi01_01_03_02Rule105XPowerTimesBinomialPowerRewriting.body G (.app2 .add (.int 1)
      (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))
      (.pow (.var "a") (.int (-1)))))) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_02Rule105XPowerTimesBinomialPowerRewriting.conditions G rubi01_01_03_02Rule105XPowerTimesBinomialPowerRewriting.result rubi01_01_03_02Rule105XPowerTimesBinomialPowerRewriting.integrals :=
  S.rewriting_holds_of_split_powers L (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))
      (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))
        (.pow (.var "a") (.int (-1)))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))
        (.pow (.var "a") (.int (-1)))))
      (.var "a")
      (.var "p") "k" []
    (by decide) (by decide) (by decide) hG (S.term_continuousIn L (by decide))
    (rubi01_01_03_02Rule105XPowerTimesBinomialPowerRewriting_integrand_splits L)

theorem rubi01_01_03_02Rule105XPowerTimesBinomialPowerRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule105XPowerTimesBinomialPowerRewriting.heads rubi01_01_03_02Rule105XPowerTimesBinomialPowerRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule105XPowerTimesBinomialPowerRewriting.heads], fun E _ =>
    rubi01_01_03_02Rule105XPowerTimesBinomialPowerRewriting_holds_of_laws (InterpretationLaws.realWithHeads E) (.ofMonomial (.realWithHeads E) (.realWithHeads E)
      (powDefined_of_ln_defined_realWithHeads E))
      (equalValuesAwayFromCut_monomial _ _ _ _ _)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_01_03_02Rule105XPowerTimesBinomialPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule105XPowerTimesBinomialPowerRewriting.heads rubi01_01_03_02Rule105XPowerTimesBinomialPowerRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_off_cut_of_powerOfProductSplits (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))
      (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))
        (.pow (.var "a") (.int (-1)))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))
        (.pow (.var "a") (.int (-1)))))
      (.var "a")
      (.var "p")
    (by decide) (by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule105XPowerTimesBinomialPowerRewriting.heads]) (fun E => rubi01_01_03_02Rule105XPowerTimesBinomialPowerRewriting_integrand_splits (InterpretationLaws.complexWithHeads E))
    fun E => rubi01_01_03_02Rule105XPowerTimesBinomialPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (.complex E) (equalValuesAwayFromCut_complex E _ _)

theorem rubi01_01_03_02Version4_16Rule074XPowerTimesBinomialPowerRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (S : PowerOfProductSplitLaws P) {G : Expr}
    (hG : EqualValuesAwayFromCut P S rubi01_01_03_02Version4_16Rule074XPowerTimesBinomialPowerRewriting.body G (.var "x")) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_02Version4_16Rule074XPowerTimesBinomialPowerRewriting.conditions G rubi01_01_03_02Version4_16Rule074XPowerTimesBinomialPowerRewriting.result rubi01_01_03_02Version4_16Rule074XPowerTimesBinomialPowerRewriting.integrals :=
  S.rewriting_holds_of_split_powers L (.app2 .mul (.var "c") (.var "x"))
      (.app2 .mul (.var "c") (.var "x"))
      (.var "x")
      (.var "x")
      (.var "c")
      (.var "m") "k" []
    (by decide) (by decide) (by decide) hG (S.term_continuousIn L (by decide))
    (powerOfProductSplits_mul_var (by decide))

theorem rubi01_01_03_02Version4_16Rule074XPowerTimesBinomialPowerRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_02Version4_16Rule074XPowerTimesBinomialPowerRewriting.heads rubi01_01_03_02Version4_16Rule074XPowerTimesBinomialPowerRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02Version4_16Rule074XPowerTimesBinomialPowerRewriting.heads], fun E _ =>
    rubi01_01_03_02Version4_16Rule074XPowerTimesBinomialPowerRewriting_holds_of_laws (InterpretationLaws.realWithHeads E) (.ofMonomial (.realWithHeads E) (.realWithHeads E)
      (powDefined_of_ln_defined_realWithHeads E))
      (equalValuesAwayFromCut_monomial _ _ _ _ _)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_01_03_02Version4_16Rule074XPowerTimesBinomialPowerRewriting_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_01_03_02Version4_16Rule074XPowerTimesBinomialPowerRewriting.heads rubi01_01_03_02Version4_16Rule074XPowerTimesBinomialPowerRewriting .complex :=
  holdsOffAllCutsWithHeads_off_cut_of_powerOfProductSplits (.app2 .mul (.var "c") (.var "x"))
      (.app2 .mul (.var "c") (.var "x"))
      (.var "x")
      (.var "x")
      (.var "c")
      (.var "m")
    (by decide) (by simp [AllHeadsHaveMeaning, rubi01_01_03_02Version4_16Rule074XPowerTimesBinomialPowerRewriting.heads]) (fun E => powerOfProductSplits_mul_var (by decide))
    fun E => rubi01_01_03_02Version4_16Rule074XPowerTimesBinomialPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (.complex E) (equalValuesAwayFromCut_complex E _ _)

theorem rubi01_01_03_02Version4_16Rule074XPowerTimesBinomialPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_02Version4_16Rule074XPowerTimesBinomialPowerRewriting.heads rubi01_01_03_02Version4_16Rule074XPowerTimesBinomialPowerRewriting .complex := .of_off_all_cuts (by decide) rubi01_01_03_02Version4_16Rule074XPowerTimesBinomialPowerRewriting_holds_off_all_cuts

theorem rubi01_01_03_02Version4_16Rule075XPowerTimesTwoBinomialPowersRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (S : PowerOfProductSplitLaws P) {G : Expr}
    (hG : EqualValuesAwayFromCut P S rubi01_01_03_02Version4_16Rule075XPowerTimesTwoBinomialPowersRewriting.body G (.var "x")) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_02Version4_16Rule075XPowerTimesTwoBinomialPowersRewriting.conditions G rubi01_01_03_02Version4_16Rule075XPowerTimesTwoBinomialPowersRewriting.result rubi01_01_03_02Version4_16Rule075XPowerTimesTwoBinomialPowersRewriting.integrals :=
  S.rewriting_holds_of_split_powers L (.app2 .mul (.var "c") (.var "x"))
      (.app2 .mul (.var "c") (.var "x"))
      (.var "x")
      (.var "x")
      (.var "c")
      (.var "m") "k" []
    (by decide) (by decide) (by decide) hG (S.term_continuousIn L (by decide))
    (powerOfProductSplits_mul_var (by decide))

theorem rubi01_01_03_02Version4_16Rule075XPowerTimesTwoBinomialPowersRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_02Version4_16Rule075XPowerTimesTwoBinomialPowersRewriting.heads rubi01_01_03_02Version4_16Rule075XPowerTimesTwoBinomialPowersRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02Version4_16Rule075XPowerTimesTwoBinomialPowersRewriting.heads], fun E _ =>
    rubi01_01_03_02Version4_16Rule075XPowerTimesTwoBinomialPowersRewriting_holds_of_laws (InterpretationLaws.realWithHeads E) (.ofMonomial (.realWithHeads E) (.realWithHeads E)
      (powDefined_of_ln_defined_realWithHeads E))
      (equalValuesAwayFromCut_monomial _ _ _ _ _)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_01_03_02Version4_16Rule075XPowerTimesTwoBinomialPowersRewriting_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_01_03_02Version4_16Rule075XPowerTimesTwoBinomialPowersRewriting.heads rubi01_01_03_02Version4_16Rule075XPowerTimesTwoBinomialPowersRewriting .complex :=
  holdsOffAllCutsWithHeads_off_cut_of_powerOfProductSplits (.app2 .mul (.var "c") (.var "x"))
      (.app2 .mul (.var "c") (.var "x"))
      (.var "x")
      (.var "x")
      (.var "c")
      (.var "m")
    (by decide) (by simp [AllHeadsHaveMeaning, rubi01_01_03_02Version4_16Rule075XPowerTimesTwoBinomialPowersRewriting.heads]) (fun E => powerOfProductSplits_mul_var (by decide))
    fun E => rubi01_01_03_02Version4_16Rule075XPowerTimesTwoBinomialPowersRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (.complex E) (equalValuesAwayFromCut_complex E _ _)

theorem rubi01_01_03_02Version4_16Rule075XPowerTimesTwoBinomialPowersRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_02Version4_16Rule075XPowerTimesTwoBinomialPowersRewriting.heads rubi01_01_03_02Version4_16Rule075XPowerTimesTwoBinomialPowersRewriting .complex := .of_off_all_cuts (by decide) rubi01_01_03_02Version4_16Rule075XPowerTimesTwoBinomialPowersRewriting_holds_off_all_cuts

end OSR.Rubi
