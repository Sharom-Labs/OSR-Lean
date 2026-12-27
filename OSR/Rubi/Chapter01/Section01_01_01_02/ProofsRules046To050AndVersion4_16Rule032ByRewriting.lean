module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_01_02.StatedRules025To050AndUnreleasedRule040AndVersion4_16Rules016To032
public import OSR.Toolkit.LocallyConstantScale
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantOffCut

@[expose] public section

/-!
# Rubi section 1.1.1.2: a constant taken out of a power

Over ℂ off the branch cut of the new base.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi01_01_01_02Rule046XPowerTimesLinearPowerRewriting_integrand_splits {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    PowerOfProductSplits I P rubi01_01_01_02Rule046XPowerTimesLinearPowerRewriting.conditions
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

theorem rubi01_01_01_02Rule046XPowerTimesLinearPowerRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (S : PowerOfProductSplitLaws P) {G : Expr}
    (hG : EqualValuesAwayFromCut P S rubi01_01_01_02Rule046XPowerTimesLinearPowerRewriting.body G (.app2 .add (.int 1) (.app2 .mul
      (.app2 .mul (.var "d") (.var "x")) (.pow (.var "c") (.int (-1)))))) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_02Rule046XPowerTimesLinearPowerRewriting.conditions G rubi01_01_01_02Rule046XPowerTimesLinearPowerRewriting.result rubi01_01_01_02Rule046XPowerTimesLinearPowerRewriting.integrals :=
  S.rewriting_holds_of_split_powers L (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))
      (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "d") (.var "x"))
        (.pow (.var "c") (.int (-1)))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "d") (.var "x"))
        (.pow (.var "c") (.int (-1)))))
      (.var "c")
      (.var "n") "k" []
    (by decide) (by decide) (by decide) hG (S.term_continuousIn L (by decide))
    (rubi01_01_01_02Rule046XPowerTimesLinearPowerRewriting_integrand_splits L)

theorem rubi01_01_01_02Rule046XPowerTimesLinearPowerRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_02Rule046XPowerTimesLinearPowerRewriting.heads rubi01_01_01_02Rule046XPowerTimesLinearPowerRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_02Rule046XPowerTimesLinearPowerRewriting.heads], fun E _ =>
    rubi01_01_01_02Rule046XPowerTimesLinearPowerRewriting_holds_of_laws (InterpretationLaws.realWithHeads E) (.ofMonomial (.realWithHeads E) (.realWithHeads E) (powDefined_of_ln_defined_realWithHeads E))
      (equalValuesAwayFromCut_monomial _ _ _ _ _)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_01_01_02Rule046XPowerTimesLinearPowerRewriting_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_01_01_02Rule046XPowerTimesLinearPowerRewriting.heads rubi01_01_01_02Rule046XPowerTimesLinearPowerRewriting .complex :=
  holdsOffAllCutsWithHeads_off_cut_of_powerOfProductSplits (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))
      (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "d") (.var "x"))
        (.pow (.var "c") (.int (-1)))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "d") (.var "x"))
        (.pow (.var "c") (.int (-1)))))
      (.var "c")
      (.var "n")
    (by decide) (by simp [AllHeadsHaveMeaning, rubi01_01_01_02Rule046XPowerTimesLinearPowerRewriting.heads]) (fun E => rubi01_01_01_02Rule046XPowerTimesLinearPowerRewriting_integrand_splits (InterpretationLaws.complexWithHeads E))
    fun E => rubi01_01_01_02Rule046XPowerTimesLinearPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (.complex E) (equalValuesAwayFromCut_complex E _ _)

theorem rubi01_01_01_02Rule046XPowerTimesLinearPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_02Rule046XPowerTimesLinearPowerRewriting.heads rubi01_01_01_02Rule046XPowerTimesLinearPowerRewriting .complex := .of_off_all_cuts (by decide) rubi01_01_01_02Rule046XPowerTimesLinearPowerRewriting_holds_off_all_cuts

theorem rubi01_01_01_02Rule047XPowerTimesLinearPowerRewriting_integrand_splits {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    PowerOfProductSplits I P rubi01_01_01_02Rule047XPowerTimesLinearPowerRewriting.conditions
      (.app2 .mul (.var "b") (.var "x"))
      (.app2 .mul (.var "b") (.var "x"))
      (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "x"))
        (.pow (.var "c") (.int (-1))))
      (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "x"))
        (.pow (.var "c") (.int (-1))))
      (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c"))
        (.pow (.var "d") (.int (-1)))) := by
  intro env hcs c1 c0 y hu
  read_values at c1 c0 hu ⊢
  split_bases L

theorem rubi01_01_01_02Rule047XPowerTimesLinearPowerRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (S : PowerOfProductSplitLaws P) {G : Expr}
    (hG : EqualValuesAwayFromCut P S rubi01_01_01_02Rule047XPowerTimesLinearPowerRewriting.body G (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d"))
      (.var "x")) (.pow (.var "c") (.int (-1))))) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_02Rule047XPowerTimesLinearPowerRewriting.conditions G rubi01_01_01_02Rule047XPowerTimesLinearPowerRewriting.result rubi01_01_01_02Rule047XPowerTimesLinearPowerRewriting.integrals :=
  S.rewriting_holds_of_split_powers L (.app2 .mul (.var "b") (.var "x"))
      (.app2 .mul (.var "b") (.var "x"))
      (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "x"))
        (.pow (.var "c") (.int (-1))))
      (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "x"))
        (.pow (.var "c") (.int (-1))))
      (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c"))
        (.pow (.var "d") (.int (-1))))
      (.var "m") "k" []
    (by decide) (by decide) (by decide) hG (S.term_continuousIn L (by decide))
    (rubi01_01_01_02Rule047XPowerTimesLinearPowerRewriting_integrand_splits L)

theorem rubi01_01_01_02Rule047XPowerTimesLinearPowerRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_02Rule047XPowerTimesLinearPowerRewriting.heads rubi01_01_01_02Rule047XPowerTimesLinearPowerRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_02Rule047XPowerTimesLinearPowerRewriting.heads], fun E _ =>
    rubi01_01_01_02Rule047XPowerTimesLinearPowerRewriting_holds_of_laws (InterpretationLaws.realWithHeads E) (.ofMonomial (.realWithHeads E) (.realWithHeads E) (powDefined_of_ln_defined_realWithHeads E))
      (equalValuesAwayFromCut_monomial _ _ _ _ _)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_01_01_02Rule047XPowerTimesLinearPowerRewriting_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_01_01_02Rule047XPowerTimesLinearPowerRewriting.heads rubi01_01_01_02Rule047XPowerTimesLinearPowerRewriting .complex :=
  holdsOffAllCutsWithHeads_off_cut_of_powerOfProductSplits (.app2 .mul (.var "b") (.var "x"))
      (.app2 .mul (.var "b") (.var "x"))
      (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "x"))
        (.pow (.var "c") (.int (-1))))
      (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "x"))
        (.pow (.var "c") (.int (-1))))
      (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c"))
        (.pow (.var "d") (.int (-1))))
      (.var "m")
    (by decide) (by simp [AllHeadsHaveMeaning, rubi01_01_01_02Rule047XPowerTimesLinearPowerRewriting.heads]) (fun E => rubi01_01_01_02Rule047XPowerTimesLinearPowerRewriting_integrand_splits (InterpretationLaws.complexWithHeads E))
    fun E => rubi01_01_01_02Rule047XPowerTimesLinearPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (.complex E) (equalValuesAwayFromCut_complex E _ _)

theorem rubi01_01_01_02Rule047XPowerTimesLinearPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_02Rule047XPowerTimesLinearPowerRewriting.heads rubi01_01_01_02Rule047XPowerTimesLinearPowerRewriting .complex := .of_off_all_cuts (by decide) rubi01_01_01_02Rule047XPowerTimesLinearPowerRewriting_holds_off_all_cuts

theorem rubi01_01_01_02Rule050TwoLinearPowersRewriting_integrand_splits {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    PowerOfProductSplits I P rubi01_01_01_02Rule050TwoLinearPowersRewriting.conditions
      (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))
      (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))
      (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))
        (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1))))
      (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "c"))
        (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1))))
        (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "x"))
        (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))))
      (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.pow (.var "b") (.int (-1))))
        := by
  intro env hcs c1 c0 y hu
  read_values at c1 c0 hu ⊢
  split_bases L

theorem rubi01_01_01_02Rule050TwoLinearPowersRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (S : PowerOfProductSplitLaws P) {G : Expr}
    (hG : EqualValuesAwayFromCut P S rubi01_01_01_02Rule050TwoLinearPowersRewriting.body G (.app2 .mul (.app2 .mul (.var "b")
      (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))
      (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c"))
      (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1))))) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_02Rule050TwoLinearPowersRewriting.conditions G rubi01_01_01_02Rule050TwoLinearPowersRewriting.result rubi01_01_01_02Rule050TwoLinearPowersRewriting.integrals :=
  S.reductionHolds_integer_part_with_inverse_constant L (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))
      (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))
      (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))
        (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1))))
      (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "c"))
        (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1))))
        (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "x"))
        (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))))
      (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.pow (.var "b") (.int (-1))))
      (.app2 .mul (.var "b") (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))) (.var "n") "k" []
    (by decide) (by decide) (by decide) hG (S.term_continuousIn L (by decide))
    (rubi01_01_01_02Rule050TwoLinearPowersRewriting_integrand_splits L) (by decide) fun env hcs c1 c0 => by
      read_values at c1 c0 ⊢
      split_bases L

theorem rubi01_01_01_02Rule050TwoLinearPowersRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_02Rule050TwoLinearPowersRewriting.heads rubi01_01_01_02Rule050TwoLinearPowersRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_02Rule050TwoLinearPowersRewriting.heads], fun E _ =>
    rubi01_01_01_02Rule050TwoLinearPowersRewriting_holds_of_laws (InterpretationLaws.realWithHeads E) (.ofMonomial (.realWithHeads E) (.realWithHeads E) (powDefined_of_ln_defined_realWithHeads E))
      (equalValuesAwayFromCut_monomial _ _ _ _ _)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_01_01_02Rule050TwoLinearPowersRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_02Rule050TwoLinearPowersRewriting.heads rubi01_01_01_02Rule050TwoLinearPowersRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_off_cut_of_powerOfProductSplits (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))
      (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))
      (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))
        (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1))))
      (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "c"))
        (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1))))
        (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "x"))
        (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))))
      (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.pow (.var "b") (.int (-1))))
      (.var "n")
    (by decide) (by simp [AllHeadsHaveMeaning, rubi01_01_01_02Rule050TwoLinearPowersRewriting.heads]) (fun E => rubi01_01_01_02Rule050TwoLinearPowersRewriting_integrand_splits (InterpretationLaws.complexWithHeads E))
    fun E => rubi01_01_01_02Rule050TwoLinearPowersRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (.complex E) (equalValuesAwayFromCut_complex E _ _)

theorem rubi01_01_01_02Version4_16Rule032TwoLinearPowersRewriting_integrand_splits {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    PowerOfProductSplits I P rubi01_01_01_02Version4_16Rule032TwoLinearPowersRewriting.conditions
      (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))
      (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))
      (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))
        (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1))))
      (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "c"))
        (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1))))
        (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "x"))
        (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))))
      (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.pow (.var "b") (.int (-1))))
        := by
  intro env hcs c1 c0 y hu
  read_values at c1 c0 hu ⊢
  split_bases L

theorem rubi01_01_01_02Version4_16Rule032TwoLinearPowersRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (S : PowerOfProductSplitLaws P) {G : Expr}
    (hG : EqualValuesAwayFromCut P S rubi01_01_01_02Version4_16Rule032TwoLinearPowersRewriting.body G (.app2 .mul (.app2 .mul (.var "b")
      (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))
      (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c"))
      (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1))))) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_02Version4_16Rule032TwoLinearPowersRewriting.conditions G rubi01_01_01_02Version4_16Rule032TwoLinearPowersRewriting.result rubi01_01_01_02Version4_16Rule032TwoLinearPowersRewriting.integrals :=
  S.reductionHolds_integer_part_with_inverse_constant L (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))
      (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))
      (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))
        (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1))))
      (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "c"))
        (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1))))
        (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "x"))
        (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))))
      (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.pow (.var "b") (.int (-1))))
      (.app2 .mul (.var "b") (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))) (.var "n") "k" []
    (by decide) (by decide) (by decide) hG (S.term_continuousIn L (by decide))
    (rubi01_01_01_02Version4_16Rule032TwoLinearPowersRewriting_integrand_splits L) (by decide) fun env hcs c1 c0 => by
      read_values at c1 c0 ⊢
      split_bases L

theorem rubi01_01_01_02Version4_16Rule032TwoLinearPowersRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_02Version4_16Rule032TwoLinearPowersRewriting.heads rubi01_01_01_02Version4_16Rule032TwoLinearPowersRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_02Version4_16Rule032TwoLinearPowersRewriting.heads], fun E _ =>
    rubi01_01_01_02Version4_16Rule032TwoLinearPowersRewriting_holds_of_laws (InterpretationLaws.realWithHeads E) (.ofMonomial (.realWithHeads E) (.realWithHeads E)
      (powDefined_of_ln_defined_realWithHeads E))
      (equalValuesAwayFromCut_monomial _ _ _ _ _)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_01_01_02Version4_16Rule032TwoLinearPowersRewriting_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_01_01_02Version4_16Rule032TwoLinearPowersRewriting.heads rubi01_01_01_02Version4_16Rule032TwoLinearPowersRewriting .complex :=
  holdsOffAllCutsWithHeads_off_cut_of_powerOfProductSplits (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))
      (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))
      (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))
        (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1))))
      (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "c"))
        (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1))))
        (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "x"))
        (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))))
      (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.pow (.var "b") (.int (-1))))
      (.var "n")
    (by decide) (by simp [AllHeadsHaveMeaning, rubi01_01_01_02Version4_16Rule032TwoLinearPowersRewriting.heads]) (fun E => rubi01_01_01_02Version4_16Rule032TwoLinearPowersRewriting_integrand_splits
      (InterpretationLaws.complexWithHeads E))
    fun E => rubi01_01_01_02Version4_16Rule032TwoLinearPowersRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (.complex E) (equalValuesAwayFromCut_complex E _ _)

theorem rubi01_01_01_02Version4_16Rule032TwoLinearPowersRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_02Version4_16Rule032TwoLinearPowersRewriting.heads rubi01_01_01_02Version4_16Rule032TwoLinearPowersRewriting .complex := .of_off_all_cuts (by decide) rubi01_01_01_02Version4_16Rule032TwoLinearPowersRewriting_holds_off_all_cuts

end OSR.Rubi
