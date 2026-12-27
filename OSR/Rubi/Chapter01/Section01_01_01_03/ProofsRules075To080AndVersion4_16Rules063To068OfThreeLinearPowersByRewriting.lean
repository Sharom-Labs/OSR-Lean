module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_01_03.StatedRules007To080AndUnreleasedRules071To073AndVersion4_16Rules007To068
public import OSR.Toolkit.LocallyConstantScale
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantOffCut

@[expose] public section

/-!
# Rubi section 1.1.1.3: a constant taken out of a power

Over ℂ off the branch cut of the new base.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi01_01_01_03Rule075XPowerTimesTwoLinearPowersRewriting_integrand_splits {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    PowerOfProductSplits I P rubi01_01_01_03Rule075XPowerTimesTwoLinearPowersRewriting.conditions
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

theorem rubi01_01_01_03Rule075XPowerTimesTwoLinearPowersRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (S : PowerOfProductSplitLaws P) {G : Expr}
    (hG : EqualValuesAwayFromCut P S rubi01_01_01_03Rule075XPowerTimesTwoLinearPowersRewriting.body G (.app2 .add (.int 1) (.app2 .mul
      (.app2 .mul (.var "d") (.var "x")) (.pow (.var "c") (.int (-1)))))) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_03Rule075XPowerTimesTwoLinearPowersRewriting.conditions G rubi01_01_01_03Rule075XPowerTimesTwoLinearPowersRewriting.result rubi01_01_01_03Rule075XPowerTimesTwoLinearPowersRewriting.integrals :=
  S.rewriting_holds_of_split_powers L (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))
      (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "d") (.var "x"))
        (.pow (.var "c") (.int (-1)))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "d") (.var "x"))
        (.pow (.var "c") (.int (-1)))))
      (.var "c")
      (.var "n") "k" []
    (by decide) (by decide) (by decide) hG (S.term_continuousIn L (by decide))
    (rubi01_01_01_03Rule075XPowerTimesTwoLinearPowersRewriting_integrand_splits L)

theorem rubi01_01_01_03Rule075XPowerTimesTwoLinearPowersRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_03Rule075XPowerTimesTwoLinearPowersRewriting.heads rubi01_01_01_03Rule075XPowerTimesTwoLinearPowersRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_03Rule075XPowerTimesTwoLinearPowersRewriting.heads], fun E _ =>
    rubi01_01_01_03Rule075XPowerTimesTwoLinearPowersRewriting_holds_of_laws (InterpretationLaws.realWithHeads E) (.ofMonomial (.realWithHeads E) (.realWithHeads E) (powDefined_of_ln_defined_realWithHeads E))
      (equalValuesAwayFromCut_monomial _ _ _ _ _)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_01_01_03Rule075XPowerTimesTwoLinearPowersRewriting_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_01_01_03Rule075XPowerTimesTwoLinearPowersRewriting.heads rubi01_01_01_03Rule075XPowerTimesTwoLinearPowersRewriting .complex :=
  holdsOffAllCutsWithHeads_off_cut_of_powerOfProductSplits (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))
      (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "d") (.var "x"))
        (.pow (.var "c") (.int (-1)))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "d") (.var "x"))
        (.pow (.var "c") (.int (-1)))))
      (.var "c")
      (.var "n")
    (by decide) (by simp [AllHeadsHaveMeaning, rubi01_01_01_03Rule075XPowerTimesTwoLinearPowersRewriting.heads]) (fun E => rubi01_01_01_03Rule075XPowerTimesTwoLinearPowersRewriting_integrand_splits (InterpretationLaws.complexWithHeads E))
    fun E => rubi01_01_01_03Rule075XPowerTimesTwoLinearPowersRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (.complex E) (equalValuesAwayFromCut_complex E _ _)

theorem rubi01_01_01_03Rule075XPowerTimesTwoLinearPowersRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_03Rule075XPowerTimesTwoLinearPowersRewriting.heads rubi01_01_01_03Rule075XPowerTimesTwoLinearPowersRewriting .complex := .of_off_all_cuts (by decide) rubi01_01_01_03Rule075XPowerTimesTwoLinearPowersRewriting_holds_off_all_cuts

theorem rubi01_01_01_03Rule077ThreeLinearPowersRewriting_integrand_splits {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    PowerOfProductSplits I P rubi01_01_01_03Rule077ThreeLinearPowersRewriting.conditions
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

theorem rubi01_01_01_03Rule077ThreeLinearPowersRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (S : PowerOfProductSplitLaws P) {G : Expr}
    (hG : EqualValuesAwayFromCut P S rubi01_01_01_03Rule077ThreeLinearPowersRewriting.body G (.app2 .mul (.app2 .mul (.var "b")
      (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))
      (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c"))
      (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1))))) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_03Rule077ThreeLinearPowersRewriting.conditions G rubi01_01_01_03Rule077ThreeLinearPowersRewriting.result rubi01_01_01_03Rule077ThreeLinearPowersRewriting.integrals :=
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
    (rubi01_01_01_03Rule077ThreeLinearPowersRewriting_integrand_splits L) (by decide) fun env hcs c1 c0 => by
      read_values at c1 c0 ⊢
      split_bases L

theorem rubi01_01_01_03Rule077ThreeLinearPowersRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_03Rule077ThreeLinearPowersRewriting.heads rubi01_01_01_03Rule077ThreeLinearPowersRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_03Rule077ThreeLinearPowersRewriting.heads], fun E _ =>
    rubi01_01_01_03Rule077ThreeLinearPowersRewriting_holds_of_laws (InterpretationLaws.realWithHeads E) (.ofMonomial (.realWithHeads E) (.realWithHeads E) (powDefined_of_ln_defined_realWithHeads E))
      (equalValuesAwayFromCut_monomial _ _ _ _ _)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_01_01_03Rule077ThreeLinearPowersRewriting_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_01_01_03Rule077ThreeLinearPowersRewriting.heads rubi01_01_01_03Rule077ThreeLinearPowersRewriting .complex :=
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
    (by decide) (by simp [AllHeadsHaveMeaning, rubi01_01_01_03Rule077ThreeLinearPowersRewriting.heads]) (fun E => rubi01_01_01_03Rule077ThreeLinearPowersRewriting_integrand_splits (InterpretationLaws.complexWithHeads E))
    fun E => rubi01_01_01_03Rule077ThreeLinearPowersRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (.complex E) (equalValuesAwayFromCut_complex E _ _)

theorem rubi01_01_01_03Rule077ThreeLinearPowersRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_03Rule077ThreeLinearPowersRewriting.heads rubi01_01_01_03Rule077ThreeLinearPowersRewriting .complex := .of_off_all_cuts (by decide) rubi01_01_01_03Rule077ThreeLinearPowersRewriting_holds_off_all_cuts

theorem rubi01_01_01_03Rule079ThreeLinearPowersRewriting_integrand_splits {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    PowerOfProductSplits I P rubi01_01_01_03Rule079ThreeLinearPowersRewriting.conditions
      (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))
      (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))
      (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))
        (.pow (.app2 .add (.app2 .mul (.var "b") (.var "e"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int (-1))))
      (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "e"))
        (.pow (.app2 .add (.app2 .mul (.var "b") (.var "e"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int (-1))))
        (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.var "x"))
        (.pow (.app2 .add (.app2 .mul (.var "b") (.var "e"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int (-1)))))
      (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "e"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.pow (.var "b") (.int (-1))))
        := by
  intro env hcs c1 c0 y hu
  read_values at c1 c0 hu ⊢
  split_bases L

theorem rubi01_01_01_03Rule079ThreeLinearPowersRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (S : PowerOfProductSplitLaws P) {G : Expr}
    (hG : EqualValuesAwayFromCut P S rubi01_01_01_03Rule079ThreeLinearPowersRewriting.body G (.app2 .mul (.app2 .mul (.var "b")
      (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))
      (.pow (.app2 .add (.app2 .mul (.var "b") (.var "e"))
      (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int (-1))))) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_03Rule079ThreeLinearPowersRewriting.conditions G rubi01_01_01_03Rule079ThreeLinearPowersRewriting.result rubi01_01_01_03Rule079ThreeLinearPowersRewriting.integrals :=
  S.reductionHolds_integer_part_with_inverse_constant L (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))
      (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))
      (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))
        (.pow (.app2 .add (.app2 .mul (.var "b") (.var "e"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int (-1))))
      (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "e"))
        (.pow (.app2 .add (.app2 .mul (.var "b") (.var "e"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int (-1))))
        (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.var "x"))
        (.pow (.app2 .add (.app2 .mul (.var "b") (.var "e"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int (-1)))))
      (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "e"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.pow (.var "b") (.int (-1))))
      (.app2 .mul (.var "b") (.pow (.app2 .add (.app2 .mul (.var "b") (.var "e"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int (-1)))) (.var "p") "k" []
    (by decide) (by decide) (by decide) hG (S.term_continuousIn L (by decide))
    (rubi01_01_01_03Rule079ThreeLinearPowersRewriting_integrand_splits L) (by decide) fun env hcs c1 c0 => by
      read_values at c1 c0 ⊢
      split_bases L

theorem rubi01_01_01_03Rule079ThreeLinearPowersRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_03Rule079ThreeLinearPowersRewriting.heads rubi01_01_01_03Rule079ThreeLinearPowersRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_03Rule079ThreeLinearPowersRewriting.heads], fun E _ =>
    rubi01_01_01_03Rule079ThreeLinearPowersRewriting_holds_of_laws (InterpretationLaws.realWithHeads E) (.ofMonomial (.realWithHeads E) (.realWithHeads E) (powDefined_of_ln_defined_realWithHeads E))
      (equalValuesAwayFromCut_monomial _ _ _ _ _)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_01_01_03Rule079ThreeLinearPowersRewriting_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_01_01_03Rule079ThreeLinearPowersRewriting.heads rubi01_01_01_03Rule079ThreeLinearPowersRewriting .complex :=
  holdsOffAllCutsWithHeads_off_cut_of_powerOfProductSplits (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))
      (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))
      (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))
        (.pow (.app2 .add (.app2 .mul (.var "b") (.var "e"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int (-1))))
      (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "e"))
        (.pow (.app2 .add (.app2 .mul (.var "b") (.var "e"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int (-1))))
        (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.var "x"))
        (.pow (.app2 .add (.app2 .mul (.var "b") (.var "e"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int (-1)))))
      (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "e"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.pow (.var "b") (.int (-1))))
      (.var "p")
    (by decide) (by simp [AllHeadsHaveMeaning, rubi01_01_01_03Rule079ThreeLinearPowersRewriting.heads]) (fun E => rubi01_01_01_03Rule079ThreeLinearPowersRewriting_integrand_splits (InterpretationLaws.complexWithHeads E))
    fun E => rubi01_01_01_03Rule079ThreeLinearPowersRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (.complex E) (equalValuesAwayFromCut_complex E _ _)

theorem rubi01_01_01_03Rule079ThreeLinearPowersRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_03Rule079ThreeLinearPowersRewriting.heads rubi01_01_01_03Rule079ThreeLinearPowersRewriting .complex := .of_off_all_cuts (by decide) rubi01_01_01_03Rule079ThreeLinearPowersRewriting_holds_off_all_cuts

theorem rubi01_01_01_03Rule080ThreeLinearPowersRewriting_integrand_splits {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    PowerOfProductSplits I P rubi01_01_01_03Rule080ThreeLinearPowersRewriting.conditions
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

theorem rubi01_01_01_03Rule080ThreeLinearPowersRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (S : PowerOfProductSplitLaws P) {G : Expr}
    (hG : EqualValuesAwayFromCut P S rubi01_01_01_03Rule080ThreeLinearPowersRewriting.body G (.app2 .mul (.app2 .mul (.var "b")
      (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))
      (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c"))
      (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1))))) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_03Rule080ThreeLinearPowersRewriting.conditions G rubi01_01_01_03Rule080ThreeLinearPowersRewriting.result rubi01_01_01_03Rule080ThreeLinearPowersRewriting.integrals :=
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
    (rubi01_01_01_03Rule080ThreeLinearPowersRewriting_integrand_splits L) (by decide) fun env hcs c1 c0 => by
      read_values at c1 c0 ⊢
      split_bases L

theorem rubi01_01_01_03Rule080ThreeLinearPowersRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_03Rule080ThreeLinearPowersRewriting.heads rubi01_01_01_03Rule080ThreeLinearPowersRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_03Rule080ThreeLinearPowersRewriting.heads], fun E _ =>
    rubi01_01_01_03Rule080ThreeLinearPowersRewriting_holds_of_laws (InterpretationLaws.realWithHeads E) (.ofMonomial (.realWithHeads E) (.realWithHeads E) (powDefined_of_ln_defined_realWithHeads E))
      (equalValuesAwayFromCut_monomial _ _ _ _ _)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_01_01_03Rule080ThreeLinearPowersRewriting_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_01_01_03Rule080ThreeLinearPowersRewriting.heads rubi01_01_01_03Rule080ThreeLinearPowersRewriting .complex :=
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
    (by decide) (by simp [AllHeadsHaveMeaning, rubi01_01_01_03Rule080ThreeLinearPowersRewriting.heads]) (fun E => rubi01_01_01_03Rule080ThreeLinearPowersRewriting_integrand_splits (InterpretationLaws.complexWithHeads E))
    fun E => rubi01_01_01_03Rule080ThreeLinearPowersRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (.complex E) (equalValuesAwayFromCut_complex E _ _)

theorem rubi01_01_01_03Rule080ThreeLinearPowersRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_03Rule080ThreeLinearPowersRewriting.heads rubi01_01_01_03Rule080ThreeLinearPowersRewriting .complex := .of_off_all_cuts (by decide) rubi01_01_01_03Rule080ThreeLinearPowersRewriting_holds_off_all_cuts

theorem rubi01_01_01_03Version4_16Rule063XPowerTimesTwoLinearPowersRewriting_integrand_splits {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    PowerOfProductSplits I P rubi01_01_01_03Version4_16Rule063XPowerTimesTwoLinearPowersRewriting.conditions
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

theorem rubi01_01_01_03Version4_16Rule063XPowerTimesTwoLinearPowersRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (S : PowerOfProductSplitLaws P) {G : Expr}
    (hG : EqualValuesAwayFromCut P S rubi01_01_01_03Version4_16Rule063XPowerTimesTwoLinearPowersRewriting.body G (.app2 .add (.int 1)
      (.app2 .mul (.app2 .mul (.var "d") (.var "x")) (.pow (.var "c") (.int (-1)))))) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_03Version4_16Rule063XPowerTimesTwoLinearPowersRewriting.conditions G rubi01_01_01_03Version4_16Rule063XPowerTimesTwoLinearPowersRewriting.result rubi01_01_01_03Version4_16Rule063XPowerTimesTwoLinearPowersRewriting.integrals :=
  S.rewriting_holds_of_split_powers L (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))
      (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "d") (.var "x"))
        (.pow (.var "c") (.int (-1)))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "d") (.var "x"))
        (.pow (.var "c") (.int (-1)))))
      (.var "c")
      (.var "n") "k" []
    (by decide) (by decide) (by decide) hG (S.term_continuousIn L (by decide))
    (rubi01_01_01_03Version4_16Rule063XPowerTimesTwoLinearPowersRewriting_integrand_splits L)

theorem rubi01_01_01_03Version4_16Rule063XPowerTimesTwoLinearPowersRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_03Version4_16Rule063XPowerTimesTwoLinearPowersRewriting.heads rubi01_01_01_03Version4_16Rule063XPowerTimesTwoLinearPowersRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_03Version4_16Rule063XPowerTimesTwoLinearPowersRewriting.heads], fun E _ =>
    rubi01_01_01_03Version4_16Rule063XPowerTimesTwoLinearPowersRewriting_holds_of_laws (InterpretationLaws.realWithHeads E) (.ofMonomial (.realWithHeads E) (.realWithHeads E)
      (powDefined_of_ln_defined_realWithHeads E))
      (equalValuesAwayFromCut_monomial _ _ _ _ _)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_01_01_03Version4_16Rule063XPowerTimesTwoLinearPowersRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_03Version4_16Rule063XPowerTimesTwoLinearPowersRewriting.heads rubi01_01_01_03Version4_16Rule063XPowerTimesTwoLinearPowersRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_off_cut_of_powerOfProductSplits (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))
      (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "d") (.var "x"))
        (.pow (.var "c") (.int (-1)))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "d") (.var "x"))
        (.pow (.var "c") (.int (-1)))))
      (.var "c")
      (.var "n")
    (by decide) (by simp [AllHeadsHaveMeaning, rubi01_01_01_03Version4_16Rule063XPowerTimesTwoLinearPowersRewriting.heads]) (fun E => rubi01_01_01_03Version4_16Rule063XPowerTimesTwoLinearPowersRewriting_integrand_splits
      (InterpretationLaws.complexWithHeads E))
    fun E => rubi01_01_01_03Version4_16Rule063XPowerTimesTwoLinearPowersRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (.complex E) (equalValuesAwayFromCut_complex E _ _)

theorem rubi01_01_01_03Version4_16Rule065ThreeLinearPowersRewriting_integrand_splits {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    PowerOfProductSplits I P rubi01_01_01_03Version4_16Rule065ThreeLinearPowersRewriting.conditions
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

theorem rubi01_01_01_03Version4_16Rule065ThreeLinearPowersRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (S : PowerOfProductSplitLaws P) {G : Expr}
    (hG : EqualValuesAwayFromCut P S rubi01_01_01_03Version4_16Rule065ThreeLinearPowersRewriting.body G (.app2 .mul (.app2 .mul (.var "b")
      (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))
      (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c"))
      (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1))))) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_03Version4_16Rule065ThreeLinearPowersRewriting.conditions G rubi01_01_01_03Version4_16Rule065ThreeLinearPowersRewriting.result rubi01_01_01_03Version4_16Rule065ThreeLinearPowersRewriting.integrals :=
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
    (rubi01_01_01_03Version4_16Rule065ThreeLinearPowersRewriting_integrand_splits L) (by decide) fun env hcs c1 c0 => by
      read_values at c1 c0 ⊢
      split_bases L

theorem rubi01_01_01_03Version4_16Rule065ThreeLinearPowersRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_03Version4_16Rule065ThreeLinearPowersRewriting.heads rubi01_01_01_03Version4_16Rule065ThreeLinearPowersRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_03Version4_16Rule065ThreeLinearPowersRewriting.heads], fun E _ =>
    rubi01_01_01_03Version4_16Rule065ThreeLinearPowersRewriting_holds_of_laws (InterpretationLaws.realWithHeads E) (.ofMonomial (.realWithHeads E) (.realWithHeads E)
      (powDefined_of_ln_defined_realWithHeads E))
      (equalValuesAwayFromCut_monomial _ _ _ _ _)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_01_01_03Version4_16Rule065ThreeLinearPowersRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_03Version4_16Rule065ThreeLinearPowersRewriting.heads rubi01_01_01_03Version4_16Rule065ThreeLinearPowersRewriting .complex := .of_off_all_cuts (by decide) <|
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
    (by decide) (by simp [AllHeadsHaveMeaning, rubi01_01_01_03Version4_16Rule065ThreeLinearPowersRewriting.heads]) (fun E => rubi01_01_01_03Version4_16Rule065ThreeLinearPowersRewriting_integrand_splits
      (InterpretationLaws.complexWithHeads E))
    fun E => rubi01_01_01_03Version4_16Rule065ThreeLinearPowersRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (.complex E) (equalValuesAwayFromCut_complex E _ _)

theorem rubi01_01_01_03Version4_16Rule067ThreeLinearPowersRewriting_integrand_splits {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    PowerOfProductSplits I P rubi01_01_01_03Version4_16Rule067ThreeLinearPowersRewriting.conditions
      (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))
      (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))
      (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))
        (.pow (.app2 .add (.app2 .mul (.var "b") (.var "e"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int (-1))))
      (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "e"))
        (.pow (.app2 .add (.app2 .mul (.var "b") (.var "e"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int (-1))))
        (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.var "x"))
        (.pow (.app2 .add (.app2 .mul (.var "b") (.var "e"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int (-1)))))
      (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "e"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.pow (.var "b") (.int (-1))))
        := by
  intro env hcs c1 c0 y hu
  read_values at c1 c0 hu ⊢
  split_bases L

theorem rubi01_01_01_03Version4_16Rule067ThreeLinearPowersRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (S : PowerOfProductSplitLaws P) {G : Expr}
    (hG : EqualValuesAwayFromCut P S rubi01_01_01_03Version4_16Rule067ThreeLinearPowersRewriting.body G (.app2 .mul (.app2 .mul (.var "b")
      (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))
      (.pow (.app2 .add (.app2 .mul (.var "b") (.var "e"))
      (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int (-1))))) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_03Version4_16Rule067ThreeLinearPowersRewriting.conditions G rubi01_01_01_03Version4_16Rule067ThreeLinearPowersRewriting.result rubi01_01_01_03Version4_16Rule067ThreeLinearPowersRewriting.integrals :=
  S.reductionHolds_integer_part_with_inverse_constant L (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))
      (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))
      (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))
        (.pow (.app2 .add (.app2 .mul (.var "b") (.var "e"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int (-1))))
      (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "e"))
        (.pow (.app2 .add (.app2 .mul (.var "b") (.var "e"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int (-1))))
        (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.var "x"))
        (.pow (.app2 .add (.app2 .mul (.var "b") (.var "e"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int (-1)))))
      (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "e"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.pow (.var "b") (.int (-1))))
      (.app2 .mul (.var "b") (.pow (.app2 .add (.app2 .mul (.var "b") (.var "e"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int (-1)))) (.var "p") "k" []
    (by decide) (by decide) (by decide) hG (S.term_continuousIn L (by decide))
    (rubi01_01_01_03Version4_16Rule067ThreeLinearPowersRewriting_integrand_splits L) (by decide) fun env hcs c1 c0 => by
      read_values at c1 c0 ⊢
      split_bases L

theorem rubi01_01_01_03Version4_16Rule067ThreeLinearPowersRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_03Version4_16Rule067ThreeLinearPowersRewriting.heads rubi01_01_01_03Version4_16Rule067ThreeLinearPowersRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_03Version4_16Rule067ThreeLinearPowersRewriting.heads], fun E _ =>
    rubi01_01_01_03Version4_16Rule067ThreeLinearPowersRewriting_holds_of_laws (InterpretationLaws.realWithHeads E) (.ofMonomial (.realWithHeads E) (.realWithHeads E)
      (powDefined_of_ln_defined_realWithHeads E))
      (equalValuesAwayFromCut_monomial _ _ _ _ _)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_01_01_03Version4_16Rule067ThreeLinearPowersRewriting_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_01_01_03Version4_16Rule067ThreeLinearPowersRewriting.heads rubi01_01_01_03Version4_16Rule067ThreeLinearPowersRewriting .complex :=
  holdsOffAllCutsWithHeads_off_cut_of_powerOfProductSplits (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))
      (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))
      (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))
        (.pow (.app2 .add (.app2 .mul (.var "b") (.var "e"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int (-1))))
      (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "e"))
        (.pow (.app2 .add (.app2 .mul (.var "b") (.var "e"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int (-1))))
        (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.var "x"))
        (.pow (.app2 .add (.app2 .mul (.var "b") (.var "e"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int (-1)))))
      (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "e"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.pow (.var "b") (.int (-1))))
      (.var "p")
    (by decide) (by simp [AllHeadsHaveMeaning, rubi01_01_01_03Version4_16Rule067ThreeLinearPowersRewriting.heads]) (fun E => rubi01_01_01_03Version4_16Rule067ThreeLinearPowersRewriting_integrand_splits
      (InterpretationLaws.complexWithHeads E))
    fun E => rubi01_01_01_03Version4_16Rule067ThreeLinearPowersRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (.complex E) (equalValuesAwayFromCut_complex E _ _)

theorem rubi01_01_01_03Version4_16Rule067ThreeLinearPowersRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_03Version4_16Rule067ThreeLinearPowersRewriting.heads rubi01_01_01_03Version4_16Rule067ThreeLinearPowersRewriting .complex := .of_off_all_cuts (by decide) rubi01_01_01_03Version4_16Rule067ThreeLinearPowersRewriting_holds_off_all_cuts

theorem rubi01_01_01_03Version4_16Rule068ThreeLinearPowersRewriting_integrand_splits {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    PowerOfProductSplits I P rubi01_01_01_03Version4_16Rule068ThreeLinearPowersRewriting.conditions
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

theorem rubi01_01_01_03Version4_16Rule068ThreeLinearPowersRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (S : PowerOfProductSplitLaws P) {G : Expr}
    (hG : EqualValuesAwayFromCut P S rubi01_01_01_03Version4_16Rule068ThreeLinearPowersRewriting.body G (.app2 .mul (.app2 .mul (.var "b")
      (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))
      (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c"))
      (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1))))) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_03Version4_16Rule068ThreeLinearPowersRewriting.conditions G rubi01_01_01_03Version4_16Rule068ThreeLinearPowersRewriting.result rubi01_01_01_03Version4_16Rule068ThreeLinearPowersRewriting.integrals :=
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
    (rubi01_01_01_03Version4_16Rule068ThreeLinearPowersRewriting_integrand_splits L) (by decide) fun env hcs c1 c0 => by
      read_values at c1 c0 ⊢
      split_bases L

theorem rubi01_01_01_03Version4_16Rule068ThreeLinearPowersRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_03Version4_16Rule068ThreeLinearPowersRewriting.heads rubi01_01_01_03Version4_16Rule068ThreeLinearPowersRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_03Version4_16Rule068ThreeLinearPowersRewriting.heads], fun E _ =>
    rubi01_01_01_03Version4_16Rule068ThreeLinearPowersRewriting_holds_of_laws (InterpretationLaws.realWithHeads E) (.ofMonomial (.realWithHeads E) (.realWithHeads E)
      (powDefined_of_ln_defined_realWithHeads E))
      (equalValuesAwayFromCut_monomial _ _ _ _ _)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_01_01_03Version4_16Rule068ThreeLinearPowersRewriting_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_01_01_03Version4_16Rule068ThreeLinearPowersRewriting.heads rubi01_01_01_03Version4_16Rule068ThreeLinearPowersRewriting .complex :=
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
    (by decide) (by simp [AllHeadsHaveMeaning, rubi01_01_01_03Version4_16Rule068ThreeLinearPowersRewriting.heads]) (fun E => rubi01_01_01_03Version4_16Rule068ThreeLinearPowersRewriting_integrand_splits
      (InterpretationLaws.complexWithHeads E))
    fun E => rubi01_01_01_03Version4_16Rule068ThreeLinearPowersRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (.complex E) (equalValuesAwayFromCut_complex E _ _)

theorem rubi01_01_01_03Version4_16Rule068ThreeLinearPowersRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_03Version4_16Rule068ThreeLinearPowersRewriting.heads rubi01_01_01_03Version4_16Rule068ThreeLinearPowersRewriting .complex := .of_off_all_cuts (by decide) rubi01_01_01_03Version4_16Rule068ThreeLinearPowersRewriting_holds_off_all_cuts

end OSR.Rubi
