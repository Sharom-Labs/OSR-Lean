module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_01_05.StatedConstantFactor
public import OSR.Toolkit.LocallyConstantScale
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantOffCut

@[expose] public section

/-!
# Rubi section 5.1.5: a constant taken out of a power

Over ℂ off the branch cut of the new base.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi05_01_05Rule039LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting_integrand_splits {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    PowerOfProductSplits I P rubi05_01_05Rule039LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting.conditions
      (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2))))
      (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2)))
        (.pow (.var "x") (.int 2))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2)))
        (.pow (.var "x") (.int 2))))
      (.var "d") := by
  intro env hcs c1 c0 y hu
  have h0 := (hcs.conditionHolds_of_mem 0 rfl).2.2
  read_values at c1 c0 hu h0 ⊢
  split_bases L

theorem rubi05_01_05Rule039LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (S : PowerOfProductSplitLaws P) {G : Expr}
    (hG : EqualValuesAwayFromCut P S rubi05_01_05Rule039LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting.body G (.app2 .add (.int 1) (.app2 .mul
      (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2))))) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_05Rule039LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting.conditions G rubi05_01_05Rule039LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting.result rubi05_01_05Rule039LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting.integrals :=
  S.reductionHolds_power_quotient L (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2))))
      (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2)))
        (.pow (.var "x") (.int 2))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2)))
        (.pow (.var "x") (.int 2))))
      (.var "d")
      (.var "p") []
    (by decide) (by decide) hG (S.term_continuousIn L (by decide))
    (rubi05_01_05Rule039LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting_integrand_splits L)

theorem rubi05_01_05Rule039LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_05Rule039LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting.heads rubi05_01_05Rule039LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_05Rule039LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting.heads], fun E _ =>
    rubi05_01_05Rule039LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting_holds_of_laws (InterpretationLaws.realWithHeads E) (.ofMonomial (.realWithHeads E) (.realWithHeads E) (powDefined_of_ln_defined_realWithHeads E))
      (equalValuesAwayFromCut_monomial _ _ _ _ _)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi05_01_05Rule039LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_05Rule039LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting.heads rubi05_01_05Rule039LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_off_cut_of_powerOfProductSplits (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2))))
      (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2)))
        (.pow (.var "x") (.int 2))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2)))
        (.pow (.var "x") (.int 2))))
      (.var "d")
      (.var "p")
    (by decide) (by simp [AllHeadsHaveMeaning, rubi05_01_05Rule039LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting.heads]) (fun E => rubi05_01_05Rule039LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting_integrand_splits (InterpretationLaws.complexWithHeads E))
    fun E => rubi05_01_05Rule039LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (.complex E) (equalValuesAwayFromCut_complex E _ _)

theorem rubi05_01_05Rule040LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting_integrand_splits {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    PowerOfProductSplits I P rubi05_01_05Rule040LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting.conditions
      (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2))))
      (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2)))
        (.pow (.var "x") (.int 2))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2)))
        (.pow (.var "x") (.int 2))))
      (.var "d") := by
  intro env hcs c1 c0 y hu
  have h0 := (hcs.conditionHolds_of_mem 0 rfl).2.2
  read_values at c1 c0 hu h0 ⊢
  split_bases L

theorem rubi05_01_05Rule040LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (S : PowerOfProductSplitLaws P) {G : Expr}
    (hG : EqualValuesAwayFromCut P S rubi05_01_05Rule040LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting.body G (.app2 .add (.int 1) (.app2 .mul
      (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2))))) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_05Rule040LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting.conditions G rubi05_01_05Rule040LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting.result rubi05_01_05Rule040LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting.integrals :=
  S.reductionHolds_power_quotient L (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2))))
      (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2)))
        (.pow (.var "x") (.int 2))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2)))
        (.pow (.var "x") (.int 2))))
      (.var "d")
      (.var "p") []
    (by decide) (by decide) hG (S.term_continuousIn L (by decide))
    (rubi05_01_05Rule040LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting_integrand_splits L)

theorem rubi05_01_05Rule040LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_05Rule040LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting.heads rubi05_01_05Rule040LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_05Rule040LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting.heads], fun E _ =>
    rubi05_01_05Rule040LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting_holds_of_laws (InterpretationLaws.realWithHeads E) (.ofMonomial (.realWithHeads E) (.realWithHeads E) (powDefined_of_ln_defined_realWithHeads E))
      (equalValuesAwayFromCut_monomial _ _ _ _ _)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi05_01_05Rule040LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_05Rule040LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting.heads rubi05_01_05Rule040LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_off_cut_of_powerOfProductSplits (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2))))
      (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2)))
        (.pow (.var "x") (.int 2))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2)))
        (.pow (.var "x") (.int 2))))
      (.var "d")
      (.var "p")
    (by decide) (by simp [AllHeadsHaveMeaning, rubi05_01_05Rule040LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting.heads]) (fun E => rubi05_01_05Rule040LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting_integrand_splits (InterpretationLaws.complexWithHeads E))
    fun E => rubi05_01_05Rule040LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (.complex E) (equalValuesAwayFromCut_complex E _ _)

theorem rubi05_01_05Rule043LogOfLinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting_integrand_splits {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    PowerOfProductSplits I P rubi05_01_05Rule043LogOfLinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting.conditions
      (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2))))
      (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2)))
        (.pow (.var "x") (.int 2))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2)))
        (.pow (.var "x") (.int 2))))
      (.var "d") := by
  intro env hcs c1 c0 y hu
  have h0 := (hcs.conditionHolds_of_mem 0 rfl).2.2
  read_values at c1 c0 hu h0 ⊢
  split_bases L

theorem rubi05_01_05Rule043LogOfLinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (S : PowerOfProductSplitLaws P) {G : Expr}
    (hG : EqualValuesAwayFromCut P S rubi05_01_05Rule043LogOfLinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting.body G (.app2 .add (.int 1) (.app2 .mul
      (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2))))) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_05Rule043LogOfLinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting.conditions G rubi05_01_05Rule043LogOfLinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting.result rubi05_01_05Rule043LogOfLinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting.integrals :=
  S.reductionHolds_power_quotient L (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2))))
      (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2)))
        (.pow (.var "x") (.int 2))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2)))
        (.pow (.var "x") (.int 2))))
      (.var "d")
      (.var "p") []
    (by decide) (by decide) hG (S.term_continuousIn L (by decide))
    (rubi05_01_05Rule043LogOfLinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting_integrand_splits L)

theorem rubi05_01_05Rule043LogOfLinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_05Rule043LogOfLinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting.heads rubi05_01_05Rule043LogOfLinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_05Rule043LogOfLinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting.heads], fun E _ =>
    rubi05_01_05Rule043LogOfLinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting_holds_of_laws (InterpretationLaws.realWithHeads E) (.ofMonomial (.realWithHeads E) (.realWithHeads E) (powDefined_of_ln_defined_realWithHeads E))
      (equalValuesAwayFromCut_monomial _ _ _ _ _)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi05_01_05Rule043LogOfLinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_05Rule043LogOfLinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting.heads rubi05_01_05Rule043LogOfLinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_off_cut_of_powerOfProductSplits (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2))))
      (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2)))
        (.pow (.var "x") (.int 2))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2)))
        (.pow (.var "x") (.int 2))))
      (.var "d")
      (.var "p")
    (by decide) (by simp [AllHeadsHaveMeaning, rubi05_01_05Rule043LogOfLinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting.heads]) (fun E => rubi05_01_05Rule043LogOfLinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting_integrand_splits (InterpretationLaws.complexWithHeads E))
    fun E => rubi05_01_05Rule043LogOfLinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (.complex E) (equalValuesAwayFromCut_complex E _ _)

theorem rubi05_01_05Rule044LogOfLinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting_integrand_splits {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    PowerOfProductSplits I P rubi05_01_05Rule044LogOfLinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting.conditions
      (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2))))
      (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2)))
        (.pow (.var "x") (.int 2))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2)))
        (.pow (.var "x") (.int 2))))
      (.var "d") := by
  intro env hcs c1 c0 y hu
  have h0 := (hcs.conditionHolds_of_mem 0 rfl).2.2
  read_values at c1 c0 hu h0 ⊢
  split_bases L

theorem rubi05_01_05Rule044LogOfLinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (S : PowerOfProductSplitLaws P) {G : Expr}
    (hG : EqualValuesAwayFromCut P S rubi05_01_05Rule044LogOfLinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting.body G (.app2 .add (.int 1) (.app2 .mul
      (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2))))) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_05Rule044LogOfLinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting.conditions G rubi05_01_05Rule044LogOfLinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting.result rubi05_01_05Rule044LogOfLinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting.integrals :=
  S.reductionHolds_power_quotient L (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2))))
      (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2)))
        (.pow (.var "x") (.int 2))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2)))
        (.pow (.var "x") (.int 2))))
      (.var "d")
      (.var "p") []
    (by decide) (by decide) hG (S.term_continuousIn L (by decide))
    (rubi05_01_05Rule044LogOfLinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting_integrand_splits L)

theorem rubi05_01_05Rule044LogOfLinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_05Rule044LogOfLinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting.heads rubi05_01_05Rule044LogOfLinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_05Rule044LogOfLinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting.heads], fun E _ =>
    rubi05_01_05Rule044LogOfLinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting_holds_of_laws (InterpretationLaws.realWithHeads E) (.ofMonomial (.realWithHeads E) (.realWithHeads E) (powDefined_of_ln_defined_realWithHeads E))
      (equalValuesAwayFromCut_monomial _ _ _ _ _)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi05_01_05Rule044LogOfLinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_05Rule044LogOfLinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting.heads rubi05_01_05Rule044LogOfLinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_off_cut_of_powerOfProductSplits (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2))))
      (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2)))
        (.pow (.var "x") (.int 2))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2)))
        (.pow (.var "x") (.int 2))))
      (.var "d")
      (.var "p")
    (by decide) (by simp [AllHeadsHaveMeaning, rubi05_01_05Rule044LogOfLinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting.heads]) (fun E => rubi05_01_05Rule044LogOfLinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting_integrand_splits (InterpretationLaws.complexWithHeads E))
    fun E => rubi05_01_05Rule044LogOfLinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (.complex E) (equalValuesAwayFromCut_complex E _ _)

end OSR.Rubi
