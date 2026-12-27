module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_01_05.StatedConstantFactor
public import OSR.Toolkit.LocallyConstantScale
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantOffCut

@[expose] public section

/-!
# Rubi section 7.1.5: a constant taken out of a power

Over ℂ off the branch cut of the new base.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi07_01_05Rule020LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting_integrand_splits {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    PowerOfProductSplits I P rubi07_01_05Rule020LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting.conditions
      (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2))))
      (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2))))
      (.app2 .add (.int 1) (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2))))
      (.app2 .add (.int 1) (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2))))
      (.var "d") := by
  intro env hcs c1 c0 y hu
  have h0 := (hcs.conditionHolds_of_mem 0 rfl).2.2
  read_values at c1 c0 hu h0 ⊢
  split_bases L

theorem rubi07_01_05Rule020LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (S : PowerOfProductSplitLaws P) {G : Expr}
    (hG : EqualValuesAwayFromCut P S rubi07_01_05Rule020LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting.body G (.app2 .add (.int 1) (.app2 .mul (.pow (.var "c") (.int 2))
      (.pow (.var "x") (.int 2))))) :
    ReductionHoldsForAllExponents I P "x" rubi07_01_05Rule020LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting.conditions G rubi07_01_05Rule020LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting.result rubi07_01_05Rule020LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting.integrals :=
  S.reductionHolds_power_quotient L (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2))))
      (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2))))
      (.app2 .add (.int 1) (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2))))
      (.app2 .add (.int 1) (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2))))
      (.var "d")
      (.var "p") []
    (by decide) (by decide) hG (S.term_continuousIn L (by decide))
    (rubi07_01_05Rule020LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting_integrand_splits L)

theorem rubi07_01_05Rule020LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_05Rule020LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting.heads rubi07_01_05Rule020LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_05Rule020LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting.heads], fun E _ =>
    rubi07_01_05Rule020LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting_holds_of_laws (InterpretationLaws.realWithHeads E) (.ofMonomial (.realWithHeads E) (.realWithHeads E) (powDefined_of_ln_defined_realWithHeads E))
      (equalValuesAwayFromCut_monomial _ _ _ _ _)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi07_01_05Rule020LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_05Rule020LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting.heads rubi07_01_05Rule020LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_off_cut_of_powerOfProductSplits (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2))))
      (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2))))
      (.app2 .add (.int 1) (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2))))
      (.app2 .add (.int 1) (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2))))
      (.var "d")
      (.var "p")
    (by decide) (by simp [AllHeadsHaveMeaning, rubi07_01_05Rule020LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting.heads]) (fun E => rubi07_01_05Rule020LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting_integrand_splits (InterpretationLaws.complexWithHeads E))
    fun E => rubi07_01_05Rule020LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (.complex E) (equalValuesAwayFromCut_complex E _ _)

theorem rubi07_01_05Rule022LogOfLinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting_integrand_splits {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    PowerOfProductSplits I P rubi07_01_05Rule022LogOfLinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting.conditions
      (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2))))
      (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2))))
      (.app2 .add (.int 1) (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2))))
      (.app2 .add (.int 1) (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2))))
      (.var "d") := by
  intro env hcs c1 c0 y hu
  have h0 := (hcs.conditionHolds_of_mem 0 rfl).2.2
  read_values at c1 c0 hu h0 ⊢
  split_bases L

theorem rubi07_01_05Rule022LogOfLinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (S : PowerOfProductSplitLaws P) {G : Expr}
    (hG : EqualValuesAwayFromCut P S rubi07_01_05Rule022LogOfLinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting.body G (.app2 .add (.int 1) (.app2 .mul (.pow (.var "c") (.int 2))
      (.pow (.var "x") (.int 2))))) :
    ReductionHoldsForAllExponents I P "x" rubi07_01_05Rule022LogOfLinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting.conditions G rubi07_01_05Rule022LogOfLinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting.result rubi07_01_05Rule022LogOfLinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting.integrals :=
  S.reductionHolds_power_quotient L (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2))))
      (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2))))
      (.app2 .add (.int 1) (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2))))
      (.app2 .add (.int 1) (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2))))
      (.var "d")
      (.var "p") []
    (by decide) (by decide) hG (S.term_continuousIn L (by decide))
    (rubi07_01_05Rule022LogOfLinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting_integrand_splits L)

theorem rubi07_01_05Rule022LogOfLinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_05Rule022LogOfLinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting.heads rubi07_01_05Rule022LogOfLinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_05Rule022LogOfLinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting.heads], fun E _ =>
    rubi07_01_05Rule022LogOfLinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting_holds_of_laws (InterpretationLaws.realWithHeads E) (.ofMonomial (.realWithHeads E) (.realWithHeads E) (powDefined_of_ln_defined_realWithHeads E))
      (equalValuesAwayFromCut_monomial _ _ _ _ _)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi07_01_05Rule022LogOfLinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_05Rule022LogOfLinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting.heads rubi07_01_05Rule022LogOfLinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_off_cut_of_powerOfProductSplits (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2))))
      (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2))))
      (.app2 .add (.int 1) (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2))))
      (.app2 .add (.int 1) (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2))))
      (.var "d")
      (.var "p")
    (by decide) (by simp [AllHeadsHaveMeaning, rubi07_01_05Rule022LogOfLinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting.heads]) (fun E => rubi07_01_05Rule022LogOfLinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting_integrand_splits (InterpretationLaws.complexWithHeads E))
    fun E => rubi07_01_05Rule022LogOfLinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (.complex E) (equalValuesAwayFromCut_complex E _ _)

end OSR.Rubi
