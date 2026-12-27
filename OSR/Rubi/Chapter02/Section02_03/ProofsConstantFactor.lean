module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter02.Section02_03.StatedConstantFactor
public import OSR.Toolkit.LocallyConstantScale
import OSR.FractionalPower.PrincipalValues.ExponentialBases
import OSR.Toolkit.LocallyConstantOffCut

@[expose] public section

/-!
# Rubi section 2.3: a constant taken out of a power

Over ℂ off the branch cut of the new base.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi02_03Rule023LinearPowerTimesExpOfBinomialInLinearRewriting_integrand_splits {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    PowerOfProductSplits I P rubi02_03Rule023LinearPowerTimesExpOfBinomialInLinearRewriting.conditions
      (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))
      (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))
      (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))
      (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))
      (.app2 .mul (.var "f") (.pow (.var "d") (.int (-1)))) := by
  intro env hcs c1 c0 y hu
  have h0 := (hcs.conditionHolds_of_mem 0 rfl).2.2
  read_values at c1 c0 hu h0 ⊢
  split_bases L

theorem rubi02_03Rule023LinearPowerTimesExpOfBinomialInLinearRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (S : PowerOfProductSplitLaws P) {G : Expr}
    (hG : EqualValuesAwayFromCut P S rubi02_03Rule023LinearPowerTimesExpOfBinomialInLinearRewriting.body G (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) :
    ReductionHoldsForAllExponents I P "x" rubi02_03Rule023LinearPowerTimesExpOfBinomialInLinearRewriting.conditions G rubi02_03Rule023LinearPowerTimesExpOfBinomialInLinearRewriting.result rubi02_03Rule023LinearPowerTimesExpOfBinomialInLinearRewriting.integrals :=
  S.reductionHolds_power_quotient L (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))
      (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))
      (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))
      (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))
      (.app2 .mul (.var "f") (.pow (.var "d") (.int (-1))))
      (.var "m") []
    (by decide) (by decide) hG (S.term_continuousIn L (by decide))
    (rubi02_03Rule023LinearPowerTimesExpOfBinomialInLinearRewriting_integrand_splits L)

theorem rubi02_03Rule023LinearPowerTimesExpOfBinomialInLinearRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi02_03Rule023LinearPowerTimesExpOfBinomialInLinearRewriting.heads rubi02_03Rule023LinearPowerTimesExpOfBinomialInLinearRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi02_03Rule023LinearPowerTimesExpOfBinomialInLinearRewriting.heads], fun E _ =>
    rubi02_03Rule023LinearPowerTimesExpOfBinomialInLinearRewriting_holds_of_laws (InterpretationLaws.realWithHeads E) (.ofMonomial (.realWithHeads E) (.realWithHeads E) (powDefined_of_ln_defined_realWithHeads E))
      (equalValuesAwayFromCut_monomial _ _ _ _ _)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi02_03Rule023LinearPowerTimesExpOfBinomialInLinearRewriting_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi02_03Rule023LinearPowerTimesExpOfBinomialInLinearRewriting.heads rubi02_03Rule023LinearPowerTimesExpOfBinomialInLinearRewriting .complex :=
  holdsOffAllCutsWithHeads_off_cut_of_powerOfProductSplits (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))
      (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))
      (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))
      (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))
      (.app2 .mul (.var "f") (.pow (.var "d") (.int (-1))))
      (.var "m")
    (by decide) (by simp [AllHeadsHaveMeaning, rubi02_03Rule023LinearPowerTimesExpOfBinomialInLinearRewriting.heads]) (fun E => rubi02_03Rule023LinearPowerTimesExpOfBinomialInLinearRewriting_integrand_splits (InterpretationLaws.complexWithHeads E))
    fun E => rubi02_03Rule023LinearPowerTimesExpOfBinomialInLinearRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (.complex E) (equalValuesAwayFromCut_complex E _ _)

theorem rubi02_03Rule023LinearPowerTimesExpOfBinomialInLinearRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi02_03Rule023LinearPowerTimesExpOfBinomialInLinearRewriting.heads rubi02_03Rule023LinearPowerTimesExpOfBinomialInLinearRewriting .complex := OSR.FractionalPower.holdsForAllExponentsWithHeads_of_doubled_exponents ["F"] ["a", "b"] (by decide) rubi02_03Rule023LinearPowerTimesExpOfBinomialInLinearRewriting_holds_off_all_cuts

theorem rubi02_03Rule059ExpTimesPowerOfLinearInExpRewriting_integrand_splits {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    PowerOfProductSplits I P rubi02_03Rule059ExpTimesPowerOfLinearInExpRewriting.conditions
      (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "F")
        (.app2 .mul (.var "e") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))))
      (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "F")
        (.app2 .mul (.var "e") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1))))
        (.pow (.var "F") (.app2 .mul (.var "e") (.app2 .add (.var "c")
        (.app2 .mul (.var "d") (.var "x")))))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1))))
        (.pow (.var "F") (.app2 .mul (.var "e") (.app2 .add (.var "c")
        (.app2 .mul (.var "d") (.var "x")))))))
      (.var "a") := by
  intro env hcs c1 c0 y hu
  read_values at c1 c0 hu ⊢
  split_bases L

theorem rubi02_03Rule059ExpTimesPowerOfLinearInExpRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (S : PowerOfProductSplitLaws P) {G : Expr}
    (hG : EqualValuesAwayFromCut P S rubi02_03Rule059ExpTimesPowerOfLinearInExpRewriting.body G (.app2 .add (.int 1) (.app2 .mul
      (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1))))
      (.pow (.var "F") (.app2 .mul (.var "e") (.app2 .add (.var "c")
      (.app2 .mul (.var "d") (.var "x"))))))))
    (hv : ContinuousIn S (.app2 .add (.int 1) (.app2 .mul
      (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1))))
      (.pow (.var "F") (.app2 .mul (.var "e") (.app2 .add (.var "c")
      (.app2 .mul (.var "d") (.var "x")))))))) :
    ReductionHoldsForAllExponents I P "x" rubi02_03Rule059ExpTimesPowerOfLinearInExpRewriting.conditions G rubi02_03Rule059ExpTimesPowerOfLinearInExpRewriting.result rubi02_03Rule059ExpTimesPowerOfLinearInExpRewriting.integrals :=
  S.reductionHolds_power_quotient L (.app2 .add (.var "a") (.app2 .mul (.var "b")
      (.pow (.var "F") (.app2 .mul (.var "e") (.app2 .add (.var "c")
      (.app2 .mul (.var "d") (.var "x")))))))
      (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "F")
        (.app2 .mul (.var "e") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1))))
        (.pow (.var "F") (.app2 .mul (.var "e") (.app2 .add (.var "c")
        (.app2 .mul (.var "d") (.var "x")))))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1))))
        (.pow (.var "F") (.app2 .mul (.var "e") (.app2 .add (.var "c")
        (.app2 .mul (.var "d") (.var "x")))))))
      (.var "a")
      (.var "p") []
    (by decide) (by decide) hG hv
    (rubi02_03Rule059ExpTimesPowerOfLinearInExpRewriting_integrand_splits L)

theorem rubi02_03Rule059ExpTimesPowerOfLinearInExpRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi02_03Rule059ExpTimesPowerOfLinearInExpRewriting.heads rubi02_03Rule059ExpTimesPowerOfLinearInExpRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi02_03Rule059ExpTimesPowerOfLinearInExpRewriting.heads], fun E _ =>
    rubi02_03Rule059ExpTimesPowerOfLinearInExpRewriting_holds_of_laws (InterpretationLaws.realWithHeads E) (.ofMonomial (.realWithHeads E) (.realWithHeads E) (powDefined_of_ln_defined_realWithHeads E))
      (equalValuesAwayFromCut_monomial _ _ _ _ _) fun h => h.elim⟩

end OSR.Rubi
