module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_02_02.StatedRules001To019
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Rubi.Chapter03.Section03_02_02.ProofsRule001WithLinearPower
import OSR.Toolkit.BranchCutShapes
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.OffLogLaws

@[expose] public section

/-!
# Rubi section 3.2.2: rules over ℝ and, off their branch cuts, over ℂ
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

theorem rubi03_02_02Rule001LinearPowerTimesLinearTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (h1 : LogDerivativeLaws I) (h2 : StrictOrderLaws I)
    (h3 : ∀ m, I.lt (-2) m → ¬m + 2 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi03_02_02Rule001LinearPowerTimesLinearTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReduction.conditions
      rubi03_02_02Rule001LinearPowerTimesLinearTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReduction.body rubi03_02_02Rule001LinearPowerTimesLinearTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReduction.result
      rubi03_02_02Rule001LinearPowerTimesLinearTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReduction.integrals := fun env h =>
  rubi03_02_02Rule001LinearPowerTimesLinearTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionNondegenerate_holds_of_laws I P K h1 h2 env (by
    simp [rubi03_02_02Rule001LinearPowerTimesLinearTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at h
    simp [rubi03_02_02Rule001LinearPowerTimesLinearTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers]
    casesm* _ ∧ _
    (repeat' apply And.intro) <;> first
      | assumption
      | exact h3 _ (by assumption))

theorem rubi03_02_02Rule001LinearPowerTimesLinearTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_02_02Rule001LinearPowerTimesLinearTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReduction.heads rubi03_02_02Rule001LinearPowerTimesLinearTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_02_02Rule001LinearPowerTimesLinearTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReduction.heads], fun E _ =>
    rubi03_02_02Rule001LinearPowerTimesLinearTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReduction_holds_of_laws _ _ (PowerDerivativeLaws.realWithHeads E) (LogDerivativeLaws.real_with_heads E) (StrictOrderLaws.strictOrderLaws_real_withHeadInterpretation E)
      fun m (h : (-2 : ℝ) < m) => by linarith⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi03_02_02Rule001LinearPowerTimesLinearTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_02_02Rule001LinearPowerTimesLinearTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReduction.heads rubi03_02_02Rule001LinearPowerTimesLinearTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_02_02Rule001LinearPowerTimesLinearTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReduction.heads])
    (fun E _ => branchCutsAreThin_of_moves (by decide)) fun E _ =>
      rubi03_02_02Rule001LinearPowerTimesLinearTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReduction_holds_of_laws _ _ (InterpretationLaws.complex_away_from_log_cut E).pow (LogDerivativeLaws.complex_away_from_log_cut E) (StrictOrderLaws.complex_away_from_log_cut E) fun m h e => by
        obtain rfl : m = -2 := eq_neg_of_add_eq_zero_left e
        exact lt_irrefl _ (show (-2 : ℂ).re < (-2 : ℂ).re from h.2.2)

end OSR.Rubi
