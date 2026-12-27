module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter05.Section05_03_07.StatedRules001To064
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Rubi.Chapter05.Section05_03_07.ProofsRule018XPowerTimesArccotOfQuotientOfXBySqrtQuadraticBinomialReduction
import OSR.Rubi.Chapter05.Section05_03_07.ProofsRules016To017WithPowersOfXByReduction
import OSR.Rubi.Chapter05.Section05_03_07.ProofsRules019To021WithPowersOfQuadraticBinomialAndArctanOfQuotientOfXBySqrtQuadraticBinomialInClosedForm
import OSR.Rubi.Chapter05.Section05_03_07.ProofsRules022To025OfPowersOfArctanOrArccotOfXOverSqrtQuadraticBinomial
import OSR.Toolkit.BranchCutConstants
import OSR.Toolkit.Nonconstant
import OSR.Toolkit.NonzeroFactors

@[expose] public section

/-!
# Rubi section 5.3.7: rules over ℝ and, off their branch cuts, over ℂ
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

theorem rubi05_03_07Rule017XPowerTimesArctanOfQuotientOfXBySqrtQuadraticBinomialReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (h1 : InverseFunctionDerivativeLaws I) (h2 : ArctanDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_07Rule017XPowerTimesArctanOfQuotientOfXBySqrtQuadraticBinomialReduction.conditions
      rubi05_03_07Rule017XPowerTimesArctanOfQuotientOfXBySqrtQuadraticBinomialReduction.body rubi05_03_07Rule017XPowerTimesArctanOfQuotientOfXBySqrtQuadraticBinomialReduction.result
      rubi05_03_07Rule017XPowerTimesArctanOfQuotientOfXBySqrtQuadraticBinomialReduction.integrals := fun env h t hF => by
  have H := rubi05_03_07Rule017XPowerTimesArctanOfQuotientOfXBySqrtQuadraticBinomialReductionListCopyNondegenerate_holds_of_laws I P K h1 h2 env (by
    simp [rubi05_03_07Rule017XPowerTimesArctanOfQuotientOfXBySqrtQuadraticBinomialReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at h
    simp [rubi05_03_07Rule017XPowerTimesArctanOfQuotientOfXBySqrtQuadraticBinomialReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers]
    casesm* _ ∧ _
    (repeat' apply And.intro) <;> first
      | assumption
      | exact add_ne_zero_of_ne_neg (by assumption)) t hF
  refine ⟨H.1, fun Φ hΦ => ?_⟩
  obtain ⟨d1, d2⟩ := H.2 Φ hΦ
  refine ⟨d1.mono fun v hv => ?_, d2.congr_of_eventuallyEq (.of_forall fun v => ?_)⟩
  · simp only [rubi05_03_07Rule017XPowerTimesArctanOfQuotientOfXBySqrtQuadraticBinomialReduction, rubi05_03_07Rule017XPowerTimesArctanOfQuotientOfXBySqrtQuadraticBinomialReductionListCopyNondegenerate, DefinedWithPowers, true_and, and_assoc] at hv ⊢
    exact hv
  · simp only [rubi05_03_07Rule017XPowerTimesArctanOfQuotientOfXBySqrtQuadraticBinomialReduction, rubi05_03_07Rule017XPowerTimesArctanOfQuotientOfXBySqrtQuadraticBinomialReductionListCopyNondegenerate, evalWithPowers]
    ring

theorem rubi05_03_07Rule017XPowerTimesArctanOfQuotientOfXBySqrtQuadraticBinomialReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_07Rule017XPowerTimesArctanOfQuotientOfXBySqrtQuadraticBinomialReduction.heads rubi05_03_07Rule017XPowerTimesArctanOfQuotientOfXBySqrtQuadraticBinomialReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_07Rule017XPowerTimesArctanOfQuotientOfXBySqrtQuadraticBinomialReduction.heads], fun E _ =>
    rubi05_03_07Rule017XPowerTimesArctanOfQuotientOfXBySqrtQuadraticBinomialReduction_holds_of_laws _ _ (PowerDerivativeLaws.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) (ArctanDerivativeLaws.real_with_heads E)⟩

theorem rubi05_03_07Rule017XPowerTimesArctanOfQuotientOfXBySqrtQuadraticBinomialReduction_conditions_imply_b_add_c_sq_eq_zero (E : HeadInterpretation ℂ) (env : String → ℂ)
    (h : ∀ c ∈ rubi05_03_07Rule017XPowerTimesArctanOfQuotientOfXBySqrtQuadraticBinomialReduction.conditions, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env c) :
    env "b" + env "c" ^ 2 = 0 := by
  have H := h (.eq (.app2 .add (.var "b") (.pow (.var "c") (.int 2))) (.int 0)) (by simp [rubi05_03_07Rule017XPowerTimesArctanOfQuotientOfXBySqrtQuadraticBinomialReduction])
  simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, (PowerDerivativeLaws.complexWithHeads E).pow_two] using H

/-- Off the branch cuts, over ℂ. -/
theorem rubi05_03_07Rule017XPowerTimesArctanOfQuotientOfXBySqrtQuadraticBinomialReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_07Rule017XPowerTimesArctanOfQuotientOfXBySqrtQuadraticBinomialReduction.heads rubi05_03_07Rule017XPowerTimesArctanOfQuotientOfXBySqrtQuadraticBinomialReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_07Rule017XPowerTimesArctanOfQuotientOfXBySqrtQuadraticBinomialReduction.heads])
    (fun E _ => branchCutsAreThin_arctan_sqrt (cs := rubi05_03_07Rule017XPowerTimesArctanOfQuotientOfXBySqrtQuadraticBinomialReduction.conditions) (a := "a")
      (b := "b") (c := "c") (by decide) (by decide) (by decide)
      (rubi05_03_07Rule017XPowerTimesArctanOfQuotientOfXBySqrtQuadraticBinomialReduction_conditions_imply_b_add_c_sq_eq_zero E) (by decide)) fun E _ =>
      rubi05_03_07Rule017XPowerTimesArctanOfQuotientOfXBySqrtQuadraticBinomialReduction_holds_of_laws _ _ (InterpretationLaws.complex_away_from_log_cut E).pow (inverseFunctionDerivativeLaws_complexAwayFromLogCut E) (ArctanDerivativeLaws.complex_away_from_log_cut E)

theorem rubi05_03_07Rule018XPowerTimesArccotOfQuotientOfXBySqrtQuadraticBinomialReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (h1 : InverseFunctionDerivativeLaws I) (h2 : ArctanDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_07Rule018XPowerTimesArccotOfQuotientOfXBySqrtQuadraticBinomialReduction.conditions
      rubi05_03_07Rule018XPowerTimesArccotOfQuotientOfXBySqrtQuadraticBinomialReduction.body rubi05_03_07Rule018XPowerTimesArccotOfQuotientOfXBySqrtQuadraticBinomialReduction.result
      rubi05_03_07Rule018XPowerTimesArccotOfQuotientOfXBySqrtQuadraticBinomialReduction.integrals := fun env h =>
  rubi05_03_07Rule018XPowerTimesArccotOfQuotientOfXBySqrtQuadraticBinomialReductionNondegenerate_holds_of_laws I P K h1 h2 env (by
    simp [rubi05_03_07Rule018XPowerTimesArccotOfQuotientOfXBySqrtQuadraticBinomialReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at h
    simp [rubi05_03_07Rule018XPowerTimesArccotOfQuotientOfXBySqrtQuadraticBinomialReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers]
    casesm* _ ∧ _
    (repeat' apply And.intro) <;> first
      | assumption
      | exact add_ne_zero_of_ne_neg (by assumption))

theorem rubi05_03_07Rule018XPowerTimesArccotOfQuotientOfXBySqrtQuadraticBinomialReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_07Rule018XPowerTimesArccotOfQuotientOfXBySqrtQuadraticBinomialReduction.heads rubi05_03_07Rule018XPowerTimesArccotOfQuotientOfXBySqrtQuadraticBinomialReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_07Rule018XPowerTimesArccotOfQuotientOfXBySqrtQuadraticBinomialReduction.heads], fun E _ =>
    rubi05_03_07Rule018XPowerTimesArccotOfQuotientOfXBySqrtQuadraticBinomialReduction_holds_of_laws _ _ (PowerDerivativeLaws.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) (ArctanDerivativeLaws.real_with_heads E)⟩

theorem rubi05_03_07Rule018XPowerTimesArccotOfQuotientOfXBySqrtQuadraticBinomialReduction_conditions_imply_b_add_c_sq_eq_zero (E : HeadInterpretation ℂ) (env : String → ℂ)
    (h : ∀ c ∈ rubi05_03_07Rule018XPowerTimesArccotOfQuotientOfXBySqrtQuadraticBinomialReduction.conditions, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env c) :
    env "b" + env "c" ^ 2 = 0 := by
  have H := h (.eq (.app2 .add (.var "b") (.pow (.var "c") (.int 2))) (.int 0)) (by simp [rubi05_03_07Rule018XPowerTimesArccotOfQuotientOfXBySqrtQuadraticBinomialReduction])
  simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, (PowerDerivativeLaws.complexWithHeads E).pow_two] using H

/-- Off the branch cuts, over ℂ. -/
theorem rubi05_03_07Rule018XPowerTimesArccotOfQuotientOfXBySqrtQuadraticBinomialReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_07Rule018XPowerTimesArccotOfQuotientOfXBySqrtQuadraticBinomialReduction.heads rubi05_03_07Rule018XPowerTimesArccotOfQuotientOfXBySqrtQuadraticBinomialReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_07Rule018XPowerTimesArccotOfQuotientOfXBySqrtQuadraticBinomialReduction.heads])
    (fun E _ => branchCutsAreThin_arctan_sqrt_inv (cs := rubi05_03_07Rule018XPowerTimesArccotOfQuotientOfXBySqrtQuadraticBinomialReduction.conditions) (a := "a")
      (b := "b") (c := "c") (by decide) (by decide) (by decide)
      (rubi05_03_07Rule018XPowerTimesArccotOfQuotientOfXBySqrtQuadraticBinomialReduction_conditions_imply_b_add_c_sq_eq_zero E) (by decide)) fun E _ =>
      rubi05_03_07Rule018XPowerTimesArccotOfQuotientOfXBySqrtQuadraticBinomialReduction_holds_of_laws _ _ (InterpretationLaws.complex_away_from_log_cut E).pow (inverseFunctionDerivativeLaws_complexAwayFromLogCut E) (ArctanDerivativeLaws.complex_away_from_log_cut E)

theorem rubi05_03_07Rule021PowerOfArctanOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (h1 : InverseFunctionDerivativeLaws I) (h2 : ArctanDerivativeLaws I) :
    AntiderivativeHoldsForAllExponents I P "x" rubi05_03_07Rule021PowerOfArctanOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm.conditions
      rubi05_03_07Rule021PowerOfArctanOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm.body rubi05_03_07Rule021PowerOfArctanOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm.result := fun env h =>
  rubi05_03_07Rule021PowerOfArctanOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormNondegenerate_holds_of_laws I P K h1 h2 env (by
    simp [rubi05_03_07Rule021PowerOfArctanOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at h
    simp [rubi05_03_07Rule021PowerOfArctanOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers]
    casesm* _ ∧ _
    (repeat' apply And.intro) <;> first
      | assumption
      | exact add_ne_zero_of_ne_neg (by assumption))

theorem rubi05_03_07Rule021PowerOfArctanOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_07Rule021PowerOfArctanOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm.heads rubi05_03_07Rule021PowerOfArctanOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_07Rule021PowerOfArctanOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm.heads], fun E _ =>
    rubi05_03_07Rule021PowerOfArctanOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm_holds_of_laws _ _ (PowerDerivativeLaws.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) (ArctanDerivativeLaws.real_with_heads E)⟩

theorem rubi05_03_07Rule021PowerOfArctanOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm_conditions_imply_b_add_c_sq_eq_zero (E : HeadInterpretation ℂ) (env : String → ℂ)
    (h : ∀ c ∈ rubi05_03_07Rule021PowerOfArctanOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm.conditions, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env c) :
    env "b" + env "c" ^ 2 = 0 := by
  have H := h (.eq (.app2 .add (.var "b") (.pow (.var "c") (.int 2))) (.int 0)) (by simp [rubi05_03_07Rule021PowerOfArctanOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm])
  simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, (PowerDerivativeLaws.complexWithHeads E).pow_two] using H

/-- Off the branch cuts, over ℂ. -/
theorem rubi05_03_07Rule021PowerOfArctanOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_07Rule021PowerOfArctanOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm.heads rubi05_03_07Rule021PowerOfArctanOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_07Rule021PowerOfArctanOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm.heads])
    (fun E _ => branchCutsAreThin_arctan_sqrt (cs := rubi05_03_07Rule021PowerOfArctanOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm.conditions) (a := "a")
      (b := "b") (c := "c") (by decide) (by decide) (by decide)
      (rubi05_03_07Rule021PowerOfArctanOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm_conditions_imply_b_add_c_sq_eq_zero E) (by decide)) fun E _ =>
      rubi05_03_07Rule021PowerOfArctanOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm_holds_of_laws _ _ (InterpretationLaws.complex_away_from_log_cut E).pow (inverseFunctionDerivativeLaws_complexAwayFromLogCut E) (ArctanDerivativeLaws.complex_away_from_log_cut E)

theorem rubi05_03_07Rule022PowerOfArccotOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_07Rule022PowerOfArccotOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm.heads rubi05_03_07Rule022PowerOfArccotOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_07Rule022PowerOfArccotOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm.heads], fun E _ =>
    rubi05_03_07Rule022PowerOfArccotOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm_holds_of_laws _ _ (PowerDerivativeLaws.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) (ArctanDerivativeLaws.real_with_heads E)⟩

theorem rubi05_03_07Rule022PowerOfArccotOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm_conditions_imply_b_add_c_sq_eq_zero (E : HeadInterpretation ℂ) (env : String → ℂ)
    (h : ∀ c ∈ rubi05_03_07Rule022PowerOfArccotOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm.conditions, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env c) :
    env "b" + env "c" ^ 2 = 0 := by
  have H := h (.eq (.app2 .add (.var "b") (.pow (.var "c") (.int 2))) (.int 0)) (by simp [rubi05_03_07Rule022PowerOfArccotOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm])
  simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, (PowerDerivativeLaws.complexWithHeads E).pow_two] using H

/-- Off the branch cuts, over ℂ. -/
theorem rubi05_03_07Rule022PowerOfArccotOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_07Rule022PowerOfArccotOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm.heads rubi05_03_07Rule022PowerOfArccotOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_07Rule022PowerOfArccotOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm.heads])
    (fun E _ => branchCutsAreThin_arctan_sqrt_inv (cs := rubi05_03_07Rule022PowerOfArccotOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm.conditions) (a := "a")
      (b := "b") (c := "c") (by decide) (by decide) (by decide)
      (rubi05_03_07Rule022PowerOfArccotOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm_conditions_imply_b_add_c_sq_eq_zero E) (by decide)) fun E _ =>
      rubi05_03_07Rule022PowerOfArccotOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm_holds_of_laws _ _ (InterpretationLaws.complex_away_from_log_cut E).pow (inverseFunctionDerivativeLaws_complexAwayFromLogCut E) (ArctanDerivativeLaws.complex_away_from_log_cut E)

theorem rubi05_03_07Rule023PowerOfArctanOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_07Rule023PowerOfArctanOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting.heads rubi05_03_07Rule023PowerOfArctanOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_07Rule023PowerOfArctanOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting.heads], fun E _ =>
    rubi05_03_07Rule023PowerOfArctanOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting_holds_of_laws _ _ (PowerDerivativeLaws.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) (ArctanDerivativeLaws.real_with_heads E)⟩

theorem rubi05_03_07Rule023PowerOfArctanOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting_conditions_imply_b_add_c_sq_eq_zero (E : HeadInterpretation ℂ) (env : String → ℂ)
    (h : ∀ c ∈ rubi05_03_07Rule023PowerOfArctanOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting.conditions, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env c) :
    env "b" + env "c" ^ 2 = 0 := by
  have H := h (.eq (.app2 .add (.var "b") (.pow (.var "c") (.int 2))) (.int 0)) (by simp [rubi05_03_07Rule023PowerOfArctanOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting])
  simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, (PowerDerivativeLaws.complexWithHeads E).pow_two] using H

/-- Off the branch cuts, over ℂ. -/
theorem rubi05_03_07Rule023PowerOfArctanOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_07Rule023PowerOfArctanOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting.heads rubi05_03_07Rule023PowerOfArctanOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_07Rule023PowerOfArctanOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting.heads])
    (fun E _ => branchCutsAreThin_arctan_sqrt (cs := rubi05_03_07Rule023PowerOfArctanOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting.conditions) (a := "a")
      (b := "b") (c := "c") (by decide) (by decide) (by decide)
      (rubi05_03_07Rule023PowerOfArctanOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting_conditions_imply_b_add_c_sq_eq_zero E) (by decide)) fun E _ =>
      rubi05_03_07Rule023PowerOfArctanOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting_holds_of_laws _ _ (InterpretationLaws.complex_away_from_log_cut E).pow (inverseFunctionDerivativeLaws_complexAwayFromLogCut E) (ArctanDerivativeLaws.complex_away_from_log_cut E)

theorem rubi05_03_07Rule024PowerOfArccotOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_07Rule024PowerOfArccotOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting.heads rubi05_03_07Rule024PowerOfArccotOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_07Rule024PowerOfArccotOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting.heads], fun E _ =>
    rubi05_03_07Rule024PowerOfArccotOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting_holds_of_laws _ _ (PowerDerivativeLaws.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) (ArctanDerivativeLaws.real_with_heads E)⟩

theorem rubi05_03_07Rule024PowerOfArccotOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting_conditions_imply_b_add_c_sq_eq_zero (E : HeadInterpretation ℂ) (env : String → ℂ)
    (h : ∀ c ∈ rubi05_03_07Rule024PowerOfArccotOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting.conditions, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env c) :
    env "b" + env "c" ^ 2 = 0 := by
  have H := h (.eq (.app2 .add (.var "b") (.pow (.var "c") (.int 2))) (.int 0)) (by simp [rubi05_03_07Rule024PowerOfArccotOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting])
  simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, (PowerDerivativeLaws.complexWithHeads E).pow_two] using H

/-- Off the branch cuts, over ℂ. -/
theorem rubi05_03_07Rule024PowerOfArccotOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_07Rule024PowerOfArccotOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting.heads rubi05_03_07Rule024PowerOfArccotOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_07Rule024PowerOfArccotOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting.heads])
    (fun E _ => branchCutsAreThin_arctan_sqrt_inv (cs := rubi05_03_07Rule024PowerOfArccotOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting.conditions) (a := "a")
      (b := "b") (c := "c") (by decide) (by decide) (by decide)
      (rubi05_03_07Rule024PowerOfArccotOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting_conditions_imply_b_add_c_sq_eq_zero E) (by decide)) fun E _ =>
      rubi05_03_07Rule024PowerOfArccotOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting_holds_of_laws _ _ (InterpretationLaws.complex_away_from_log_cut E).pow (inverseFunctionDerivativeLaws_complexAwayFromLogCut E) (ArctanDerivativeLaws.complex_away_from_log_cut E)

end OSR.Rubi
