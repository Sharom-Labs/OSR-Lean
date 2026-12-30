module

public import OSR.Rubi.Chapter01.Section01_01_01_03.ProofsOfWrittenSquareRootNormalizations
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ComplexSquareRoots
import OSR.Toolkit.LinearCombination

@[expose] public section

/-! # Normalize affine radicals by a positive slope magnitude -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

private theorem complex_sqrt_div_positive (u : ℂ) {r : ℝ} (hr : 0 < r) :
    ((u / (r : ℂ) ∈ Complex.slitPlane ∨ u / (r : ℂ) = 0) ↔
      (u ∈ Complex.slitPlane ∨ u = 0)) ∧
    ComplexFunctions.sqrt (u / (r : ℂ)) =
      ComplexFunctions.sqrt u / ComplexFunctions.sqrt (r : ℂ) := by
  have hn : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have he : (r : ℂ) * (u / (r : ℂ)) = u := by field_simp
  have harg : (r : ℂ).arg + (u / (r : ℂ)).arg ∈ Set.Ioc (-Real.pi) Real.pi := by
    simpa [Complex.arg_ofReal_of_nonneg hr.le] using Complex.arg_mem_Ioc (u / (r : ℂ))
  have hm := Complex.mul_cpow harg (2⁻¹ : ℂ)
  rw [he] at hm
  refine ⟨?_, ?_⟩
  · conv_rhs => rw [← he]
    simp only [Complex.mem_slitPlane_iff, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, add_zero, mul_pos_iff_of_pos_left hr,
      ne_eq, hr.ne', mul_eq_zero, hn, false_or]
  · simp only [ComplexFunctions.sqrt]
    rw [hm, mul_div_cancel_left₀ _ (Complex.cpow_ne_zero_iff.mpr (Or.inl hn))]

namespace AffineRadicalSlopeMagnitude

def slopeMagnitude (d : String) : Expr := .app1 .abs (.var d)

def rootScale (d : String) : Expr := .app2 .root (slopeMagnitude d) (.int 2)

end AffineRadicalSlopeMagnitude

open AffineRadicalSlopeMagnitude

/-- Normalize one denominator radical by its nonzero affine slope's magnitude. -/
def rubi01_01_01_03Rule036OneOverProductOfLinearAndSqrtLinearAndFourthRootOfLinearRewritingAsPrintedBySlopeMagnitude : CalculusRule :=
  {rubi01_01_01_03Rule036OneOverProductOfLinearAndSqrtLinearAndFourthRootOfLinearRewritingAsPrinted with
    id := rubi01_01_01_03Rule036OneOverProductOfLinearAndSqrtLinearAndFourthRootOfLinearRewritingAsPrinted.id ++ "BySlopeMagnitude"
    result := .app2 .mul (.pow (rootScale "d") (.int (-1))) (.var "I1")
    integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .root (.app2 .div (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app1 .abs (.var "d"))) (.int 2))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .mul (.int 1) (.pow (.int 4) (.int (-1)))))) (.int (-1)))))]
    conditions := [.ne (.var "d") (.int 0)] }

/-- The normalized radical keeps the source's real sign and zero set. -/
theorem rubi01_01_01_03Rule036OneOverProductOfLinearAndSqrtLinearAndFourthRootOfLinearRewritingAsPrintedBySlopeMagnitude_holds_real :
    rubi01_01_01_03Rule036OneOverProductOfLinearAndSqrtLinearAndFourthRootOfLinearRewritingAsPrintedBySlopeMagnitude.HoldsForAllExponents .real := by
  refine InterpretationLaws.real.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  have hs : env "d" ≠ 0 := by
    simp only [rubi01_01_01_03Rule036OneOverProductOfLinearAndSqrtLinearAndFourthRootOfLinearRewritingAsPrintedBySlopeMagnitude, AllConditionsHold, ConditionHolds, TermIsDefined,
      exprValue, FieldInterpretation.real, Int.cast_zero, true_and] at hc
    tauto
  norm_num [rubi01_01_01_03Rule036OneOverProductOfLinearAndSqrtLinearAndFourthRootOfLinearRewritingAsPrintedBySlopeMagnitude, rubi01_01_01_03Rule036OneOverProductOfLinearAndSqrtLinearAndFourthRootOfLinearRewritingAsPrinted, rubi01_01_01_03Rule036OneOverProductOfLinearAndSqrtLinearAndFourthRootOfLinearRewriting, slopeMagnitude, rootScale,
    AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, Function.update,
    DefinedWithPowers, evalWithPowers, FieldInterpretation.real, PowerExtension.real,
    intValue?_eq_some_iff, hs, abs_pos.mpr hs, ne_of_gt (Real.sqrt_pos.mpr (abs_pos.mpr hs))] at hF ⊢
  have hD : 0 ≤ (env "c" + env "d" * x) / |env "d"| := div_nonneg (by tauto) (abs_nonneg _)
  refine ⟨⟨⟨hD, hF.1.2⟩, hF.2⟩, ?_⟩
  have hscale := (Real.sqrt_pos.mpr (abs_pos.mpr hs)).ne'
  generalize √|env "d"| = z at hscale ⊢
  field_simp [hscale]

/-- Positive real scaling preserves the principal square root and its cut. -/
theorem rubi01_01_01_03Rule036OneOverProductOfLinearAndSqrtLinearAndFourthRootOfLinearRewritingAsPrintedBySlopeMagnitude_holds_complex :
    rubi01_01_01_03Rule036OneOverProductOfLinearAndSqrtLinearAndFourthRootOfLinearRewritingAsPrintedBySlopeMagnitude.HoldsForAllExponents .complex := by
  apply CalculusRule.HoldsForAllExponents.of_off_all_cuts (by decide)
  refine InterpretationLaws.complex.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  have hs : env "d" ≠ 0 := by
    simp only [rubi01_01_01_03Rule036OneOverProductOfLinearAndSqrtLinearAndFourthRootOfLinearRewritingAsPrintedBySlopeMagnitude, AllConditionsHold, ConditionHolds, TermIsDefined,
      exprValue, FieldInterpretation.complex, Int.cast_zero, true_and] at hc
    tauto
  have hr := norm_pos_iff.mpr hs
  have hn : (‖env "d"‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hp : (‖env "d"‖ : ℂ) ∈ Complex.slitPlane := Complex.ofReal_mem_slitPlane.mpr hr
  have hz := (complex_sqrt_eq_zero (‖env "d"‖ : ℂ)).not.mpr hn
  obtain ⟨hD, hE⟩ := complex_sqrt_div_positive (env "c" + env "d" * x) hr
  norm_num [rubi01_01_01_03Rule036OneOverProductOfLinearAndSqrtLinearAndFourthRootOfLinearRewritingAsPrintedBySlopeMagnitude, rubi01_01_01_03Rule036OneOverProductOfLinearAndSqrtLinearAndFourthRootOfLinearRewritingAsPrinted, rubi01_01_01_03Rule036OneOverProductOfLinearAndSqrtLinearAndFourthRootOfLinearRewriting, slopeMagnitude, rootScale,
    AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, Function.update,
    DefinedWithPowers, evalWithPowers, FieldInterpretation.complex, PowerExtension.complex,
    intValue?_eq_some_iff, hp, hn, hz, Complex.cpow_neg_one] at hF ⊢
  simp [div_eq_zero_iff, hn] at hD
  simp only [hD, hE, div_eq_zero_iff, hz, or_false]
  refine ⟨hF, ?_⟩
  field_simp [hz]

/-- Normalize one denominator radical by its nonzero affine slope's magnitude. -/
def rubi01_01_01_03Rule038OneOverProductOfLinearAndSqrtLinearAndLinearToThreeFourthsRewritingAsPrintedBySlopeMagnitude : CalculusRule :=
  {rubi01_01_01_03Rule038OneOverProductOfLinearAndSqrtLinearAndLinearToThreeFourthsRewritingAsPrinted with
    id := rubi01_01_01_03Rule038OneOverProductOfLinearAndSqrtLinearAndLinearToThreeFourthsRewritingAsPrinted.id ++ "BySlopeMagnitude"
    result := .app2 .mul (.pow (rootScale "d") (.int (-1))) (.var "I1")
    integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .root (.app2 .div (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app1 .abs (.var "d"))) (.int 2))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .mul (.int 3) (.pow (.int 4) (.int (-1)))))) (.int (-1)))))]
    conditions := [.ne (.var "d") (.int 0)] }

/-- The normalized radical keeps the source's real sign and zero set. -/
theorem rubi01_01_01_03Rule038OneOverProductOfLinearAndSqrtLinearAndLinearToThreeFourthsRewritingAsPrintedBySlopeMagnitude_holds_real :
    rubi01_01_01_03Rule038OneOverProductOfLinearAndSqrtLinearAndLinearToThreeFourthsRewritingAsPrintedBySlopeMagnitude.HoldsForAllExponents .real := by
  refine InterpretationLaws.real.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  have hs : env "d" ≠ 0 := by
    simp only [rubi01_01_01_03Rule038OneOverProductOfLinearAndSqrtLinearAndLinearToThreeFourthsRewritingAsPrintedBySlopeMagnitude, AllConditionsHold, ConditionHolds, TermIsDefined,
      exprValue, FieldInterpretation.real, Int.cast_zero, true_and] at hc
    tauto
  norm_num [rubi01_01_01_03Rule038OneOverProductOfLinearAndSqrtLinearAndLinearToThreeFourthsRewritingAsPrintedBySlopeMagnitude, rubi01_01_01_03Rule038OneOverProductOfLinearAndSqrtLinearAndLinearToThreeFourthsRewritingAsPrinted, rubi01_01_01_03Rule038OneOverProductOfLinearAndSqrtLinearAndLinearToThreeFourthsRewriting, slopeMagnitude, rootScale,
    AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, Function.update,
    DefinedWithPowers, evalWithPowers, FieldInterpretation.real, PowerExtension.real,
    intValue?_eq_some_iff, hs, abs_pos.mpr hs, ne_of_gt (Real.sqrt_pos.mpr (abs_pos.mpr hs))] at hF ⊢
  have hD : 0 ≤ (env "c" + env "d" * x) / |env "d"| := div_nonneg (by tauto) (abs_nonneg _)
  refine ⟨⟨⟨hD, hF.1.2⟩, hF.2⟩, ?_⟩
  have hscale := (Real.sqrt_pos.mpr (abs_pos.mpr hs)).ne'
  generalize √|env "d"| = z at hscale ⊢
  field_simp [hscale]

/-- Positive real scaling preserves the principal square root and its cut. -/
theorem rubi01_01_01_03Rule038OneOverProductOfLinearAndSqrtLinearAndLinearToThreeFourthsRewritingAsPrintedBySlopeMagnitude_holds_complex :
    rubi01_01_01_03Rule038OneOverProductOfLinearAndSqrtLinearAndLinearToThreeFourthsRewritingAsPrintedBySlopeMagnitude.HoldsForAllExponents .complex := by
  apply CalculusRule.HoldsForAllExponents.of_off_all_cuts (by decide)
  refine InterpretationLaws.complex.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  have hs : env "d" ≠ 0 := by
    simp only [rubi01_01_01_03Rule038OneOverProductOfLinearAndSqrtLinearAndLinearToThreeFourthsRewritingAsPrintedBySlopeMagnitude, AllConditionsHold, ConditionHolds, TermIsDefined,
      exprValue, FieldInterpretation.complex, Int.cast_zero, true_and] at hc
    tauto
  have hr := norm_pos_iff.mpr hs
  have hn : (‖env "d"‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hp : (‖env "d"‖ : ℂ) ∈ Complex.slitPlane := Complex.ofReal_mem_slitPlane.mpr hr
  have hz := (complex_sqrt_eq_zero (‖env "d"‖ : ℂ)).not.mpr hn
  obtain ⟨hD, hE⟩ := complex_sqrt_div_positive (env "c" + env "d" * x) hr
  norm_num [rubi01_01_01_03Rule038OneOverProductOfLinearAndSqrtLinearAndLinearToThreeFourthsRewritingAsPrintedBySlopeMagnitude, rubi01_01_01_03Rule038OneOverProductOfLinearAndSqrtLinearAndLinearToThreeFourthsRewritingAsPrinted, rubi01_01_01_03Rule038OneOverProductOfLinearAndSqrtLinearAndLinearToThreeFourthsRewriting, slopeMagnitude, rootScale,
    AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, Function.update,
    DefinedWithPowers, evalWithPowers, FieldInterpretation.complex, PowerExtension.complex,
    intValue?_eq_some_iff, hp, hn, hz, Complex.cpow_neg_one] at hF ⊢
  simp [div_eq_zero_iff, hn] at hD
  simp only [hD, hE, div_eq_zero_iff, hz, or_false]
  refine ⟨hF, ?_⟩
  field_simp [hz]

/-- Normalize one denominator radical by its nonzero affine slope's magnitude. -/
def rubi01_01_01_03Rule041SqrtLinearOverProductOfSqrtXAndSqrtLinearRewritingAsPrintedBySlopeMagnitude : CalculusRule :=
  {rubi01_01_01_03Rule041SqrtLinearOverProductOfSqrtXAndSqrtLinearRewritingAsPrinted with
    id := rubi01_01_01_03Rule041SqrtLinearOverProductOfSqrtXAndSqrtLinearRewritingAsPrinted.id ++ "BySlopeMagnitude"
    result := .app2 .mul (.pow (rootScale "d") (.int (-1))) (.var "I1")
    integrals := [("I1", (.app2 .mul (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int 2)) (.pow (.app2 .mul (.app2 .root (.app2 .mul (.var "b") (.var "x")) (.int 2)) (.app2 .root (.app2 .div (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app1 .abs (.var "d"))) (.int 2))) (.int (-1)))))]
    conditions := [.ne (.var "d") (.int 0)] }

/-- The normalized radical keeps the source's real sign and zero set. -/
theorem rubi01_01_01_03Rule041SqrtLinearOverProductOfSqrtXAndSqrtLinearRewritingAsPrintedBySlopeMagnitude_holds_real :
    rubi01_01_01_03Rule041SqrtLinearOverProductOfSqrtXAndSqrtLinearRewritingAsPrintedBySlopeMagnitude.HoldsForAllExponents .real := by
  refine InterpretationLaws.real.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  have hs : env "d" ≠ 0 := by
    simp only [rubi01_01_01_03Rule041SqrtLinearOverProductOfSqrtXAndSqrtLinearRewritingAsPrintedBySlopeMagnitude, AllConditionsHold, ConditionHolds, TermIsDefined,
      exprValue, FieldInterpretation.real, Int.cast_zero, true_and] at hc
    tauto
  norm_num [rubi01_01_01_03Rule041SqrtLinearOverProductOfSqrtXAndSqrtLinearRewritingAsPrintedBySlopeMagnitude, rubi01_01_01_03Rule041SqrtLinearOverProductOfSqrtXAndSqrtLinearRewritingAsPrinted, rubi01_01_01_03Rule041SqrtLinearOverProductOfSqrtXAndSqrtLinearRewriting, slopeMagnitude, rootScale,
    AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, Function.update,
    DefinedWithPowers, evalWithPowers, FieldInterpretation.real, PowerExtension.real,
    intValue?_eq_some_iff, hs, abs_pos.mpr hs, ne_of_gt (Real.sqrt_pos.mpr (abs_pos.mpr hs))] at hF ⊢
  have hD : 0 ≤ (env "c" + env "d" * x) / |env "d"| := div_nonneg (by tauto) (abs_nonneg _)
  refine ⟨by tauto, ?_⟩
  have hscale := (Real.sqrt_pos.mpr (abs_pos.mpr hs)).ne'
  generalize √|env "d"| = z at hscale ⊢
  field_simp [hscale]

/-- Positive real scaling preserves the principal square root and its cut. -/
theorem rubi01_01_01_03Rule041SqrtLinearOverProductOfSqrtXAndSqrtLinearRewritingAsPrintedBySlopeMagnitude_holds_complex :
    rubi01_01_01_03Rule041SqrtLinearOverProductOfSqrtXAndSqrtLinearRewritingAsPrintedBySlopeMagnitude.HoldsForAllExponents .complex := by
  apply CalculusRule.HoldsForAllExponents.of_off_all_cuts (by decide)
  refine InterpretationLaws.complex.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  have hs : env "d" ≠ 0 := by
    simp only [rubi01_01_01_03Rule041SqrtLinearOverProductOfSqrtXAndSqrtLinearRewritingAsPrintedBySlopeMagnitude, AllConditionsHold, ConditionHolds, TermIsDefined,
      exprValue, FieldInterpretation.complex, Int.cast_zero, true_and] at hc
    tauto
  have hr := norm_pos_iff.mpr hs
  have hn : (‖env "d"‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hp : (‖env "d"‖ : ℂ) ∈ Complex.slitPlane := Complex.ofReal_mem_slitPlane.mpr hr
  have hz := (complex_sqrt_eq_zero (‖env "d"‖ : ℂ)).not.mpr hn
  obtain ⟨hD, hE⟩ := complex_sqrt_div_positive (env "c" + env "d" * x) hr
  norm_num [rubi01_01_01_03Rule041SqrtLinearOverProductOfSqrtXAndSqrtLinearRewritingAsPrintedBySlopeMagnitude, rubi01_01_01_03Rule041SqrtLinearOverProductOfSqrtXAndSqrtLinearRewritingAsPrinted, rubi01_01_01_03Rule041SqrtLinearOverProductOfSqrtXAndSqrtLinearRewriting, slopeMagnitude, rootScale,
    AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, Function.update,
    DefinedWithPowers, evalWithPowers, FieldInterpretation.complex, PowerExtension.complex,
    intValue?_eq_some_iff, hp, hn, hz, Complex.cpow_neg_one] at hF ⊢
  simp [div_eq_zero_iff, hn] at hD
  simp only [hD, hE, div_eq_zero_iff, hz, or_false]
  refine ⟨hF, ?_⟩
  field_simp [hz]

/-- Normalize one denominator radical by its nonzero affine slope's magnitude. -/
def rubi01_01_01_03Rule045SqrtLinearOverTwoSqrtsOfLinearRewritingAsPrintedBySlopeMagnitude : CalculusRule :=
  {rubi01_01_01_03Rule045SqrtLinearOverTwoSqrtsOfLinearRewritingAsPrinted with
    id := rubi01_01_01_03Rule045SqrtLinearOverTwoSqrtsOfLinearRewritingAsPrinted.id ++ "BySlopeMagnitude"
    result := .app2 .mul (.pow (rootScale "d") (.int (-1))) (.var "I1")
    integrals := [("I1", (.app2 .mul (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int 2)) (.pow (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int 2)) (.app2 .root (.app2 .div (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app1 .abs (.var "d"))) (.int 2))) (.int (-1)))))]
    conditions := [.ne (.var "d") (.int 0)] }

/-- The normalized radical keeps the source's real sign and zero set. -/
theorem rubi01_01_01_03Rule045SqrtLinearOverTwoSqrtsOfLinearRewritingAsPrintedBySlopeMagnitude_holds_real :
    rubi01_01_01_03Rule045SqrtLinearOverTwoSqrtsOfLinearRewritingAsPrintedBySlopeMagnitude.HoldsForAllExponents .real := by
  refine InterpretationLaws.real.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  have hs : env "d" ≠ 0 := by
    simp only [rubi01_01_01_03Rule045SqrtLinearOverTwoSqrtsOfLinearRewritingAsPrintedBySlopeMagnitude, AllConditionsHold, ConditionHolds, TermIsDefined,
      exprValue, FieldInterpretation.real, Int.cast_zero, true_and] at hc
    tauto
  norm_num [rubi01_01_01_03Rule045SqrtLinearOverTwoSqrtsOfLinearRewritingAsPrintedBySlopeMagnitude, rubi01_01_01_03Rule045SqrtLinearOverTwoSqrtsOfLinearRewritingAsPrinted, rubi01_01_01_03Rule045SqrtLinearOverTwoSqrtsOfLinearRewriting, slopeMagnitude, rootScale,
    AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, Function.update,
    DefinedWithPowers, evalWithPowers, FieldInterpretation.real, PowerExtension.real,
    intValue?_eq_some_iff, hs, abs_pos.mpr hs, ne_of_gt (Real.sqrt_pos.mpr (abs_pos.mpr hs))] at hF ⊢
  have hD : 0 ≤ (env "c" + env "d" * x) / |env "d"| := div_nonneg (by tauto) (abs_nonneg _)
  refine ⟨by tauto, ?_⟩
  have hscale := (Real.sqrt_pos.mpr (abs_pos.mpr hs)).ne'
  generalize √|env "d"| = z at hscale ⊢
  field_simp [hscale]

/-- Positive real scaling preserves the principal square root and its cut. -/
theorem rubi01_01_01_03Rule045SqrtLinearOverTwoSqrtsOfLinearRewritingAsPrintedBySlopeMagnitude_holds_complex :
    rubi01_01_01_03Rule045SqrtLinearOverTwoSqrtsOfLinearRewritingAsPrintedBySlopeMagnitude.HoldsForAllExponents .complex := by
  apply CalculusRule.HoldsForAllExponents.of_off_all_cuts (by decide)
  refine InterpretationLaws.complex.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  have hs : env "d" ≠ 0 := by
    simp only [rubi01_01_01_03Rule045SqrtLinearOverTwoSqrtsOfLinearRewritingAsPrintedBySlopeMagnitude, AllConditionsHold, ConditionHolds, TermIsDefined,
      exprValue, FieldInterpretation.complex, Int.cast_zero, true_and] at hc
    tauto
  have hr := norm_pos_iff.mpr hs
  have hn : (‖env "d"‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hp : (‖env "d"‖ : ℂ) ∈ Complex.slitPlane := Complex.ofReal_mem_slitPlane.mpr hr
  have hz := (complex_sqrt_eq_zero (‖env "d"‖ : ℂ)).not.mpr hn
  obtain ⟨hD, hE⟩ := complex_sqrt_div_positive (env "c" + env "d" * x) hr
  norm_num [rubi01_01_01_03Rule045SqrtLinearOverTwoSqrtsOfLinearRewritingAsPrintedBySlopeMagnitude, rubi01_01_01_03Rule045SqrtLinearOverTwoSqrtsOfLinearRewritingAsPrinted, rubi01_01_01_03Rule045SqrtLinearOverTwoSqrtsOfLinearRewriting, slopeMagnitude, rootScale,
    AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, Function.update,
    DefinedWithPowers, evalWithPowers, FieldInterpretation.complex, PowerExtension.complex,
    intValue?_eq_some_iff, hp, hn, hz, Complex.cpow_neg_one] at hF ⊢
  simp [div_eq_zero_iff, hn] at hD
  simp only [hD, hE, div_eq_zero_iff, hz, or_false]
  refine ⟨hF, ?_⟩
  field_simp [hz]

/-- Normalize one denominator radical by its nonzero affine slope's magnitude. -/
def rubi01_01_01_03Rule048OneOverProductOfSqrtXAndTwoSqrtsOfLinearRewritingAsPrintedBySlopeMagnitude : CalculusRule :=
  {rubi01_01_01_03Rule048OneOverProductOfSqrtXAndTwoSqrtsOfLinearRewritingAsPrinted with
    id := rubi01_01_01_03Rule048OneOverProductOfSqrtXAndTwoSqrtsOfLinearRewritingAsPrinted.id ++ "BySlopeMagnitude"
    result := .app2 .mul (.pow (rootScale "d") (.int (-1))) (.var "I1")
    integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.app2 .mul (.var "b") (.var "x")) (.int 2)) (.app2 .root (.app2 .div (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app1 .abs (.var "d"))) (.int 2))) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int 2))) (.int (-1)))))]
    conditions := [.ne (.var "d") (.int 0)] }

/-- The normalized radical keeps the source's real sign and zero set. -/
theorem rubi01_01_01_03Rule048OneOverProductOfSqrtXAndTwoSqrtsOfLinearRewritingAsPrintedBySlopeMagnitude_holds_real :
    rubi01_01_01_03Rule048OneOverProductOfSqrtXAndTwoSqrtsOfLinearRewritingAsPrintedBySlopeMagnitude.HoldsForAllExponents .real := by
  refine InterpretationLaws.real.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  have hs : env "d" ≠ 0 := by
    simp only [rubi01_01_01_03Rule048OneOverProductOfSqrtXAndTwoSqrtsOfLinearRewritingAsPrintedBySlopeMagnitude, AllConditionsHold, ConditionHolds, TermIsDefined,
      exprValue, FieldInterpretation.real, Int.cast_zero, true_and] at hc
    tauto
  norm_num [rubi01_01_01_03Rule048OneOverProductOfSqrtXAndTwoSqrtsOfLinearRewritingAsPrintedBySlopeMagnitude, rubi01_01_01_03Rule048OneOverProductOfSqrtXAndTwoSqrtsOfLinearRewritingAsPrinted, rubi01_01_01_03Rule048OneOverProductOfSqrtXAndTwoSqrtsOfLinearRewriting, slopeMagnitude, rootScale,
    AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, Function.update,
    DefinedWithPowers, evalWithPowers, FieldInterpretation.real, PowerExtension.real,
    intValue?_eq_some_iff, hs, abs_pos.mpr hs, ne_of_gt (Real.sqrt_pos.mpr (abs_pos.mpr hs))] at hF ⊢
  have hD : 0 ≤ (env "c" + env "d" * x) / |env "d"| := div_nonneg (by tauto) (abs_nonneg _)
  refine ⟨by tauto, ?_⟩
  have hscale := (Real.sqrt_pos.mpr (abs_pos.mpr hs)).ne'
  generalize √|env "d"| = z at hscale ⊢
  field_simp [hscale]

/-- Positive real scaling preserves the principal square root and its cut. -/
theorem rubi01_01_01_03Rule048OneOverProductOfSqrtXAndTwoSqrtsOfLinearRewritingAsPrintedBySlopeMagnitude_holds_complex :
    rubi01_01_01_03Rule048OneOverProductOfSqrtXAndTwoSqrtsOfLinearRewritingAsPrintedBySlopeMagnitude.HoldsForAllExponents .complex := by
  apply CalculusRule.HoldsForAllExponents.of_off_all_cuts (by decide)
  refine InterpretationLaws.complex.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  have hs : env "d" ≠ 0 := by
    simp only [rubi01_01_01_03Rule048OneOverProductOfSqrtXAndTwoSqrtsOfLinearRewritingAsPrintedBySlopeMagnitude, AllConditionsHold, ConditionHolds, TermIsDefined,
      exprValue, FieldInterpretation.complex, Int.cast_zero, true_and] at hc
    tauto
  have hr := norm_pos_iff.mpr hs
  have hn : (‖env "d"‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hp : (‖env "d"‖ : ℂ) ∈ Complex.slitPlane := Complex.ofReal_mem_slitPlane.mpr hr
  have hz := (complex_sqrt_eq_zero (‖env "d"‖ : ℂ)).not.mpr hn
  obtain ⟨hD, hE⟩ := complex_sqrt_div_positive (env "c" + env "d" * x) hr
  norm_num [rubi01_01_01_03Rule048OneOverProductOfSqrtXAndTwoSqrtsOfLinearRewritingAsPrintedBySlopeMagnitude, rubi01_01_01_03Rule048OneOverProductOfSqrtXAndTwoSqrtsOfLinearRewritingAsPrinted, rubi01_01_01_03Rule048OneOverProductOfSqrtXAndTwoSqrtsOfLinearRewriting, slopeMagnitude, rootScale,
    AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, Function.update,
    DefinedWithPowers, evalWithPowers, FieldInterpretation.complex, PowerExtension.complex,
    intValue?_eq_some_iff, hp, hn, hz, Complex.cpow_neg_one] at hF ⊢
  simp [div_eq_zero_iff, hn] at hD
  simp only [hD, hE, div_eq_zero_iff, hz, or_false]
  refine ⟨hF, ?_⟩
  field_simp [hz]

/-- Normalize one denominator radical by its nonzero affine slope's magnitude. -/
def rubi01_01_01_03Rule053OneOverThreeSqrtsOfLinearRewritingAsPrintedBySlopeMagnitude : CalculusRule :=
  {rubi01_01_01_03Rule053OneOverThreeSqrtsOfLinearRewritingAsPrinted with
    id := rubi01_01_01_03Rule053OneOverThreeSqrtsOfLinearRewritingAsPrinted.id ++ "BySlopeMagnitude"
    result := .app2 .mul (.pow (rootScale "d") (.int (-1))) (.var "I1")
    integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int 2)) (.app2 .root (.app2 .div (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app1 .abs (.var "d"))) (.int 2))) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int 2))) (.int (-1)))))]
    conditions := [.ne (.var "d") (.int 0)] }

/-- The normalized radical keeps the source's real sign and zero set. -/
theorem rubi01_01_01_03Rule053OneOverThreeSqrtsOfLinearRewritingAsPrintedBySlopeMagnitude_holds_real :
    rubi01_01_01_03Rule053OneOverThreeSqrtsOfLinearRewritingAsPrintedBySlopeMagnitude.HoldsForAllExponents .real := by
  refine InterpretationLaws.real.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  have hs : env "d" ≠ 0 := by
    simp only [rubi01_01_01_03Rule053OneOverThreeSqrtsOfLinearRewritingAsPrintedBySlopeMagnitude, AllConditionsHold, ConditionHolds, TermIsDefined,
      exprValue, FieldInterpretation.real, Int.cast_zero, true_and] at hc
    tauto
  norm_num [rubi01_01_01_03Rule053OneOverThreeSqrtsOfLinearRewritingAsPrintedBySlopeMagnitude, rubi01_01_01_03Rule053OneOverThreeSqrtsOfLinearRewritingAsPrinted, rubi01_01_01_03Rule053OneOverThreeSqrtsOfLinearRewriting, slopeMagnitude, rootScale,
    AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, Function.update,
    DefinedWithPowers, evalWithPowers, FieldInterpretation.real, PowerExtension.real,
    intValue?_eq_some_iff, hs, abs_pos.mpr hs, ne_of_gt (Real.sqrt_pos.mpr (abs_pos.mpr hs))] at hF ⊢
  have hD : 0 ≤ (env "c" + env "d" * x) / |env "d"| := div_nonneg (by tauto) (abs_nonneg _)
  refine ⟨by tauto, ?_⟩
  have hscale := (Real.sqrt_pos.mpr (abs_pos.mpr hs)).ne'
  generalize √|env "d"| = z at hscale ⊢
  field_simp [hscale]

/-- Positive real scaling preserves the principal square root and its cut. -/
theorem rubi01_01_01_03Rule053OneOverThreeSqrtsOfLinearRewritingAsPrintedBySlopeMagnitude_holds_complex :
    rubi01_01_01_03Rule053OneOverThreeSqrtsOfLinearRewritingAsPrintedBySlopeMagnitude.HoldsForAllExponents .complex := by
  apply CalculusRule.HoldsForAllExponents.of_off_all_cuts (by decide)
  refine InterpretationLaws.complex.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  have hs : env "d" ≠ 0 := by
    simp only [rubi01_01_01_03Rule053OneOverThreeSqrtsOfLinearRewritingAsPrintedBySlopeMagnitude, AllConditionsHold, ConditionHolds, TermIsDefined,
      exprValue, FieldInterpretation.complex, Int.cast_zero, true_and] at hc
    tauto
  have hr := norm_pos_iff.mpr hs
  have hn : (‖env "d"‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hp : (‖env "d"‖ : ℂ) ∈ Complex.slitPlane := Complex.ofReal_mem_slitPlane.mpr hr
  have hz := (complex_sqrt_eq_zero (‖env "d"‖ : ℂ)).not.mpr hn
  obtain ⟨hD, hE⟩ := complex_sqrt_div_positive (env "c" + env "d" * x) hr
  norm_num [rubi01_01_01_03Rule053OneOverThreeSqrtsOfLinearRewritingAsPrintedBySlopeMagnitude, rubi01_01_01_03Rule053OneOverThreeSqrtsOfLinearRewritingAsPrinted, rubi01_01_01_03Rule053OneOverThreeSqrtsOfLinearRewriting, slopeMagnitude, rootScale,
    AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, Function.update,
    DefinedWithPowers, evalWithPowers, FieldInterpretation.complex, PowerExtension.complex,
    intValue?_eq_some_iff, hp, hn, hz, Complex.cpow_neg_one] at hF ⊢
  simp [div_eq_zero_iff, hn] at hD
  simp only [hD, hE, div_eq_zero_iff, hz, or_false]
  refine ⟨hF, ?_⟩
  field_simp [hz]

/-- Normalize one denominator radical by its nonzero affine slope's magnitude. -/
def rubi01_01_01_03Rule054OneOverThreeSqrtsOfLinearRewritingAsPrintedBySlopeMagnitude : CalculusRule :=
  {rubi01_01_01_03Rule054OneOverThreeSqrtsOfLinearRewritingAsPrinted with
    id := rubi01_01_01_03Rule054OneOverThreeSqrtsOfLinearRewritingAsPrinted.id ++ "BySlopeMagnitude"
    result := .app2 .mul (.pow (rootScale "f") (.int (-1))) (.var "I1")
    integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2))) (.app2 .root (.app2 .div (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app1 .abs (.var "f"))) (.int 2))) (.int (-1)))))]
    conditions := [.ne (.var "f") (.int 0)] }

/-- The normalized radical keeps the source's real sign and zero set. -/
theorem rubi01_01_01_03Rule054OneOverThreeSqrtsOfLinearRewritingAsPrintedBySlopeMagnitude_holds_real :
    rubi01_01_01_03Rule054OneOverThreeSqrtsOfLinearRewritingAsPrintedBySlopeMagnitude.HoldsForAllExponents .real := by
  refine InterpretationLaws.real.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  have hs : env "f" ≠ 0 := by
    simp only [rubi01_01_01_03Rule054OneOverThreeSqrtsOfLinearRewritingAsPrintedBySlopeMagnitude, AllConditionsHold, ConditionHolds, TermIsDefined,
      exprValue, FieldInterpretation.real, Int.cast_zero, true_and] at hc
    tauto
  norm_num [rubi01_01_01_03Rule054OneOverThreeSqrtsOfLinearRewritingAsPrintedBySlopeMagnitude, rubi01_01_01_03Rule054OneOverThreeSqrtsOfLinearRewritingAsPrinted, rubi01_01_01_03Rule054OneOverThreeSqrtsOfLinearRewriting, slopeMagnitude, rootScale,
    AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, Function.update,
    DefinedWithPowers, evalWithPowers, FieldInterpretation.real, PowerExtension.real,
    intValue?_eq_some_iff, hs, abs_pos.mpr hs, ne_of_gt (Real.sqrt_pos.mpr (abs_pos.mpr hs))] at hF ⊢
  have hD : 0 ≤ (env "e" + env "f" * x) / |env "f"| := div_nonneg (by tauto) (abs_nonneg _)
  refine ⟨by tauto, ?_⟩
  have hscale := (Real.sqrt_pos.mpr (abs_pos.mpr hs)).ne'
  generalize √|env "f"| = z at hscale ⊢
  field_simp [hscale]

/-- Positive real scaling preserves the principal square root and its cut. -/
theorem rubi01_01_01_03Rule054OneOverThreeSqrtsOfLinearRewritingAsPrintedBySlopeMagnitude_holds_complex :
    rubi01_01_01_03Rule054OneOverThreeSqrtsOfLinearRewritingAsPrintedBySlopeMagnitude.HoldsForAllExponents .complex := by
  apply CalculusRule.HoldsForAllExponents.of_off_all_cuts (by decide)
  refine InterpretationLaws.complex.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  have hs : env "f" ≠ 0 := by
    simp only [rubi01_01_01_03Rule054OneOverThreeSqrtsOfLinearRewritingAsPrintedBySlopeMagnitude, AllConditionsHold, ConditionHolds, TermIsDefined,
      exprValue, FieldInterpretation.complex, Int.cast_zero, true_and] at hc
    tauto
  have hr := norm_pos_iff.mpr hs
  have hn : (‖env "f"‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hp : (‖env "f"‖ : ℂ) ∈ Complex.slitPlane := Complex.ofReal_mem_slitPlane.mpr hr
  have hz := (complex_sqrt_eq_zero (‖env "f"‖ : ℂ)).not.mpr hn
  obtain ⟨hD, hE⟩ := complex_sqrt_div_positive (env "e" + env "f" * x) hr
  norm_num [rubi01_01_01_03Rule054OneOverThreeSqrtsOfLinearRewritingAsPrintedBySlopeMagnitude, rubi01_01_01_03Rule054OneOverThreeSqrtsOfLinearRewritingAsPrinted, rubi01_01_01_03Rule054OneOverThreeSqrtsOfLinearRewriting, slopeMagnitude, rootScale,
    AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, Function.update,
    DefinedWithPowers, evalWithPowers, FieldInterpretation.complex, PowerExtension.complex,
    intValue?_eq_some_iff, hp, hn, hz, Complex.cpow_neg_one] at hF ⊢
  simp [div_eq_zero_iff, hn] at hD
  simp only [hD, hE, div_eq_zero_iff, hz, or_false]
  refine ⟨hF, ?_⟩
  field_simp [hz]

end OSR.Rubi
