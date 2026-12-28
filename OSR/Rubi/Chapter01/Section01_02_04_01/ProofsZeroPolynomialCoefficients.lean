module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_04_01.StatedLocallyConstantFactor
public import OSR.Toolkit.ZeroPolynomialCoefficients
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ComplexSquareRoots
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

/-! # Power rewritings when the extra polynomial coefficients vanish -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Drop the two zero-coefficient terms without splitting any principal powers. -/
def rubi01_02_04_01Rule003SqrtOfXPowerSumRewritingZeroCoefficients : CalculusRule :=
  { rubi01_02_04_01Rule003SqrtOfXPowerSumRewriting with
    id := "integration.rubi01_02_04_01Rule003SqrtOfXPowerSumRewritingZeroCoefficients"
    result := (.var "I1")
    integrals := [("I1", (.app2 .root (.app2 .mul (.var "a") (.pow (.var "x") (.var "q"))) (.int 2)))]
    offCutComplex := []
    description := "Rewrite with two zero polynomial coefficients"
    conditions := [.eq (.var "b") (.int 0), .eq (.var "c") (.int 0)] }

noncomputable def rubi01_02_04_01Rule003SqrtOfXPowerSumRewritingZeroCoefficients.heads : List HeadSemantics := []

theorem rubi01_02_04_01Rule003SqrtOfXPowerSumRewritingZeroCoefficients_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_04_01Rule003SqrtOfXPowerSumRewritingZeroCoefficients.heads rubi01_02_04_01Rule003SqrtOfXPowerSumRewritingZeroCoefficients .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_04_01Rule003SqrtOfXPowerSumRewritingZeroCoefficients.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.complexWithHeads E).reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_04_01Rule003SqrtOfXPowerSumRewritingZeroCoefficients, rubi01_02_04_01Rule003SqrtOfXPowerSumRewriting] at hc hF ⊢
  read_rule at hc hF ⊢
  simp only [hc.1, hc.2, zero_mul, add_zero, one_mul] at hF ⊢
  simp [assignmentWithIntegrals, exprValue, evalWithPowers, evalArgumentsWithPowers, (InterpretationLaws.complexWithHeads E).pow.pow_neg_one] at hF ⊢
  tauto

theorem rubi01_02_04_01Rule003SqrtOfXPowerSumRewritingZeroCoefficients_instance : ZeroPolynomialCoefficientsInstance rubi01_02_04_01Rule003SqrtOfXPowerSumRewritingZeroCoefficients rubi01_02_04_01Rule003SqrtOfXPowerSumRewriting false := by
  refine ⟨?_, ?_, ?_⟩
  · integral_cut_point_values [rubi01_02_04_01Rule003SqrtOfXPowerSumRewritingZeroCoefficients, rubi01_02_04_01Rule003SqrtOfXPowerSumRewriting]
    norm_num [zeroPolynomialCoefficientsEnv]
  · filter_upwards [Complex.continuous_re.continuousAt.eventually (lt_mem_nhds (by norm_num : 0 < (1 : ℂ).re))] with x hx
    integral_cut_point_values [rubi01_02_04_01Rule003SqrtOfXPowerSumRewritingZeroCoefficients, rubi01_02_04_01Rule003SqrtOfXPowerSumRewriting]
    norm_num [zeroPolynomialCoefficientsEnv, Complex.cpow_one, Complex.ext_iff]
    have h2 : intValue? (2 : ℂ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
    tauto
  · integral_cut_point_values [rubi01_02_04_01Rule003SqrtOfXPowerSumRewritingZeroCoefficients, rubi01_02_04_01Rule003SqrtOfXPowerSumRewriting]
    norm_num [zeroPolynomialCoefficientsEnv]

/-- Drop the two zero-coefficient terms without splitting any principal powers. -/
def rubi01_02_04_01Rule005OneOverSqrtOfXPowerSumRewritingZeroCoefficients : CalculusRule :=
  { rubi01_02_04_01Rule005OneOverSqrtOfXPowerSumRewriting with
    id := "integration.rubi01_02_04_01Rule005OneOverSqrtOfXPowerSumRewritingZeroCoefficients"
    result := (.var "I1")
    integrals := [("I1", (.pow (.app2 .root (.app2 .mul (.var "a") (.pow (.var "x") (.var "q"))) (.int 2)) (.int (-1))))]
    offCutComplex := []
    description := "Rewrite with two zero polynomial coefficients"
    conditions := [.eq (.var "b") (.int 0), .eq (.var "c") (.int 0)] }

noncomputable def rubi01_02_04_01Rule005OneOverSqrtOfXPowerSumRewritingZeroCoefficients.heads : List HeadSemantics := []

theorem rubi01_02_04_01Rule005OneOverSqrtOfXPowerSumRewritingZeroCoefficients_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_04_01Rule005OneOverSqrtOfXPowerSumRewritingZeroCoefficients.heads rubi01_02_04_01Rule005OneOverSqrtOfXPowerSumRewritingZeroCoefficients .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_04_01Rule005OneOverSqrtOfXPowerSumRewritingZeroCoefficients.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.complexWithHeads E).reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_04_01Rule005OneOverSqrtOfXPowerSumRewritingZeroCoefficients, rubi01_02_04_01Rule005OneOverSqrtOfXPowerSumRewriting] at hc hF ⊢
  read_rule at hc hF ⊢
  simp only [hc.1, hc.2, zero_mul, add_zero, one_mul] at hF ⊢
  simp [assignmentWithIntegrals, exprValue, evalWithPowers, evalArgumentsWithPowers, (InterpretationLaws.complexWithHeads E).pow.pow_neg_one] at hF ⊢
  tauto

theorem rubi01_02_04_01Rule005OneOverSqrtOfXPowerSumRewritingZeroCoefficients_instance : ZeroPolynomialCoefficientsInstance rubi01_02_04_01Rule005OneOverSqrtOfXPowerSumRewritingZeroCoefficients rubi01_02_04_01Rule005OneOverSqrtOfXPowerSumRewriting false := by
  refine ⟨?_, ?_, ?_⟩
  · integral_cut_point_values [rubi01_02_04_01Rule005OneOverSqrtOfXPowerSumRewritingZeroCoefficients, rubi01_02_04_01Rule005OneOverSqrtOfXPowerSumRewriting]
    norm_num [zeroPolynomialCoefficientsEnv]
  · filter_upwards [Complex.continuous_re.continuousAt.eventually (lt_mem_nhds (by norm_num : 0 < (1 : ℂ).re))] with x hx
    integral_cut_point_values [rubi01_02_04_01Rule005OneOverSqrtOfXPowerSumRewritingZeroCoefficients, rubi01_02_04_01Rule005OneOverSqrtOfXPowerSumRewriting]
    norm_num [zeroPolynomialCoefficientsEnv, Complex.cpow_one, Complex.ext_iff]
    have h2 : intValue? (2 : ℂ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
    have hs : ComplexFunctions.sqrt x ≠ 0 := (complex_sqrt_eq_zero x).not.mpr
      ((Complex.slitPlane_ne_zero) (Or.inl hx))
    have hs0 : (ComplexFunctions.sqrt x).re = 0 → (ComplexFunctions.sqrt x).im ≠ 0 :=
      fun hr hi => hs (Complex.ext (by simpa using hr) (by simpa using hi))
    tauto
  · integral_cut_point_values [rubi01_02_04_01Rule005OneOverSqrtOfXPowerSumRewritingZeroCoefficients, rubi01_02_04_01Rule005OneOverSqrtOfXPowerSumRewriting]
    norm_num [zeroPolynomialCoefficientsEnv]

/-- Drop the two zero-coefficient terms without splitting any principal powers. -/
def rubi01_02_04_01Rule008PowerOfXPowerSumRewritingZeroCoefficients : CalculusRule :=
  { rubi01_02_04_01Rule008PowerOfXPowerSumRewriting with
    id := "integration.rubi01_02_04_01Rule008PowerOfXPowerSumRewritingZeroCoefficients"
    result := (.var "I1")
    integrals := [("I1", (.pow (.app2 .mul (.var "a") (.pow (.var "x") (.var "q"))) (.var "p")))]
    offCutComplex := []
    description := "Rewrite with two zero polynomial coefficients"
    conditions := [.eq (.var "b") (.int 0), .eq (.var "c") (.int 0)] }

noncomputable def rubi01_02_04_01Rule008PowerOfXPowerSumRewritingZeroCoefficients.heads : List HeadSemantics := []

theorem rubi01_02_04_01Rule008PowerOfXPowerSumRewritingZeroCoefficients_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_04_01Rule008PowerOfXPowerSumRewritingZeroCoefficients.heads rubi01_02_04_01Rule008PowerOfXPowerSumRewritingZeroCoefficients .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_04_01Rule008PowerOfXPowerSumRewritingZeroCoefficients.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.complexWithHeads E).reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_04_01Rule008PowerOfXPowerSumRewritingZeroCoefficients, rubi01_02_04_01Rule008PowerOfXPowerSumRewriting] at hc hF ⊢
  read_rule at hc hF ⊢
  simp only [hc.1, hc.2, zero_mul, add_zero, one_mul] at hF ⊢
  simp [assignmentWithIntegrals, exprValue, evalWithPowers, evalArgumentsWithPowers, (InterpretationLaws.complexWithHeads E).pow.pow_neg_one] at hF ⊢
  tauto

theorem rubi01_02_04_01Rule008PowerOfXPowerSumRewritingZeroCoefficients_instance : ZeroPolynomialCoefficientsInstance rubi01_02_04_01Rule008PowerOfXPowerSumRewritingZeroCoefficients rubi01_02_04_01Rule008PowerOfXPowerSumRewriting false := by
  refine ⟨?_, ?_, ?_⟩
  · integral_cut_point_values [rubi01_02_04_01Rule008PowerOfXPowerSumRewritingZeroCoefficients, rubi01_02_04_01Rule008PowerOfXPowerSumRewriting]
    norm_num [zeroPolynomialCoefficientsEnv]
  · filter_upwards [Complex.continuous_re.continuousAt.eventually (lt_mem_nhds (by norm_num : 0 < (1 : ℂ).re))] with x hx
    integral_cut_point_values [rubi01_02_04_01Rule008PowerOfXPowerSumRewritingZeroCoefficients, rubi01_02_04_01Rule008PowerOfXPowerSumRewriting]
    norm_num [zeroPolynomialCoefficientsEnv, Complex.cpow_one, Complex.ext_iff]
    tauto
  · integral_cut_point_values [rubi01_02_04_01Rule008PowerOfXPowerSumRewritingZeroCoefficients, rubi01_02_04_01Rule008PowerOfXPowerSumRewriting]
    norm_num [zeroPolynomialCoefficientsEnv]

end OSR.Rubi
