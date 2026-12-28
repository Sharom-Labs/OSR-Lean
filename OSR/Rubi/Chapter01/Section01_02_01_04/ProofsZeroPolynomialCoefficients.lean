module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_04.StatedLocallyConstantFactor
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
def rubi01_02_01_04Rule003TwoQuadraticPowersRewritingZeroCoefficients : CalculusRule :=
  { rubi01_02_01_04Rule003TwoQuadraticPowersRewriting with
    id := "integration.rubi01_02_01_04Rule003TwoQuadraticPowersRewritingZeroCoefficients"
    result := (.app2 .mul (.pow (.var "a") (.var "p")) (.var "I1"))
    integrals := [("I1", (.pow (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.var "q")))]
    offCutComplex := []
    description := "Rewrite with two zero polynomial coefficients"
    conditions := [.eq (.var "b") (.int 0), .eq (.var "c") (.int 0)] }

noncomputable def rubi01_02_01_04Rule003TwoQuadraticPowersRewritingZeroCoefficients.heads : List HeadSemantics := []

theorem rubi01_02_01_04Rule003TwoQuadraticPowersRewritingZeroCoefficients_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_04Rule003TwoQuadraticPowersRewritingZeroCoefficients.heads rubi01_02_01_04Rule003TwoQuadraticPowersRewritingZeroCoefficients .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_04Rule003TwoQuadraticPowersRewritingZeroCoefficients.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.complexWithHeads E).reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_04Rule003TwoQuadraticPowersRewritingZeroCoefficients, rubi01_02_01_04Rule003TwoQuadraticPowersRewriting] at hc hF ⊢
  read_rule at hc hF ⊢
  simp only [hc.1, hc.2, zero_mul, add_zero, one_mul] at hF ⊢
  simp [assignmentWithIntegrals, exprValue, evalWithPowers, evalArgumentsWithPowers, (InterpretationLaws.complexWithHeads E).pow.pow_neg_one] at hF ⊢
  tauto

theorem rubi01_02_01_04Rule003TwoQuadraticPowersRewritingZeroCoefficients_instance : ZeroPolynomialCoefficientsInstance rubi01_02_01_04Rule003TwoQuadraticPowersRewritingZeroCoefficients rubi01_02_01_04Rule003TwoQuadraticPowersRewriting true := by
  refine ⟨?_, ?_, ?_⟩
  · integral_cut_point_values [rubi01_02_01_04Rule003TwoQuadraticPowersRewritingZeroCoefficients, rubi01_02_01_04Rule003TwoQuadraticPowersRewriting]
    norm_num [zeroPolynomialCoefficientsEnv]
  · filter_upwards [Complex.continuous_re.continuousAt.eventually (lt_mem_nhds (by norm_num : 0 < (1 : ℂ).re))] with x hx
    integral_cut_point_values [rubi01_02_01_04Rule003TwoQuadraticPowersRewritingZeroCoefficients, rubi01_02_01_04Rule003TwoQuadraticPowersRewriting]
    norm_num [zeroPolynomialCoefficientsEnv, Complex.cpow_one, Complex.ext_iff]
  · integral_cut_point_values [rubi01_02_01_04Rule003TwoQuadraticPowersRewritingZeroCoefficients, rubi01_02_01_04Rule003TwoQuadraticPowersRewriting]
    norm_num [zeroPolynomialCoefficientsEnv]

end OSR.Rubi
