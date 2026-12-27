module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_05.StatedRules013To016
public import OSR.Toolkit.ReciprocalCutInstances
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.SubstitutionDomain
import OSR.Toolkit.ZeroOrderArctangent

@[expose] public section
noncomputable section

/-! # Constant inverse-tangent factors over a binomial -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- A nonreal angle argument with defined inverse tangent and unit binomial parameters. -/
def constantLinearAngleEnv (cot : Bool) (s : String) : ℂ :=
  if s = "b" then 0 else if s = "a" then if cot then (1 + Complex.I)⁻¹ else 1 + Complex.I else 1

/-- With zero slope there is no need for the complex logarithm expansion. -/
def rubi05_03_05Rule013ArctanOfLinearOverBinomialExpansionConstantArgument : CalculusRule :=
  { rubi05_03_05Rule013ArctanOfLinearOverBinomialExpansion with
    id := "integration.rubi05_03_05Rule013ArctanOfLinearOverBinomialExpansionConstantArgument"
    result := .app2 .mul (.app1 .arctan (.var "a")) (.var "I1")
    integrals := [("I1", (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.int (-1))))]
    offCutComplex := []
    description := "Factor a constant inverse tangent out of the reciprocal binomial integral"
    conditions := [.eq (.var "b") (.int 0)] }

noncomputable def rubi05_03_05Rule013ArctanOfLinearOverBinomialExpansionConstantArgument.heads : List HeadSemantics := []

theorem rubi05_03_05Rule013ArctanOfLinearOverBinomialExpansionConstantArgument_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_05Rule013ArctanOfLinearOverBinomialExpansionConstantArgument.heads rubi05_03_05Rule013ArctanOfLinearOverBinomialExpansionConstantArgument .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi05_03_05Rule013ArctanOfLinearOverBinomialExpansionConstantArgument.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.complexWithHeads E).reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi05_03_05Rule013ArctanOfLinearOverBinomialExpansionConstantArgument, rubi05_03_05Rule013ArctanOfLinearOverBinomialExpansion] at hc hF ⊢
  read_rule at hc hF ⊢
  simp only [hc, zero_mul, add_zero] at hF ⊢
  simp [assignmentWithIntegrals, exprValue, (InterpretationLaws.complexWithHeads E).pow.pow_neg_one]
  tauto

theorem rubi05_03_05Rule013ArctanOfLinearOverBinomialExpansionConstantArgument_instance :
    let I := FieldInterpretation.complex.withHeadInterpretation reciprocalCutHeads
    let P := PowerExtension.complexWithHeads reciprocalCutHeads
    let env := constantLinearAngleEnv false
    (∀ c ∈ rubi05_03_05Rule013ArctanOfLinearOverBinomialExpansionConstantArgument.conditions, ConditionHoldsWithPowers I P env c) ∧
    (∀ᶠ x : ℂ in 𝓝 1, DefinedWithPowers I P (Function.update env "x" x) rubi05_03_05Rule013ArctanOfLinearOverBinomialExpansionConstantArgument.body) ∧
    ¬ (∀ c ∈ rubi05_03_05Rule013ArctanOfLinearOverBinomialExpansion.conditions, ConditionHoldsWithPowers I P env c) := by
  refine ⟨?_, ?_, ?_⟩
  · integral_cut_point_values [rubi05_03_05Rule013ArctanOfLinearOverBinomialExpansionConstantArgument, rubi05_03_05Rule013ArctanOfLinearOverBinomialExpansion]
    norm_num [constantLinearAngleEnv]
  · filter_upwards [Complex.continuous_re.continuousAt.eventually (lt_mem_nhds (by norm_num : 0 < (1 : ℂ).re))] with x hx
    integral_cut_point_values [rubi05_03_05Rule013ArctanOfLinearOverBinomialExpansionConstantArgument, rubi05_03_05Rule013ArctanOfLinearOverBinomialExpansion]
    norm_num [constantLinearAngleEnv, zero_order_arctan_rad, Complex.cpow_one, Complex.ext_iff]
    have hp : 0 < 1 + x.re := by linarith
    tauto
  · integral_cut_point_values [rubi05_03_05Rule013ArctanOfLinearOverBinomialExpansionConstantArgument, rubi05_03_05Rule013ArctanOfLinearOverBinomialExpansion]
    norm_num [constantLinearAngleEnv, zero_order_arctan_rad, Complex.cpow_neg, Complex.ext_iff, Complex.normSq_apply]

/-- With zero slope there is no need for the complex logarithm expansion. -/
def rubi05_03_05Rule014ArccotOfLinearOverBinomialExpansionConstantArgument : CalculusRule :=
  { rubi05_03_05Rule014ArccotOfLinearOverBinomialExpansion with
    id := "integration.rubi05_03_05Rule014ArccotOfLinearOverBinomialExpansionConstantArgument"
    result := .app2 .mul (.app1 .arctan (.pow (.var "a") (.int (-1)))) (.var "I1")
    integrals := [("I1", (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.int (-1))))]
    offCutComplex := []
    description := "Factor a constant inverse tangent out of the reciprocal binomial integral"
    conditions := [.eq (.var "b") (.int 0)] }

noncomputable def rubi05_03_05Rule014ArccotOfLinearOverBinomialExpansionConstantArgument.heads : List HeadSemantics := []

theorem rubi05_03_05Rule014ArccotOfLinearOverBinomialExpansionConstantArgument_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_05Rule014ArccotOfLinearOverBinomialExpansionConstantArgument.heads rubi05_03_05Rule014ArccotOfLinearOverBinomialExpansionConstantArgument .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi05_03_05Rule014ArccotOfLinearOverBinomialExpansionConstantArgument.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.complexWithHeads E).reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi05_03_05Rule014ArccotOfLinearOverBinomialExpansionConstantArgument, rubi05_03_05Rule014ArccotOfLinearOverBinomialExpansion] at hc hF ⊢
  read_rule at hc hF ⊢
  simp only [hc, zero_mul, add_zero] at hF ⊢
  simp [assignmentWithIntegrals, exprValue, (InterpretationLaws.complexWithHeads E).pow.pow_neg_one]
  tauto

theorem rubi05_03_05Rule014ArccotOfLinearOverBinomialExpansionConstantArgument_instance :
    let I := FieldInterpretation.complex.withHeadInterpretation reciprocalCutHeads
    let P := PowerExtension.complexWithHeads reciprocalCutHeads
    let env := constantLinearAngleEnv true
    (∀ c ∈ rubi05_03_05Rule014ArccotOfLinearOverBinomialExpansionConstantArgument.conditions, ConditionHoldsWithPowers I P env c) ∧
    (∀ᶠ x : ℂ in 𝓝 1, DefinedWithPowers I P (Function.update env "x" x) rubi05_03_05Rule014ArccotOfLinearOverBinomialExpansionConstantArgument.body) ∧
    ¬ (∀ c ∈ rubi05_03_05Rule014ArccotOfLinearOverBinomialExpansion.conditions, ConditionHoldsWithPowers I P env c) := by
  refine ⟨?_, ?_, ?_⟩
  · integral_cut_point_values [rubi05_03_05Rule014ArccotOfLinearOverBinomialExpansionConstantArgument, rubi05_03_05Rule014ArccotOfLinearOverBinomialExpansion]
    norm_num [constantLinearAngleEnv]
  · filter_upwards [Complex.continuous_re.continuousAt.eventually (lt_mem_nhds (by norm_num : 0 < (1 : ℂ).re))] with x hx
    integral_cut_point_values [rubi05_03_05Rule014ArccotOfLinearOverBinomialExpansionConstantArgument, rubi05_03_05Rule014ArccotOfLinearOverBinomialExpansion]
    norm_num [constantLinearAngleEnv, zero_order_arctan_rad, Complex.cpow_one, Complex.ext_iff]
    have hp : 0 < 1 + x.re := by linarith
    tauto
  · integral_cut_point_values [rubi05_03_05Rule014ArccotOfLinearOverBinomialExpansionConstantArgument, rubi05_03_05Rule014ArccotOfLinearOverBinomialExpansion]
    norm_num [constantLinearAngleEnv, zero_order_arctan_rad, Complex.cpow_neg, Complex.ext_iff, Complex.normSq_apply]

end OSR.Rubi
