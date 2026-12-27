module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_02_03.StatedRules001To025
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.LogAbs
import OSR.Toolkit.LogarithmOverRoot
import OSR.Toolkit.Nonconstant
import OSR.Toolkit.OffLogLaws
import OSR.Toolkit.SubstitutionDomain
import OSR.Toolkit.WeightedArccosh

@[expose] public section
noncomputable section

/-! # Rubi section 7.2.3: `1/(√(d + e x²) (a + b arccosh(c x)))`, also with `√(d₁ + e₁ x) √(d₂ + e₂ x)` -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- `ln|u|` for `ln(u)`. -/
def rubi07_02_03Rule003OneOverProductOfSqrtQuadraticBinomialAndLinearInArccoshClosedFormRealForm : CalculusRule := {rubi07_02_03Rule003OneOverProductOfSqrtQuadraticBinomialAndLinearInArccoshClosedForm with
  id := rubi07_02_03Rule003OneOverProductOfSqrtQuadraticBinomialAndLinearInArccoshClosedForm.id ++ "RealForm"
  offCutComplex := []
  result := .app2 .mul (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "b") (.var "c")) (.int (-1))))
    (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.int (-1)) (.app2 .mul (.var "c") (.var "x"))) (.int 2)))
      (.pow (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))
    (.app1 .ln (.app1 .abs (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "c") (.var "x")))))))}

/-- The heads `rubi07_02_03Rule003OneOverProductOfSqrtQuadraticBinomialAndLinearInArccoshClosedFormRealForm` uses. -/
def rubi07_02_03Rule003OneOverProductOfSqrtQuadraticBinomialAndLinearInArccoshClosedFormRealForm.heads : List HeadSemantics := []

theorem rubi07_02_03Rule003OneOverProductOfSqrtQuadraticBinomialAndLinearInArccoshClosedFormRealForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_03Rule003OneOverProductOfSqrtQuadraticBinomialAndLinearInArccoshClosedFormRealForm.heads rubi07_02_03Rule003OneOverProductOfSqrtQuadraticBinomialAndLinearInArccoshClosedFormRealForm .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi07_02_03Rule003OneOverProductOfSqrtQuadraticBinomialAndLinearInArccoshClosedFormRealForm.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).antiderivative_holds_near_point fun env hc t hF => ?_
  simp only [rubi07_02_03Rule003OneOverProductOfSqrtQuadraticBinomialAndLinearInArccoshClosedFormRealForm, rubi07_02_03Rule003OneOverProductOfSqrtQuadraticBinomialAndLinearInArccoshClosedForm] at hc hF ⊢
  read_rule at hc hF ⊢
  obtain ⟨he, b0, c0⟩ := hc
  have L := InterpretationLaws.realWithHeads E
  have ic := inverseFunctionDerivativeLaws_realWithHeads E
  have hh := ArccoshDerivativeLaws.real_with_heads E
  obtain ⟨⟨hr, -⟩, h3⟩ := hF.self_of_nhds
  have hN := hF.mono fun v hv => hv.1.2
  obtain ⟨-, -, -, k3⟩ := hh.arccosh_factors_defined_and_hasDerivAt L c0 hN
  have s1 := hh.hasLogarithmicDerivativeAt_arccosh_roots ic L c0 hN
  have s2 := hasLogarithmicDerivativeAt_root_quadratic hh ic L c0 hN he hr (radicand_ne_zero_of_root_ne_zero L hr (left_ne_zero_of_mul h3))
  refine ⟨_, _, (IsLogarithmOn.real_ln_abs E).over_root s1 s2 k3 b0 c0 (right_ne_zero_of_mul h3), by ring,
    hF.mono fun v hv => ⟨?_, by simp only [one_mul]⟩⟩
  obtain ⟨⟨hr, h2⟩, h3⟩ := hv
  obtain ⟨g1, g2, -⟩ := hh.root _ h2
  exact ⟨⟨mul_ne_zero b0 c0, ⟨g2, g1⟩, hr, left_ne_zero_of_mul h3⟩, ⟨h2, abs_defined_real _ _⟩,
    (ln_defined_abs_real _ _).2 (right_ne_zero_of_mul h3)⟩

theorem rubi07_02_03Rule003OneOverProductOfSqrtQuadraticBinomialAndLinearInArccoshClosedForm_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x" rubi07_02_03Rule003OneOverProductOfSqrtQuadraticBinomialAndLinearInArccoshClosedForm.conditions
    rubi07_02_03Rule003OneOverProductOfSqrtQuadraticBinomialAndLinearInArccoshClosedForm.body rubi07_02_03Rule003OneOverProductOfSqrtQuadraticBinomialAndLinearInArccoshClosedForm.offCutComplex :=
  branchCutsAreThin_cons_of_deriv branchCutsAreThin_nil fun env hc t hF => by
    simp only [rubi07_02_03Rule003OneOverProductOfSqrtQuadraticBinomialAndLinearInArccoshClosedForm, List.not_mem_nil] at hc hF ⊢
    read_rule at hc hF ⊢
    obtain ⟨he, b0, c0⟩ := hc
    have L := InterpretationLaws.complexWithHeads E
    have hh := ArccoshDerivativeLaws.complex_with_heads E
    refine ⟨fun v => env "b" * (env "c" * ((FieldInterpretation.complex.withHeadInterpretation E).root (1 + env "c" * v) 2 *
      (FieldInterpretation.complex.withHeadInterpretation E).root (-1 + env "c" * v) 2)⁻¹), hF.eventually_nhds.mono fun v hv => ?_⟩
    obtain ⟨-, k2, -, k3⟩ := hh.arccosh_factors_defined_and_hasDerivAt L c0 (hv.mono fun w hw => hw.1.2)
    exact ⟨hv.self_of_nhds.1.2, (k3.const_mul (env "b")).const_add (env "a"), mul_ne_zero b0 (mul_ne_zero c0 (inv_ne_zero k2))⟩

/-- Off the branch cut of the logarithm in the result. -/
theorem rubi07_02_03Rule003OneOverProductOfSqrtQuadraticBinomialAndLinearInArccoshClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_03Rule003OneOverProductOfSqrtQuadraticBinomialAndLinearInArccoshClosedForm.heads rubi07_02_03Rule003OneOverProductOfSqrtQuadraticBinomialAndLinearInArccoshClosedForm .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_antiderivative_near_point (by decide) (by simp [AllHeadsHaveMeaning, rubi07_02_03Rule003OneOverProductOfSqrtQuadraticBinomialAndLinearInArccoshClosedForm.heads]) (fun E _ => rubi07_02_03Rule003OneOverProductOfSqrtQuadraticBinomialAndLinearInArccoshClosedForm_branch_cuts_thin_complex E)
    fun E _ env hc t hF => ?_
  simp only [rubi07_02_03Rule003OneOverProductOfSqrtQuadraticBinomialAndLinearInArccoshClosedForm, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc hF ⊢
  read_rule at hc hF ⊢
  obtain ⟨he, b0, c0⟩ := hc
  have L := InterpretationLaws.complex_away_from_log_cut E
  have ic : InverseFunctionDerivativeLaws (complexAwayFromLogCut E) := inverseFunctionDerivativeLaws_complexAwayFromLogCut E
  have hh := ArccoshDerivativeLaws.complex_away_from_log_cut E
  obtain ⟨⟨⟨hr, -⟩, h3⟩, hS⟩ := hF.self_of_nhds
  have hN := hF.mono fun v hv => hv.1.1.2
  obtain ⟨-, -, -, k3⟩ := hh.arccosh_factors_defined_and_hasDerivAt L c0 hN
  have s1 := hh.hasLogarithmicDerivativeAt_arccosh_roots ic L c0 hN
  have s2 := hasLogarithmicDerivativeAt_root_quadratic hh ic L c0 hN he hr (radicand_ne_zero_of_root_ne_zero L hr (left_ne_zero_of_mul h3))
  refine ⟨_, _, (IsLogarithmOn.complex_away_from_log_cut E).over_root s1 s2 k3 b0 c0 hS, by ring,
    hF.mono fun v hv => ⟨?_, by simp only [one_mul]⟩⟩
  obtain ⟨⟨⟨hr, h2⟩, h3⟩, hS⟩ := hv
  obtain ⟨g1, g2, -⟩ := hh.root _ h2
  exact ⟨⟨mul_ne_zero b0 c0, ⟨g2, g1⟩, hr, left_ne_zero_of_mul h3⟩, h2, hS⟩

/-- `ln|u|` for `ln(u)`. -/
def rubi07_02_03Rule004OneOverProductOfTwoSqrtsOfLinearAndLinearInArccoshClosedFormRealForm : CalculusRule := {rubi07_02_03Rule004OneOverProductOfTwoSqrtsOfLinearAndLinearInArccoshClosedForm with
  id := rubi07_02_03Rule004OneOverProductOfTwoSqrtsOfLinearAndLinearInArccoshClosedForm.id ++ "RealForm"
  offCutComplex := []
  result := .app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "b") (.var "c")) (.int (-1))))
      (.app2 .mul (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int 2))
        (.pow (.app2 .root (.app2 .add (.var "d1") (.app2 .mul (.var "e1") (.var "x"))) (.int 2)) (.int (-1)))))
      (.app2 .mul (.app2 .root (.app2 .add (.int (-1)) (.app2 .mul (.var "c") (.var "x"))) (.int 2))
        (.pow (.app2 .root (.app2 .add (.var "d2") (.app2 .mul (.var "e2") (.var "x"))) (.int 2)) (.int (-1)))))
    (.app1 .ln (.app1 .abs (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "c") (.var "x")))))))}

/-- The heads `rubi07_02_03Rule004OneOverProductOfTwoSqrtsOfLinearAndLinearInArccoshClosedFormRealForm` uses. -/
def rubi07_02_03Rule004OneOverProductOfTwoSqrtsOfLinearAndLinearInArccoshClosedFormRealForm.heads : List HeadSemantics := []

theorem rubi07_02_03Rule004OneOverProductOfTwoSqrtsOfLinearAndLinearInArccoshClosedFormRealForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_03Rule004OneOverProductOfTwoSqrtsOfLinearAndLinearInArccoshClosedFormRealForm.heads rubi07_02_03Rule004OneOverProductOfTwoSqrtsOfLinearAndLinearInArccoshClosedFormRealForm .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi07_02_03Rule004OneOverProductOfTwoSqrtsOfLinearAndLinearInArccoshClosedFormRealForm.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).antiderivative_holds_near_point fun env hc t hF => ?_
  simp only [rubi07_02_03Rule004OneOverProductOfTwoSqrtsOfLinearAndLinearInArccoshClosedFormRealForm, rubi07_02_03Rule004OneOverProductOfTwoSqrtsOfLinearAndLinearInArccoshClosedForm] at hc hF ⊢
  read_rule at hc hF ⊢
  obtain ⟨he₁, he₂, b0, c0⟩ := hc
  have L := InterpretationLaws.realWithHeads E
  have ic := inverseFunctionDerivativeLaws_realWithHeads E
  have hh := ArccoshDerivativeLaws.real_with_heads E
  obtain ⟨⟨⟨hr₁, hr₂⟩, -⟩, h3⟩ := hF.self_of_nhds
  have hN := hF.mono fun v hv => hv.1.2
  obtain ⟨-, -, -, k3⟩ := hh.arccosh_factors_defined_and_hasDerivAt L c0 hN
  have s1 := hh.hasLogarithmicDerivativeAt_arccosh_roots ic L c0 hN
  have s2 := hasLogarithmicDerivativeAt_root_linear_mul_root_linear hh ic L c0 hN he₁ he₂ hr₁ hr₂
    (radicand_ne_zero_of_root_ne_zero L hr₁ (left_ne_zero_of_mul (left_ne_zero_of_mul h3))) (radicand_ne_zero_of_root_ne_zero L hr₂ (right_ne_zero_of_mul (left_ne_zero_of_mul h3)))
  refine ⟨_, _, (IsLogarithmOn.real_ln_abs E).over_root s1 s2 k3 b0 c0 (right_ne_zero_of_mul h3), by ring,
    hF.mono fun v hv => ⟨?_, by simp only [one_mul, mul_inv]; ring⟩⟩
  obtain ⟨⟨⟨hr₁, hr₂⟩, h2⟩, h3⟩ := hv
  obtain ⟨g1, g2, -⟩ := hh.root _ h2
  exact ⟨⟨⟨mul_ne_zero b0 c0, g2, hr₁, left_ne_zero_of_mul (left_ne_zero_of_mul h3)⟩, g1, hr₂, right_ne_zero_of_mul (left_ne_zero_of_mul h3)⟩, ⟨h2, abs_defined_real _ _⟩,
    (ln_defined_abs_real _ _).2 (right_ne_zero_of_mul h3)⟩

theorem rubi07_02_03Rule004OneOverProductOfTwoSqrtsOfLinearAndLinearInArccoshClosedForm_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x" rubi07_02_03Rule004OneOverProductOfTwoSqrtsOfLinearAndLinearInArccoshClosedForm.conditions
    rubi07_02_03Rule004OneOverProductOfTwoSqrtsOfLinearAndLinearInArccoshClosedForm.body rubi07_02_03Rule004OneOverProductOfTwoSqrtsOfLinearAndLinearInArccoshClosedForm.offCutComplex :=
  branchCutsAreThin_cons_of_deriv branchCutsAreThin_nil fun env hc t hF => by
    simp only [rubi07_02_03Rule004OneOverProductOfTwoSqrtsOfLinearAndLinearInArccoshClosedForm, List.not_mem_nil] at hc hF ⊢
    read_rule at hc hF ⊢
    obtain ⟨he₁, he₂, b0, c0⟩ := hc
    have L := InterpretationLaws.complexWithHeads E
    have hh := ArccoshDerivativeLaws.complex_with_heads E
    refine ⟨fun v => env "b" * (env "c" * ((FieldInterpretation.complex.withHeadInterpretation E).root (1 + env "c" * v) 2 *
      (FieldInterpretation.complex.withHeadInterpretation E).root (-1 + env "c" * v) 2)⁻¹), hF.eventually_nhds.mono fun v hv => ?_⟩
    obtain ⟨-, k2, -, k3⟩ := hh.arccosh_factors_defined_and_hasDerivAt L c0 (hv.mono fun w hw => hw.1.2)
    exact ⟨hv.self_of_nhds.1.2, (k3.const_mul (env "b")).const_add (env "a"), mul_ne_zero b0 (mul_ne_zero c0 (inv_ne_zero k2))⟩

/-- Off the branch cut of the logarithm in the result. -/
theorem rubi07_02_03Rule004OneOverProductOfTwoSqrtsOfLinearAndLinearInArccoshClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_03Rule004OneOverProductOfTwoSqrtsOfLinearAndLinearInArccoshClosedForm.heads rubi07_02_03Rule004OneOverProductOfTwoSqrtsOfLinearAndLinearInArccoshClosedForm .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_antiderivative_near_point (by decide) (by simp [AllHeadsHaveMeaning, rubi07_02_03Rule004OneOverProductOfTwoSqrtsOfLinearAndLinearInArccoshClosedForm.heads]) (fun E _ => rubi07_02_03Rule004OneOverProductOfTwoSqrtsOfLinearAndLinearInArccoshClosedForm_branch_cuts_thin_complex E)
    fun E _ env hc t hF => ?_
  simp only [rubi07_02_03Rule004OneOverProductOfTwoSqrtsOfLinearAndLinearInArccoshClosedForm, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc hF ⊢
  read_rule at hc hF ⊢
  obtain ⟨he₁, he₂, b0, c0⟩ := hc
  have L := InterpretationLaws.complex_away_from_log_cut E
  have ic : InverseFunctionDerivativeLaws (complexAwayFromLogCut E) := inverseFunctionDerivativeLaws_complexAwayFromLogCut E
  have hh := ArccoshDerivativeLaws.complex_away_from_log_cut E
  obtain ⟨⟨⟨⟨hr₁, hr₂⟩, -⟩, h3⟩, hS⟩ := hF.self_of_nhds
  have hN := hF.mono fun v hv => hv.1.1.2
  obtain ⟨-, -, -, k3⟩ := hh.arccosh_factors_defined_and_hasDerivAt L c0 hN
  have s1 := hh.hasLogarithmicDerivativeAt_arccosh_roots ic L c0 hN
  have s2 := hasLogarithmicDerivativeAt_root_linear_mul_root_linear hh ic L c0 hN he₁ he₂ hr₁ hr₂
    (radicand_ne_zero_of_root_ne_zero L hr₁ (left_ne_zero_of_mul (left_ne_zero_of_mul h3))) (radicand_ne_zero_of_root_ne_zero L hr₂ (right_ne_zero_of_mul (left_ne_zero_of_mul h3)))
  refine ⟨_, _, (IsLogarithmOn.complex_away_from_log_cut E).over_root s1 s2 k3 b0 c0 hS, by ring,
    hF.mono fun v hv => ⟨?_, by simp only [one_mul, mul_inv]; ring⟩⟩
  obtain ⟨⟨⟨⟨hr₁, hr₂⟩, h2⟩, h3⟩, hS⟩ := hv
  obtain ⟨g1, g2, -⟩ := hh.root _ h2
  exact ⟨⟨⟨mul_ne_zero b0 c0, g2, hr₁, left_ne_zero_of_mul (left_ne_zero_of_mul h3)⟩, g1, hr₂, right_ne_zero_of_mul (left_ne_zero_of_mul h3)⟩, h2, hS⟩

end OSR.Rubi
