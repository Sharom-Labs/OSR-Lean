module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_01_03.StatedRules002To017
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.LogAbs
import OSR.Toolkit.LogarithmOverRoot
import OSR.Toolkit.Nonconstant
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

/-! # Rubi section 7.1.3: `1/(√(d + e x²) (a + b arcsinh(c x)))` -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- `ln|u|` for `ln(u)`. -/
def rubi07_01_03Rule002OneOverProductOfSqrtQuadraticBinomialAndLinearInArcsinhClosedFormRealForm : CalculusRule := {rubi07_01_03Rule002OneOverProductOfSqrtQuadraticBinomialAndLinearInArcsinhClosedForm with
  id := rubi07_01_03Rule002OneOverProductOfSqrtQuadraticBinomialAndLinearInArcsinhClosedForm.id ++ "RealForm"
  offCutComplex := []
  result := .app2 .mul (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "b") (.var "c")) (.int (-1))))
    (.app2 .mul (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2)))) (.int 2))
      (.pow (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))
    (.app1 .ln (.app1 .abs (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var "c") (.var "x")))))))}

/-- The heads `rubi07_01_03Rule002OneOverProductOfSqrtQuadraticBinomialAndLinearInArcsinhClosedFormRealForm` uses. -/
def rubi07_01_03Rule002OneOverProductOfSqrtQuadraticBinomialAndLinearInArcsinhClosedFormRealForm.heads : List HeadSemantics := []

theorem rubi07_01_03Rule002OneOverProductOfSqrtQuadraticBinomialAndLinearInArcsinhClosedFormRealForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_03Rule002OneOverProductOfSqrtQuadraticBinomialAndLinearInArcsinhClosedFormRealForm.heads rubi07_01_03Rule002OneOverProductOfSqrtQuadraticBinomialAndLinearInArcsinhClosedFormRealForm .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi07_01_03Rule002OneOverProductOfSqrtQuadraticBinomialAndLinearInArcsinhClosedFormRealForm.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).antiderivative_holds_near_point fun env hc t hF => ?_
  simp only [rubi07_01_03Rule002OneOverProductOfSqrtQuadraticBinomialAndLinearInArcsinhClosedFormRealForm, rubi07_01_03Rule002OneOverProductOfSqrtQuadraticBinomialAndLinearInArcsinhClosedForm] at hc hF ⊢
  read_rule at hc hF ⊢
  obtain ⟨he, b0, c0⟩ := hc
  have L := InterpretationLaws.realWithHeads E
  have ic := inverseFunctionDerivativeLaws_realWithHeads E
  obtain ⟨⟨hr, h2⟩, h3⟩ := hF.self_of_nhds
  obtain ⟨k1, k2, k3⟩ := hasDerivAt_arcsinh_mul ic h2
  obtain ⟨r, s1, s2⟩ := proportional_radicand_roots_same_logarithmic_derivative L he k1 k2 hr (radicand_ne_zero_of_root_ne_zero L hr (left_ne_zero_of_mul h3))
  refine ⟨_, _, (IsLogarithmOn.real_ln_abs E).over_root s1 s2 k3 b0 c0 (right_ne_zero_of_mul h3), by ring,
    hF.mono fun v hv => ⟨?_, by simp only [one_mul]⟩⟩
  obtain ⟨⟨hr, h2⟩, h3⟩ := hv
  exact ⟨⟨mul_ne_zero b0 c0, (hasDerivAt_arcsinh_mul ic h2).1, hr, left_ne_zero_of_mul h3⟩, ⟨h2, abs_defined_real _ _⟩,
    (ln_defined_abs_real _ _).2 (right_ne_zero_of_mul h3)⟩

theorem rubi07_01_03Rule002OneOverProductOfSqrtQuadraticBinomialAndLinearInArcsinhClosedForm_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x" rubi07_01_03Rule002OneOverProductOfSqrtQuadraticBinomialAndLinearInArcsinhClosedForm.conditions
    rubi07_01_03Rule002OneOverProductOfSqrtQuadraticBinomialAndLinearInArcsinhClosedForm.body rubi07_01_03Rule002OneOverProductOfSqrtQuadraticBinomialAndLinearInArcsinhClosedForm.offCutComplex :=
  branchCutsAreThin_cons_of_deriv branchCutsAreThin_nil fun env hc t hF => by
    simp only [rubi07_01_03Rule002OneOverProductOfSqrtQuadraticBinomialAndLinearInArcsinhClosedForm, List.not_mem_nil] at hc hF ⊢
    read_rule at hc hF ⊢
    obtain ⟨he, b0, c0⟩ := hc
    have ic := inverseFunctionDerivativeLaws_complexWithHeads E
    have L := InterpretationLaws.complexWithHeads E
    refine ⟨fun v => env "b" * (env "c" * ((FieldInterpretation.complex.withHeadInterpretation E).root (1 + env "c" ^ 2 * v ^ 2) 2)⁻¹),
      hF.mono fun v hv => ?_⟩
    obtain ⟨⟨hr, h2⟩, h3⟩ := hv
    obtain ⟨k1, k2, k3⟩ := hasDerivAt_arcsinh_mul ic h2
    exact ⟨h2, (k3.const_mul (env "b")).const_add (env "a"), mul_ne_zero b0 (mul_ne_zero c0 (inv_ne_zero (L.root_ne_zero k1 k2)))⟩

/-- Off the branch cut of the logarithm in the result. -/
theorem rubi07_01_03Rule002OneOverProductOfSqrtQuadraticBinomialAndLinearInArcsinhClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_03Rule002OneOverProductOfSqrtQuadraticBinomialAndLinearInArcsinhClosedForm.heads rubi07_01_03Rule002OneOverProductOfSqrtQuadraticBinomialAndLinearInArcsinhClosedForm .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_antiderivative_near_point (by decide) (by simp [AllHeadsHaveMeaning, rubi07_01_03Rule002OneOverProductOfSqrtQuadraticBinomialAndLinearInArcsinhClosedForm.heads]) (fun E _ => rubi07_01_03Rule002OneOverProductOfSqrtQuadraticBinomialAndLinearInArcsinhClosedForm_branch_cuts_thin_complex E)
    fun E _ env hc t hF => ?_
  simp only [rubi07_01_03Rule002OneOverProductOfSqrtQuadraticBinomialAndLinearInArcsinhClosedForm, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc hF ⊢
  read_rule at hc hF ⊢
  obtain ⟨he, b0, c0⟩ := hc
  have L := InterpretationLaws.complex_away_from_log_cut E
  have ic : InverseFunctionDerivativeLaws (complexAwayFromLogCut E) := inverseFunctionDerivativeLaws_complexAwayFromLogCut E
  obtain ⟨⟨⟨hr, h2⟩, h3⟩, hS⟩ := hF.self_of_nhds
  obtain ⟨k1, k2, k3⟩ := hasDerivAt_arcsinh_mul ic h2
  obtain ⟨r, s1, s2⟩ := proportional_radicand_roots_same_logarithmic_derivative L he k1 k2 hr (radicand_ne_zero_of_root_ne_zero L hr (left_ne_zero_of_mul h3))
  refine ⟨_, _, (IsLogarithmOn.complex_away_from_log_cut E).over_root s1 s2 k3 b0 c0 hS, by ring,
    hF.mono fun v hv => ⟨?_, by simp only [one_mul]⟩⟩
  obtain ⟨⟨⟨hr, h2⟩, h3⟩, hS⟩ := hv
  exact ⟨⟨mul_ne_zero b0 c0, (hasDerivAt_arcsinh_mul ic h2).1, hr, left_ne_zero_of_mul h3⟩, h2, hS⟩

end OSR.Rubi
