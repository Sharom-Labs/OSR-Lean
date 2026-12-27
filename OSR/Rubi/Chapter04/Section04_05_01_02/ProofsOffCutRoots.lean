module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_01_02.StatedOffCutRoots
public import OSR.Toolkit.LocallyConstantBases
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantTrigonometric
import OSR.Toolkit.ThreeHalfPower
import OSR.Toolkit.ThreeHalves
import OSR.Toolkit.TrigReduction

@[expose] public section

/-! # Rubi section 4.5.1.2: powers and roots of a new base, off the branch cuts -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi04_05_01_02Rule064CscToThreeHalvesOverLinearInCscRewritingAwayFromBranchCuts_holds_of_laws {F' : Expr} {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_05_01_02Rule064CscToThreeHalvesOverLinearInCscRewritingAwayFromBranchCuts.conditions rubi04_05_01_02Rule064CscToThreeHalvesOverLinearInCscRewritingAwayFromBranchCuts.body F'
      [((.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))), (.pow (.int 2) (.int (-1))))]) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_02Rule064CscToThreeHalvesOverLinearInCscRewritingAwayFromBranchCuts.conditions F' rubi04_05_01_02Rule064CscToThreeHalvesOverLinearInCscRewritingAwayFromBranchCuts.result rubi04_05_01_02Rule064CscToThreeHalvesOverLinearInCscRewritingAwayFromBranchCuts.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hz
  slope_values [rubi04_05_01_02Rule064CscToThreeHalvesOverLinearInCscRewritingAwayFromBranchCuts] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨d0, f0⟩ := hc
  obtain ⟨⟨hd, hu⟩, -, h0⟩ := hF
  obtain ⟨hu, u0, R0, eu⟩ := pow_three_halves_eq_mul_root_of_powDefined L (hu.resolve_left fun ⟨n, hn, _⟩ => three_half_ne_int n hn)
  have hz' : I.rootDefined (d * I.sin (e + f * x)) 2 := L.root_of_half _ _ 1 hz (by norm_num)
  have w0 := L.pow.ne_zero _ _ hz
  have W0 := L.root_ne_zero hz' w0
  have s0 := L.fn.csc_ne _ hd
  have g1 := FunctionHasDerivativeAt.csc L.fn hd rfl
  have v0 := L.fn.csc_ne_zero hd
  have b0 : b + a * I.sin (e + f * x) ≠ 0 := by
    intro h
    rw [L.fn.csc_eq] at h0
    exact h0 (by field_simp; linear_combination h)
  refine ⟨⟨hz', mul_ne_zero W0 b0⟩, ⟨⟨d0, ⟨d0, s0⟩, hz'⟩, ⟨d0, hd, v0, g1⟩, hu⟩, ?_, ?_⟩
  · rw [L.fn.cot_eq, L.fn.csc_eq]
    field_simp
    try ring
  · rw [eu]
    generalize I.root (d * I.fn .csc (e + f * x)) 2 = R at *
    generalize I.root (d * I.sin (e + f * x)) 2 = W at *
    rw [L.fn.csc_eq] at *
    generalize I.sin (e + f * x) = s at *
    rw [show a + b * s⁻¹ = (b + a * s) * s⁻¹ by field_simp; ring]
    field_simp

theorem rubi04_05_01_02Rule064CscToThreeHalvesOverLinearInCscRewritingAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_05_01_02Rule064CscToThreeHalvesOverLinearInCscRewritingAwayFromBranchCuts.conditions rubi04_05_01_02Rule064CscToThreeHalvesOverLinearInCscRewritingAwayFromBranchCuts.body rubi04_05_01_02Rule064CscToThreeHalvesOverLinearInCscRewritingAwayFromBranchCuts.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := InterpretationLaws.complexWithHeads E
  slope_values [rubi04_05_01_02Rule064CscToThreeHalvesOverLinearInCscRewritingAwayFromBranchCuts] at hc' hF
  simp only [rubi04_05_01_02Rule064CscToThreeHalvesOverLinearInCscRewritingAwayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi04_05_01_02Rule064CscToThreeHalvesOverLinearInCscRewritingAwayFromBranchCuts] at ⊢
      try first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
    ((hasNonzeroDerivativeNear_sine (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all)).const_mul (c := (env "d")) (by grind)).congr fun v => by
      slope_values [rubi04_05_01_02Rule064CscToThreeHalvesOverLinearInCscRewritingAwayFromBranchCuts]
      try ring⟩

theorem rubi04_05_01_02Rule064CscToThreeHalvesOverLinearInCscRewritingAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_01_02Rule064CscToThreeHalvesOverLinearInCscRewritingAwayFromBranchCuts.heads rubi04_05_01_02Rule064CscToThreeHalvesOverLinearInCscRewritingAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_05_01_02Rule064CscToThreeHalvesOverLinearInCscRewritingAwayFromBranchCuts.heads]) rubi04_05_01_02Rule064CscToThreeHalvesOverLinearInCscRewritingAwayFromBranchCuts_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi04_05_01_02Rule064CscToThreeHalvesOverLinearInCscRewritingAwayFromBranchCuts_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_05_01_02Rule064CscToThreeHalvesOverLinearInCscRewritingAwayFromBranchCuts]))

theorem rubi04_05_01_02Rule074CscToThreeHalvesOverSqrtOfLinearInCscRewritingAwayFromBranchCuts_holds_of_laws {F' : Expr} {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_05_01_02Rule074CscToThreeHalvesOverSqrtOfLinearInCscRewritingAwayFromBranchCuts.conditions rubi04_05_01_02Rule074CscToThreeHalvesOverSqrtOfLinearInCscRewritingAwayFromBranchCuts.body F'
      [((.app2 .add (.var "b") (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))), (.pow (.int 2) (.int (-1))))]) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_02Rule074CscToThreeHalvesOverSqrtOfLinearInCscRewritingAwayFromBranchCuts.conditions F' rubi04_05_01_02Rule074CscToThreeHalvesOverSqrtOfLinearInCscRewritingAwayFromBranchCuts.result rubi04_05_01_02Rule074CscToThreeHalvesOverSqrtOfLinearInCscRewritingAwayFromBranchCuts.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hz
  slope_values [rubi04_05_01_02Rule074CscToThreeHalvesOverSqrtOfLinearInCscRewritingAwayFromBranchCuts] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨-, f0⟩ := hc
  obtain ⟨⟨hd, hu⟩, ⟨-, hA⟩, A0⟩ := hF
  obtain ⟨hu, u0, R0, eu⟩ := pow_three_halves_eq_mul_root_of_powDefined L (hu.resolve_left fun ⟨n, hn, _⟩ => three_half_ne_int n hn)
  have hz' : I.rootDefined (b + a * I.sin (e + f * x)) 2 := L.root_of_half _ _ 1 hz (by norm_num)
  have w0 := L.pow.ne_zero _ _ hz
  have W0 := L.root_ne_zero hz' w0
  have d0 := left_ne_zero_of_mul u0
  have s0 := L.fn.csc_ne _ hd
  have g1 := FunctionHasDerivativeAt.csc L.fn hd rfl
  have v0 := L.fn.csc_ne_zero hd
  have rA := L.ne_zero_of_root_ne_zero hA A0
  refine ⟨⟨hz', mul_ne_zero s0 W0⟩, ⟨⟨⟨d0, ⟨d0, hd, v0, g1⟩, hu⟩, w0, hz'⟩, ⟨hd, rA, g1⟩, hA⟩, ?_, ?_⟩
  · rw [L.fn.cot_eq, L.fn.csc_eq]
    generalize I.sin (e + f * x) = s at *
    rw [show a + b * s⁻¹ = (b + a * s) * s⁻¹ by field_simp; ring]
    obtain ⟨W, hW⟩ : ∃ W, W = b + a * s := ⟨_, rfl⟩
    rw [← hW] at w0 ⊢
    field_simp
    rw [hW]
    ring
  · rw [eu, L.fn.csc_eq]
    generalize I.root (d * (I.sin (e + f * x))⁻¹) 2 = R at *
    generalize I.root (a + b * (I.sin (e + f * x))⁻¹) 2 = Q at *
    rw [L.fn.csc_eq] at A0
    field_simp

theorem rubi04_05_01_02Rule074CscToThreeHalvesOverSqrtOfLinearInCscRewritingAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_05_01_02Rule074CscToThreeHalvesOverSqrtOfLinearInCscRewritingAwayFromBranchCuts.conditions rubi04_05_01_02Rule074CscToThreeHalvesOverSqrtOfLinearInCscRewritingAwayFromBranchCuts.body rubi04_05_01_02Rule074CscToThreeHalvesOverSqrtOfLinearInCscRewritingAwayFromBranchCuts.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := InterpretationLaws.complexWithHeads E
  slope_values [rubi04_05_01_02Rule074CscToThreeHalvesOverSqrtOfLinearInCscRewritingAwayFromBranchCuts] at hc' hF
  simp only [rubi04_05_01_02Rule074CscToThreeHalvesOverSqrtOfLinearInCscRewritingAwayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi04_05_01_02Rule074CscToThreeHalvesOverSqrtOfLinearInCscRewritingAwayFromBranchCuts] at ⊢
      try first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
    (((hasNonzeroDerivativeNear_sine (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all)).const_mul (c := (env "a")) (by grind)).const_add ((env "b"))).congr fun v => by
      slope_values [rubi04_05_01_02Rule074CscToThreeHalvesOverSqrtOfLinearInCscRewritingAwayFromBranchCuts]
      try ring⟩

theorem rubi04_05_01_02Rule074CscToThreeHalvesOverSqrtOfLinearInCscRewritingAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_01_02Rule074CscToThreeHalvesOverSqrtOfLinearInCscRewritingAwayFromBranchCuts.heads rubi04_05_01_02Rule074CscToThreeHalvesOverSqrtOfLinearInCscRewritingAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_05_01_02Rule074CscToThreeHalvesOverSqrtOfLinearInCscRewritingAwayFromBranchCuts.heads]) rubi04_05_01_02Rule074CscToThreeHalvesOverSqrtOfLinearInCscRewritingAwayFromBranchCuts_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi04_05_01_02Rule074CscToThreeHalvesOverSqrtOfLinearInCscRewritingAwayFromBranchCuts_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_05_01_02Rule074CscToThreeHalvesOverSqrtOfLinearInCscRewritingAwayFromBranchCuts]))

end OSR.Rubi
