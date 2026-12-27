module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_03_01_02.StatedOffCutRoots
public import OSR.Toolkit.LocallyConstantBases
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantTrigonometric
import OSR.Toolkit.ThreeHalfPower
import OSR.Toolkit.ThreeHalves
import OSR.Toolkit.TrigReduction

@[expose] public section

/-! # Rubi section 4.3.1.2: powers and roots of a new base, off the branch cuts -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi04_03_01_02Rule014SecToThreeHalvesOverSqrtOfLinearInTanRewritingAwayFromBranchCuts_holds_of_laws {F' : Expr} {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_03_01_02Rule014SecToThreeHalvesOverSqrtOfLinearInTanRewritingAwayFromBranchCuts.conditions rubi04_03_01_02Rule014SecToThreeHalvesOverSqrtOfLinearInTanRewritingAwayFromBranchCuts.body F'
      [((.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))), (.pow (.int 2) (.int (-1))))]) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_01_02Rule014SecToThreeHalvesOverSqrtOfLinearInTanRewritingAwayFromBranchCuts.conditions F' rubi04_03_01_02Rule014SecToThreeHalvesOverSqrtOfLinearInTanRewritingAwayFromBranchCuts.result rubi04_03_01_02Rule014SecToThreeHalvesOverSqrtOfLinearInTanRewritingAwayFromBranchCuts.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hz
  slope_values [rubi04_03_01_02Rule014SecToThreeHalvesOverSqrtOfLinearInTanRewritingAwayFromBranchCuts] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨h1, b0, f0⟩ := hc
  obtain ⟨⟨hd, hu⟩, ⟨hT, hA⟩, A0⟩ := hF
  obtain ⟨hu, u0, R0, eu⟩ := pow_three_halves_eq_mul_root_of_powDefined L (hu.resolve_left fun ⟨n, hn, _⟩ => three_half_ne_int n hn)
  have hz' : I.rootDefined (a + -1 * b * I.tan (e + f * x)) 2 := L.root_of_half _ _ 1 hz (by norm_num)
  have w0 := L.pow.ne_zero _ _ hz
  have W0 := L.root_ne_zero hz' w0
  have d0 := left_ne_zero_of_mul u0
  have c0 := L.fn.sec_ne _ hd
  have g1 := FunctionHasDerivativeAt.sec L.fn hd rfl
  have v0 := L.fn.sec_ne_zero hd
  have rA := L.ne_zero_of_root_ne_zero hA A0
  have q := L.fn.sq (e + f * x)
  have g2 := FunctionHasDerivativeAt.tan L.fn hT rfl
  have t2 : (1 + I.tan (e + f * x) ^ 2) * I.cos (e + f * x) ^ 2 = 1 := by
    rw [L.fn.tan_eq]
    field_simp
    linear_combination q
  have t0 : 1 + I.tan (e + f * x) ^ 2 ≠ 0 := left_ne_zero_of_mul (t2 ▸ one_ne_zero)
  have e1 : (a + -1 * b * I.tan (e + f * x)) * (a + b * I.tan (e + f * x)) = -b ^ 2 * (1 + I.tan (e + f * x) ^ 2) := by linear_combination h1
  have sl : 2⁻¹ * (-1 * b * ((1 + I.tan (e + f * x) ^ 2) * f) * (a + -1 * b * I.tan (e + f * x))⁻¹) +
      2⁻¹ * (b * ((1 + I.tan (e + f * x) ^ 2) * f) * (a + b * I.tan (e + f * x))⁻¹) = I.tan (e + f * x) * f := by
    have i1 : (a + -1 * b * I.tan (e + f * x))⁻¹ = (a + b * I.tan (e + f * x)) * (-b ^ 2 * (1 + I.tan (e + f * x) ^ 2))⁻¹ := by
      rw [← e1]; field_simp
    have i2 : (a + b * I.tan (e + f * x))⁻¹ = (a + -1 * b * I.tan (e + f * x)) * (-b ^ 2 * (1 + I.tan (e + f * x) ^ 2))⁻¹ := by
      rw [← e1, mul_inv, ← mul_assoc, mul_inv_cancel₀ w0, one_mul]
    rw [i1, i2]
    generalize I.tan (e + f * x) = T at *
    generalize 1 + T ^ 2 = U at *
    field_simp
    ring
  refine ⟨⟨⟨hd, hu⟩, hT, hz'⟩, ⟨⟨d0, hd, v0, g1⟩, ⟨⟨hT, w0, g2⟩, hz'⟩, ⟨hT, rA, g2⟩, hA⟩, ?_, ?_⟩
  · rw [sl]
    field_simp
    try ring
  · rw [eu]
    generalize I.root (d * I.fn .sec (e + f * x)) 2 = R at *
    generalize I.root (a + -1 * b * I.tan (e + f * x)) 2 = W at *
    generalize I.root (a + b * I.tan (e + f * x)) 2 = Q at *
    field_simp

theorem rubi04_03_01_02Rule014SecToThreeHalvesOverSqrtOfLinearInTanRewritingAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_03_01_02Rule014SecToThreeHalvesOverSqrtOfLinearInTanRewritingAwayFromBranchCuts.conditions rubi04_03_01_02Rule014SecToThreeHalvesOverSqrtOfLinearInTanRewritingAwayFromBranchCuts.body rubi04_03_01_02Rule014SecToThreeHalvesOverSqrtOfLinearInTanRewritingAwayFromBranchCuts.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := InterpretationLaws.complexWithHeads E
  slope_values [rubi04_03_01_02Rule014SecToThreeHalvesOverSqrtOfLinearInTanRewritingAwayFromBranchCuts] at hc' hF
  simp only [rubi04_03_01_02Rule014SecToThreeHalvesOverSqrtOfLinearInTanRewritingAwayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi04_03_01_02Rule014SecToThreeHalvesOverSqrtOfLinearInTanRewritingAwayFromBranchCuts] at ⊢
      try first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
    (((hasNonzeroDerivativeNear_tangent (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all) (hF.mono fun v hv => by
      first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq])).const_mul (c := -1 * (env "b")) (by grind)).const_add ((env "a"))).congr fun v => by
      slope_values [rubi04_03_01_02Rule014SecToThreeHalvesOverSqrtOfLinearInTanRewritingAwayFromBranchCuts]
      try ring⟩

theorem rubi04_03_01_02Rule014SecToThreeHalvesOverSqrtOfLinearInTanRewritingAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_03_01_02Rule014SecToThreeHalvesOverSqrtOfLinearInTanRewritingAwayFromBranchCuts.heads rubi04_03_01_02Rule014SecToThreeHalvesOverSqrtOfLinearInTanRewritingAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_03_01_02Rule014SecToThreeHalvesOverSqrtOfLinearInTanRewritingAwayFromBranchCuts.heads]) rubi04_03_01_02Rule014SecToThreeHalvesOverSqrtOfLinearInTanRewritingAwayFromBranchCuts_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi04_03_01_02Rule014SecToThreeHalvesOverSqrtOfLinearInTanRewritingAwayFromBranchCuts_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_03_01_02Rule014SecToThreeHalvesOverSqrtOfLinearInTanRewritingAwayFromBranchCuts]))

theorem rubi04_03_01_02Rule033OneOverProductOfCosToThreeHalvesAndSqrtOfLinearInTanRewritingAwayFromBranchCuts_holds_of_laws {F' : Expr} {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_03_01_02Rule033OneOverProductOfCosToThreeHalvesAndSqrtOfLinearInTanRewritingAwayFromBranchCuts.conditions rubi04_03_01_02Rule033OneOverProductOfCosToThreeHalvesAndSqrtOfLinearInTanRewritingAwayFromBranchCuts.body F'
      [((.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))), (.pow (.int 2) (.int (-1))))]) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_01_02Rule033OneOverProductOfCosToThreeHalvesAndSqrtOfLinearInTanRewritingAwayFromBranchCuts.conditions F' rubi04_03_01_02Rule033OneOverProductOfCosToThreeHalvesAndSqrtOfLinearInTanRewritingAwayFromBranchCuts.result rubi04_03_01_02Rule033OneOverProductOfCosToThreeHalvesAndSqrtOfLinearInTanRewritingAwayFromBranchCuts.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hz
  slope_values [rubi04_03_01_02Rule033OneOverProductOfCosToThreeHalvesAndSqrtOfLinearInTanRewritingAwayFromBranchCuts] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨h1, b0, f0⟩ := hc
  obtain ⟨⟨hu, hT, hA⟩, h0⟩ := hF
  have A0 := right_ne_zero_of_mul h0
  obtain ⟨hu, u0, R0, eu⟩ := pow_three_halves_eq_mul_root_of_powDefined L (hu.resolve_left fun ⟨n, hn, _⟩ => three_half_ne_int n hn)
  have hz' : I.rootDefined (a + -1 * b * I.tan (e + f * x)) 2 := L.root_of_half _ _ 1 hz (by norm_num)
  have w0 := L.pow.ne_zero _ _ hz
  have W0 := L.root_ne_zero hz' w0
  have d0 := left_ne_zero_of_mul u0
  have c0 := L.fn.tan_ne _ hT
  have rA := L.ne_zero_of_root_ne_zero hA A0
  have q := L.fn.sq (e + f * x)
  have g2 := FunctionHasDerivativeAt.tan L.fn hT rfl
  have t2 : (1 + I.tan (e + f * x) ^ 2) * I.cos (e + f * x) ^ 2 = 1 := by
    rw [L.fn.tan_eq]
    field_simp
    linear_combination q
  have t0 : 1 + I.tan (e + f * x) ^ 2 ≠ 0 := left_ne_zero_of_mul (t2 ▸ one_ne_zero)
  have e1 : (a + -1 * b * I.tan (e + f * x)) * (a + b * I.tan (e + f * x)) = -b ^ 2 * (1 + I.tan (e + f * x) ^ 2) := by linear_combination h1
  have sl : 2⁻¹ * (-1 * b * ((1 + I.tan (e + f * x) ^ 2) * f) * (a + -1 * b * I.tan (e + f * x))⁻¹) +
      2⁻¹ * (b * ((1 + I.tan (e + f * x) ^ 2) * f) * (a + b * I.tan (e + f * x))⁻¹) = I.tan (e + f * x) * f := by
    have i1 : (a + -1 * b * I.tan (e + f * x))⁻¹ = (a + b * I.tan (e + f * x)) * (-b ^ 2 * (1 + I.tan (e + f * x) ^ 2))⁻¹ := by
      rw [← e1]; field_simp
    have i2 : (a + b * I.tan (e + f * x))⁻¹ = (a + -1 * b * I.tan (e + f * x)) * (-b ^ 2 * (1 + I.tan (e + f * x) ^ 2))⁻¹ := by
      rw [← e1, mul_inv, ← mul_assoc, mul_inv_cancel₀ w0, one_mul]
    rw [i1, i2]
    generalize I.tan (e + f * x) = T at *
    generalize 1 + T ^ 2 = U at *
    field_simp
    ring
  refine ⟨⟨⟨hT, hz'⟩, hu, R0⟩, ⟨⟨⟨d0, c0⟩, ⟨hT, w0, g2⟩, hz'⟩, ⟨hT, rA, g2⟩, hA⟩, ?_, ?_⟩
  · rw [add_assoc, sl, L.fn.tan_eq]
    field_simp
    try ring
  · rw [eu]
    generalize I.root (d * I.cos (e + f * x)) 2 = R at *
    generalize I.root (a + -1 * b * I.tan (e + f * x)) 2 = W at *
    generalize I.root (a + b * I.tan (e + f * x)) 2 = Q at *
    field_simp

theorem rubi04_03_01_02Rule033OneOverProductOfCosToThreeHalvesAndSqrtOfLinearInTanRewritingAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_03_01_02Rule033OneOverProductOfCosToThreeHalvesAndSqrtOfLinearInTanRewritingAwayFromBranchCuts.conditions rubi04_03_01_02Rule033OneOverProductOfCosToThreeHalvesAndSqrtOfLinearInTanRewritingAwayFromBranchCuts.body rubi04_03_01_02Rule033OneOverProductOfCosToThreeHalvesAndSqrtOfLinearInTanRewritingAwayFromBranchCuts.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := InterpretationLaws.complexWithHeads E
  slope_values [rubi04_03_01_02Rule033OneOverProductOfCosToThreeHalvesAndSqrtOfLinearInTanRewritingAwayFromBranchCuts] at hc' hF
  simp only [rubi04_03_01_02Rule033OneOverProductOfCosToThreeHalvesAndSqrtOfLinearInTanRewritingAwayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi04_03_01_02Rule033OneOverProductOfCosToThreeHalvesAndSqrtOfLinearInTanRewritingAwayFromBranchCuts] at ⊢
      try first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
    (((hasNonzeroDerivativeNear_tangent (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all) (hF.mono fun v hv => by
      first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq])).const_mul (c := -1 * (env "b")) (by grind)).const_add ((env "a"))).congr fun v => by
      slope_values [rubi04_03_01_02Rule033OneOverProductOfCosToThreeHalvesAndSqrtOfLinearInTanRewritingAwayFromBranchCuts]
      try ring⟩

theorem rubi04_03_01_02Rule033OneOverProductOfCosToThreeHalvesAndSqrtOfLinearInTanRewritingAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_03_01_02Rule033OneOverProductOfCosToThreeHalvesAndSqrtOfLinearInTanRewritingAwayFromBranchCuts.heads rubi04_03_01_02Rule033OneOverProductOfCosToThreeHalvesAndSqrtOfLinearInTanRewritingAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_03_01_02Rule033OneOverProductOfCosToThreeHalvesAndSqrtOfLinearInTanRewritingAwayFromBranchCuts.heads]) rubi04_03_01_02Rule033OneOverProductOfCosToThreeHalvesAndSqrtOfLinearInTanRewritingAwayFromBranchCuts_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi04_03_01_02Rule033OneOverProductOfCosToThreeHalvesAndSqrtOfLinearInTanRewritingAwayFromBranchCuts_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_03_01_02Rule033OneOverProductOfCosToThreeHalvesAndSqrtOfLinearInTanRewritingAwayFromBranchCuts]))

end OSR.Rubi
