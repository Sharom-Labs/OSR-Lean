module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_03_01_02.StatedOffCutPowers
public import OSR.Toolkit.LocallyConstantBases
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantTrigonometric

@[expose] public section

/-! # Rubi section 4.3.1.2: powers and roots of a new base, off the branch cuts -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi04_03_01_02Rule022SecPowerTimesPowerOfLinearInTanRewritingAwayFromBranchCuts_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    {F' : Expr} (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_03_01_02Rule022SecPowerTimesPowerOfLinearInTanRewritingAwayFromBranchCuts.conditions rubi04_03_01_02Rule022SecPowerTimesPowerOfLinearInTanRewritingAwayFromBranchCuts.body F'
      [((.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))), (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1))))), ((.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))), (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))))]) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_01_02Rule022SecPowerTimesPowerOfLinearInTanRewritingAwayFromBranchCuts.conditions F' rubi04_03_01_02Rule022SecPowerTimesPowerOfLinearInTanRewritingAwayFromBranchCuts.result
      rubi04_03_01_02Rule022SecPowerTimesPowerOfLinearInTanRewritingAwayFromBranchCuts.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true] at hz
  slope_values [rubi04_03_01_02Rule022SecPowerTimesPowerOfLinearInTanRewritingAwayFromBranchCuts] at hc hF hz ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  casesm* _ ∧ _
  have h1 : P.powDefined (d * I.fn .sec (e + f * x)) (m) := by assumption
  have h2 : P.powDefined (a + b * I.tan (e + f * x)) (n) := by assumption
  have z1 : P.powDefined (a + b * I.tan (e + f * x)) (m * 2⁻¹) := by assumption
  have z2 : P.powDefined (a + -1 * b * I.tan (e + f * x)) (m * 2⁻¹) := by assumption
  have n1 := L.pow.ne_zero _ _ h1
  have n2 := L.pow.ne_zero _ _ h2
  have n3 := L.pow.ne_zero _ _ z2
  have c0 : I.cos (e + f * x) ≠ 0 := L.fn.sec_ne _ (by assumption : I.fnDefined .sec (e + f * x))
  have Dsec0 := FunctionHasDerivativeAt.sec L.fn (L.fn.sec_of _ c0) rfl
  have gsec0 : I.fn .sec (e + f * x) ≠ 0 := by rw [L.fn.sec_eq]; exact inv_ne_zero c0
  have Dtan0 := FunctionHasDerivativeAt.tan L.fn (L.fn.tan_of _ c0) rfl
  have q0 := L.fn.sq (e + f * x)
  obtain ⟨d0, e0⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 1 0 (m * 2⁻¹ + n) h2 z1 (by push_cast; ring)
  have u1 := L.alg.ne_zero _ _ h1
  have u2 := L.alg.ne_zero _ _ h2
  have u3 := L.alg.ne_zero _ _ z1
  have u4 := L.alg.ne_zero _ _ z2
  have f0 := L.alg.ne_zero _ _ d0
  refine ⟨by grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of], by grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of], ?_, ?_⟩
  · have h0 : a ^ 2 + b ^ 2 = 0 := by assumption
    have e1 : (a + -1 * b * I.tan (e + f * x)) * (a + b * I.tan (e + f * x)) = -b ^ 2 * (1 + I.tan (e + f * x) ^ 2) := by
      linear_combination h0
    have sl : 2⁻¹ * (-1 * b * ((1 + I.tan (e + f * x) ^ 2) * f) * (a + -1 * b * I.tan (e + f * x))⁻¹) +
        2⁻¹ * (b * ((1 + I.tan (e + f * x) ^ 2) * f) * (a + b * I.tan (e + f * x))⁻¹) = I.tan (e + f * x) * f := by
      have K0 : -b ^ 2 * (1 + I.tan (e + f * x) ^ 2) ≠ 0 := e1 ▸ mul_ne_zero n3 n2
      have b0 : b ≠ 0 := fun h => K0 (by rw [h]; ring)
      have t0 : 1 + I.tan (e + f * x) ^ 2 ≠ 0 := right_ne_zero_of_mul K0
      have i1 : (a + -1 * b * I.tan (e + f * x))⁻¹ = (a + b * I.tan (e + f * x)) * (-b ^ 2 * (1 + I.tan (e + f * x) ^ 2))⁻¹ := by
        rw [← e1]; field_simp
      have i2 : (a + b * I.tan (e + f * x))⁻¹ = (a + -1 * b * I.tan (e + f * x)) * (-b ^ 2 * (1 + I.tan (e + f * x) ^ 2))⁻¹ := by
        rw [← e1, mul_inv, ← mul_assoc, mul_inv_cancel₀ n3, one_mul]
      rw [i1, i2]
      generalize I.tan (e + f * x) = T at *
      generalize 1 + T ^ 2 = U at *
      field_simp
      ring
    linear_combination (m * I.tan (e + f * x) * f) * mul_inv_cancel₀ gsec0 - m * sl
  · rw [e0]
    generalize P.pow (d * I.fn .sec (e + f * x)) (m) = Y0 at *
    generalize P.pow (a + b * I.tan (e + f * x)) (n) = Y1 at *
    generalize P.pow (a + b * I.tan (e + f * x)) (m * 2⁻¹) = Y2 at *
    generalize P.pow (a + -1 * b * I.tan (e + f * x)) (m * 2⁻¹) = Y3 at *
    try simp only [zpow_neg, zpow_one, zpow_zero, mul_one, mul_zpow, inv_zpow]
    field_simp
    try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, inv_zpow, inv_mul_cancel₀, mul_inv_cancel₀, mul_one]
    try field_simp
    try ring1
    try grind [L.fn.sec_eq, L.fn.csc_eq]

theorem rubi04_03_01_02Rule022SecPowerTimesPowerOfLinearInTanRewritingAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_03_01_02Rule022SecPowerTimesPowerOfLinearInTanRewritingAwayFromBranchCuts.conditions rubi04_03_01_02Rule022SecPowerTimesPowerOfLinearInTanRewritingAwayFromBranchCuts.body rubi04_03_01_02Rule022SecPowerTimesPowerOfLinearInTanRewritingAwayFromBranchCuts.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := InterpretationLaws.complexWithHeads E
  slope_values [rubi04_03_01_02Rule022SecPowerTimesPowerOfLinearInTanRewritingAwayFromBranchCuts] at hc' hF
  simp only [rubi04_03_01_02Rule022SecPowerTimesPowerOfLinearInTanRewritingAwayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
        slope_values [rubi04_03_01_02Rule022SecPowerTimesPowerOfLinearInTanRewritingAwayFromBranchCuts] at ⊢
        try first
          | grind
          | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
      (((hasNonzeroDerivativeNear_tangent (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all) (hF.mono fun v hv => by
      first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq])).const_mul (c := (env "b")) (by grind)).const_add ((env "a"))).congr fun v => by
        slope_values [rubi04_03_01_02Rule022SecPowerTimesPowerOfLinearInTanRewritingAwayFromBranchCuts]
        try ring⟩
  · exact ⟨hF.mono fun v hv => by
        slope_values [rubi04_03_01_02Rule022SecPowerTimesPowerOfLinearInTanRewritingAwayFromBranchCuts] at ⊢
        try first
          | grind
          | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
      (((hasNonzeroDerivativeNear_tangent (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all) (hF.mono fun v hv => by
      first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq])).const_mul (c := -1 * (env "b")) (by grind)).const_add ((env "a"))).congr fun v => by
        slope_values [rubi04_03_01_02Rule022SecPowerTimesPowerOfLinearInTanRewritingAwayFromBranchCuts]
        try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rubi04_03_01_02Rule022SecPowerTimesPowerOfLinearInTanRewritingAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_03_01_02Rule022SecPowerTimesPowerOfLinearInTanRewritingAwayFromBranchCuts.heads rubi04_03_01_02Rule022SecPowerTimesPowerOfLinearInTanRewritingAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_03_01_02Rule022SecPowerTimesPowerOfLinearInTanRewritingAwayFromBranchCuts.heads]) rubi04_03_01_02Rule022SecPowerTimesPowerOfLinearInTanRewritingAwayFromBranchCuts_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi04_03_01_02Rule022SecPowerTimesPowerOfLinearInTanRewritingAwayFromBranchCuts_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_03_01_02Rule022SecPowerTimesPowerOfLinearInTanRewritingAwayFromBranchCuts]))

end OSR.Rubi
