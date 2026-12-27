module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_06.StatedOffCutPowers
public import OSR.Toolkit.LocallyConstantBases
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantSums

@[expose] public section

/-! # Rubi section 4.1.6: powers and roots of a new base, off the branch cuts -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi04_01_06Rule054CosPowerTimesPowerOfLinearInSecAndTanRewritingAwayFromBranchCuts_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    {F' : Expr} (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_01_06Rule054CosPowerTimesPowerOfLinearInSecAndTanRewritingAwayFromBranchCuts.conditions rubi04_01_06Rule054CosPowerTimesPowerOfLinearInSecAndTanRewritingAwayFromBranchCuts.body F'
      [((.app2 .add (.app2 .add (.var "b") (.app2 .mul (.var "a") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))), (.var "n"))]) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_06Rule054CosPowerTimesPowerOfLinearInSecAndTanRewritingAwayFromBranchCuts.conditions F' rubi04_01_06Rule054CosPowerTimesPowerOfLinearInSecAndTanRewritingAwayFromBranchCuts.result
      rubi04_01_06Rule054CosPowerTimesPowerOfLinearInSecAndTanRewritingAwayFromBranchCuts.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true] at hz
  slope_values [rubi04_01_06Rule054CosPowerTimesPowerOfLinearInSecAndTanRewritingAwayFromBranchCuts] at hc hF hz ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n at *
  casesm* _ ∧ _
  have h1 : P.powDefined (I.cos (d + e * x)) (n) := by assumption
  have h2 : P.powDefined (a + b * I.fn .sec (d + e * x) + c * I.tan (d + e * x)) (n) := by assumption
  have z1 : P.powDefined (b + a * I.cos (d + e * x) + c * I.sin (d + e * x)) (n) := by assumption
  have n1 := L.pow.ne_zero _ _ h1
  have n2 := L.pow.ne_zero _ _ h2
  have n3 := L.pow.ne_zero _ _ z1
  have c0 : I.cos (d + e * x) ≠ 0 := L.fn.sec_ne _ (by assumption : I.fnDefined .sec (d + e * x))
  have Dsec0 := FunctionHasDerivativeAt.sec L.fn (L.fn.sec_of _ c0) rfl
  have gsec0 : I.fn .sec (d + e * x) ≠ 0 := by rw [L.fn.sec_eq]; exact inv_ne_zero c0
  have Dtan0 := FunctionHasDerivativeAt.tan L.fn (L.fn.tan_of _ c0) rfl
  have q0 := L.fn.sq (d + e * x)
  have u1 := L.alg.ne_zero _ _ h1
  have u2 := L.alg.ne_zero _ _ h2
  have u3 := L.alg.ne_zero _ _ z1
  refine ⟨by grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of], by grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of], ?_, ?_⟩
  · have hw : a + b * I.fn .sec (d + e * x) + c * I.tan (d + e * x) = (b + a * I.cos (d + e * x) + c * I.sin (d + e * x)) * (I.cos (d + e * x))⁻¹ := by
      rw [L.fn.sec_eq, L.fn.tan_eq]
      field_simp
      try ring
    have ht : 1 + I.tan (d + e * x) ^ 2 = (I.cos (d + e * x))⁻¹ ^ 2 := by
      rw [L.fn.tan_eq]
      field_simp
      linear_combination q0
    rw [hw, ht, L.fn.sec_eq, L.fn.tan_eq]
    generalize I.cos (d + e * x) = C at *
    generalize I.sin (d + e * x) = S at *
    obtain ⟨W, hW⟩ : ∃ W, W = b + a * C + c * S := ⟨_, rfl⟩
    have W0 : W ≠ 0 := hW ▸ n3
    rw [← hW]
    field_simp
    rw [hW]
    first
      | ring1
      | linear_combination c * q0
      | linear_combination -c * q0
      | grind
  · generalize P.pow (I.cos (d + e * x)) (n) = Y0 at *
    generalize P.pow (a + b * I.fn .sec (d + e * x) + c * I.tan (d + e * x)) (n) = Y1 at *
    generalize P.pow (b + a * I.cos (d + e * x) + c * I.sin (d + e * x)) (n) = Y2 at *
    try simp only [zpow_neg, zpow_one, zpow_zero, mul_one, mul_zpow, inv_zpow]
    field_simp
    try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, inv_zpow, inv_mul_cancel₀, mul_inv_cancel₀, mul_one]
    try field_simp
    try ring1
    try (rw [← mul_zpow]; congr 1; field_simp)
    try grind [L.fn.sec_eq, L.fn.csc_eq]

theorem rubi04_01_06Rule054CosPowerTimesPowerOfLinearInSecAndTanRewritingAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_01_06Rule054CosPowerTimesPowerOfLinearInSecAndTanRewritingAwayFromBranchCuts.conditions rubi04_01_06Rule054CosPowerTimesPowerOfLinearInSecAndTanRewritingAwayFromBranchCuts.body rubi04_01_06Rule054CosPowerTimesPowerOfLinearInSecAndTanRewritingAwayFromBranchCuts.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := InterpretationLaws.complexWithHeads E
  slope_values [rubi04_01_06Rule054CosPowerTimesPowerOfLinearInSecAndTanRewritingAwayFromBranchCuts] at hc' hF
  simp only [rubi04_01_06Rule054CosPowerTimesPowerOfLinearInSecAndTanRewritingAwayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi04_01_06Rule054CosPowerTimesPowerOfLinearInSecAndTanRewritingAwayFromBranchCuts] at ⊢
      try first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
    (hasNonzeroDerivativeNear_cosine_add_sine (E := E) (t := t) (a := (env "a")) (b := (env "b")) (c := (env "c")) (d := (env "d")) (e := (env "e")) (by simp_all) (by simp_all)).congr fun v => by
      slope_values [rubi04_01_06Rule054CosPowerTimesPowerOfLinearInSecAndTanRewritingAwayFromBranchCuts]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi04_01_06Rule054CosPowerTimesPowerOfLinearInSecAndTanRewritingAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_06Rule054CosPowerTimesPowerOfLinearInSecAndTanRewritingAwayFromBranchCuts.heads rubi04_01_06Rule054CosPowerTimesPowerOfLinearInSecAndTanRewritingAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_01_06Rule054CosPowerTimesPowerOfLinearInSecAndTanRewritingAwayFromBranchCuts.heads]) rubi04_01_06Rule054CosPowerTimesPowerOfLinearInSecAndTanRewritingAwayFromBranchCuts_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi04_01_06Rule054CosPowerTimesPowerOfLinearInSecAndTanRewritingAwayFromBranchCuts_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_01_06Rule054CosPowerTimesPowerOfLinearInSecAndTanRewritingAwayFromBranchCuts]))

theorem rubi04_01_06Rule055SinPowerTimesPowerOfLinearInCscAndCotRewritingAwayFromBranchCuts_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    {F' : Expr} (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_01_06Rule055SinPowerTimesPowerOfLinearInCscAndCotRewritingAwayFromBranchCuts.conditions rubi04_01_06Rule055SinPowerTimesPowerOfLinearInCscAndCotRewritingAwayFromBranchCuts.body F'
      [((.app2 .add (.app2 .add (.var "b") (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))), (.var "n"))]) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_06Rule055SinPowerTimesPowerOfLinearInCscAndCotRewritingAwayFromBranchCuts.conditions F' rubi04_01_06Rule055SinPowerTimesPowerOfLinearInCscAndCotRewritingAwayFromBranchCuts.result
      rubi04_01_06Rule055SinPowerTimesPowerOfLinearInCscAndCotRewritingAwayFromBranchCuts.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true] at hz
  slope_values [rubi04_01_06Rule055SinPowerTimesPowerOfLinearInCscAndCotRewritingAwayFromBranchCuts] at hc hF hz ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n at *
  casesm* _ ∧ _
  have h1 : P.powDefined (I.sin (d + e * x)) (n) := by assumption
  have h2 : P.powDefined (a + b * I.fn .csc (d + e * x) + c * I.fn .cot (d + e * x)) (n) := by assumption
  have z1 : P.powDefined (b + a * I.sin (d + e * x) + c * I.cos (d + e * x)) (n) := by assumption
  have n1 := L.pow.ne_zero _ _ h1
  have n2 := L.pow.ne_zero _ _ h2
  have n3 := L.pow.ne_zero _ _ z1
  have s0 : I.sin (d + e * x) ≠ 0 := L.fn.csc_ne _ (by assumption : I.fnDefined .csc (d + e * x))
  have Dcsc0 := FunctionHasDerivativeAt.csc L.fn (L.fn.csc_of _ s0) rfl
  have gcsc0 : I.fn .csc (d + e * x) ≠ 0 := by rw [L.fn.csc_eq]; exact inv_ne_zero s0
  have Dcot0 := FunctionHasDerivativeAt.cot L.fn (L.fn.cot_of _ s0) rfl
  have q0 := L.fn.sq (d + e * x)
  have u1 := L.alg.ne_zero _ _ h1
  have u2 := L.alg.ne_zero _ _ h2
  have u3 := L.alg.ne_zero _ _ z1
  refine ⟨by grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of], by grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of], ?_, ?_⟩
  · have hw : a + b * I.fn .csc (d + e * x) + c * I.fn .cot (d + e * x) = (b + a * I.sin (d + e * x) + c * I.cos (d + e * x)) * (I.sin (d + e * x))⁻¹ := by
      rw [L.fn.csc_eq, L.fn.cot_eq]
      field_simp
      try ring
    have ht : 1 + I.fn .cot (d + e * x) ^ 2 = (I.sin (d + e * x))⁻¹ ^ 2 := by
      rw [L.fn.cot_eq]
      field_simp
      linear_combination q0
    rw [hw, ht, L.fn.csc_eq, L.fn.cot_eq]
    generalize I.sin (d + e * x) = C at *
    generalize I.cos (d + e * x) = S at *
    obtain ⟨W, hW⟩ : ∃ W, W = b + a * C + c * S := ⟨_, rfl⟩
    have W0 : W ≠ 0 := hW ▸ n3
    rw [← hW]
    field_simp
    rw [hW]
    first
      | ring1
      | linear_combination c * q0
      | linear_combination -c * q0
      | grind
  · generalize P.pow (I.sin (d + e * x)) (n) = Y0 at *
    generalize P.pow (a + b * I.fn .csc (d + e * x) + c * I.fn .cot (d + e * x)) (n) = Y1 at *
    generalize P.pow (b + a * I.sin (d + e * x) + c * I.cos (d + e * x)) (n) = Y2 at *
    try simp only [zpow_neg, zpow_one, zpow_zero, mul_one, mul_zpow, inv_zpow]
    field_simp
    try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, inv_zpow, inv_mul_cancel₀, mul_inv_cancel₀, mul_one]
    try field_simp
    try ring1
    try (rw [← mul_zpow]; congr 1; field_simp)
    try grind [L.fn.sec_eq, L.fn.csc_eq]

theorem rubi04_01_06Rule055SinPowerTimesPowerOfLinearInCscAndCotRewritingAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_01_06Rule055SinPowerTimesPowerOfLinearInCscAndCotRewritingAwayFromBranchCuts.conditions rubi04_01_06Rule055SinPowerTimesPowerOfLinearInCscAndCotRewritingAwayFromBranchCuts.body rubi04_01_06Rule055SinPowerTimesPowerOfLinearInCscAndCotRewritingAwayFromBranchCuts.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := InterpretationLaws.complexWithHeads E
  slope_values [rubi04_01_06Rule055SinPowerTimesPowerOfLinearInCscAndCotRewritingAwayFromBranchCuts] at hc' hF
  simp only [rubi04_01_06Rule055SinPowerTimesPowerOfLinearInCscAndCotRewritingAwayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi04_01_06Rule055SinPowerTimesPowerOfLinearInCscAndCotRewritingAwayFromBranchCuts] at ⊢
      try first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
    (hasNonzeroDerivativeNear_cosine_add_sine (E := E) (t := t) (a := (env "c")) (b := (env "b")) (c := (env "a")) (d := (env "d")) (e := (env "e")) (by simp_all) (by simp_all)).congr fun v => by
      slope_values [rubi04_01_06Rule055SinPowerTimesPowerOfLinearInCscAndCotRewritingAwayFromBranchCuts]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi04_01_06Rule055SinPowerTimesPowerOfLinearInCscAndCotRewritingAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_06Rule055SinPowerTimesPowerOfLinearInCscAndCotRewritingAwayFromBranchCuts.heads rubi04_01_06Rule055SinPowerTimesPowerOfLinearInCscAndCotRewritingAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_01_06Rule055SinPowerTimesPowerOfLinearInCscAndCotRewritingAwayFromBranchCuts.heads]) rubi04_01_06Rule055SinPowerTimesPowerOfLinearInCscAndCotRewritingAwayFromBranchCuts_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi04_01_06Rule055SinPowerTimesPowerOfLinearInCscAndCotRewritingAwayFromBranchCuts_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_01_06Rule055SinPowerTimesPowerOfLinearInCscAndCotRewritingAwayFromBranchCuts]))

theorem rubi04_01_06Rule058SecPowerTimesPowerOfLinearInSecAndTanRewritingAwayFromBranchCuts_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    {F' : Expr} (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_01_06Rule058SecPowerTimesPowerOfLinearInSecAndTanRewritingAwayFromBranchCuts.conditions rubi04_01_06Rule058SecPowerTimesPowerOfLinearInSecAndTanRewritingAwayFromBranchCuts.body F'
      [((.app2 .add (.app2 .add (.var "b") (.app2 .mul (.var "a") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))), (.var "n"))]) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_06Rule058SecPowerTimesPowerOfLinearInSecAndTanRewritingAwayFromBranchCuts.conditions F' rubi04_01_06Rule058SecPowerTimesPowerOfLinearInSecAndTanRewritingAwayFromBranchCuts.result
      rubi04_01_06Rule058SecPowerTimesPowerOfLinearInSecAndTanRewritingAwayFromBranchCuts.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true] at hz
  slope_values [rubi04_01_06Rule058SecPowerTimesPowerOfLinearInSecAndTanRewritingAwayFromBranchCuts] at hc hF hz ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" = n at *
  casesm* _ ∧ _
  have h1 : P.powDefined (I.fn .sec (d + e * x)) (n) := by assumption
  have h2 : P.powDefined (a + b * I.fn .sec (d + e * x) + c * I.tan (d + e * x)) (m) := by assumption
  have z1 : P.powDefined (b + a * I.cos (d + e * x) + c * I.sin (d + e * x)) (n) := by assumption
  have n1 := L.pow.ne_zero _ _ h1
  have n2 := L.pow.ne_zero _ _ h2
  have n3 := L.pow.ne_zero _ _ z1
  have c0 : I.cos (d + e * x) ≠ 0 := L.fn.sec_ne _ (by assumption : I.fnDefined .sec (d + e * x))
  have Dsec0 := FunctionHasDerivativeAt.sec L.fn (L.fn.sec_of _ c0) rfl
  have gsec0 : I.fn .sec (d + e * x) ≠ 0 := by rw [L.fn.sec_eq]; exact inv_ne_zero c0
  have Dtan0 := FunctionHasDerivativeAt.tan L.fn (L.fn.tan_of _ c0) rfl
  have q0 := L.fn.sq (d + e * x)
  have hrel : m + n = 0 := by assumption
  obtain ⟨d0, e0⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow (-1) 0 0 (n) h2 h2 (by push_cast; linear_combination (1) * hrel)
  have u1 := L.alg.ne_zero _ _ h1
  have u2 := L.alg.ne_zero _ _ h2
  have u3 := L.alg.ne_zero _ _ z1
  have f0 := L.alg.ne_zero _ _ d0
  refine ⟨by grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of], by grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of], ?_, ?_⟩
  · have hw : a + b * I.fn .sec (d + e * x) + c * I.tan (d + e * x) = (b + a * I.cos (d + e * x) + c * I.sin (d + e * x)) * (I.cos (d + e * x))⁻¹ := by
      rw [L.fn.sec_eq, L.fn.tan_eq]
      field_simp
      try ring
    have ht : 1 + I.tan (d + e * x) ^ 2 = (I.cos (d + e * x))⁻¹ ^ 2 := by
      rw [L.fn.tan_eq]
      field_simp
      linear_combination q0
    rw [hw, ht, L.fn.sec_eq, L.fn.tan_eq]
    generalize I.cos (d + e * x) = C at *
    generalize I.sin (d + e * x) = S at *
    obtain ⟨W, hW⟩ : ∃ W, W = b + a * C + c * S := ⟨_, rfl⟩
    have W0 : W ≠ 0 := hW ▸ n3
    rw [← hW]
    field_simp
    rw [hW]
    first
      | ring1
      | linear_combination c * q0
      | linear_combination -c * q0
      | grind
  · rw [e0]
    generalize P.pow (I.fn .sec (d + e * x)) (n) = Y0 at *
    generalize P.pow (a + b * I.fn .sec (d + e * x) + c * I.tan (d + e * x)) (m) = Y1 at *
    generalize P.pow (b + a * I.cos (d + e * x) + c * I.sin (d + e * x)) (n) = Y2 at *
    try simp only [zpow_neg, zpow_one, zpow_zero, mul_one, mul_zpow, inv_zpow]
    field_simp
    try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, inv_zpow, inv_mul_cancel₀, mul_inv_cancel₀, mul_one]
    try field_simp
    try ring1
    try (rw [← mul_zpow]; congr 1; field_simp)
    try grind [L.fn.sec_eq, L.fn.csc_eq]

theorem rubi04_01_06Rule058SecPowerTimesPowerOfLinearInSecAndTanRewritingAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_01_06Rule058SecPowerTimesPowerOfLinearInSecAndTanRewritingAwayFromBranchCuts.conditions rubi04_01_06Rule058SecPowerTimesPowerOfLinearInSecAndTanRewritingAwayFromBranchCuts.body rubi04_01_06Rule058SecPowerTimesPowerOfLinearInSecAndTanRewritingAwayFromBranchCuts.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := InterpretationLaws.complexWithHeads E
  slope_values [rubi04_01_06Rule058SecPowerTimesPowerOfLinearInSecAndTanRewritingAwayFromBranchCuts] at hc' hF
  simp only [rubi04_01_06Rule058SecPowerTimesPowerOfLinearInSecAndTanRewritingAwayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi04_01_06Rule058SecPowerTimesPowerOfLinearInSecAndTanRewritingAwayFromBranchCuts] at ⊢
      try first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
    (hasNonzeroDerivativeNear_cosine_add_sine (E := E) (t := t) (a := (env "a")) (b := (env "b")) (c := (env "c")) (d := (env "d")) (e := (env "e")) (by simp_all) (by simp_all)).congr fun v => by
      slope_values [rubi04_01_06Rule058SecPowerTimesPowerOfLinearInSecAndTanRewritingAwayFromBranchCuts]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi04_01_06Rule058SecPowerTimesPowerOfLinearInSecAndTanRewritingAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_06Rule058SecPowerTimesPowerOfLinearInSecAndTanRewritingAwayFromBranchCuts.heads rubi04_01_06Rule058SecPowerTimesPowerOfLinearInSecAndTanRewritingAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_01_06Rule058SecPowerTimesPowerOfLinearInSecAndTanRewritingAwayFromBranchCuts.heads]) rubi04_01_06Rule058SecPowerTimesPowerOfLinearInSecAndTanRewritingAwayFromBranchCuts_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi04_01_06Rule058SecPowerTimesPowerOfLinearInSecAndTanRewritingAwayFromBranchCuts_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_01_06Rule058SecPowerTimesPowerOfLinearInSecAndTanRewritingAwayFromBranchCuts]))

theorem rubi04_01_06Rule059CscPowerTimesPowerOfLinearInCscAndCotRewritingAwayFromBranchCuts_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    {F' : Expr} (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_01_06Rule059CscPowerTimesPowerOfLinearInCscAndCotRewritingAwayFromBranchCuts.conditions rubi04_01_06Rule059CscPowerTimesPowerOfLinearInCscAndCotRewritingAwayFromBranchCuts.body F'
      [((.app2 .add (.app2 .add (.var "b") (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))), (.var "n"))]) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_06Rule059CscPowerTimesPowerOfLinearInCscAndCotRewritingAwayFromBranchCuts.conditions F' rubi04_01_06Rule059CscPowerTimesPowerOfLinearInCscAndCotRewritingAwayFromBranchCuts.result
      rubi04_01_06Rule059CscPowerTimesPowerOfLinearInCscAndCotRewritingAwayFromBranchCuts.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true] at hz
  slope_values [rubi04_01_06Rule059CscPowerTimesPowerOfLinearInCscAndCotRewritingAwayFromBranchCuts] at hc hF hz ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" = n at *
  casesm* _ ∧ _
  have h1 : P.powDefined (I.fn .csc (d + e * x)) (n) := by assumption
  have h2 : P.powDefined (a + b * I.fn .csc (d + e * x) + c * I.fn .cot (d + e * x)) (m) := by assumption
  have z1 : P.powDefined (b + a * I.sin (d + e * x) + c * I.cos (d + e * x)) (n) := by assumption
  have n1 := L.pow.ne_zero _ _ h1
  have n2 := L.pow.ne_zero _ _ h2
  have n3 := L.pow.ne_zero _ _ z1
  have s0 : I.sin (d + e * x) ≠ 0 := L.fn.csc_ne _ (by assumption : I.fnDefined .csc (d + e * x))
  have Dcsc0 := FunctionHasDerivativeAt.csc L.fn (L.fn.csc_of _ s0) rfl
  have gcsc0 : I.fn .csc (d + e * x) ≠ 0 := by rw [L.fn.csc_eq]; exact inv_ne_zero s0
  have Dcot0 := FunctionHasDerivativeAt.cot L.fn (L.fn.cot_of _ s0) rfl
  have q0 := L.fn.sq (d + e * x)
  have hrel : m + n = 0 := by assumption
  obtain ⟨d0, e0⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow (-1) 0 0 (n) h2 h2 (by push_cast; linear_combination (1) * hrel)
  have u1 := L.alg.ne_zero _ _ h1
  have u2 := L.alg.ne_zero _ _ h2
  have u3 := L.alg.ne_zero _ _ z1
  have f0 := L.alg.ne_zero _ _ d0
  refine ⟨by grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of], by grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of], ?_, ?_⟩
  · have hw : a + b * I.fn .csc (d + e * x) + c * I.fn .cot (d + e * x) = (b + a * I.sin (d + e * x) + c * I.cos (d + e * x)) * (I.sin (d + e * x))⁻¹ := by
      rw [L.fn.csc_eq, L.fn.cot_eq]
      field_simp
      try ring
    have ht : 1 + I.fn .cot (d + e * x) ^ 2 = (I.sin (d + e * x))⁻¹ ^ 2 := by
      rw [L.fn.cot_eq]
      field_simp
      linear_combination q0
    rw [hw, ht, L.fn.csc_eq, L.fn.cot_eq]
    generalize I.sin (d + e * x) = C at *
    generalize I.cos (d + e * x) = S at *
    obtain ⟨W, hW⟩ : ∃ W, W = b + a * C + c * S := ⟨_, rfl⟩
    have W0 : W ≠ 0 := hW ▸ n3
    rw [← hW]
    field_simp
    rw [hW]
    first
      | ring1
      | linear_combination c * q0
      | linear_combination -c * q0
      | grind
  · rw [e0]
    generalize P.pow (I.fn .csc (d + e * x)) (n) = Y0 at *
    generalize P.pow (a + b * I.fn .csc (d + e * x) + c * I.fn .cot (d + e * x)) (m) = Y1 at *
    generalize P.pow (b + a * I.sin (d + e * x) + c * I.cos (d + e * x)) (n) = Y2 at *
    try simp only [zpow_neg, zpow_one, zpow_zero, mul_one, mul_zpow, inv_zpow]
    field_simp
    try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, inv_zpow, inv_mul_cancel₀, mul_inv_cancel₀, mul_one]
    try field_simp
    try ring1
    try (rw [← mul_zpow]; congr 1; field_simp)
    try grind [L.fn.sec_eq, L.fn.csc_eq]

theorem rubi04_01_06Rule059CscPowerTimesPowerOfLinearInCscAndCotRewritingAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_01_06Rule059CscPowerTimesPowerOfLinearInCscAndCotRewritingAwayFromBranchCuts.conditions rubi04_01_06Rule059CscPowerTimesPowerOfLinearInCscAndCotRewritingAwayFromBranchCuts.body rubi04_01_06Rule059CscPowerTimesPowerOfLinearInCscAndCotRewritingAwayFromBranchCuts.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := InterpretationLaws.complexWithHeads E
  slope_values [rubi04_01_06Rule059CscPowerTimesPowerOfLinearInCscAndCotRewritingAwayFromBranchCuts] at hc' hF
  simp only [rubi04_01_06Rule059CscPowerTimesPowerOfLinearInCscAndCotRewritingAwayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi04_01_06Rule059CscPowerTimesPowerOfLinearInCscAndCotRewritingAwayFromBranchCuts] at ⊢
      try first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
    (hasNonzeroDerivativeNear_cosine_add_sine (E := E) (t := t) (a := (env "c")) (b := (env "b")) (c := (env "a")) (d := (env "d")) (e := (env "e")) (by simp_all) (by simp_all)).congr fun v => by
      slope_values [rubi04_01_06Rule059CscPowerTimesPowerOfLinearInCscAndCotRewritingAwayFromBranchCuts]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi04_01_06Rule059CscPowerTimesPowerOfLinearInCscAndCotRewritingAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_06Rule059CscPowerTimesPowerOfLinearInCscAndCotRewritingAwayFromBranchCuts.heads rubi04_01_06Rule059CscPowerTimesPowerOfLinearInCscAndCotRewritingAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_01_06Rule059CscPowerTimesPowerOfLinearInCscAndCotRewritingAwayFromBranchCuts.heads]) rubi04_01_06Rule059CscPowerTimesPowerOfLinearInCscAndCotRewritingAwayFromBranchCuts_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi04_01_06Rule059CscPowerTimesPowerOfLinearInCscAndCotRewritingAwayFromBranchCuts_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_01_06Rule059CscPowerTimesPowerOfLinearInCscAndCotRewritingAwayFromBranchCuts]))

end OSR.Rubi
