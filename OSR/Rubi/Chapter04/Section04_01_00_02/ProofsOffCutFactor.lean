module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_00_02.StatedOffCutFactor
public import OSR.Toolkit.LocallyConstantBases
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantTrigonometric

@[expose] public section

/-! # Rubi section 4.1.0.2: a factor taken out of the integral, over ℂ off its branch cuts -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi04_01_00_02Rule013SinPowerTimesTanPowerRewritingAwayFromBranchCuts_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    {F' : Expr} (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_01_00_02Rule013SinPowerTimesTanPowerRewritingAwayFromBranchCuts.conditions rubi04_01_00_02Rule013SinPowerTimesTanPowerRewritingAwayFromBranchCuts.body F'
      [((.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))), (.var "n")), ((.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))), (.var "n"))]) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_00_02Rule013SinPowerTimesTanPowerRewritingAwayFromBranchCuts.conditions F' rubi04_01_00_02Rule013SinPowerTimesTanPowerRewritingAwayFromBranchCuts.result
      rubi04_01_00_02Rule013SinPowerTimesTanPowerRewritingAwayFromBranchCuts.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true] at hz
  slope_values [rubi04_01_00_02Rule013SinPowerTimesTanPowerRewritingAwayFromBranchCuts] at hc hF hz ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  casesm* _ ∧ _
  have h1 : P.powDefined (a * I.sin (e + f * x)) (m) := by assumption
  have h2 : P.powDefined (b * I.tan (e + f * x)) (n) := by assumption
  have z1 : P.powDefined (a * I.sin (e + f * x)) (n) := by assumption
  have z2 : P.powDefined (I.cos (e + f * x)) (n) := by assumption
  have n1 := L.pow.ne_zero _ _ h1
  have n2 := L.pow.ne_zero _ _ h2
  have n3 := L.pow.ne_zero _ _ z2
  have s0 : I.sin (e + f * x) ≠ 0 := fun h => n1 (by simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h])
  have c0 : I.cos (e + f * x) ≠ 0 := L.fn.tan_ne _ (by assumption : I.tanDefined (e + f * x))
  have Dtan0 := FunctionHasDerivativeAt.tan L.fn (L.fn.tan_of _ c0) rfl
  have gtan0 : I.tan (e + f * x) ≠ 0 := by rw [L.fn.tan_eq]; exact mul_ne_zero s0 (inv_ne_zero c0)
  have q0 := L.fn.sq (e + f * x)
  obtain ⟨d0, e0⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 1 0 (m + n) h1 z1 (by push_cast; ring)
  have u1 := L.alg.ne_zero _ _ h1
  have u2 := L.alg.ne_zero _ _ z1
  have u3 := L.alg.ne_zero _ _ h2
  have u4 := L.alg.ne_zero _ _ z2
  have f0 := L.alg.ne_zero _ _ d0
  refine ⟨by grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of], by grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of], ?_, ?_⟩
  · try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
    field_simp
    first
      | ring1
      | grind
  · rw [e0]
    generalize P.pow (a * I.sin (e + f * x)) (m) = Y0 at *
    generalize P.pow (a * I.sin (e + f * x)) (n) = Y1 at *
    generalize P.pow (b * I.tan (e + f * x)) (n) = Y2 at *
    generalize P.pow (I.cos (e + f * x)) (n) = Y3 at *
    try simp only [zpow_neg, zpow_one, zpow_zero, mul_one, mul_zpow, inv_zpow]
    field_simp
    try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, inv_zpow, inv_mul_cancel₀, mul_inv_cancel₀, mul_one]
    try field_simp
    try ring1
    try grind [L.fn.sec_eq, L.fn.csc_eq]

theorem rubi04_01_00_02Rule013SinPowerTimesTanPowerRewritingAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_01_00_02Rule013SinPowerTimesTanPowerRewritingAwayFromBranchCuts.conditions rubi04_01_00_02Rule013SinPowerTimesTanPowerRewritingAwayFromBranchCuts.body rubi04_01_00_02Rule013SinPowerTimesTanPowerRewritingAwayFromBranchCuts.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := InterpretationLaws.complexWithHeads E
  slope_values [rubi04_01_00_02Rule013SinPowerTimesTanPowerRewritingAwayFromBranchCuts] at hc' hF
  simp only [rubi04_01_00_02Rule013SinPowerTimesTanPowerRewritingAwayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
        slope_values [rubi04_01_00_02Rule013SinPowerTimesTanPowerRewritingAwayFromBranchCuts] at ⊢
        try first
          | grind
          | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
      ((hasNonzeroDerivativeNear_sine (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all)).const_mul (c := (env "a")) (by grind)).congr fun v => by
        slope_values [rubi04_01_00_02Rule013SinPowerTimesTanPowerRewritingAwayFromBranchCuts]
        try ring⟩
  · exact ⟨hF.mono fun v hv => by
        slope_values [rubi04_01_00_02Rule013SinPowerTimesTanPowerRewritingAwayFromBranchCuts] at ⊢
        try first
          | grind
          | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
      (hasNonzeroDerivativeNear_cosine (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all)).congr fun v => by
        slope_values [rubi04_01_00_02Rule013SinPowerTimesTanPowerRewritingAwayFromBranchCuts]
        try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rubi04_01_00_02Rule013SinPowerTimesTanPowerRewritingAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_00_02Rule013SinPowerTimesTanPowerRewritingAwayFromBranchCuts.heads rubi04_01_00_02Rule013SinPowerTimesTanPowerRewritingAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_01_00_02Rule013SinPowerTimesTanPowerRewritingAwayFromBranchCuts.heads]) rubi04_01_00_02Rule013SinPowerTimesTanPowerRewritingAwayFromBranchCuts_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi04_01_00_02Rule013SinPowerTimesTanPowerRewritingAwayFromBranchCuts_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_01_00_02Rule013SinPowerTimesTanPowerRewritingAwayFromBranchCuts]))

theorem rubi04_01_00_02Rule014SinPowerTimesTanPowerRewritingAwayFromBranchCuts_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    {F' : Expr} (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_01_00_02Rule014SinPowerTimesTanPowerRewritingAwayFromBranchCuts.conditions rubi04_01_00_02Rule014SinPowerTimesTanPowerRewritingAwayFromBranchCuts.body F'
      [((.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))), (.app2 .add (.var "m") (.var "n"))), ((.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))), (.var "n"))]) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_00_02Rule014SinPowerTimesTanPowerRewritingAwayFromBranchCuts.conditions F' rubi04_01_00_02Rule014SinPowerTimesTanPowerRewritingAwayFromBranchCuts.result
      rubi04_01_00_02Rule014SinPowerTimesTanPowerRewritingAwayFromBranchCuts.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true] at hz
  slope_values [rubi04_01_00_02Rule014SinPowerTimesTanPowerRewritingAwayFromBranchCuts] at hc hF hz ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  casesm* _ ∧ _
  have h1 : P.powDefined (a * I.sin (e + f * x)) (m) := by assumption
  have h2 : P.powDefined (b * I.tan (e + f * x)) (n) := by assumption
  have z1 : P.powDefined (a * I.sin (e + f * x)) (m + n) := by assumption
  have z2 : P.powDefined (I.cos (e + f * x)) (n) := by assumption
  have n1 := L.pow.ne_zero _ _ h1
  have n2 := L.pow.ne_zero _ _ h2
  have n3 := L.pow.ne_zero _ _ z2
  have s0 : I.sin (e + f * x) ≠ 0 := fun h => n1 (by simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h])
  have c0 : I.cos (e + f * x) ≠ 0 := L.fn.tan_ne _ (by assumption : I.tanDefined (e + f * x))
  have Dtan0 := FunctionHasDerivativeAt.tan L.fn (L.fn.tan_of _ c0) rfl
  have gtan0 : I.tan (e + f * x) ≠ 0 := by rw [L.fn.tan_eq]; exact mul_ne_zero s0 (inv_ne_zero c0)
  have q0 := L.fn.sq (e + f * x)
  obtain ⟨d0, e0⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow (-1) 1 1 (n + 1) h1 z1 (by push_cast; ring)
  obtain ⟨d1, e1⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 0 1 (n + 1) z2 z2 (by push_cast; ring)
  obtain ⟨d2, e2⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 0 1 (n + 1) h2 h2 (by push_cast; ring)
  have u1 := L.alg.ne_zero _ _ h1
  have u2 := L.alg.ne_zero _ _ z1
  have u3 := L.alg.ne_zero _ _ h2
  have u4 := L.alg.ne_zero _ _ z2
  have f0 := L.alg.ne_zero _ _ d0
  have f1 := L.alg.ne_zero _ _ d1
  have f2 := L.alg.ne_zero _ _ d2
  refine ⟨by grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of], by grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of], ?_, ?_⟩
  · try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
    field_simp
    first
      | ring1
      | grind
  · rw [e0, e1, e2]
    generalize P.pow (a * I.sin (e + f * x)) (m) = Y0 at *
    generalize P.pow (a * I.sin (e + f * x)) (m + n) = Y1 at *
    generalize P.pow (b * I.tan (e + f * x)) (n) = Y2 at *
    generalize P.pow (I.cos (e + f * x)) (n) = Y3 at *
    try simp only [zpow_neg, zpow_one, zpow_zero, mul_one, mul_zpow, inv_zpow]
    field_simp
    try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, inv_zpow, inv_mul_cancel₀, mul_inv_cancel₀, mul_one]
    try field_simp
    try ring1
    try grind [L.fn.sec_eq, L.fn.csc_eq]

theorem rubi04_01_00_02Rule014SinPowerTimesTanPowerRewritingAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_01_00_02Rule014SinPowerTimesTanPowerRewritingAwayFromBranchCuts.conditions rubi04_01_00_02Rule014SinPowerTimesTanPowerRewritingAwayFromBranchCuts.body rubi04_01_00_02Rule014SinPowerTimesTanPowerRewritingAwayFromBranchCuts.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := InterpretationLaws.complexWithHeads E
  slope_values [rubi04_01_00_02Rule014SinPowerTimesTanPowerRewritingAwayFromBranchCuts] at hc' hF
  simp only [rubi04_01_00_02Rule014SinPowerTimesTanPowerRewritingAwayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
        slope_values [rubi04_01_00_02Rule014SinPowerTimesTanPowerRewritingAwayFromBranchCuts] at ⊢
        try first
          | grind
          | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
      ((hasNonzeroDerivativeNear_sine (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all)).const_mul (c := (env "a")) (by grind)).congr fun v => by
        slope_values [rubi04_01_00_02Rule014SinPowerTimesTanPowerRewritingAwayFromBranchCuts]
        try ring⟩
  · exact ⟨hF.mono fun v hv => by
        slope_values [rubi04_01_00_02Rule014SinPowerTimesTanPowerRewritingAwayFromBranchCuts] at ⊢
        try first
          | grind
          | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
      (hasNonzeroDerivativeNear_cosine (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all)).congr fun v => by
        slope_values [rubi04_01_00_02Rule014SinPowerTimesTanPowerRewritingAwayFromBranchCuts]
        try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rubi04_01_00_02Rule014SinPowerTimesTanPowerRewritingAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_00_02Rule014SinPowerTimesTanPowerRewritingAwayFromBranchCuts.heads rubi04_01_00_02Rule014SinPowerTimesTanPowerRewritingAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_01_00_02Rule014SinPowerTimesTanPowerRewritingAwayFromBranchCuts.heads]) rubi04_01_00_02Rule014SinPowerTimesTanPowerRewritingAwayFromBranchCuts_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi04_01_00_02Rule014SinPowerTimesTanPowerRewritingAwayFromBranchCuts_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_01_00_02Rule014SinPowerTimesTanPowerRewritingAwayFromBranchCuts]))

theorem rubi04_01_00_02Rule015CosPowerTimesTanPowerRewritingAwayFromBranchCuts_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    {F' : Expr} (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_01_00_02Rule015CosPowerTimesTanPowerRewritingAwayFromBranchCuts.conditions rubi04_01_00_02Rule015CosPowerTimesTanPowerRewritingAwayFromBranchCuts.body F'
      [((.app2 .mul (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.var "a") (.int (-1)))), (.var "m"))]) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_00_02Rule015CosPowerTimesTanPowerRewritingAwayFromBranchCuts.conditions F' rubi04_01_00_02Rule015CosPowerTimesTanPowerRewritingAwayFromBranchCuts.result
      rubi04_01_00_02Rule015CosPowerTimesTanPowerRewritingAwayFromBranchCuts.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true] at hz
  slope_values [rubi04_01_00_02Rule015CosPowerTimesTanPowerRewritingAwayFromBranchCuts] at hc hF hz ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  generalize I.ext.fn "k" [m] = K at *
  casesm* _ ∧ _
  obtain ⟨j, rfl⟩ : ∃ j : ℤ, K = ↑j := by assumption
  have h1 : P.powDefined (a * I.cos (e + f * x)) (m) := by assumption
  have h2 : P.powDefined (b * I.tan (e + f * x)) (n) := by assumption
  have z1 : P.powDefined (I.fn .sec (e + f * x) * a⁻¹) (m) := by assumption
  have n1 := L.pow.ne_zero _ _ h1
  have n2 := L.pow.ne_zero _ _ h2
  have n3 := L.pow.ne_zero _ _ z1
  have s0 : I.sin (e + f * x) ≠ 0 := fun h => n2 (by simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h])
  have c0 : I.cos (e + f * x) ≠ 0 := L.fn.tan_ne _ (by assumption : I.tanDefined (e + f * x))
  have Dsec0 := FunctionHasDerivativeAt.sec L.fn (L.fn.sec_of _ c0) rfl
  have gsec0 : I.fn .sec (e + f * x) ≠ 0 := by rw [L.fn.sec_eq]; exact inv_ne_zero c0
  have Dtan0 := FunctionHasDerivativeAt.tan L.fn (L.fn.tan_of _ c0) rfl
  have gtan0 : I.tan (e + f * x) ≠ 0 := by rw [L.fn.tan_eq]; exact mul_ne_zero s0 (inv_ne_zero c0)
  have q0 := L.fn.sq (e + f * x)
  obtain ⟨d0, e0⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 0 (-j) (m + -1 * ↑j) z1 z1 (by push_cast; ring)
  obtain ⟨d1, e1⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 0 (-j) (m + -1 * ↑j) h1 h1 (by push_cast; ring)
  have u1 := L.alg.ne_zero _ _ h1
  have u2 := L.alg.ne_zero _ _ h2
  have u3 := L.alg.ne_zero _ _ z1
  have f0 := L.alg.ne_zero _ _ d0
  have f1 := L.alg.ne_zero _ _ d1
  refine ⟨by grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of], by grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of], ?_, ?_⟩
  · try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
    field_simp
    first
      | ring1
      | grind
  · rw [e0, e1]
    try simp only [L.pow.pow_int]
    generalize P.pow (a * I.cos (e + f * x)) (m) = Y0 at *
    generalize P.pow (b * I.tan (e + f * x)) (n) = Y1 at *
    generalize P.pow (I.fn .sec (e + f * x) * a⁻¹) (m) = Y2 at *
    try simp only [zpow_neg, zpow_one, zpow_zero, mul_one, mul_zpow, inv_zpow]
    field_simp
    try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, inv_zpow, inv_mul_cancel₀, mul_inv_cancel₀, mul_one]
    try field_simp
    try ring1
    try grind [L.fn.sec_eq, L.fn.csc_eq]

theorem rubi04_01_00_02Rule015CosPowerTimesTanPowerRewritingAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_01_00_02Rule015CosPowerTimesTanPowerRewritingAwayFromBranchCuts.conditions rubi04_01_00_02Rule015CosPowerTimesTanPowerRewritingAwayFromBranchCuts.body rubi04_01_00_02Rule015CosPowerTimesTanPowerRewritingAwayFromBranchCuts.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := InterpretationLaws.complexWithHeads E
  slope_values [rubi04_01_00_02Rule015CosPowerTimesTanPowerRewritingAwayFromBranchCuts] at hc' hF
  simp only [rubi04_01_00_02Rule015CosPowerTimesTanPowerRewritingAwayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi04_01_00_02Rule015CosPowerTimesTanPowerRewritingAwayFromBranchCuts] at ⊢
      try first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
    ((hasNonzeroDerivativeNear_secant (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all) (hF.mono fun v hv => by
      first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq])).const_mul (c := (env "a")⁻¹) (by grind)).congr fun v => by
      slope_values [rubi04_01_00_02Rule015CosPowerTimesTanPowerRewritingAwayFromBranchCuts]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi04_01_00_02Rule015CosPowerTimesTanPowerRewritingAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_00_02Rule015CosPowerTimesTanPowerRewritingAwayFromBranchCuts.heads rubi04_01_00_02Rule015CosPowerTimesTanPowerRewritingAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_01_00_02Rule015CosPowerTimesTanPowerRewritingAwayFromBranchCuts.heads]) rubi04_01_00_02Rule015CosPowerTimesTanPowerRewritingAwayFromBranchCuts_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi04_01_00_02Rule015CosPowerTimesTanPowerRewritingAwayFromBranchCuts_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_01_00_02Rule015CosPowerTimesTanPowerRewritingAwayFromBranchCuts]))

theorem rubi04_01_00_02Rule016CotPowerTimesTanPowerRewritingAwayFromBranchCuts_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    {F' : Expr} (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_01_00_02Rule016CotPowerTimesTanPowerRewritingAwayFromBranchCuts.conditions rubi04_01_00_02Rule016CotPowerTimesTanPowerRewritingAwayFromBranchCuts.body F'
      [((.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))), (.var "m"))]) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_00_02Rule016CotPowerTimesTanPowerRewritingAwayFromBranchCuts.conditions F' rubi04_01_00_02Rule016CotPowerTimesTanPowerRewritingAwayFromBranchCuts.result
      rubi04_01_00_02Rule016CotPowerTimesTanPowerRewritingAwayFromBranchCuts.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true] at hz
  slope_values [rubi04_01_00_02Rule016CotPowerTimesTanPowerRewritingAwayFromBranchCuts] at hc hF hz ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  casesm* _ ∧ _
  have h1 : P.powDefined (a * I.fn .cot (e + f * x)) (m) := by assumption
  have h2 : P.powDefined (b * I.tan (e + f * x)) (n) := by assumption
  have z1 : P.powDefined (b * I.tan (e + f * x)) (m) := by assumption
  have n1 := L.pow.ne_zero _ _ h1
  have n2 := L.pow.ne_zero _ _ h2
  have s0 : I.sin (e + f * x) ≠ 0 := L.fn.cot_ne _ (by assumption : I.fnDefined .cot (e + f * x))
  have c0 : I.cos (e + f * x) ≠ 0 := L.fn.tan_ne _ (by assumption : I.tanDefined (e + f * x))
  have Dtan0 := FunctionHasDerivativeAt.tan L.fn (L.fn.tan_of _ c0) rfl
  have gtan0 : I.tan (e + f * x) ≠ 0 := by rw [L.fn.tan_eq]; exact mul_ne_zero s0 (inv_ne_zero c0)
  have Dcot0 := FunctionHasDerivativeAt.cot L.fn (L.fn.cot_of _ s0) rfl
  have gcot0 : I.fn .cot (e + f * x) ≠ 0 := by rw [L.fn.cot_eq]; exact mul_ne_zero c0 (inv_ne_zero s0)
  have tc0 : I.fn .cot (e + f * x) = (I.tan (e + f * x))⁻¹ := by rw [L.fn.tan_eq, L.fn.cot_eq]; field_simp
  have q0 := L.fn.sq (e + f * x)
  obtain ⟨d0, e0⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 (-1) 0 (n + -1 * m) h2 z1 (by push_cast; ring)
  have u1 := L.alg.ne_zero _ _ h1
  have u2 := L.alg.ne_zero _ _ h2
  have u3 := L.alg.ne_zero _ _ z1
  have f0 := L.alg.ne_zero _ _ d0
  refine ⟨by grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of], by grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of], ?_, ?_⟩
  · try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
    field_simp
    first
      | ring1
      | grind
  · rw [e0]
    generalize P.pow (a * I.fn .cot (e + f * x)) (m) = Y0 at *
    generalize P.pow (b * I.tan (e + f * x)) (n) = Y1 at *
    generalize P.pow (b * I.tan (e + f * x)) (m) = Y2 at *
    try simp only [zpow_neg, zpow_one, zpow_zero, mul_one, mul_zpow, inv_zpow]
    try simp only [tc0, inv_zpow]
    field_simp
    try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, inv_zpow, inv_mul_cancel₀, mul_inv_cancel₀, mul_one]
    try field_simp
    try ring1
    try grind [L.fn.sec_eq, L.fn.csc_eq]

theorem rubi04_01_00_02Rule016CotPowerTimesTanPowerRewritingAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_01_00_02Rule016CotPowerTimesTanPowerRewritingAwayFromBranchCuts.conditions rubi04_01_00_02Rule016CotPowerTimesTanPowerRewritingAwayFromBranchCuts.body rubi04_01_00_02Rule016CotPowerTimesTanPowerRewritingAwayFromBranchCuts.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := InterpretationLaws.complexWithHeads E
  slope_values [rubi04_01_00_02Rule016CotPowerTimesTanPowerRewritingAwayFromBranchCuts] at hc' hF
  simp only [rubi04_01_00_02Rule016CotPowerTimesTanPowerRewritingAwayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi04_01_00_02Rule016CotPowerTimesTanPowerRewritingAwayFromBranchCuts] at ⊢
      try first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
    ((hasNonzeroDerivativeNear_tangent (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all) (hF.mono fun v hv => by
      first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq])).const_mul (c := (env "b")) (by grind)).congr fun v => by
      slope_values [rubi04_01_00_02Rule016CotPowerTimesTanPowerRewritingAwayFromBranchCuts]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi04_01_00_02Rule016CotPowerTimesTanPowerRewritingAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_00_02Rule016CotPowerTimesTanPowerRewritingAwayFromBranchCuts.heads rubi04_01_00_02Rule016CotPowerTimesTanPowerRewritingAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_01_00_02Rule016CotPowerTimesTanPowerRewritingAwayFromBranchCuts.heads]) rubi04_01_00_02Rule016CotPowerTimesTanPowerRewritingAwayFromBranchCuts_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi04_01_00_02Rule016CotPowerTimesTanPowerRewritingAwayFromBranchCuts_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_01_00_02Rule016CotPowerTimesTanPowerRewritingAwayFromBranchCuts]))

theorem rubi04_01_00_02Rule031CscPowerTimesTanPowerRewritingAwayFromBranchCuts_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    {F' : Expr} (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_01_00_02Rule031CscPowerTimesTanPowerRewritingAwayFromBranchCuts.conditions rubi04_01_00_02Rule031CscPowerTimesTanPowerRewritingAwayFromBranchCuts.body F'
      [((.app2 .mul (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.var "a") (.int (-1)))), (.var "m"))]) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_00_02Rule031CscPowerTimesTanPowerRewritingAwayFromBranchCuts.conditions F' rubi04_01_00_02Rule031CscPowerTimesTanPowerRewritingAwayFromBranchCuts.result
      rubi04_01_00_02Rule031CscPowerTimesTanPowerRewritingAwayFromBranchCuts.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true] at hz
  slope_values [rubi04_01_00_02Rule031CscPowerTimesTanPowerRewritingAwayFromBranchCuts] at hc hF hz ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  generalize I.ext.fn "k" [m] = K at *
  casesm* _ ∧ _
  obtain ⟨j, rfl⟩ : ∃ j : ℤ, K = ↑j := by assumption
  have h1 : P.powDefined (a * I.fn .csc (e + f * x)) (m) := by assumption
  have h2 : P.powDefined (b * I.tan (e + f * x)) (n) := by assumption
  have z1 : P.powDefined (I.sin (e + f * x) * a⁻¹) (m) := by assumption
  have n1 := L.pow.ne_zero _ _ h1
  have n2 := L.pow.ne_zero _ _ h2
  have n3 := L.pow.ne_zero _ _ z1
  have s0 : I.sin (e + f * x) ≠ 0 := L.fn.csc_ne _ (by assumption : I.fnDefined .csc (e + f * x))
  have c0 : I.cos (e + f * x) ≠ 0 := L.fn.tan_ne _ (by assumption : I.tanDefined (e + f * x))
  have Dcsc0 := FunctionHasDerivativeAt.csc L.fn (L.fn.csc_of _ s0) rfl
  have gcsc0 : I.fn .csc (e + f * x) ≠ 0 := by rw [L.fn.csc_eq]; exact inv_ne_zero s0
  have Dtan0 := FunctionHasDerivativeAt.tan L.fn (L.fn.tan_of _ c0) rfl
  have gtan0 : I.tan (e + f * x) ≠ 0 := by rw [L.fn.tan_eq]; exact mul_ne_zero s0 (inv_ne_zero c0)
  have q0 := L.fn.sq (e + f * x)
  obtain ⟨d0, e0⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 0 (-j) (m + -1 * ↑j) z1 z1 (by push_cast; ring)
  obtain ⟨d1, e1⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 0 (-j) (m + -1 * ↑j) h1 h1 (by push_cast; ring)
  have u1 := L.alg.ne_zero _ _ h1
  have u2 := L.alg.ne_zero _ _ h2
  have u3 := L.alg.ne_zero _ _ z1
  have f0 := L.alg.ne_zero _ _ d0
  have f1 := L.alg.ne_zero _ _ d1
  refine ⟨by grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of], by grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of], ?_, ?_⟩
  · try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
    field_simp
    first
      | ring1
      | grind
  · rw [e0, e1]
    try simp only [L.pow.pow_int]
    generalize P.pow (a * I.fn .csc (e + f * x)) (m) = Y0 at *
    generalize P.pow (b * I.tan (e + f * x)) (n) = Y1 at *
    generalize P.pow (I.sin (e + f * x) * a⁻¹) (m) = Y2 at *
    try simp only [zpow_neg, zpow_one, zpow_zero, mul_one, mul_zpow, inv_zpow]
    field_simp
    try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, inv_zpow, inv_mul_cancel₀, mul_inv_cancel₀, mul_one]
    try field_simp
    try ring1
    try grind [L.fn.sec_eq, L.fn.csc_eq]

theorem rubi04_01_00_02Rule031CscPowerTimesTanPowerRewritingAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_01_00_02Rule031CscPowerTimesTanPowerRewritingAwayFromBranchCuts.conditions rubi04_01_00_02Rule031CscPowerTimesTanPowerRewritingAwayFromBranchCuts.body rubi04_01_00_02Rule031CscPowerTimesTanPowerRewritingAwayFromBranchCuts.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := InterpretationLaws.complexWithHeads E
  slope_values [rubi04_01_00_02Rule031CscPowerTimesTanPowerRewritingAwayFromBranchCuts] at hc' hF
  simp only [rubi04_01_00_02Rule031CscPowerTimesTanPowerRewritingAwayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi04_01_00_02Rule031CscPowerTimesTanPowerRewritingAwayFromBranchCuts] at ⊢
      try first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
    ((hasNonzeroDerivativeNear_sine (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all)).const_mul (c := (env "a")⁻¹) (by grind)).congr fun v => by
      slope_values [rubi04_01_00_02Rule031CscPowerTimesTanPowerRewritingAwayFromBranchCuts]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi04_01_00_02Rule031CscPowerTimesTanPowerRewritingAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_00_02Rule031CscPowerTimesTanPowerRewritingAwayFromBranchCuts.heads rubi04_01_00_02Rule031CscPowerTimesTanPowerRewritingAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_01_00_02Rule031CscPowerTimesTanPowerRewritingAwayFromBranchCuts.heads]) rubi04_01_00_02Rule031CscPowerTimesTanPowerRewritingAwayFromBranchCuts_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi04_01_00_02Rule031CscPowerTimesTanPowerRewritingAwayFromBranchCuts_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_01_00_02Rule031CscPowerTimesTanPowerRewritingAwayFromBranchCuts]))

end OSR.Rubi
