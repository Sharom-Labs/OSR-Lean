module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_07_01.StatedOffCutFactor
public import OSR.Toolkit.LocallyConstantBases
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantTrigonometric

@[expose] public section

/-! # Rubi section 4.7.1: a factor taken out of the integral, over ℂ off its branch cuts -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi04_07_01Rule001FunctionTimesTanPowerTimesSinPowerRewritingAwayFromBranchCuts_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    {F' : Expr} (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_07_01Rule001FunctionTimesTanPowerTimesSinPowerRewritingAwayFromBranchCuts.conditions rubi04_07_01Rule001FunctionTimesTanPowerTimesSinPowerRewritingAwayFromBranchCuts.body F'
      [((.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))), (.var "m")), ((.app2 .mul (.var "d") (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))), (.var "m"))]) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_01Rule001FunctionTimesTanPowerTimesSinPowerRewritingAwayFromBranchCuts.conditions F' rubi04_07_01Rule001FunctionTimesTanPowerTimesSinPowerRewritingAwayFromBranchCuts.result
      rubi04_07_01Rule001FunctionTimesTanPowerTimesSinPowerRewritingAwayFromBranchCuts.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true] at hz
  slope_values [rubi04_07_01Rule001FunctionTimesTanPowerTimesSinPowerRewritingAwayFromBranchCuts] at hc hF hz ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  casesm* _ ∧ _
  have h1 : P.powDefined (c * I.tan (a + b * x)) (m) := by assumption
  have h2 : P.powDefined (d * I.sin (a + b * x)) (n) := by assumption
  have z1 : P.powDefined (d * I.sin (a + b * x)) (m) := by assumption
  have z2 : P.powDefined (d * I.cos (a + b * x)) (m) := by assumption
  have n1 := L.pow.ne_zero _ _ h1
  have n2 := L.pow.ne_zero _ _ h2
  have n3 := L.pow.ne_zero _ _ z2
  have s0 : I.sin (a + b * x) ≠ 0 := fun h => n1 (by simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h])
  have c0 : I.cos (a + b * x) ≠ 0 := L.fn.tan_ne _ (by assumption : I.tanDefined (a + b * x))
  have Dtan0 := FunctionHasDerivativeAt.tan L.fn (L.fn.tan_of _ c0) rfl
  have gtan0 : I.tan (a + b * x) ≠ 0 := by rw [L.fn.tan_eq]; exact mul_ne_zero s0 (inv_ne_zero c0)
  have q0 := L.fn.sq (a + b * x)
  obtain ⟨d0, e0⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 1 0 (m + n) h2 z1 (by push_cast; ring)
  have u1 := L.alg.ne_zero _ _ h1
  have u2 := L.alg.ne_zero _ _ h2
  have u3 := L.alg.ne_zero _ _ z1
  have u4 := L.alg.ne_zero _ _ z2
  have f0 := L.alg.ne_zero _ _ d0
  refine ⟨by grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of], by grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of], ?_, ?_⟩
  · try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
    field_simp
    first
      | ring1
      | grind
  · rw [e0]
    generalize P.pow (c * I.tan (a + b * x)) (m) = Y0 at *
    generalize P.pow (d * I.sin (a + b * x)) (n) = Y1 at *
    generalize P.pow (d * I.sin (a + b * x)) (m) = Y2 at *
    generalize P.pow (d * I.cos (a + b * x)) (m) = Y3 at *
    try simp only [zpow_neg, zpow_one, zpow_zero, mul_one, mul_zpow, inv_zpow]
    field_simp
    try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, inv_zpow, inv_mul_cancel₀, mul_inv_cancel₀, mul_one]
    try field_simp
    try ring1
    try grind [L.fn.sec_eq, L.fn.csc_eq]

theorem rubi04_07_01Rule001FunctionTimesTanPowerTimesSinPowerRewritingAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_07_01Rule001FunctionTimesTanPowerTimesSinPowerRewritingAwayFromBranchCuts.conditions rubi04_07_01Rule001FunctionTimesTanPowerTimesSinPowerRewritingAwayFromBranchCuts.body rubi04_07_01Rule001FunctionTimesTanPowerTimesSinPowerRewritingAwayFromBranchCuts.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := InterpretationLaws.complexWithHeads E
  slope_values [rubi04_07_01Rule001FunctionTimesTanPowerTimesSinPowerRewritingAwayFromBranchCuts] at hc' hF
  simp only [rubi04_07_01Rule001FunctionTimesTanPowerTimesSinPowerRewritingAwayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
        slope_values [rubi04_07_01Rule001FunctionTimesTanPowerTimesSinPowerRewritingAwayFromBranchCuts] at ⊢
        try first
          | grind
          | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
      ((hasNonzeroDerivativeNear_sine (E := E) (t := t) (a := (env "a")) (b := (env "b")) (by simp_all)).const_mul (c := (env "d")) (by grind)).congr fun v => by
        slope_values [rubi04_07_01Rule001FunctionTimesTanPowerTimesSinPowerRewritingAwayFromBranchCuts]
        try ring⟩
  · exact ⟨hF.mono fun v hv => by
        slope_values [rubi04_07_01Rule001FunctionTimesTanPowerTimesSinPowerRewritingAwayFromBranchCuts] at ⊢
        try first
          | grind
          | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
      ((hasNonzeroDerivativeNear_cosine (E := E) (t := t) (a := (env "a")) (b := (env "b")) (by simp_all)).const_mul (c := (env "d")) (by grind)).congr fun v => by
        slope_values [rubi04_07_01Rule001FunctionTimesTanPowerTimesSinPowerRewritingAwayFromBranchCuts]
        try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rubi04_07_01Rule001FunctionTimesTanPowerTimesSinPowerRewritingAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_01Rule001FunctionTimesTanPowerTimesSinPowerRewritingAwayFromBranchCuts.heads rubi04_07_01Rule001FunctionTimesTanPowerTimesSinPowerRewritingAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_07_01Rule001FunctionTimesTanPowerTimesSinPowerRewritingAwayFromBranchCuts.heads]) rubi04_07_01Rule001FunctionTimesTanPowerTimesSinPowerRewritingAwayFromBranchCuts_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi04_07_01Rule001FunctionTimesTanPowerTimesSinPowerRewritingAwayFromBranchCuts_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_07_01Rule001FunctionTimesTanPowerTimesSinPowerRewritingAwayFromBranchCuts]))

theorem rubi04_07_01Rule002FunctionTimesTanPowerTimesCosPowerRewritingAwayFromBranchCuts_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    {F' : Expr} (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_07_01Rule002FunctionTimesTanPowerTimesCosPowerRewritingAwayFromBranchCuts.conditions rubi04_07_01Rule002FunctionTimesTanPowerTimesCosPowerRewritingAwayFromBranchCuts.body F'
      [((.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))), (.var "m")), ((.app2 .mul (.var "d") (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))), (.var "m"))]) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_01Rule002FunctionTimesTanPowerTimesCosPowerRewritingAwayFromBranchCuts.conditions F' rubi04_07_01Rule002FunctionTimesTanPowerTimesCosPowerRewritingAwayFromBranchCuts.result
      rubi04_07_01Rule002FunctionTimesTanPowerTimesCosPowerRewritingAwayFromBranchCuts.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true] at hz
  slope_values [rubi04_07_01Rule002FunctionTimesTanPowerTimesCosPowerRewritingAwayFromBranchCuts] at hc hF hz ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  casesm* _ ∧ _
  have h1 : P.powDefined (c * I.tan (a + b * x)) (m) := by assumption
  have h2 : P.powDefined (d * I.cos (a + b * x)) (n) := by assumption
  have z1 : P.powDefined (d * I.sin (a + b * x)) (m) := by assumption
  have z2 : P.powDefined (d * I.cos (a + b * x)) (m) := by assumption
  have n1 := L.pow.ne_zero _ _ h1
  have n2 := L.pow.ne_zero _ _ h2
  have n3 := L.pow.ne_zero _ _ z1
  have s0 : I.sin (a + b * x) ≠ 0 := fun h => n1 (by simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h])
  have c0 : I.cos (a + b * x) ≠ 0 := L.fn.tan_ne _ (by assumption : I.tanDefined (a + b * x))
  have Dtan0 := FunctionHasDerivativeAt.tan L.fn (L.fn.tan_of _ c0) rfl
  have gtan0 : I.tan (a + b * x) ≠ 0 := by rw [L.fn.tan_eq]; exact mul_ne_zero s0 (inv_ne_zero c0)
  have q0 := L.fn.sq (a + b * x)
  obtain ⟨d0, e0⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow (-1) 1 0 (m + -1 * n) h2 z2 (by push_cast; ring)
  have u1 := L.alg.ne_zero _ _ h1
  have u2 := L.alg.ne_zero _ _ h2
  have u3 := L.alg.ne_zero _ _ z2
  have u4 := L.alg.ne_zero _ _ z1
  have f0 := L.alg.ne_zero _ _ d0
  refine ⟨by grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of], by grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of], ?_, ?_⟩
  · try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
    field_simp
    first
      | ring1
      | grind
  · rw [e0]
    generalize P.pow (c * I.tan (a + b * x)) (m) = Y0 at *
    generalize P.pow (d * I.cos (a + b * x)) (n) = Y1 at *
    generalize P.pow (d * I.cos (a + b * x)) (m) = Y2 at *
    generalize P.pow (d * I.sin (a + b * x)) (m) = Y3 at *
    try simp only [zpow_neg, zpow_one, zpow_zero, mul_one, mul_zpow, inv_zpow]
    field_simp
    try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, inv_zpow, inv_mul_cancel₀, mul_inv_cancel₀, mul_one]
    try field_simp
    try ring1
    try grind [L.fn.sec_eq, L.fn.csc_eq]

theorem rubi04_07_01Rule002FunctionTimesTanPowerTimesCosPowerRewritingAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_07_01Rule002FunctionTimesTanPowerTimesCosPowerRewritingAwayFromBranchCuts.conditions rubi04_07_01Rule002FunctionTimesTanPowerTimesCosPowerRewritingAwayFromBranchCuts.body rubi04_07_01Rule002FunctionTimesTanPowerTimesCosPowerRewritingAwayFromBranchCuts.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := InterpretationLaws.complexWithHeads E
  slope_values [rubi04_07_01Rule002FunctionTimesTanPowerTimesCosPowerRewritingAwayFromBranchCuts] at hc' hF
  simp only [rubi04_07_01Rule002FunctionTimesTanPowerTimesCosPowerRewritingAwayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
        slope_values [rubi04_07_01Rule002FunctionTimesTanPowerTimesCosPowerRewritingAwayFromBranchCuts] at ⊢
        try first
          | grind
          | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
      ((hasNonzeroDerivativeNear_sine (E := E) (t := t) (a := (env "a")) (b := (env "b")) (by simp_all)).const_mul (c := (env "d")) (by grind)).congr fun v => by
        slope_values [rubi04_07_01Rule002FunctionTimesTanPowerTimesCosPowerRewritingAwayFromBranchCuts]
        try ring⟩
  · exact ⟨hF.mono fun v hv => by
        slope_values [rubi04_07_01Rule002FunctionTimesTanPowerTimesCosPowerRewritingAwayFromBranchCuts] at ⊢
        try first
          | grind
          | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
      ((hasNonzeroDerivativeNear_cosine (E := E) (t := t) (a := (env "a")) (b := (env "b")) (by simp_all)).const_mul (c := (env "d")) (by grind)).congr fun v => by
        slope_values [rubi04_07_01Rule002FunctionTimesTanPowerTimesCosPowerRewritingAwayFromBranchCuts]
        try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rubi04_07_01Rule002FunctionTimesTanPowerTimesCosPowerRewritingAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_01Rule002FunctionTimesTanPowerTimesCosPowerRewritingAwayFromBranchCuts.heads rubi04_07_01Rule002FunctionTimesTanPowerTimesCosPowerRewritingAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_07_01Rule002FunctionTimesTanPowerTimesCosPowerRewritingAwayFromBranchCuts.heads]) rubi04_07_01Rule002FunctionTimesTanPowerTimesCosPowerRewritingAwayFromBranchCuts_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi04_07_01Rule002FunctionTimesTanPowerTimesCosPowerRewritingAwayFromBranchCuts_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_07_01Rule002FunctionTimesTanPowerTimesCosPowerRewritingAwayFromBranchCuts]))

theorem rubi04_07_01Rule003FunctionTimesCotPowerTimesSinPowerRewritingAwayFromBranchCuts_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    {F' : Expr} (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_07_01Rule003FunctionTimesCotPowerTimesSinPowerRewritingAwayFromBranchCuts.conditions rubi04_07_01Rule003FunctionTimesCotPowerTimesSinPowerRewritingAwayFromBranchCuts.body F'
      [((.app2 .mul (.var "d") (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))), (.var "m")), ((.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))), (.var "m"))]) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_01Rule003FunctionTimesCotPowerTimesSinPowerRewritingAwayFromBranchCuts.conditions F' rubi04_07_01Rule003FunctionTimesCotPowerTimesSinPowerRewritingAwayFromBranchCuts.result
      rubi04_07_01Rule003FunctionTimesCotPowerTimesSinPowerRewritingAwayFromBranchCuts.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true] at hz
  slope_values [rubi04_07_01Rule003FunctionTimesCotPowerTimesSinPowerRewritingAwayFromBranchCuts] at hc hF hz ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  casesm* _ ∧ _
  have h1 : P.powDefined (c * I.fn .cot (a + b * x)) (m) := by assumption
  have h2 : P.powDefined (d * I.sin (a + b * x)) (n) := by assumption
  have z1 : P.powDefined (d * I.cos (a + b * x)) (m) := by assumption
  have z2 : P.powDefined (d * I.sin (a + b * x)) (m) := by assumption
  have n1 := L.pow.ne_zero _ _ h1
  have n2 := L.pow.ne_zero _ _ h2
  have n3 := L.pow.ne_zero _ _ z1
  have s0 : I.sin (a + b * x) ≠ 0 := L.fn.cot_ne _ (by assumption : I.fnDefined .cot (a + b * x))
  have c0 : I.cos (a + b * x) ≠ 0 := fun h => n1 (by simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h])
  have Dcot0 := FunctionHasDerivativeAt.cot L.fn (L.fn.cot_of _ s0) rfl
  have gcot0 : I.fn .cot (a + b * x) ≠ 0 := by rw [L.fn.cot_eq]; exact mul_ne_zero c0 (inv_ne_zero s0)
  have q0 := L.fn.sq (a + b * x)
  obtain ⟨d0, e0⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow (-1) 1 0 (m + -1 * n) h2 z2 (by push_cast; ring)
  have u1 := L.alg.ne_zero _ _ h1
  have u2 := L.alg.ne_zero _ _ h2
  have u3 := L.alg.ne_zero _ _ z2
  have u4 := L.alg.ne_zero _ _ z1
  have f0 := L.alg.ne_zero _ _ d0
  refine ⟨by grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of], by grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of], ?_, ?_⟩
  · try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
    field_simp
    first
      | ring1
      | grind
  · rw [e0]
    generalize P.pow (c * I.fn .cot (a + b * x)) (m) = Y0 at *
    generalize P.pow (d * I.sin (a + b * x)) (n) = Y1 at *
    generalize P.pow (d * I.sin (a + b * x)) (m) = Y2 at *
    generalize P.pow (d * I.cos (a + b * x)) (m) = Y3 at *
    try simp only [zpow_neg, zpow_one, zpow_zero, mul_one, mul_zpow, inv_zpow]
    field_simp
    try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, inv_zpow, inv_mul_cancel₀, mul_inv_cancel₀, mul_one]
    try field_simp
    try ring1
    try grind [L.fn.sec_eq, L.fn.csc_eq]

theorem rubi04_07_01Rule003FunctionTimesCotPowerTimesSinPowerRewritingAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_07_01Rule003FunctionTimesCotPowerTimesSinPowerRewritingAwayFromBranchCuts.conditions rubi04_07_01Rule003FunctionTimesCotPowerTimesSinPowerRewritingAwayFromBranchCuts.body rubi04_07_01Rule003FunctionTimesCotPowerTimesSinPowerRewritingAwayFromBranchCuts.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := InterpretationLaws.complexWithHeads E
  slope_values [rubi04_07_01Rule003FunctionTimesCotPowerTimesSinPowerRewritingAwayFromBranchCuts] at hc' hF
  simp only [rubi04_07_01Rule003FunctionTimesCotPowerTimesSinPowerRewritingAwayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
        slope_values [rubi04_07_01Rule003FunctionTimesCotPowerTimesSinPowerRewritingAwayFromBranchCuts] at ⊢
        try first
          | grind
          | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
      ((hasNonzeroDerivativeNear_cosine (E := E) (t := t) (a := (env "a")) (b := (env "b")) (by simp_all)).const_mul (c := (env "d")) (by grind)).congr fun v => by
        slope_values [rubi04_07_01Rule003FunctionTimesCotPowerTimesSinPowerRewritingAwayFromBranchCuts]
        try ring⟩
  · exact ⟨hF.mono fun v hv => by
        slope_values [rubi04_07_01Rule003FunctionTimesCotPowerTimesSinPowerRewritingAwayFromBranchCuts] at ⊢
        try first
          | grind
          | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
      ((hasNonzeroDerivativeNear_sine (E := E) (t := t) (a := (env "a")) (b := (env "b")) (by simp_all)).const_mul (c := (env "d")) (by grind)).congr fun v => by
        slope_values [rubi04_07_01Rule003FunctionTimesCotPowerTimesSinPowerRewritingAwayFromBranchCuts]
        try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rubi04_07_01Rule003FunctionTimesCotPowerTimesSinPowerRewritingAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_01Rule003FunctionTimesCotPowerTimesSinPowerRewritingAwayFromBranchCuts.heads rubi04_07_01Rule003FunctionTimesCotPowerTimesSinPowerRewritingAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_07_01Rule003FunctionTimesCotPowerTimesSinPowerRewritingAwayFromBranchCuts.heads]) rubi04_07_01Rule003FunctionTimesCotPowerTimesSinPowerRewritingAwayFromBranchCuts_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi04_07_01Rule003FunctionTimesCotPowerTimesSinPowerRewritingAwayFromBranchCuts_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_07_01Rule003FunctionTimesCotPowerTimesSinPowerRewritingAwayFromBranchCuts]))

theorem rubi04_07_01Rule004FunctionTimesCotPowerTimesCosPowerRewritingAwayFromBranchCuts_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    {F' : Expr} (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_07_01Rule004FunctionTimesCotPowerTimesCosPowerRewritingAwayFromBranchCuts.conditions rubi04_07_01Rule004FunctionTimesCotPowerTimesCosPowerRewritingAwayFromBranchCuts.body F'
      [((.app2 .mul (.var "d") (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))), (.var "m")), ((.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))), (.var "m"))]) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_01Rule004FunctionTimesCotPowerTimesCosPowerRewritingAwayFromBranchCuts.conditions F' rubi04_07_01Rule004FunctionTimesCotPowerTimesCosPowerRewritingAwayFromBranchCuts.result
      rubi04_07_01Rule004FunctionTimesCotPowerTimesCosPowerRewritingAwayFromBranchCuts.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true] at hz
  slope_values [rubi04_07_01Rule004FunctionTimesCotPowerTimesCosPowerRewritingAwayFromBranchCuts] at hc hF hz ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  casesm* _ ∧ _
  have h1 : P.powDefined (c * I.fn .cot (a + b * x)) (m) := by assumption
  have h2 : P.powDefined (d * I.cos (a + b * x)) (n) := by assumption
  have z1 : P.powDefined (d * I.cos (a + b * x)) (m) := by assumption
  have z2 : P.powDefined (d * I.sin (a + b * x)) (m) := by assumption
  have n1 := L.pow.ne_zero _ _ h1
  have n2 := L.pow.ne_zero _ _ h2
  have n3 := L.pow.ne_zero _ _ z2
  have s0 : I.sin (a + b * x) ≠ 0 := L.fn.cot_ne _ (by assumption : I.fnDefined .cot (a + b * x))
  have c0 : I.cos (a + b * x) ≠ 0 := fun h => n1 (by simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h])
  have Dcot0 := FunctionHasDerivativeAt.cot L.fn (L.fn.cot_of _ s0) rfl
  have gcot0 : I.fn .cot (a + b * x) ≠ 0 := by rw [L.fn.cot_eq]; exact mul_ne_zero c0 (inv_ne_zero s0)
  have q0 := L.fn.sq (a + b * x)
  obtain ⟨d0, e0⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 1 0 (m + n) h2 z1 (by push_cast; ring)
  have u1 := L.alg.ne_zero _ _ h1
  have u2 := L.alg.ne_zero _ _ h2
  have u3 := L.alg.ne_zero _ _ z1
  have u4 := L.alg.ne_zero _ _ z2
  have f0 := L.alg.ne_zero _ _ d0
  refine ⟨by grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of], by grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of], ?_, ?_⟩
  · try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
    field_simp
    first
      | ring1
      | grind
  · rw [e0]
    generalize P.pow (c * I.fn .cot (a + b * x)) (m) = Y0 at *
    generalize P.pow (d * I.cos (a + b * x)) (n) = Y1 at *
    generalize P.pow (d * I.cos (a + b * x)) (m) = Y2 at *
    generalize P.pow (d * I.sin (a + b * x)) (m) = Y3 at *
    try simp only [zpow_neg, zpow_one, zpow_zero, mul_one, mul_zpow, inv_zpow]
    field_simp
    try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, inv_zpow, inv_mul_cancel₀, mul_inv_cancel₀, mul_one]
    try field_simp
    try ring1
    try grind [L.fn.sec_eq, L.fn.csc_eq]

theorem rubi04_07_01Rule004FunctionTimesCotPowerTimesCosPowerRewritingAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_07_01Rule004FunctionTimesCotPowerTimesCosPowerRewritingAwayFromBranchCuts.conditions rubi04_07_01Rule004FunctionTimesCotPowerTimesCosPowerRewritingAwayFromBranchCuts.body rubi04_07_01Rule004FunctionTimesCotPowerTimesCosPowerRewritingAwayFromBranchCuts.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := InterpretationLaws.complexWithHeads E
  slope_values [rubi04_07_01Rule004FunctionTimesCotPowerTimesCosPowerRewritingAwayFromBranchCuts] at hc' hF
  simp only [rubi04_07_01Rule004FunctionTimesCotPowerTimesCosPowerRewritingAwayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
        slope_values [rubi04_07_01Rule004FunctionTimesCotPowerTimesCosPowerRewritingAwayFromBranchCuts] at ⊢
        try first
          | grind
          | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
      ((hasNonzeroDerivativeNear_cosine (E := E) (t := t) (a := (env "a")) (b := (env "b")) (by simp_all)).const_mul (c := (env "d")) (by grind)).congr fun v => by
        slope_values [rubi04_07_01Rule004FunctionTimesCotPowerTimesCosPowerRewritingAwayFromBranchCuts]
        try ring⟩
  · exact ⟨hF.mono fun v hv => by
        slope_values [rubi04_07_01Rule004FunctionTimesCotPowerTimesCosPowerRewritingAwayFromBranchCuts] at ⊢
        try first
          | grind
          | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
      ((hasNonzeroDerivativeNear_sine (E := E) (t := t) (a := (env "a")) (b := (env "b")) (by simp_all)).const_mul (c := (env "d")) (by grind)).congr fun v => by
        slope_values [rubi04_07_01Rule004FunctionTimesCotPowerTimesCosPowerRewritingAwayFromBranchCuts]
        try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rubi04_07_01Rule004FunctionTimesCotPowerTimesCosPowerRewritingAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_01Rule004FunctionTimesCotPowerTimesCosPowerRewritingAwayFromBranchCuts.heads rubi04_07_01Rule004FunctionTimesCotPowerTimesCosPowerRewritingAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_07_01Rule004FunctionTimesCotPowerTimesCosPowerRewritingAwayFromBranchCuts.heads]) rubi04_07_01Rule004FunctionTimesCotPowerTimesCosPowerRewritingAwayFromBranchCuts_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi04_07_01Rule004FunctionTimesCotPowerTimesCosPowerRewritingAwayFromBranchCuts_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_07_01Rule004FunctionTimesCotPowerTimesCosPowerRewritingAwayFromBranchCuts]))

theorem rubi04_07_01Rule005FunctionTimesSecPowerTimesCosPowerRewritingAwayFromBranchCuts_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    {F' : Expr} (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_07_01Rule005FunctionTimesSecPowerTimesCosPowerRewritingAwayFromBranchCuts.conditions rubi04_07_01Rule005FunctionTimesSecPowerTimesCosPowerRewritingAwayFromBranchCuts.body F'
      [((.app2 .mul (.var "d") (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))), (.var "m"))]) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_01Rule005FunctionTimesSecPowerTimesCosPowerRewritingAwayFromBranchCuts.conditions F' rubi04_07_01Rule005FunctionTimesSecPowerTimesCosPowerRewritingAwayFromBranchCuts.result
      rubi04_07_01Rule005FunctionTimesSecPowerTimesCosPowerRewritingAwayFromBranchCuts.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true] at hz
  slope_values [rubi04_07_01Rule005FunctionTimesSecPowerTimesCosPowerRewritingAwayFromBranchCuts] at hc hF hz ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  casesm* _ ∧ _
  have h1 : P.powDefined (c * I.fn .sec (a + b * x)) (m) := by assumption
  have h2 : P.powDefined (d * I.cos (a + b * x)) (n) := by assumption
  have z1 : P.powDefined (d * I.cos (a + b * x)) (m) := by assumption
  have n1 := L.pow.ne_zero _ _ h1
  have n2 := L.pow.ne_zero _ _ h2
  have c0 : I.cos (a + b * x) ≠ 0 := L.fn.sec_ne _ (by assumption : I.fnDefined .sec (a + b * x))
  have Dsec0 := FunctionHasDerivativeAt.sec L.fn (L.fn.sec_of _ c0) rfl
  have gsec0 : I.fn .sec (a + b * x) ≠ 0 := by rw [L.fn.sec_eq]; exact inv_ne_zero c0
  have q0 := L.fn.sq (a + b * x)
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
    generalize P.pow (c * I.fn .sec (a + b * x)) (m) = Y0 at *
    generalize P.pow (d * I.cos (a + b * x)) (n) = Y1 at *
    generalize P.pow (d * I.cos (a + b * x)) (m) = Y2 at *
    try simp only [zpow_neg, zpow_one, zpow_zero, mul_one, mul_zpow, inv_zpow]
    field_simp
    try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, inv_zpow, inv_mul_cancel₀, mul_inv_cancel₀, mul_one]
    try field_simp
    try ring1
    try grind [L.fn.sec_eq, L.fn.csc_eq]

theorem rubi04_07_01Rule005FunctionTimesSecPowerTimesCosPowerRewritingAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_07_01Rule005FunctionTimesSecPowerTimesCosPowerRewritingAwayFromBranchCuts.conditions rubi04_07_01Rule005FunctionTimesSecPowerTimesCosPowerRewritingAwayFromBranchCuts.body rubi04_07_01Rule005FunctionTimesSecPowerTimesCosPowerRewritingAwayFromBranchCuts.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := InterpretationLaws.complexWithHeads E
  slope_values [rubi04_07_01Rule005FunctionTimesSecPowerTimesCosPowerRewritingAwayFromBranchCuts] at hc' hF
  simp only [rubi04_07_01Rule005FunctionTimesSecPowerTimesCosPowerRewritingAwayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi04_07_01Rule005FunctionTimesSecPowerTimesCosPowerRewritingAwayFromBranchCuts] at ⊢
      try first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
    ((hasNonzeroDerivativeNear_cosine (E := E) (t := t) (a := (env "a")) (b := (env "b")) (by simp_all)).const_mul (c := (env "d")) (by grind)).congr fun v => by
      slope_values [rubi04_07_01Rule005FunctionTimesSecPowerTimesCosPowerRewritingAwayFromBranchCuts]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi04_07_01Rule005FunctionTimesSecPowerTimesCosPowerRewritingAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_01Rule005FunctionTimesSecPowerTimesCosPowerRewritingAwayFromBranchCuts.heads rubi04_07_01Rule005FunctionTimesSecPowerTimesCosPowerRewritingAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_07_01Rule005FunctionTimesSecPowerTimesCosPowerRewritingAwayFromBranchCuts.heads]) rubi04_07_01Rule005FunctionTimesSecPowerTimesCosPowerRewritingAwayFromBranchCuts_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi04_07_01Rule005FunctionTimesSecPowerTimesCosPowerRewritingAwayFromBranchCuts_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_07_01Rule005FunctionTimesSecPowerTimesCosPowerRewritingAwayFromBranchCuts]))

theorem rubi04_07_01Rule009FunctionTimesSecPowerRewritingAwayFromBranchCuts_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    {F' : Expr} (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_07_01Rule009FunctionTimesSecPowerRewritingAwayFromBranchCuts.conditions rubi04_07_01Rule009FunctionTimesSecPowerRewritingAwayFromBranchCuts.body F'
      [((.app2 .mul (.var "c") (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))), (.var "m"))]) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_01Rule009FunctionTimesSecPowerRewritingAwayFromBranchCuts.conditions F' rubi04_07_01Rule009FunctionTimesSecPowerRewritingAwayFromBranchCuts.result
      rubi04_07_01Rule009FunctionTimesSecPowerRewritingAwayFromBranchCuts.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true] at hz
  slope_values [rubi04_07_01Rule009FunctionTimesSecPowerRewritingAwayFromBranchCuts] at hc hF hz ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "c" = c, env "m" = m at *
  casesm* _ ∧ _
  have h1 : P.powDefined (c * I.fn .sec (a + b * x)) (m) := by assumption
  have z1 : P.powDefined (c * I.cos (a + b * x)) (m) := by assumption
  have n1 := L.pow.ne_zero _ _ h1
  have n2 := L.pow.ne_zero _ _ z1
  have c0 : I.cos (a + b * x) ≠ 0 := L.fn.sec_ne _ (by assumption : I.fnDefined .sec (a + b * x))
  have Dsec0 := FunctionHasDerivativeAt.sec L.fn (L.fn.sec_of _ c0) rfl
  have gsec0 : I.fn .sec (a + b * x) ≠ 0 := by rw [L.fn.sec_eq]; exact inv_ne_zero c0
  have q0 := L.fn.sq (a + b * x)
  have u1 := L.alg.ne_zero _ _ h1
  have u2 := L.alg.ne_zero _ _ z1
  refine ⟨by grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of], by grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of], ?_, ?_⟩
  · try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
    field_simp
    first
      | ring1
      | grind
  · generalize P.pow (c * I.fn .sec (a + b * x)) (m) = Y0 at *
    generalize P.pow (c * I.cos (a + b * x)) (m) = Y1 at *
    try simp only [zpow_neg, zpow_one, zpow_zero, mul_one, mul_zpow, inv_zpow]
    field_simp
    try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, inv_zpow, inv_mul_cancel₀, mul_inv_cancel₀, mul_one]
    try field_simp
    try ring1
    try grind [L.fn.sec_eq, L.fn.csc_eq]

theorem rubi04_07_01Rule009FunctionTimesSecPowerRewritingAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_07_01Rule009FunctionTimesSecPowerRewritingAwayFromBranchCuts.conditions rubi04_07_01Rule009FunctionTimesSecPowerRewritingAwayFromBranchCuts.body rubi04_07_01Rule009FunctionTimesSecPowerRewritingAwayFromBranchCuts.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := InterpretationLaws.complexWithHeads E
  slope_values [rubi04_07_01Rule009FunctionTimesSecPowerRewritingAwayFromBranchCuts] at hc' hF
  simp only [rubi04_07_01Rule009FunctionTimesSecPowerRewritingAwayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi04_07_01Rule009FunctionTimesSecPowerRewritingAwayFromBranchCuts] at ⊢
      try first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
    ((hasNonzeroDerivativeNear_cosine (E := E) (t := t) (a := (env "a")) (b := (env "b")) (by simp_all)).const_mul (c := (env "c")) (by grind)).congr fun v => by
      slope_values [rubi04_07_01Rule009FunctionTimesSecPowerRewritingAwayFromBranchCuts]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi04_07_01Rule009FunctionTimesSecPowerRewritingAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_01Rule009FunctionTimesSecPowerRewritingAwayFromBranchCuts.heads rubi04_07_01Rule009FunctionTimesSecPowerRewritingAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_07_01Rule009FunctionTimesSecPowerRewritingAwayFromBranchCuts.heads]) rubi04_07_01Rule009FunctionTimesSecPowerRewritingAwayFromBranchCuts_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi04_07_01Rule009FunctionTimesSecPowerRewritingAwayFromBranchCuts_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_07_01Rule009FunctionTimesSecPowerRewritingAwayFromBranchCuts]))

theorem rubi04_07_01Rule010FunctionTimesCscPowerRewritingAwayFromBranchCuts_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    {F' : Expr} (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_07_01Rule010FunctionTimesCscPowerRewritingAwayFromBranchCuts.conditions rubi04_07_01Rule010FunctionTimesCscPowerRewritingAwayFromBranchCuts.body F'
      [((.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))), (.var "m"))]) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_01Rule010FunctionTimesCscPowerRewritingAwayFromBranchCuts.conditions F' rubi04_07_01Rule010FunctionTimesCscPowerRewritingAwayFromBranchCuts.result
      rubi04_07_01Rule010FunctionTimesCscPowerRewritingAwayFromBranchCuts.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true] at hz
  slope_values [rubi04_07_01Rule010FunctionTimesCscPowerRewritingAwayFromBranchCuts] at hc hF hz ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "c" = c, env "m" = m at *
  casesm* _ ∧ _
  have h1 : P.powDefined (c * I.fn .csc (a + b * x)) (m) := by assumption
  have z1 : P.powDefined (c * I.sin (a + b * x)) (m) := by assumption
  have n1 := L.pow.ne_zero _ _ h1
  have n2 := L.pow.ne_zero _ _ z1
  have s0 : I.sin (a + b * x) ≠ 0 := L.fn.csc_ne _ (by assumption : I.fnDefined .csc (a + b * x))
  have Dcsc0 := FunctionHasDerivativeAt.csc L.fn (L.fn.csc_of _ s0) rfl
  have gcsc0 : I.fn .csc (a + b * x) ≠ 0 := by rw [L.fn.csc_eq]; exact inv_ne_zero s0
  have q0 := L.fn.sq (a + b * x)
  have u1 := L.alg.ne_zero _ _ h1
  have u2 := L.alg.ne_zero _ _ z1
  refine ⟨by grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of], by grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of], ?_, ?_⟩
  · try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
    field_simp
    first
      | ring1
      | grind
  · generalize P.pow (c * I.fn .csc (a + b * x)) (m) = Y0 at *
    generalize P.pow (c * I.sin (a + b * x)) (m) = Y1 at *
    try simp only [zpow_neg, zpow_one, zpow_zero, mul_one, mul_zpow, inv_zpow]
    field_simp
    try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, inv_zpow, inv_mul_cancel₀, mul_inv_cancel₀, mul_one]
    try field_simp
    try ring1
    try grind [L.fn.sec_eq, L.fn.csc_eq]

theorem rubi04_07_01Rule010FunctionTimesCscPowerRewritingAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_07_01Rule010FunctionTimesCscPowerRewritingAwayFromBranchCuts.conditions rubi04_07_01Rule010FunctionTimesCscPowerRewritingAwayFromBranchCuts.body rubi04_07_01Rule010FunctionTimesCscPowerRewritingAwayFromBranchCuts.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := InterpretationLaws.complexWithHeads E
  slope_values [rubi04_07_01Rule010FunctionTimesCscPowerRewritingAwayFromBranchCuts] at hc' hF
  simp only [rubi04_07_01Rule010FunctionTimesCscPowerRewritingAwayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi04_07_01Rule010FunctionTimesCscPowerRewritingAwayFromBranchCuts] at ⊢
      try first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
    ((hasNonzeroDerivativeNear_sine (E := E) (t := t) (a := (env "a")) (b := (env "b")) (by simp_all)).const_mul (c := (env "c")) (by grind)).congr fun v => by
      slope_values [rubi04_07_01Rule010FunctionTimesCscPowerRewritingAwayFromBranchCuts]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi04_07_01Rule010FunctionTimesCscPowerRewritingAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_01Rule010FunctionTimesCscPowerRewritingAwayFromBranchCuts.heads rubi04_07_01Rule010FunctionTimesCscPowerRewritingAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_07_01Rule010FunctionTimesCscPowerRewritingAwayFromBranchCuts.heads]) rubi04_07_01Rule010FunctionTimesCscPowerRewritingAwayFromBranchCuts_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi04_07_01Rule010FunctionTimesCscPowerRewritingAwayFromBranchCuts_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_07_01Rule010FunctionTimesCscPowerRewritingAwayFromBranchCuts]))

end OSR.Rubi
