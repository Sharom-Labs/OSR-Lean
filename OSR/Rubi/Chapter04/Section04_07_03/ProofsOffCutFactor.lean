module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_07_03.StatedOffCutFactor
public import OSR.Toolkit.LocallyConstantBases
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantTrigonometric

@[expose] public section

/-! # Rubi section 4.7.3: a factor taken out of the integral, over ℂ off its branch cuts -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi04_07_03Rule001FunctionTimesSinPowerTimesCscPowerRewritingAwayFromBranchCuts_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    {F' : Expr} (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_07_03Rule001FunctionTimesSinPowerTimesCscPowerRewritingAwayFromBranchCuts.conditions rubi04_07_03Rule001FunctionTimesSinPowerTimesCscPowerRewritingAwayFromBranchCuts.body F'
      [((.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))), (.var "m"))]) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_03Rule001FunctionTimesSinPowerTimesCscPowerRewritingAwayFromBranchCuts.conditions F' rubi04_07_03Rule001FunctionTimesSinPowerTimesCscPowerRewritingAwayFromBranchCuts.result
      rubi04_07_03Rule001FunctionTimesSinPowerTimesCscPowerRewritingAwayFromBranchCuts.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true] at hz
  slope_values [rubi04_07_03Rule001FunctionTimesSinPowerTimesCscPowerRewritingAwayFromBranchCuts] at hc hF hz ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  casesm* _ ∧ _
  have h1 : P.powDefined (c * I.sin (a + b * x)) (m) := by assumption
  have h2 : P.powDefined (d * I.fn .csc (a + b * x)) (n) := by assumption
  have z1 : P.powDefined (d * I.fn .csc (a + b * x)) (m) := by assumption
  have n1 := L.pow.ne_zero _ _ h1
  have n2 := L.pow.ne_zero _ _ h2
  have s0 : I.sin (a + b * x) ≠ 0 := L.fn.csc_ne _ (by assumption : I.fnDefined .csc (a + b * x))
  have Dcsc0 := FunctionHasDerivativeAt.csc L.fn (L.fn.csc_of _ s0) rfl
  have gcsc0 : I.fn .csc (a + b * x) ≠ 0 := by rw [L.fn.csc_eq]; exact inv_ne_zero s0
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
    generalize P.pow (c * I.sin (a + b * x)) (m) = Y0 at *
    generalize P.pow (d * I.fn .csc (a + b * x)) (n) = Y1 at *
    generalize P.pow (d * I.fn .csc (a + b * x)) (m) = Y2 at *
    try simp only [zpow_neg, zpow_one, zpow_zero, mul_one, mul_zpow, inv_zpow]
    field_simp
    try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, inv_zpow, inv_mul_cancel₀, mul_inv_cancel₀, mul_one]
    try field_simp
    try ring1
    try grind [L.fn.sec_eq, L.fn.csc_eq]

theorem rubi04_07_03Rule001FunctionTimesSinPowerTimesCscPowerRewritingAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_07_03Rule001FunctionTimesSinPowerTimesCscPowerRewritingAwayFromBranchCuts.conditions rubi04_07_03Rule001FunctionTimesSinPowerTimesCscPowerRewritingAwayFromBranchCuts.body rubi04_07_03Rule001FunctionTimesSinPowerTimesCscPowerRewritingAwayFromBranchCuts.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := InterpretationLaws.complexWithHeads E
  slope_values [rubi04_07_03Rule001FunctionTimesSinPowerTimesCscPowerRewritingAwayFromBranchCuts] at hc' hF
  simp only [rubi04_07_03Rule001FunctionTimesSinPowerTimesCscPowerRewritingAwayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi04_07_03Rule001FunctionTimesSinPowerTimesCscPowerRewritingAwayFromBranchCuts] at ⊢
      try first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
    ((hasNonzeroDerivativeNear_cosecant (E := E) (t := t) (a := (env "a")) (b := (env "b")) (by simp_all) (hF.mono fun v hv => by
      first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq])).const_mul (c := (env "d")) (by grind)).congr fun v => by
      slope_values [rubi04_07_03Rule001FunctionTimesSinPowerTimesCscPowerRewritingAwayFromBranchCuts]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi04_07_03Rule001FunctionTimesSinPowerTimesCscPowerRewritingAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_03Rule001FunctionTimesSinPowerTimesCscPowerRewritingAwayFromBranchCuts.heads rubi04_07_03Rule001FunctionTimesSinPowerTimesCscPowerRewritingAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_07_03Rule001FunctionTimesSinPowerTimesCscPowerRewritingAwayFromBranchCuts.heads]) rubi04_07_03Rule001FunctionTimesSinPowerTimesCscPowerRewritingAwayFromBranchCuts_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi04_07_03Rule001FunctionTimesSinPowerTimesCscPowerRewritingAwayFromBranchCuts_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_07_03Rule001FunctionTimesSinPowerTimesCscPowerRewritingAwayFromBranchCuts]))

theorem rubi04_07_03Rule002FunctionTimesCosPowerTimesSecPowerRewritingAwayFromBranchCuts_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    {F' : Expr} (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_07_03Rule002FunctionTimesCosPowerTimesSecPowerRewritingAwayFromBranchCuts.conditions rubi04_07_03Rule002FunctionTimesCosPowerTimesSecPowerRewritingAwayFromBranchCuts.body F'
      [((.app2 .mul (.var "d") (.app1 .sec (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))), (.var "m"))]) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_03Rule002FunctionTimesCosPowerTimesSecPowerRewritingAwayFromBranchCuts.conditions F' rubi04_07_03Rule002FunctionTimesCosPowerTimesSecPowerRewritingAwayFromBranchCuts.result
      rubi04_07_03Rule002FunctionTimesCosPowerTimesSecPowerRewritingAwayFromBranchCuts.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true] at hz
  slope_values [rubi04_07_03Rule002FunctionTimesCosPowerTimesSecPowerRewritingAwayFromBranchCuts] at hc hF hz ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  casesm* _ ∧ _
  have h1 : P.powDefined (c * I.cos (a + b * x)) (m) := by assumption
  have h2 : P.powDefined (d * I.fn .sec (a + b * x)) (n) := by assumption
  have z1 : P.powDefined (d * I.fn .sec (a + b * x)) (m) := by assumption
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
    generalize P.pow (c * I.cos (a + b * x)) (m) = Y0 at *
    generalize P.pow (d * I.fn .sec (a + b * x)) (n) = Y1 at *
    generalize P.pow (d * I.fn .sec (a + b * x)) (m) = Y2 at *
    try simp only [zpow_neg, zpow_one, zpow_zero, mul_one, mul_zpow, inv_zpow]
    field_simp
    try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, inv_zpow, inv_mul_cancel₀, mul_inv_cancel₀, mul_one]
    try field_simp
    try ring1
    try grind [L.fn.sec_eq, L.fn.csc_eq]

theorem rubi04_07_03Rule002FunctionTimesCosPowerTimesSecPowerRewritingAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_07_03Rule002FunctionTimesCosPowerTimesSecPowerRewritingAwayFromBranchCuts.conditions rubi04_07_03Rule002FunctionTimesCosPowerTimesSecPowerRewritingAwayFromBranchCuts.body rubi04_07_03Rule002FunctionTimesCosPowerTimesSecPowerRewritingAwayFromBranchCuts.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := InterpretationLaws.complexWithHeads E
  slope_values [rubi04_07_03Rule002FunctionTimesCosPowerTimesSecPowerRewritingAwayFromBranchCuts] at hc' hF
  simp only [rubi04_07_03Rule002FunctionTimesCosPowerTimesSecPowerRewritingAwayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi04_07_03Rule002FunctionTimesCosPowerTimesSecPowerRewritingAwayFromBranchCuts] at ⊢
      try first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
    ((hasNonzeroDerivativeNear_secant (E := E) (t := t) (a := (env "a")) (b := (env "b")) (by simp_all) (hF.mono fun v hv => by
      first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq])).const_mul (c := (env "d")) (by grind)).congr fun v => by
      slope_values [rubi04_07_03Rule002FunctionTimesCosPowerTimesSecPowerRewritingAwayFromBranchCuts]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi04_07_03Rule002FunctionTimesCosPowerTimesSecPowerRewritingAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_03Rule002FunctionTimesCosPowerTimesSecPowerRewritingAwayFromBranchCuts.heads rubi04_07_03Rule002FunctionTimesCosPowerTimesSecPowerRewritingAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_07_03Rule002FunctionTimesCosPowerTimesSecPowerRewritingAwayFromBranchCuts.heads]) rubi04_07_03Rule002FunctionTimesCosPowerTimesSecPowerRewritingAwayFromBranchCuts_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi04_07_03Rule002FunctionTimesCosPowerTimesSecPowerRewritingAwayFromBranchCuts_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_07_03Rule002FunctionTimesCosPowerTimesSecPowerRewritingAwayFromBranchCuts]))

theorem rubi04_07_03Rule003FunctionTimesTanPowerTimesSecPowerRewritingAwayFromBranchCuts_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    {F' : Expr} (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_07_03Rule003FunctionTimesTanPowerTimesSecPowerRewritingAwayFromBranchCuts.conditions rubi04_07_03Rule003FunctionTimesTanPowerTimesSecPowerRewritingAwayFromBranchCuts.body F'
      [((.app2 .mul (.var "d") (.app1 .sec (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))), (.var "m")), ((.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))), (.var "m"))]) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_03Rule003FunctionTimesTanPowerTimesSecPowerRewritingAwayFromBranchCuts.conditions F' rubi04_07_03Rule003FunctionTimesTanPowerTimesSecPowerRewritingAwayFromBranchCuts.result
      rubi04_07_03Rule003FunctionTimesTanPowerTimesSecPowerRewritingAwayFromBranchCuts.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true] at hz
  slope_values [rubi04_07_03Rule003FunctionTimesTanPowerTimesSecPowerRewritingAwayFromBranchCuts] at hc hF hz ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  casesm* _ ∧ _
  have h1 : P.powDefined (c * I.tan (a + b * x)) (m) := by assumption
  have h2 : P.powDefined (d * I.fn .sec (a + b * x)) (n) := by assumption
  have z1 : P.powDefined (d * I.fn .sec (a + b * x)) (m) := by assumption
  have z2 : P.powDefined (d * I.fn .csc (a + b * x)) (m) := by assumption
  have n1 := L.pow.ne_zero _ _ h1
  have n2 := L.pow.ne_zero _ _ h2
  have n3 := L.pow.ne_zero _ _ z2
  have s0 : I.sin (a + b * x) ≠ 0 := fun h => n1 (by simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h])
  have c0 : I.cos (a + b * x) ≠ 0 := L.fn.sec_ne _ (by assumption : I.fnDefined .sec (a + b * x))
  have Dsec0 := FunctionHasDerivativeAt.sec L.fn (L.fn.sec_of _ c0) rfl
  have gsec0 : I.fn .sec (a + b * x) ≠ 0 := by rw [L.fn.sec_eq]; exact inv_ne_zero c0
  have Dcsc0 := FunctionHasDerivativeAt.csc L.fn (L.fn.csc_of _ s0) rfl
  have gcsc0 : I.fn .csc (a + b * x) ≠ 0 := by rw [L.fn.csc_eq]; exact inv_ne_zero s0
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
    generalize P.pow (d * I.fn .sec (a + b * x)) (n) = Y1 at *
    generalize P.pow (d * I.fn .sec (a + b * x)) (m) = Y2 at *
    generalize P.pow (d * I.fn .csc (a + b * x)) (m) = Y3 at *
    try simp only [zpow_neg, zpow_one, zpow_zero, mul_one, mul_zpow, inv_zpow]
    field_simp
    try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, inv_zpow, inv_mul_cancel₀, mul_inv_cancel₀, mul_one]
    try field_simp
    try ring1
    try grind [L.fn.sec_eq, L.fn.csc_eq]

theorem rubi04_07_03Rule003FunctionTimesTanPowerTimesSecPowerRewritingAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_07_03Rule003FunctionTimesTanPowerTimesSecPowerRewritingAwayFromBranchCuts.conditions rubi04_07_03Rule003FunctionTimesTanPowerTimesSecPowerRewritingAwayFromBranchCuts.body rubi04_07_03Rule003FunctionTimesTanPowerTimesSecPowerRewritingAwayFromBranchCuts.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := InterpretationLaws.complexWithHeads E
  slope_values [rubi04_07_03Rule003FunctionTimesTanPowerTimesSecPowerRewritingAwayFromBranchCuts] at hc' hF
  simp only [rubi04_07_03Rule003FunctionTimesTanPowerTimesSecPowerRewritingAwayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
        slope_values [rubi04_07_03Rule003FunctionTimesTanPowerTimesSecPowerRewritingAwayFromBranchCuts] at ⊢
        try first
          | grind
          | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
      ((hasNonzeroDerivativeNear_secant (E := E) (t := t) (a := (env "a")) (b := (env "b")) (by simp_all) (hF.mono fun v hv => by
      first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq])).const_mul (c := (env "d")) (by grind)).congr fun v => by
        slope_values [rubi04_07_03Rule003FunctionTimesTanPowerTimesSecPowerRewritingAwayFromBranchCuts]
        try ring⟩
  · exact ⟨hF.mono fun v hv => by
        slope_values [rubi04_07_03Rule003FunctionTimesTanPowerTimesSecPowerRewritingAwayFromBranchCuts] at ⊢
        try first
          | grind
          | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
      ((hasNonzeroDerivativeNear_cosecant (E := E) (t := t) (a := (env "a")) (b := (env "b")) (by simp_all) (hF.mono fun v hv => by
      first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq])).const_mul (c := (env "d")) (by grind)).congr fun v => by
        slope_values [rubi04_07_03Rule003FunctionTimesTanPowerTimesSecPowerRewritingAwayFromBranchCuts]
        try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rubi04_07_03Rule003FunctionTimesTanPowerTimesSecPowerRewritingAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_03Rule003FunctionTimesTanPowerTimesSecPowerRewritingAwayFromBranchCuts.heads rubi04_07_03Rule003FunctionTimesTanPowerTimesSecPowerRewritingAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_07_03Rule003FunctionTimesTanPowerTimesSecPowerRewritingAwayFromBranchCuts.heads]) rubi04_07_03Rule003FunctionTimesTanPowerTimesSecPowerRewritingAwayFromBranchCuts_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi04_07_03Rule003FunctionTimesTanPowerTimesSecPowerRewritingAwayFromBranchCuts_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_07_03Rule003FunctionTimesTanPowerTimesSecPowerRewritingAwayFromBranchCuts]))

theorem rubi04_07_03Rule004FunctionTimesTanPowerTimesCscPowerRewritingAwayFromBranchCuts_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    {F' : Expr} (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_07_03Rule004FunctionTimesTanPowerTimesCscPowerRewritingAwayFromBranchCuts.conditions rubi04_07_03Rule004FunctionTimesTanPowerTimesCscPowerRewritingAwayFromBranchCuts.body F'
      [((.app2 .mul (.var "d") (.app1 .sec (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))), (.var "m")), ((.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))), (.var "m"))]) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_03Rule004FunctionTimesTanPowerTimesCscPowerRewritingAwayFromBranchCuts.conditions F' rubi04_07_03Rule004FunctionTimesTanPowerTimesCscPowerRewritingAwayFromBranchCuts.result
      rubi04_07_03Rule004FunctionTimesTanPowerTimesCscPowerRewritingAwayFromBranchCuts.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true] at hz
  slope_values [rubi04_07_03Rule004FunctionTimesTanPowerTimesCscPowerRewritingAwayFromBranchCuts] at hc hF hz ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  casesm* _ ∧ _
  have h1 : P.powDefined (c * I.tan (a + b * x)) (m) := by assumption
  have h2 : P.powDefined (d * I.fn .csc (a + b * x)) (n) := by assumption
  have z1 : P.powDefined (d * I.fn .sec (a + b * x)) (m) := by assumption
  have z2 : P.powDefined (d * I.fn .csc (a + b * x)) (m) := by assumption
  have n1 := L.pow.ne_zero _ _ h1
  have n2 := L.pow.ne_zero _ _ h2
  have n3 := L.pow.ne_zero _ _ z1
  have s0 : I.sin (a + b * x) ≠ 0 := L.fn.csc_ne _ (by assumption : I.fnDefined .csc (a + b * x))
  have c0 : I.cos (a + b * x) ≠ 0 := L.fn.tan_ne _ (by assumption : I.tanDefined (a + b * x))
  have Dsec0 := FunctionHasDerivativeAt.sec L.fn (L.fn.sec_of _ c0) rfl
  have gsec0 : I.fn .sec (a + b * x) ≠ 0 := by rw [L.fn.sec_eq]; exact inv_ne_zero c0
  have Dcsc0 := FunctionHasDerivativeAt.csc L.fn (L.fn.csc_of _ s0) rfl
  have gcsc0 : I.fn .csc (a + b * x) ≠ 0 := by rw [L.fn.csc_eq]; exact inv_ne_zero s0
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
    generalize P.pow (d * I.fn .csc (a + b * x)) (n) = Y1 at *
    generalize P.pow (d * I.fn .csc (a + b * x)) (m) = Y2 at *
    generalize P.pow (d * I.fn .sec (a + b * x)) (m) = Y3 at *
    try simp only [zpow_neg, zpow_one, zpow_zero, mul_one, mul_zpow, inv_zpow]
    field_simp
    try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, inv_zpow, inv_mul_cancel₀, mul_inv_cancel₀, mul_one]
    try field_simp
    try ring1
    try grind [L.fn.sec_eq, L.fn.csc_eq]

theorem rubi04_07_03Rule004FunctionTimesTanPowerTimesCscPowerRewritingAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_07_03Rule004FunctionTimesTanPowerTimesCscPowerRewritingAwayFromBranchCuts.conditions rubi04_07_03Rule004FunctionTimesTanPowerTimesCscPowerRewritingAwayFromBranchCuts.body rubi04_07_03Rule004FunctionTimesTanPowerTimesCscPowerRewritingAwayFromBranchCuts.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := InterpretationLaws.complexWithHeads E
  slope_values [rubi04_07_03Rule004FunctionTimesTanPowerTimesCscPowerRewritingAwayFromBranchCuts] at hc' hF
  simp only [rubi04_07_03Rule004FunctionTimesTanPowerTimesCscPowerRewritingAwayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
        slope_values [rubi04_07_03Rule004FunctionTimesTanPowerTimesCscPowerRewritingAwayFromBranchCuts] at ⊢
        try first
          | grind
          | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
      ((hasNonzeroDerivativeNear_secant (E := E) (t := t) (a := (env "a")) (b := (env "b")) (by simp_all) (hF.mono fun v hv => by
      first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq])).const_mul (c := (env "d")) (by grind)).congr fun v => by
        slope_values [rubi04_07_03Rule004FunctionTimesTanPowerTimesCscPowerRewritingAwayFromBranchCuts]
        try ring⟩
  · exact ⟨hF.mono fun v hv => by
        slope_values [rubi04_07_03Rule004FunctionTimesTanPowerTimesCscPowerRewritingAwayFromBranchCuts] at ⊢
        try first
          | grind
          | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
      ((hasNonzeroDerivativeNear_cosecant (E := E) (t := t) (a := (env "a")) (b := (env "b")) (by simp_all) (hF.mono fun v hv => by
      first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq])).const_mul (c := (env "d")) (by grind)).congr fun v => by
        slope_values [rubi04_07_03Rule004FunctionTimesTanPowerTimesCscPowerRewritingAwayFromBranchCuts]
        try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rubi04_07_03Rule004FunctionTimesTanPowerTimesCscPowerRewritingAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_03Rule004FunctionTimesTanPowerTimesCscPowerRewritingAwayFromBranchCuts.heads rubi04_07_03Rule004FunctionTimesTanPowerTimesCscPowerRewritingAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_07_03Rule004FunctionTimesTanPowerTimesCscPowerRewritingAwayFromBranchCuts.heads]) rubi04_07_03Rule004FunctionTimesTanPowerTimesCscPowerRewritingAwayFromBranchCuts_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi04_07_03Rule004FunctionTimesTanPowerTimesCscPowerRewritingAwayFromBranchCuts_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_07_03Rule004FunctionTimesTanPowerTimesCscPowerRewritingAwayFromBranchCuts]))

theorem rubi04_07_03Rule005FunctionTimesCotPowerTimesSecPowerRewritingAwayFromBranchCuts_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    {F' : Expr} (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_07_03Rule005FunctionTimesCotPowerTimesSecPowerRewritingAwayFromBranchCuts.conditions rubi04_07_03Rule005FunctionTimesCotPowerTimesSecPowerRewritingAwayFromBranchCuts.body F'
      [((.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))), (.var "m")), ((.app2 .mul (.var "d") (.app1 .sec (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))), (.var "m"))]) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_03Rule005FunctionTimesCotPowerTimesSecPowerRewritingAwayFromBranchCuts.conditions F' rubi04_07_03Rule005FunctionTimesCotPowerTimesSecPowerRewritingAwayFromBranchCuts.result
      rubi04_07_03Rule005FunctionTimesCotPowerTimesSecPowerRewritingAwayFromBranchCuts.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true] at hz
  slope_values [rubi04_07_03Rule005FunctionTimesCotPowerTimesSecPowerRewritingAwayFromBranchCuts] at hc hF hz ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  casesm* _ ∧ _
  have h1 : P.powDefined (c * I.fn .cot (a + b * x)) (m) := by assumption
  have h2 : P.powDefined (d * I.fn .sec (a + b * x)) (n) := by assumption
  have z1 : P.powDefined (d * I.fn .csc (a + b * x)) (m) := by assumption
  have z2 : P.powDefined (d * I.fn .sec (a + b * x)) (m) := by assumption
  have n1 := L.pow.ne_zero _ _ h1
  have n2 := L.pow.ne_zero _ _ h2
  have n3 := L.pow.ne_zero _ _ z1
  have s0 : I.sin (a + b * x) ≠ 0 := L.fn.cot_ne _ (by assumption : I.fnDefined .cot (a + b * x))
  have c0 : I.cos (a + b * x) ≠ 0 := L.fn.sec_ne _ (by assumption : I.fnDefined .sec (a + b * x))
  have Dsec0 := FunctionHasDerivativeAt.sec L.fn (L.fn.sec_of _ c0) rfl
  have gsec0 : I.fn .sec (a + b * x) ≠ 0 := by rw [L.fn.sec_eq]; exact inv_ne_zero c0
  have Dcsc0 := FunctionHasDerivativeAt.csc L.fn (L.fn.csc_of _ s0) rfl
  have gcsc0 : I.fn .csc (a + b * x) ≠ 0 := by rw [L.fn.csc_eq]; exact inv_ne_zero s0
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
    generalize P.pow (d * I.fn .sec (a + b * x)) (n) = Y1 at *
    generalize P.pow (d * I.fn .sec (a + b * x)) (m) = Y2 at *
    generalize P.pow (d * I.fn .csc (a + b * x)) (m) = Y3 at *
    try simp only [zpow_neg, zpow_one, zpow_zero, mul_one, mul_zpow, inv_zpow]
    field_simp
    try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, inv_zpow, inv_mul_cancel₀, mul_inv_cancel₀, mul_one]
    try field_simp
    try ring1
    try grind [L.fn.sec_eq, L.fn.csc_eq]

theorem rubi04_07_03Rule005FunctionTimesCotPowerTimesSecPowerRewritingAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_07_03Rule005FunctionTimesCotPowerTimesSecPowerRewritingAwayFromBranchCuts.conditions rubi04_07_03Rule005FunctionTimesCotPowerTimesSecPowerRewritingAwayFromBranchCuts.body rubi04_07_03Rule005FunctionTimesCotPowerTimesSecPowerRewritingAwayFromBranchCuts.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := InterpretationLaws.complexWithHeads E
  slope_values [rubi04_07_03Rule005FunctionTimesCotPowerTimesSecPowerRewritingAwayFromBranchCuts] at hc' hF
  simp only [rubi04_07_03Rule005FunctionTimesCotPowerTimesSecPowerRewritingAwayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
        slope_values [rubi04_07_03Rule005FunctionTimesCotPowerTimesSecPowerRewritingAwayFromBranchCuts] at ⊢
        try first
          | grind
          | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
      ((hasNonzeroDerivativeNear_cosecant (E := E) (t := t) (a := (env "a")) (b := (env "b")) (by simp_all) (hF.mono fun v hv => by
      first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq])).const_mul (c := (env "d")) (by grind)).congr fun v => by
        slope_values [rubi04_07_03Rule005FunctionTimesCotPowerTimesSecPowerRewritingAwayFromBranchCuts]
        try ring⟩
  · exact ⟨hF.mono fun v hv => by
        slope_values [rubi04_07_03Rule005FunctionTimesCotPowerTimesSecPowerRewritingAwayFromBranchCuts] at ⊢
        try first
          | grind
          | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
      ((hasNonzeroDerivativeNear_secant (E := E) (t := t) (a := (env "a")) (b := (env "b")) (by simp_all) (hF.mono fun v hv => by
      first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq])).const_mul (c := (env "d")) (by grind)).congr fun v => by
        slope_values [rubi04_07_03Rule005FunctionTimesCotPowerTimesSecPowerRewritingAwayFromBranchCuts]
        try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rubi04_07_03Rule005FunctionTimesCotPowerTimesSecPowerRewritingAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_03Rule005FunctionTimesCotPowerTimesSecPowerRewritingAwayFromBranchCuts.heads rubi04_07_03Rule005FunctionTimesCotPowerTimesSecPowerRewritingAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_07_03Rule005FunctionTimesCotPowerTimesSecPowerRewritingAwayFromBranchCuts.heads]) rubi04_07_03Rule005FunctionTimesCotPowerTimesSecPowerRewritingAwayFromBranchCuts_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi04_07_03Rule005FunctionTimesCotPowerTimesSecPowerRewritingAwayFromBranchCuts_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_07_03Rule005FunctionTimesCotPowerTimesSecPowerRewritingAwayFromBranchCuts]))

theorem rubi04_07_03Rule006FunctionTimesCotPowerTimesCscPowerRewritingAwayFromBranchCuts_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    {F' : Expr} (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_07_03Rule006FunctionTimesCotPowerTimesCscPowerRewritingAwayFromBranchCuts.conditions rubi04_07_03Rule006FunctionTimesCotPowerTimesCscPowerRewritingAwayFromBranchCuts.body F'
      [((.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))), (.var "m")), ((.app2 .mul (.var "d") (.app1 .sec (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))), (.var "m"))]) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_03Rule006FunctionTimesCotPowerTimesCscPowerRewritingAwayFromBranchCuts.conditions F' rubi04_07_03Rule006FunctionTimesCotPowerTimesCscPowerRewritingAwayFromBranchCuts.result
      rubi04_07_03Rule006FunctionTimesCotPowerTimesCscPowerRewritingAwayFromBranchCuts.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true] at hz
  slope_values [rubi04_07_03Rule006FunctionTimesCotPowerTimesCscPowerRewritingAwayFromBranchCuts] at hc hF hz ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  casesm* _ ∧ _
  have h1 : P.powDefined (c * I.fn .cot (a + b * x)) (m) := by assumption
  have h2 : P.powDefined (d * I.fn .csc (a + b * x)) (n) := by assumption
  have z1 : P.powDefined (d * I.fn .csc (a + b * x)) (m) := by assumption
  have z2 : P.powDefined (d * I.fn .sec (a + b * x)) (m) := by assumption
  have n1 := L.pow.ne_zero _ _ h1
  have n2 := L.pow.ne_zero _ _ h2
  have n3 := L.pow.ne_zero _ _ z2
  have s0 : I.sin (a + b * x) ≠ 0 := L.fn.csc_ne _ (by assumption : I.fnDefined .csc (a + b * x))
  have c0 : I.cos (a + b * x) ≠ 0 := fun h => n1 (by simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h])
  have Dsec0 := FunctionHasDerivativeAt.sec L.fn (L.fn.sec_of _ c0) rfl
  have gsec0 : I.fn .sec (a + b * x) ≠ 0 := by rw [L.fn.sec_eq]; exact inv_ne_zero c0
  have Dcsc0 := FunctionHasDerivativeAt.csc L.fn (L.fn.csc_of _ s0) rfl
  have gcsc0 : I.fn .csc (a + b * x) ≠ 0 := by rw [L.fn.csc_eq]; exact inv_ne_zero s0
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
    generalize P.pow (d * I.fn .csc (a + b * x)) (n) = Y1 at *
    generalize P.pow (d * I.fn .csc (a + b * x)) (m) = Y2 at *
    generalize P.pow (d * I.fn .sec (a + b * x)) (m) = Y3 at *
    try simp only [zpow_neg, zpow_one, zpow_zero, mul_one, mul_zpow, inv_zpow]
    field_simp
    try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, inv_zpow, inv_mul_cancel₀, mul_inv_cancel₀, mul_one]
    try field_simp
    try ring1
    try grind [L.fn.sec_eq, L.fn.csc_eq]

theorem rubi04_07_03Rule006FunctionTimesCotPowerTimesCscPowerRewritingAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_07_03Rule006FunctionTimesCotPowerTimesCscPowerRewritingAwayFromBranchCuts.conditions rubi04_07_03Rule006FunctionTimesCotPowerTimesCscPowerRewritingAwayFromBranchCuts.body rubi04_07_03Rule006FunctionTimesCotPowerTimesCscPowerRewritingAwayFromBranchCuts.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := InterpretationLaws.complexWithHeads E
  slope_values [rubi04_07_03Rule006FunctionTimesCotPowerTimesCscPowerRewritingAwayFromBranchCuts] at hc' hF
  simp only [rubi04_07_03Rule006FunctionTimesCotPowerTimesCscPowerRewritingAwayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
        slope_values [rubi04_07_03Rule006FunctionTimesCotPowerTimesCscPowerRewritingAwayFromBranchCuts] at ⊢
        try first
          | grind
          | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
      ((hasNonzeroDerivativeNear_cosecant (E := E) (t := t) (a := (env "a")) (b := (env "b")) (by simp_all) (hF.mono fun v hv => by
      first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq])).const_mul (c := (env "d")) (by grind)).congr fun v => by
        slope_values [rubi04_07_03Rule006FunctionTimesCotPowerTimesCscPowerRewritingAwayFromBranchCuts]
        try ring⟩
  · exact ⟨hF.mono fun v hv => by
        slope_values [rubi04_07_03Rule006FunctionTimesCotPowerTimesCscPowerRewritingAwayFromBranchCuts] at ⊢
        try first
          | grind
          | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
      ((hasNonzeroDerivativeNear_secant (E := E) (t := t) (a := (env "a")) (b := (env "b")) (by simp_all) (hF.mono fun v hv => by
      first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq])).const_mul (c := (env "d")) (by grind)).congr fun v => by
        slope_values [rubi04_07_03Rule006FunctionTimesCotPowerTimesCscPowerRewritingAwayFromBranchCuts]
        try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rubi04_07_03Rule006FunctionTimesCotPowerTimesCscPowerRewritingAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_03Rule006FunctionTimesCotPowerTimesCscPowerRewritingAwayFromBranchCuts.heads rubi04_07_03Rule006FunctionTimesCotPowerTimesCscPowerRewritingAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_07_03Rule006FunctionTimesCotPowerTimesCscPowerRewritingAwayFromBranchCuts.heads]) rubi04_07_03Rule006FunctionTimesCotPowerTimesCscPowerRewritingAwayFromBranchCuts_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi04_07_03Rule006FunctionTimesCotPowerTimesCscPowerRewritingAwayFromBranchCuts_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_07_03Rule006FunctionTimesCotPowerTimesCscPowerRewritingAwayFromBranchCuts]))

theorem rubi04_07_03Rule007FunctionTimesSinPowerRewritingAwayFromBranchCuts_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    {F' : Expr} (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_07_03Rule007FunctionTimesSinPowerRewritingAwayFromBranchCuts.conditions rubi04_07_03Rule007FunctionTimesSinPowerRewritingAwayFromBranchCuts.body F'
      [((.app2 .mul (.var "c") (.app1 .csc (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))), (.var "m"))]) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_03Rule007FunctionTimesSinPowerRewritingAwayFromBranchCuts.conditions F' rubi04_07_03Rule007FunctionTimesSinPowerRewritingAwayFromBranchCuts.result
      rubi04_07_03Rule007FunctionTimesSinPowerRewritingAwayFromBranchCuts.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true] at hz
  slope_values [rubi04_07_03Rule007FunctionTimesSinPowerRewritingAwayFromBranchCuts] at hc hF hz ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "c" = c, env "m" = m at *
  casesm* _ ∧ _
  have h1 : P.powDefined (c * I.sin (a + b * x)) (m) := by assumption
  have z1 : P.powDefined (c * I.fn .csc (a + b * x)) (m) := by assumption
  have n1 := L.pow.ne_zero _ _ h1
  have n2 := L.pow.ne_zero _ _ z1
  have s0 : I.sin (a + b * x) ≠ 0 := fun h => n1 (by simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h])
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
  · generalize P.pow (c * I.sin (a + b * x)) (m) = Y0 at *
    generalize P.pow (c * I.fn .csc (a + b * x)) (m) = Y1 at *
    try simp only [zpow_neg, zpow_one, zpow_zero, mul_one, mul_zpow, inv_zpow]
    field_simp
    try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, inv_zpow, inv_mul_cancel₀, mul_inv_cancel₀, mul_one]
    try field_simp
    try ring1
    try grind [L.fn.sec_eq, L.fn.csc_eq]

theorem rubi04_07_03Rule007FunctionTimesSinPowerRewritingAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_07_03Rule007FunctionTimesSinPowerRewritingAwayFromBranchCuts.conditions rubi04_07_03Rule007FunctionTimesSinPowerRewritingAwayFromBranchCuts.body rubi04_07_03Rule007FunctionTimesSinPowerRewritingAwayFromBranchCuts.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := InterpretationLaws.complexWithHeads E
  slope_values [rubi04_07_03Rule007FunctionTimesSinPowerRewritingAwayFromBranchCuts] at hc' hF
  simp only [rubi04_07_03Rule007FunctionTimesSinPowerRewritingAwayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi04_07_03Rule007FunctionTimesSinPowerRewritingAwayFromBranchCuts] at ⊢
      try first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
    ((hasNonzeroDerivativeNear_cosecant (E := E) (t := t) (a := (env "a")) (b := (env "b")) (by simp_all) (hF.mono fun v hv => by
      first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq])).const_mul (c := (env "c")) (by grind)).congr fun v => by
      slope_values [rubi04_07_03Rule007FunctionTimesSinPowerRewritingAwayFromBranchCuts]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi04_07_03Rule007FunctionTimesSinPowerRewritingAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_03Rule007FunctionTimesSinPowerRewritingAwayFromBranchCuts.heads rubi04_07_03Rule007FunctionTimesSinPowerRewritingAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_07_03Rule007FunctionTimesSinPowerRewritingAwayFromBranchCuts.heads]) rubi04_07_03Rule007FunctionTimesSinPowerRewritingAwayFromBranchCuts_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi04_07_03Rule007FunctionTimesSinPowerRewritingAwayFromBranchCuts_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_07_03Rule007FunctionTimesSinPowerRewritingAwayFromBranchCuts]))

theorem rubi04_07_03Rule008FunctionTimesCosPowerRewritingAwayFromBranchCuts_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    {F' : Expr} (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_07_03Rule008FunctionTimesCosPowerRewritingAwayFromBranchCuts.conditions rubi04_07_03Rule008FunctionTimesCosPowerRewritingAwayFromBranchCuts.body F'
      [((.app2 .mul (.var "c") (.app1 .sec (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))), (.var "m"))]) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_03Rule008FunctionTimesCosPowerRewritingAwayFromBranchCuts.conditions F' rubi04_07_03Rule008FunctionTimesCosPowerRewritingAwayFromBranchCuts.result
      rubi04_07_03Rule008FunctionTimesCosPowerRewritingAwayFromBranchCuts.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true] at hz
  slope_values [rubi04_07_03Rule008FunctionTimesCosPowerRewritingAwayFromBranchCuts] at hc hF hz ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "c" = c, env "m" = m at *
  casesm* _ ∧ _
  have h1 : P.powDefined (c * I.cos (a + b * x)) (m) := by assumption
  have z1 : P.powDefined (c * I.fn .sec (a + b * x)) (m) := by assumption
  have n1 := L.pow.ne_zero _ _ h1
  have n2 := L.pow.ne_zero _ _ z1
  have c0 : I.cos (a + b * x) ≠ 0 := fun h => n1 (by simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h])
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
  · generalize P.pow (c * I.cos (a + b * x)) (m) = Y0 at *
    generalize P.pow (c * I.fn .sec (a + b * x)) (m) = Y1 at *
    try simp only [zpow_neg, zpow_one, zpow_zero, mul_one, mul_zpow, inv_zpow]
    field_simp
    try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, inv_zpow, inv_mul_cancel₀, mul_inv_cancel₀, mul_one]
    try field_simp
    try ring1
    try grind [L.fn.sec_eq, L.fn.csc_eq]

theorem rubi04_07_03Rule008FunctionTimesCosPowerRewritingAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_07_03Rule008FunctionTimesCosPowerRewritingAwayFromBranchCuts.conditions rubi04_07_03Rule008FunctionTimesCosPowerRewritingAwayFromBranchCuts.body rubi04_07_03Rule008FunctionTimesCosPowerRewritingAwayFromBranchCuts.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := InterpretationLaws.complexWithHeads E
  slope_values [rubi04_07_03Rule008FunctionTimesCosPowerRewritingAwayFromBranchCuts] at hc' hF
  simp only [rubi04_07_03Rule008FunctionTimesCosPowerRewritingAwayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi04_07_03Rule008FunctionTimesCosPowerRewritingAwayFromBranchCuts] at ⊢
      try first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
    ((hasNonzeroDerivativeNear_secant (E := E) (t := t) (a := (env "a")) (b := (env "b")) (by simp_all) (hF.mono fun v hv => by
      first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq])).const_mul (c := (env "c")) (by grind)).congr fun v => by
      slope_values [rubi04_07_03Rule008FunctionTimesCosPowerRewritingAwayFromBranchCuts]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi04_07_03Rule008FunctionTimesCosPowerRewritingAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_03Rule008FunctionTimesCosPowerRewritingAwayFromBranchCuts.heads rubi04_07_03Rule008FunctionTimesCosPowerRewritingAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_07_03Rule008FunctionTimesCosPowerRewritingAwayFromBranchCuts.heads]) rubi04_07_03Rule008FunctionTimesCosPowerRewritingAwayFromBranchCuts_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi04_07_03Rule008FunctionTimesCosPowerRewritingAwayFromBranchCuts_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_07_03Rule008FunctionTimesCosPowerRewritingAwayFromBranchCuts]))

end OSR.Rubi
