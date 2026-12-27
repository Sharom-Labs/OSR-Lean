module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_07_02.StatedOffCutFactor
public import OSR.Toolkit.LocallyConstantBases
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantTrigonometric

@[expose] public section

/-! # Rubi section 4.7.2: a factor taken out of the integral, over ℂ off its branch cuts -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi04_07_02Rule001FunctionTimesCotPowerTimesTanPowerRewritingAwayFromBranchCuts_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    {F' : Expr} (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_07_02Rule001FunctionTimesCotPowerTimesTanPowerRewritingAwayFromBranchCuts.conditions rubi04_07_02Rule001FunctionTimesCotPowerTimesTanPowerRewritingAwayFromBranchCuts.body F'
      [((.app2 .mul (.var "d") (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))), (.var "m"))]) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_02Rule001FunctionTimesCotPowerTimesTanPowerRewritingAwayFromBranchCuts.conditions F' rubi04_07_02Rule001FunctionTimesCotPowerTimesTanPowerRewritingAwayFromBranchCuts.result
      rubi04_07_02Rule001FunctionTimesCotPowerTimesTanPowerRewritingAwayFromBranchCuts.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true] at hz
  slope_values [rubi04_07_02Rule001FunctionTimesCotPowerTimesTanPowerRewritingAwayFromBranchCuts] at hc hF hz ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  casesm* _ ∧ _
  have h1 : P.powDefined (c * I.fn .cot (a + b * x)) (m) := by assumption
  have h2 : P.powDefined (d * I.tan (a + b * x)) (n) := by assumption
  have z1 : P.powDefined (d * I.tan (a + b * x)) (m) := by assumption
  have n1 := L.pow.ne_zero _ _ h1
  have n2 := L.pow.ne_zero _ _ h2
  have s0 : I.sin (a + b * x) ≠ 0 := L.fn.cot_ne _ (by assumption : I.fnDefined .cot (a + b * x))
  have c0 : I.cos (a + b * x) ≠ 0 := L.fn.tan_ne _ (by assumption : I.tanDefined (a + b * x))
  have Dtan0 := FunctionHasDerivativeAt.tan L.fn (L.fn.tan_of _ c0) rfl
  have gtan0 : I.tan (a + b * x) ≠ 0 := by rw [L.fn.tan_eq]; exact mul_ne_zero s0 (inv_ne_zero c0)
  have Dcot0 := FunctionHasDerivativeAt.cot L.fn (L.fn.cot_of _ s0) rfl
  have gcot0 : I.fn .cot (a + b * x) ≠ 0 := by rw [L.fn.cot_eq]; exact mul_ne_zero c0 (inv_ne_zero s0)
  have tc0 : I.fn .cot (a + b * x) = (I.tan (a + b * x))⁻¹ := by rw [L.fn.tan_eq, L.fn.cot_eq]; field_simp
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
    generalize P.pow (c * I.fn .cot (a + b * x)) (m) = Y0 at *
    generalize P.pow (d * I.tan (a + b * x)) (n) = Y1 at *
    generalize P.pow (d * I.tan (a + b * x)) (m) = Y2 at *
    try simp only [zpow_neg, zpow_one, zpow_zero, mul_one, mul_zpow, inv_zpow]
    try simp only [tc0, inv_zpow]
    field_simp
    try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, inv_zpow, inv_mul_cancel₀, mul_inv_cancel₀, mul_one]
    try field_simp
    try ring1
    try grind [L.fn.sec_eq, L.fn.csc_eq]

theorem rubi04_07_02Rule001FunctionTimesCotPowerTimesTanPowerRewritingAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_07_02Rule001FunctionTimesCotPowerTimesTanPowerRewritingAwayFromBranchCuts.conditions rubi04_07_02Rule001FunctionTimesCotPowerTimesTanPowerRewritingAwayFromBranchCuts.body rubi04_07_02Rule001FunctionTimesCotPowerTimesTanPowerRewritingAwayFromBranchCuts.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := InterpretationLaws.complexWithHeads E
  slope_values [rubi04_07_02Rule001FunctionTimesCotPowerTimesTanPowerRewritingAwayFromBranchCuts] at hc' hF
  simp only [rubi04_07_02Rule001FunctionTimesCotPowerTimesTanPowerRewritingAwayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi04_07_02Rule001FunctionTimesCotPowerTimesTanPowerRewritingAwayFromBranchCuts] at ⊢
      try first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
    ((hasNonzeroDerivativeNear_tangent (E := E) (t := t) (a := (env "a")) (b := (env "b")) (by simp_all) (hF.mono fun v hv => by
      first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq])).const_mul (c := (env "d")) (by grind)).congr fun v => by
      slope_values [rubi04_07_02Rule001FunctionTimesCotPowerTimesTanPowerRewritingAwayFromBranchCuts]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi04_07_02Rule001FunctionTimesCotPowerTimesTanPowerRewritingAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_02Rule001FunctionTimesCotPowerTimesTanPowerRewritingAwayFromBranchCuts.heads rubi04_07_02Rule001FunctionTimesCotPowerTimesTanPowerRewritingAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_07_02Rule001FunctionTimesCotPowerTimesTanPowerRewritingAwayFromBranchCuts.heads]) rubi04_07_02Rule001FunctionTimesCotPowerTimesTanPowerRewritingAwayFromBranchCuts_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi04_07_02Rule001FunctionTimesCotPowerTimesTanPowerRewritingAwayFromBranchCuts_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_07_02Rule001FunctionTimesCotPowerTimesTanPowerRewritingAwayFromBranchCuts]))

theorem rubi04_07_02Rule002FunctionTimesTanPowerTimesCosPowerRewritingAwayFromBranchCuts_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    {F' : Expr} (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_07_02Rule002FunctionTimesTanPowerTimesCosPowerRewritingAwayFromBranchCuts.conditions rubi04_07_02Rule002FunctionTimesTanPowerTimesCosPowerRewritingAwayFromBranchCuts.body F'
      [((.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))), (.var "m")), ((.app2 .mul (.var "d") (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))), (.var "m"))]) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_02Rule002FunctionTimesTanPowerTimesCosPowerRewritingAwayFromBranchCuts.conditions F' rubi04_07_02Rule002FunctionTimesTanPowerTimesCosPowerRewritingAwayFromBranchCuts.result
      rubi04_07_02Rule002FunctionTimesTanPowerTimesCosPowerRewritingAwayFromBranchCuts.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true] at hz
  slope_values [rubi04_07_02Rule002FunctionTimesTanPowerTimesCosPowerRewritingAwayFromBranchCuts] at hc hF hz ⊢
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

theorem rubi04_07_02Rule002FunctionTimesTanPowerTimesCosPowerRewritingAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_07_02Rule002FunctionTimesTanPowerTimesCosPowerRewritingAwayFromBranchCuts.conditions rubi04_07_02Rule002FunctionTimesTanPowerTimesCosPowerRewritingAwayFromBranchCuts.body rubi04_07_02Rule002FunctionTimesTanPowerTimesCosPowerRewritingAwayFromBranchCuts.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := InterpretationLaws.complexWithHeads E
  slope_values [rubi04_07_02Rule002FunctionTimesTanPowerTimesCosPowerRewritingAwayFromBranchCuts] at hc' hF
  simp only [rubi04_07_02Rule002FunctionTimesTanPowerTimesCosPowerRewritingAwayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
        slope_values [rubi04_07_02Rule002FunctionTimesTanPowerTimesCosPowerRewritingAwayFromBranchCuts] at ⊢
        try first
          | grind
          | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
      ((hasNonzeroDerivativeNear_sine (E := E) (t := t) (a := (env "a")) (b := (env "b")) (by simp_all)).const_mul (c := (env "d")) (by grind)).congr fun v => by
        slope_values [rubi04_07_02Rule002FunctionTimesTanPowerTimesCosPowerRewritingAwayFromBranchCuts]
        try ring⟩
  · exact ⟨hF.mono fun v hv => by
        slope_values [rubi04_07_02Rule002FunctionTimesTanPowerTimesCosPowerRewritingAwayFromBranchCuts] at ⊢
        try first
          | grind
          | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
      ((hasNonzeroDerivativeNear_cosine (E := E) (t := t) (a := (env "a")) (b := (env "b")) (by simp_all)).const_mul (c := (env "d")) (by grind)).congr fun v => by
        slope_values [rubi04_07_02Rule002FunctionTimesTanPowerTimesCosPowerRewritingAwayFromBranchCuts]
        try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rubi04_07_02Rule002FunctionTimesTanPowerTimesCosPowerRewritingAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_02Rule002FunctionTimesTanPowerTimesCosPowerRewritingAwayFromBranchCuts.heads rubi04_07_02Rule002FunctionTimesTanPowerTimesCosPowerRewritingAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_07_02Rule002FunctionTimesTanPowerTimesCosPowerRewritingAwayFromBranchCuts.heads]) rubi04_07_02Rule002FunctionTimesTanPowerTimesCosPowerRewritingAwayFromBranchCuts_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi04_07_02Rule002FunctionTimesTanPowerTimesCosPowerRewritingAwayFromBranchCuts_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_07_02Rule002FunctionTimesTanPowerTimesCosPowerRewritingAwayFromBranchCuts]))

theorem rubi04_07_02Rule003FunctionTimesCotPowerRewritingAwayFromBranchCuts_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    {F' : Expr} (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_07_02Rule003FunctionTimesCotPowerRewritingAwayFromBranchCuts.conditions rubi04_07_02Rule003FunctionTimesCotPowerRewritingAwayFromBranchCuts.body F'
      [((.app2 .mul (.var "c") (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))), (.var "m"))]) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_02Rule003FunctionTimesCotPowerRewritingAwayFromBranchCuts.conditions F' rubi04_07_02Rule003FunctionTimesCotPowerRewritingAwayFromBranchCuts.result
      rubi04_07_02Rule003FunctionTimesCotPowerRewritingAwayFromBranchCuts.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true] at hz
  slope_values [rubi04_07_02Rule003FunctionTimesCotPowerRewritingAwayFromBranchCuts] at hc hF hz ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "c" = c, env "m" = m at *
  casesm* _ ∧ _
  have h1 : P.powDefined (c * I.fn .cot (a + b * x)) (m) := by assumption
  have z1 : P.powDefined (c * I.tan (a + b * x)) (m) := by assumption
  have n1 := L.pow.ne_zero _ _ h1
  have n2 := L.pow.ne_zero _ _ z1
  have s0 : I.sin (a + b * x) ≠ 0 := L.fn.cot_ne _ (by assumption : I.fnDefined .cot (a + b * x))
  have c0 : I.cos (a + b * x) ≠ 0 := fun h => n1 (by simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h])
  have Dtan0 := FunctionHasDerivativeAt.tan L.fn (L.fn.tan_of _ c0) rfl
  have gtan0 : I.tan (a + b * x) ≠ 0 := by rw [L.fn.tan_eq]; exact mul_ne_zero s0 (inv_ne_zero c0)
  have Dcot0 := FunctionHasDerivativeAt.cot L.fn (L.fn.cot_of _ s0) rfl
  have gcot0 : I.fn .cot (a + b * x) ≠ 0 := by rw [L.fn.cot_eq]; exact mul_ne_zero c0 (inv_ne_zero s0)
  have tc0 : I.fn .cot (a + b * x) = (I.tan (a + b * x))⁻¹ := by rw [L.fn.tan_eq, L.fn.cot_eq]; field_simp
  have q0 := L.fn.sq (a + b * x)
  have u1 := L.alg.ne_zero _ _ h1
  have u2 := L.alg.ne_zero _ _ z1
  refine ⟨by grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of], by grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of], ?_, ?_⟩
  · try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
    field_simp
    first
      | ring1
      | grind
  · generalize P.pow (c * I.fn .cot (a + b * x)) (m) = Y0 at *
    generalize P.pow (c * I.tan (a + b * x)) (m) = Y1 at *
    try simp only [zpow_neg, zpow_one, zpow_zero, mul_one, mul_zpow, inv_zpow]
    try simp only [tc0, inv_zpow]
    field_simp
    try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, inv_zpow, inv_mul_cancel₀, mul_inv_cancel₀, mul_one]
    try field_simp
    try ring1
    try grind [L.fn.sec_eq, L.fn.csc_eq]

theorem rubi04_07_02Rule003FunctionTimesCotPowerRewritingAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_07_02Rule003FunctionTimesCotPowerRewritingAwayFromBranchCuts.conditions rubi04_07_02Rule003FunctionTimesCotPowerRewritingAwayFromBranchCuts.body rubi04_07_02Rule003FunctionTimesCotPowerRewritingAwayFromBranchCuts.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := InterpretationLaws.complexWithHeads E
  slope_values [rubi04_07_02Rule003FunctionTimesCotPowerRewritingAwayFromBranchCuts] at hc' hF
  simp only [rubi04_07_02Rule003FunctionTimesCotPowerRewritingAwayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi04_07_02Rule003FunctionTimesCotPowerRewritingAwayFromBranchCuts] at ⊢
      try first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
    ((hasNonzeroDerivativeNear_tangent (E := E) (t := t) (a := (env "a")) (b := (env "b")) (by simp_all) (hF.mono fun v hv => by
      first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq])).const_mul (c := (env "c")) (by grind)).congr fun v => by
      slope_values [rubi04_07_02Rule003FunctionTimesCotPowerRewritingAwayFromBranchCuts]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi04_07_02Rule003FunctionTimesCotPowerRewritingAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_02Rule003FunctionTimesCotPowerRewritingAwayFromBranchCuts.heads rubi04_07_02Rule003FunctionTimesCotPowerRewritingAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_07_02Rule003FunctionTimesCotPowerRewritingAwayFromBranchCuts.heads]) rubi04_07_02Rule003FunctionTimesCotPowerRewritingAwayFromBranchCuts_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi04_07_02Rule003FunctionTimesCotPowerRewritingAwayFromBranchCuts_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_07_02Rule003FunctionTimesCotPowerRewritingAwayFromBranchCuts]))

theorem rubi04_07_02Rule004FunctionTimesTanPowerRewritingAwayFromBranchCuts_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    {F' : Expr} (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_07_02Rule004FunctionTimesTanPowerRewritingAwayFromBranchCuts.conditions rubi04_07_02Rule004FunctionTimesTanPowerRewritingAwayFromBranchCuts.body F'
      [((.app2 .mul (.var "c") (.app1 .cot (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))), (.var "m"))]) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_02Rule004FunctionTimesTanPowerRewritingAwayFromBranchCuts.conditions F' rubi04_07_02Rule004FunctionTimesTanPowerRewritingAwayFromBranchCuts.result
      rubi04_07_02Rule004FunctionTimesTanPowerRewritingAwayFromBranchCuts.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true] at hz
  slope_values [rubi04_07_02Rule004FunctionTimesTanPowerRewritingAwayFromBranchCuts] at hc hF hz ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "c" = c, env "m" = m at *
  casesm* _ ∧ _
  have h1 : P.powDefined (c * I.tan (a + b * x)) (m) := by assumption
  have z1 : P.powDefined (c * I.fn .cot (a + b * x)) (m) := by assumption
  have n1 := L.pow.ne_zero _ _ h1
  have n2 := L.pow.ne_zero _ _ z1
  have s0 : I.sin (a + b * x) ≠ 0 := fun h => n1 (by simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h])
  have c0 : I.cos (a + b * x) ≠ 0 := L.fn.tan_ne _ (by assumption : I.tanDefined (a + b * x))
  have Dtan0 := FunctionHasDerivativeAt.tan L.fn (L.fn.tan_of _ c0) rfl
  have gtan0 : I.tan (a + b * x) ≠ 0 := by rw [L.fn.tan_eq]; exact mul_ne_zero s0 (inv_ne_zero c0)
  have Dcot0 := FunctionHasDerivativeAt.cot L.fn (L.fn.cot_of _ s0) rfl
  have gcot0 : I.fn .cot (a + b * x) ≠ 0 := by rw [L.fn.cot_eq]; exact mul_ne_zero c0 (inv_ne_zero s0)
  have tc0 : I.fn .cot (a + b * x) = (I.tan (a + b * x))⁻¹ := by rw [L.fn.tan_eq, L.fn.cot_eq]; field_simp
  have q0 := L.fn.sq (a + b * x)
  have u1 := L.alg.ne_zero _ _ h1
  have u2 := L.alg.ne_zero _ _ z1
  refine ⟨by grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of], by grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of], ?_, ?_⟩
  · try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
    field_simp
    first
      | ring1
      | grind
  · generalize P.pow (c * I.tan (a + b * x)) (m) = Y0 at *
    generalize P.pow (c * I.fn .cot (a + b * x)) (m) = Y1 at *
    try simp only [zpow_neg, zpow_one, zpow_zero, mul_one, mul_zpow, inv_zpow]
    try simp only [tc0, inv_zpow]
    field_simp
    try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, inv_zpow, inv_mul_cancel₀, mul_inv_cancel₀, mul_one]
    try field_simp
    try ring1
    try grind [L.fn.sec_eq, L.fn.csc_eq]

theorem rubi04_07_02Rule004FunctionTimesTanPowerRewritingAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_07_02Rule004FunctionTimesTanPowerRewritingAwayFromBranchCuts.conditions rubi04_07_02Rule004FunctionTimesTanPowerRewritingAwayFromBranchCuts.body rubi04_07_02Rule004FunctionTimesTanPowerRewritingAwayFromBranchCuts.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := InterpretationLaws.complexWithHeads E
  slope_values [rubi04_07_02Rule004FunctionTimesTanPowerRewritingAwayFromBranchCuts] at hc' hF
  simp only [rubi04_07_02Rule004FunctionTimesTanPowerRewritingAwayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi04_07_02Rule004FunctionTimesTanPowerRewritingAwayFromBranchCuts] at ⊢
      try first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
    ((hasNonzeroDerivativeNear_cotangent (E := E) (t := t) (a := (env "a")) (b := (env "b")) (by simp_all) (hF.mono fun v hv => by
      first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq])).const_mul (c := (env "c")) (by grind)).congr fun v => by
      slope_values [rubi04_07_02Rule004FunctionTimesTanPowerRewritingAwayFromBranchCuts]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi04_07_02Rule004FunctionTimesTanPowerRewritingAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_02Rule004FunctionTimesTanPowerRewritingAwayFromBranchCuts.heads rubi04_07_02Rule004FunctionTimesTanPowerRewritingAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_07_02Rule004FunctionTimesTanPowerRewritingAwayFromBranchCuts.heads]) rubi04_07_02Rule004FunctionTimesTanPowerRewritingAwayFromBranchCuts_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi04_07_02Rule004FunctionTimesTanPowerRewritingAwayFromBranchCuts_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_07_02Rule004FunctionTimesTanPowerRewritingAwayFromBranchCuts]))

end OSR.Rubi
