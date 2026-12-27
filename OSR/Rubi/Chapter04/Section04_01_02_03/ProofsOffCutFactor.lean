module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_02_03.StatedOffCutFactor
public import OSR.Toolkit.LocallyConstantBases
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantTrigonometric

@[expose] public section

/-! # Rubi section 4.1.2.3: a factor taken out of the integral, over ℂ off its branch cuts -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi04_01_02_03Rule028SinPowerTimesTwoPowersOfLinearInCscRewritingAwayFromBranchCuts_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    {F' : Expr} (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_01_02_03Rule028SinPowerTimesTwoPowersOfLinearInCscRewritingAwayFromBranchCuts.conditions rubi04_01_02_03Rule028SinPowerTimesTwoPowersOfLinearInCscRewritingAwayFromBranchCuts.body F'
      [((.app2 .mul (.var "g") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))), (.var "p"))]) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_03Rule028SinPowerTimesTwoPowersOfLinearInCscRewritingAwayFromBranchCuts.conditions F' rubi04_01_02_03Rule028SinPowerTimesTwoPowersOfLinearInCscRewritingAwayFromBranchCuts.result
      rubi04_01_02_03Rule028SinPowerTimesTwoPowersOfLinearInCscRewritingAwayFromBranchCuts.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true] at hz
  slope_values [rubi04_01_02_03Rule028SinPowerTimesTwoPowersOfLinearInCscRewritingAwayFromBranchCuts] at hc hF hz ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  casesm* _ ∧ _
  have h1 : P.powDefined (g * I.sin (e + f * x)) (p) := by assumption
  have h2 : P.powDefined (a + b * I.fn .csc (e + f * x)) (m) := by assumption
  have h3 : P.powDefined (c + d * I.fn .csc (e + f * x)) (n) := by assumption
  have z1 : P.powDefined (g * I.fn .csc (e + f * x)) (p) := by assumption
  have n1 := L.pow.ne_zero _ _ h1
  have n2 := L.pow.ne_zero _ _ h2
  have n3 := L.pow.ne_zero _ _ h3
  have n4 := L.pow.ne_zero _ _ z1
  have s0 : I.sin (e + f * x) ≠ 0 := L.fn.csc_ne _ (by assumption : I.fnDefined .csc (e + f * x))
  have Dcsc0 := FunctionHasDerivativeAt.csc L.fn (L.fn.csc_of _ s0) rfl
  have gcsc0 : I.fn .csc (e + f * x) ≠ 0 := by rw [L.fn.csc_eq]; exact inv_ne_zero s0
  have q0 := L.fn.sq (e + f * x)
  have u1 := L.alg.ne_zero _ _ h1
  have u2 := L.alg.ne_zero _ _ h2
  have u3 := L.alg.ne_zero _ _ h3
  have u4 := L.alg.ne_zero _ _ z1
  refine ⟨by grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of], by grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of], ?_, ?_⟩
  · try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
    field_simp
    first
      | ring1
      | grind
  · generalize P.pow (g * I.sin (e + f * x)) (p) = Y0 at *
    generalize P.pow (a + b * I.fn .csc (e + f * x)) (m) = Y1 at *
    generalize P.pow (c + d * I.fn .csc (e + f * x)) (n) = Y2 at *
    generalize P.pow (g * I.fn .csc (e + f * x)) (p) = Y3 at *
    try simp only [zpow_neg, zpow_one, zpow_zero, mul_one, mul_zpow, inv_zpow]
    field_simp
    try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, inv_zpow, inv_mul_cancel₀, mul_inv_cancel₀, mul_one]
    try field_simp
    try ring1
    try grind [L.fn.sec_eq, L.fn.csc_eq]

theorem rubi04_01_02_03Rule028SinPowerTimesTwoPowersOfLinearInCscRewritingAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_01_02_03Rule028SinPowerTimesTwoPowersOfLinearInCscRewritingAwayFromBranchCuts.conditions rubi04_01_02_03Rule028SinPowerTimesTwoPowersOfLinearInCscRewritingAwayFromBranchCuts.body rubi04_01_02_03Rule028SinPowerTimesTwoPowersOfLinearInCscRewritingAwayFromBranchCuts.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := InterpretationLaws.complexWithHeads E
  slope_values [rubi04_01_02_03Rule028SinPowerTimesTwoPowersOfLinearInCscRewritingAwayFromBranchCuts] at hc' hF
  simp only [rubi04_01_02_03Rule028SinPowerTimesTwoPowersOfLinearInCscRewritingAwayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi04_01_02_03Rule028SinPowerTimesTwoPowersOfLinearInCscRewritingAwayFromBranchCuts] at ⊢
      try first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
    ((hasNonzeroDerivativeNear_cosecant (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all) (hF.mono fun v hv => by
      first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq])).const_mul (c := (env "g")) (by grind)).congr fun v => by
      slope_values [rubi04_01_02_03Rule028SinPowerTimesTwoPowersOfLinearInCscRewritingAwayFromBranchCuts]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi04_01_02_03Rule028SinPowerTimesTwoPowersOfLinearInCscRewritingAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_02_03Rule028SinPowerTimesTwoPowersOfLinearInCscRewritingAwayFromBranchCuts.heads rubi04_01_02_03Rule028SinPowerTimesTwoPowersOfLinearInCscRewritingAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_01_02_03Rule028SinPowerTimesTwoPowersOfLinearInCscRewritingAwayFromBranchCuts.heads]) rubi04_01_02_03Rule028SinPowerTimesTwoPowersOfLinearInCscRewritingAwayFromBranchCuts_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi04_01_02_03Rule028SinPowerTimesTwoPowersOfLinearInCscRewritingAwayFromBranchCuts_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_01_02_03Rule028SinPowerTimesTwoPowersOfLinearInCscRewritingAwayFromBranchCuts]))

theorem rubi04_01_02_03Rule032SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewritingAwayFromBranchCuts_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    {F' : Expr} (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_01_02_03Rule032SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewritingAwayFromBranchCuts.conditions rubi04_01_02_03Rule032SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewritingAwayFromBranchCuts.body F'
      [((.app2 .mul (.var "g") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))), (.var "n")), ((.app2 .add (.var "d") (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))), (.var "n"))]) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_03Rule032SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewritingAwayFromBranchCuts.conditions F' rubi04_01_02_03Rule032SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewritingAwayFromBranchCuts.result
      rubi04_01_02_03Rule032SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewritingAwayFromBranchCuts.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true] at hz
  slope_values [rubi04_01_02_03Rule032SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewritingAwayFromBranchCuts] at hc hF hz ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  casesm* _ ∧ _
  have h1 : P.powDefined (g * I.sin (e + f * x)) (p) := by assumption
  have h2 : P.powDefined (a + b * I.sin (e + f * x)) (m) := by assumption
  have h3 : P.powDefined (c + d * I.fn .csc (e + f * x)) (n) := by assumption
  have z1 : P.powDefined (g * I.sin (e + f * x)) (n) := by assumption
  have z2 : P.powDefined (d + c * I.sin (e + f * x)) (n) := by assumption
  have n1 := L.pow.ne_zero _ _ h1
  have n2 := L.pow.ne_zero _ _ h2
  have n3 := L.pow.ne_zero _ _ h3
  have n4 := L.pow.ne_zero _ _ z2
  have s0 : I.sin (e + f * x) ≠ 0 := L.fn.csc_ne _ (by assumption : I.fnDefined .csc (e + f * x))
  have Dcsc0 := FunctionHasDerivativeAt.csc L.fn (L.fn.csc_of _ s0) rfl
  have gcsc0 : I.fn .csc (e + f * x) ≠ 0 := by rw [L.fn.csc_eq]; exact inv_ne_zero s0
  have q0 := L.fn.sq (e + f * x)
  obtain ⟨d0, e0⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 (-1) 0 (p + -1 * n) h1 z1 (by push_cast; ring)
  have u1 := L.alg.ne_zero _ _ h1
  have u2 := L.alg.ne_zero _ _ z1
  have u3 := L.alg.ne_zero _ _ h2
  have u4 := L.alg.ne_zero _ _ h3
  have u5 := L.alg.ne_zero _ _ z2
  have f0 := L.alg.ne_zero _ _ d0
  refine ⟨by grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of], by grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of], ?_, ?_⟩
  · simp only [L.fn.csc_eq, L.fn.cot_eq] at n3 ⊢
    rw [show c + d * (I.sin (e + f * x))⁻¹ = (d + c * I.sin (e + f * x)) * (I.sin (e + f * x))⁻¹ by field_simp; ring]
    have o1 : d + I.sin (e + f * x) * c ≠ 0 := by rw [mul_comm (I.sin _)]; exact n4
    field_simp
    first
      | ring1
      | grind
  · rw [e0]
    generalize P.pow (g * I.sin (e + f * x)) (p) = Y0 at *
    generalize P.pow (g * I.sin (e + f * x)) (n) = Y1 at *
    generalize P.pow (a + b * I.sin (e + f * x)) (m) = Y2 at *
    generalize P.pow (c + d * I.fn .csc (e + f * x)) (n) = Y3 at *
    generalize P.pow (d + c * I.sin (e + f * x)) (n) = Y4 at *
    try simp only [zpow_neg, zpow_one, zpow_zero, mul_one, mul_zpow, inv_zpow]
    field_simp
    try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, inv_zpow, inv_mul_cancel₀, mul_inv_cancel₀, mul_one]
    try field_simp
    try ring1
    try grind [L.fn.sec_eq, L.fn.csc_eq]

theorem rubi04_01_02_03Rule032SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewritingAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_01_02_03Rule032SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewritingAwayFromBranchCuts.conditions rubi04_01_02_03Rule032SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewritingAwayFromBranchCuts.body rubi04_01_02_03Rule032SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewritingAwayFromBranchCuts.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := InterpretationLaws.complexWithHeads E
  slope_values [rubi04_01_02_03Rule032SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewritingAwayFromBranchCuts] at hc' hF
  simp only [rubi04_01_02_03Rule032SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewritingAwayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
        slope_values [rubi04_01_02_03Rule032SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewritingAwayFromBranchCuts] at ⊢
        try first
          | grind
          | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
      ((hasNonzeroDerivativeNear_sine (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all)).const_mul (c := (env "g")) (by grind)).congr fun v => by
        slope_values [rubi04_01_02_03Rule032SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewritingAwayFromBranchCuts]
        try ring⟩
  · exact ⟨hF.mono fun v hv => by
        slope_values [rubi04_01_02_03Rule032SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewritingAwayFromBranchCuts] at ⊢
        try first
          | grind
          | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
      (((hasNonzeroDerivativeNear_sine (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all)).const_mul (c := (env "c")) (by grind)).const_add ((env "d"))).congr fun v => by
        slope_values [rubi04_01_02_03Rule032SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewritingAwayFromBranchCuts]
        try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rubi04_01_02_03Rule032SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewritingAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_02_03Rule032SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewritingAwayFromBranchCuts.heads rubi04_01_02_03Rule032SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewritingAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_01_02_03Rule032SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewritingAwayFromBranchCuts.heads]) rubi04_01_02_03Rule032SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewritingAwayFromBranchCuts_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi04_01_02_03Rule032SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewritingAwayFromBranchCuts_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_01_02_03Rule032SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewritingAwayFromBranchCuts]))

theorem rubi04_01_02_03Rule034CscPowerTimesTwoPowersOfLinearInSinRewritingAwayFromBranchCuts_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    {F' : Expr} (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_01_02_03Rule034CscPowerTimesTwoPowersOfLinearInSinRewritingAwayFromBranchCuts.conditions rubi04_01_02_03Rule034CscPowerTimesTwoPowersOfLinearInSinRewritingAwayFromBranchCuts.body F'
      [((.app2 .mul (.var "g") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))), (.var "p"))]) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_03Rule034CscPowerTimesTwoPowersOfLinearInSinRewritingAwayFromBranchCuts.conditions F' rubi04_01_02_03Rule034CscPowerTimesTwoPowersOfLinearInSinRewritingAwayFromBranchCuts.result
      rubi04_01_02_03Rule034CscPowerTimesTwoPowersOfLinearInSinRewritingAwayFromBranchCuts.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true] at hz
  slope_values [rubi04_01_02_03Rule034CscPowerTimesTwoPowersOfLinearInSinRewritingAwayFromBranchCuts] at hc hF hz ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  casesm* _ ∧ _
  have h1 : P.powDefined (g * I.fn .csc (e + f * x)) (p) := by assumption
  have h2 : P.powDefined (a + b * I.sin (e + f * x)) (m) := by assumption
  have h3 : P.powDefined (c + d * I.sin (e + f * x)) (n) := by assumption
  have z1 : P.powDefined (g * I.sin (e + f * x)) (p) := by assumption
  have n1 := L.pow.ne_zero _ _ h1
  have n2 := L.pow.ne_zero _ _ h2
  have n3 := L.pow.ne_zero _ _ h3
  have n4 := L.pow.ne_zero _ _ z1
  have s0 : I.sin (e + f * x) ≠ 0 := L.fn.csc_ne _ (by assumption : I.fnDefined .csc (e + f * x))
  have Dcsc0 := FunctionHasDerivativeAt.csc L.fn (L.fn.csc_of _ s0) rfl
  have gcsc0 : I.fn .csc (e + f * x) ≠ 0 := by rw [L.fn.csc_eq]; exact inv_ne_zero s0
  have q0 := L.fn.sq (e + f * x)
  have u1 := L.alg.ne_zero _ _ h1
  have u2 := L.alg.ne_zero _ _ h2
  have u3 := L.alg.ne_zero _ _ h3
  have u4 := L.alg.ne_zero _ _ z1
  refine ⟨by grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of], by grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of], ?_, ?_⟩
  · try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
    field_simp
    first
      | ring1
      | grind
  · generalize P.pow (g * I.fn .csc (e + f * x)) (p) = Y0 at *
    generalize P.pow (a + b * I.sin (e + f * x)) (m) = Y1 at *
    generalize P.pow (c + d * I.sin (e + f * x)) (n) = Y2 at *
    generalize P.pow (g * I.sin (e + f * x)) (p) = Y3 at *
    try simp only [zpow_neg, zpow_one, zpow_zero, mul_one, mul_zpow, inv_zpow]
    field_simp
    try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, inv_zpow, inv_mul_cancel₀, mul_inv_cancel₀, mul_one]
    try field_simp
    try ring1
    try grind [L.fn.sec_eq, L.fn.csc_eq]

theorem rubi04_01_02_03Rule034CscPowerTimesTwoPowersOfLinearInSinRewritingAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_01_02_03Rule034CscPowerTimesTwoPowersOfLinearInSinRewritingAwayFromBranchCuts.conditions rubi04_01_02_03Rule034CscPowerTimesTwoPowersOfLinearInSinRewritingAwayFromBranchCuts.body rubi04_01_02_03Rule034CscPowerTimesTwoPowersOfLinearInSinRewritingAwayFromBranchCuts.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := InterpretationLaws.complexWithHeads E
  slope_values [rubi04_01_02_03Rule034CscPowerTimesTwoPowersOfLinearInSinRewritingAwayFromBranchCuts] at hc' hF
  simp only [rubi04_01_02_03Rule034CscPowerTimesTwoPowersOfLinearInSinRewritingAwayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi04_01_02_03Rule034CscPowerTimesTwoPowersOfLinearInSinRewritingAwayFromBranchCuts] at ⊢
      try first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
    ((hasNonzeroDerivativeNear_sine (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all)).const_mul (c := (env "g")) (by grind)).congr fun v => by
      slope_values [rubi04_01_02_03Rule034CscPowerTimesTwoPowersOfLinearInSinRewritingAwayFromBranchCuts]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi04_01_02_03Rule034CscPowerTimesTwoPowersOfLinearInSinRewritingAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_02_03Rule034CscPowerTimesTwoPowersOfLinearInSinRewritingAwayFromBranchCuts.heads rubi04_01_02_03Rule034CscPowerTimesTwoPowersOfLinearInSinRewritingAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_01_02_03Rule034CscPowerTimesTwoPowersOfLinearInSinRewritingAwayFromBranchCuts.heads]) rubi04_01_02_03Rule034CscPowerTimesTwoPowersOfLinearInSinRewritingAwayFromBranchCuts_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi04_01_02_03Rule034CscPowerTimesTwoPowersOfLinearInSinRewritingAwayFromBranchCuts_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_01_02_03Rule034CscPowerTimesTwoPowersOfLinearInSinRewritingAwayFromBranchCuts]))

end OSR.Rubi
