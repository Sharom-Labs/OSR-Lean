module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_01_04.StatedOffCutFactor
public import OSR.Toolkit.LocallyConstantBases
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantTrigonometric

@[expose] public section

/-! # Rubi section 4.5.1.4: a factor taken out of the integral, over ℂ off its branch cuts -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi04_05_01_04Rule022CotPowerTimesPowerOfLinearInSecRewritingAwayFromBranchCuts_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    {F' : Expr} (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_05_01_04Rule022CotPowerTimesPowerOfLinearInSecRewritingAwayFromBranchCuts.conditions rubi04_05_01_04Rule022CotPowerTimesPowerOfLinearInSecRewritingAwayFromBranchCuts.body F'
      [((.app1 .tan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))), (.var "m"))]) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_04Rule022CotPowerTimesPowerOfLinearInSecRewritingAwayFromBranchCuts.conditions F' rubi04_05_01_04Rule022CotPowerTimesPowerOfLinearInSecRewritingAwayFromBranchCuts.result
      rubi04_05_01_04Rule022CotPowerTimesPowerOfLinearInSecRewritingAwayFromBranchCuts.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true] at hz
  slope_values [rubi04_05_01_04Rule022CotPowerTimesPowerOfLinearInSecRewritingAwayFromBranchCuts] at hc hF hz ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" = n at *
  casesm* _ ∧ _
  have h1 : P.powDefined (e * I.fn .cot (c + d * x)) (m) := by assumption
  have h2 : P.powDefined (a + b * I.fn .sec (c + d * x)) (n) := by assumption
  have z1 : P.powDefined (I.tan (c + d * x)) (m) := by assumption
  have n1 := L.pow.ne_zero _ _ h1
  have n2 := L.pow.ne_zero _ _ h2
  have n3 := L.pow.ne_zero _ _ z1
  have s0 : I.sin (c + d * x) ≠ 0 := L.fn.cot_ne _ (by assumption : I.fnDefined .cot (c + d * x))
  have c0 : I.cos (c + d * x) ≠ 0 := L.fn.sec_ne _ (by assumption : I.fnDefined .sec (c + d * x))
  have Dsec0 := FunctionHasDerivativeAt.sec L.fn (L.fn.sec_of _ c0) rfl
  have gsec0 : I.fn .sec (c + d * x) ≠ 0 := by rw [L.fn.sec_eq]; exact inv_ne_zero c0
  have Dtan0 := FunctionHasDerivativeAt.tan L.fn (L.fn.tan_of _ c0) rfl
  have gtan0 : I.tan (c + d * x) ≠ 0 := by rw [L.fn.tan_eq]; exact mul_ne_zero s0 (inv_ne_zero c0)
  have Dcot0 := FunctionHasDerivativeAt.cot L.fn (L.fn.cot_of _ s0) rfl
  have gcot0 : I.fn .cot (c + d * x) ≠ 0 := by rw [L.fn.cot_eq]; exact mul_ne_zero c0 (inv_ne_zero s0)
  have tc0 : I.fn .cot (c + d * x) = (I.tan (c + d * x))⁻¹ := by rw [L.fn.tan_eq, L.fn.cot_eq]; field_simp
  have q0 := L.fn.sq (c + d * x)
  have u1 := L.alg.ne_zero _ _ h1
  have u2 := L.alg.ne_zero _ _ h2
  have u3 := L.alg.ne_zero _ _ z1
  refine ⟨by grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of], by grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of], ?_, ?_⟩
  · try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
    field_simp
    first
      | ring1
      | grind
  · generalize P.pow (e * I.fn .cot (c + d * x)) (m) = Y0 at *
    generalize P.pow (a + b * I.fn .sec (c + d * x)) (n) = Y1 at *
    generalize P.pow (I.tan (c + d * x)) (m) = Y2 at *
    try simp only [zpow_neg, zpow_one, zpow_zero, mul_one, mul_zpow, inv_zpow]
    try simp only [tc0, inv_zpow]
    field_simp
    try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, inv_zpow, inv_mul_cancel₀, mul_inv_cancel₀, mul_one]
    try field_simp
    try ring1
    try grind [L.fn.sec_eq, L.fn.csc_eq]

theorem rubi04_05_01_04Rule022CotPowerTimesPowerOfLinearInSecRewritingAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_05_01_04Rule022CotPowerTimesPowerOfLinearInSecRewritingAwayFromBranchCuts.conditions rubi04_05_01_04Rule022CotPowerTimesPowerOfLinearInSecRewritingAwayFromBranchCuts.body rubi04_05_01_04Rule022CotPowerTimesPowerOfLinearInSecRewritingAwayFromBranchCuts.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := InterpretationLaws.complexWithHeads E
  slope_values [rubi04_05_01_04Rule022CotPowerTimesPowerOfLinearInSecRewritingAwayFromBranchCuts] at hc' hF
  simp only [rubi04_05_01_04Rule022CotPowerTimesPowerOfLinearInSecRewritingAwayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi04_05_01_04Rule022CotPowerTimesPowerOfLinearInSecRewritingAwayFromBranchCuts] at ⊢
      try first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
    (hasNonzeroDerivativeNear_tangent (E := E) (t := t) (a := (env "c")) (b := (env "d")) (by simp_all) (hF.mono fun v hv => by
      first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq])).congr fun v => by
      slope_values [rubi04_05_01_04Rule022CotPowerTimesPowerOfLinearInSecRewritingAwayFromBranchCuts]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi04_05_01_04Rule022CotPowerTimesPowerOfLinearInSecRewritingAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_01_04Rule022CotPowerTimesPowerOfLinearInSecRewritingAwayFromBranchCuts.heads rubi04_05_01_04Rule022CotPowerTimesPowerOfLinearInSecRewritingAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_05_01_04Rule022CotPowerTimesPowerOfLinearInSecRewritingAwayFromBranchCuts.heads]) rubi04_05_01_04Rule022CotPowerTimesPowerOfLinearInSecRewritingAwayFromBranchCuts_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi04_05_01_04Rule022CotPowerTimesPowerOfLinearInSecRewritingAwayFromBranchCuts_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_05_01_04Rule022CotPowerTimesPowerOfLinearInSecRewritingAwayFromBranchCuts]))

theorem rubi04_05_01_04Rule023TanPowerTimesPowerOfLinearInSecRewritingAwayFromBranchCuts_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    {F' : Expr} (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_05_01_04Rule023TanPowerTimesPowerOfLinearInSecRewritingAwayFromBranchCuts.conditions rubi04_05_01_04Rule023TanPowerTimesPowerOfLinearInSecRewritingAwayFromBranchCuts.body F'
      [((.app2 .mul (.var "e") (.app1 .tan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))), (.app2 .mul (.var "m") (.var "p")))]) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_04Rule023TanPowerTimesPowerOfLinearInSecRewritingAwayFromBranchCuts.conditions F' rubi04_05_01_04Rule023TanPowerTimesPowerOfLinearInSecRewritingAwayFromBranchCuts.result
      rubi04_05_01_04Rule023TanPowerTimesPowerOfLinearInSecRewritingAwayFromBranchCuts.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true] at hz
  slope_values [rubi04_05_01_04Rule023TanPowerTimesPowerOfLinearInSecRewritingAwayFromBranchCuts] at hc hF hz ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" = n, env "p" = p at *
  casesm* _ ∧ _
  have h1 : P.powDefined (e * P.pow (I.tan (c + d * x)) p) (m) := by assumption
  have h2 : P.powDefined (I.tan (c + d * x)) (p) := by assumption
  have h3 : P.powDefined (a + b * I.fn .sec (c + d * x)) (n) := by assumption
  have z1 : P.powDefined (e * I.tan (c + d * x)) (m * p) := by assumption
  have n1 := L.pow.ne_zero _ _ h1
  have n2 := L.pow.ne_zero _ _ h2
  have n3 := L.pow.ne_zero _ _ h3
  have n4 := L.pow.ne_zero _ _ z1
  have s0 : I.sin (c + d * x) ≠ 0 := fun h => n2 (by simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h])
  have c0 : I.cos (c + d * x) ≠ 0 := L.fn.sec_ne _ (by assumption : I.fnDefined .sec (c + d * x))
  have Dsec0 := FunctionHasDerivativeAt.sec L.fn (L.fn.sec_of _ c0) rfl
  have gsec0 : I.fn .sec (c + d * x) ≠ 0 := by rw [L.fn.sec_eq]; exact inv_ne_zero c0
  have Dtan0 := FunctionHasDerivativeAt.tan L.fn (L.fn.tan_of _ c0) rfl
  have gtan0 : I.tan (c + d * x) ≠ 0 := by rw [L.fn.tan_eq]; exact mul_ne_zero s0 (inv_ne_zero c0)
  have q0 := L.fn.sq (c + d * x)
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
  · generalize P.pow (e * P.pow (I.tan (c + d * x)) p) (m) = Y0 at *
    generalize P.pow (I.tan (c + d * x)) (p) = Y1 at *
    generalize P.pow (a + b * I.fn .sec (c + d * x)) (n) = Y2 at *
    generalize P.pow (e * I.tan (c + d * x)) (m * p) = Y3 at *
    try simp only [zpow_neg, zpow_one, zpow_zero, mul_one, mul_zpow, inv_zpow]
    field_simp
    try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, inv_zpow, inv_mul_cancel₀, mul_inv_cancel₀, mul_one]
    try field_simp
    try ring1
    try grind [L.fn.sec_eq, L.fn.csc_eq]

theorem rubi04_05_01_04Rule023TanPowerTimesPowerOfLinearInSecRewritingAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_05_01_04Rule023TanPowerTimesPowerOfLinearInSecRewritingAwayFromBranchCuts.conditions rubi04_05_01_04Rule023TanPowerTimesPowerOfLinearInSecRewritingAwayFromBranchCuts.body rubi04_05_01_04Rule023TanPowerTimesPowerOfLinearInSecRewritingAwayFromBranchCuts.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := InterpretationLaws.complexWithHeads E
  slope_values [rubi04_05_01_04Rule023TanPowerTimesPowerOfLinearInSecRewritingAwayFromBranchCuts] at hc' hF
  simp only [rubi04_05_01_04Rule023TanPowerTimesPowerOfLinearInSecRewritingAwayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi04_05_01_04Rule023TanPowerTimesPowerOfLinearInSecRewritingAwayFromBranchCuts] at ⊢
      try first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
    ((hasNonzeroDerivativeNear_tangent (E := E) (t := t) (a := (env "c")) (b := (env "d")) (by simp_all) (hF.mono fun v hv => by
      first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq])).const_mul (c := (env "e")) (by grind)).congr fun v => by
      slope_values [rubi04_05_01_04Rule023TanPowerTimesPowerOfLinearInSecRewritingAwayFromBranchCuts]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi04_05_01_04Rule023TanPowerTimesPowerOfLinearInSecRewritingAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_01_04Rule023TanPowerTimesPowerOfLinearInSecRewritingAwayFromBranchCuts.heads rubi04_05_01_04Rule023TanPowerTimesPowerOfLinearInSecRewritingAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_05_01_04Rule023TanPowerTimesPowerOfLinearInSecRewritingAwayFromBranchCuts.heads]) rubi04_05_01_04Rule023TanPowerTimesPowerOfLinearInSecRewritingAwayFromBranchCuts_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi04_05_01_04Rule023TanPowerTimesPowerOfLinearInSecRewritingAwayFromBranchCuts_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_05_01_04Rule023TanPowerTimesPowerOfLinearInSecRewritingAwayFromBranchCuts]))

theorem rubi04_05_01_04Rule024CotPowerTimesPowerOfLinearInCscRewritingAwayFromBranchCuts_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    {F' : Expr} (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_05_01_04Rule024CotPowerTimesPowerOfLinearInCscRewritingAwayFromBranchCuts.conditions rubi04_05_01_04Rule024CotPowerTimesPowerOfLinearInCscRewritingAwayFromBranchCuts.body F'
      [((.app2 .mul (.var "e") (.app1 .cot (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))), (.app2 .mul (.var "m") (.var "p")))]) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_04Rule024CotPowerTimesPowerOfLinearInCscRewritingAwayFromBranchCuts.conditions F' rubi04_05_01_04Rule024CotPowerTimesPowerOfLinearInCscRewritingAwayFromBranchCuts.result
      rubi04_05_01_04Rule024CotPowerTimesPowerOfLinearInCscRewritingAwayFromBranchCuts.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true] at hz
  slope_values [rubi04_05_01_04Rule024CotPowerTimesPowerOfLinearInCscRewritingAwayFromBranchCuts] at hc hF hz ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" = n, env "p" = p at *
  casesm* _ ∧ _
  have h1 : P.powDefined (e * P.pow (I.fn .cot (c + d * x)) p) (m) := by assumption
  have h2 : P.powDefined (I.fn .cot (c + d * x)) (p) := by assumption
  have h3 : P.powDefined (a + b * I.fn .csc (c + d * x)) (n) := by assumption
  have z1 : P.powDefined (e * I.fn .cot (c + d * x)) (m * p) := by assumption
  have n1 := L.pow.ne_zero _ _ h1
  have n2 := L.pow.ne_zero _ _ h2
  have n3 := L.pow.ne_zero _ _ h3
  have n4 := L.pow.ne_zero _ _ z1
  have s0 : I.sin (c + d * x) ≠ 0 := L.fn.csc_ne _ (by assumption : I.fnDefined .csc (c + d * x))
  have c0 : I.cos (c + d * x) ≠ 0 := fun h => n2 (by simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h])
  have Dcsc0 := FunctionHasDerivativeAt.csc L.fn (L.fn.csc_of _ s0) rfl
  have gcsc0 : I.fn .csc (c + d * x) ≠ 0 := by rw [L.fn.csc_eq]; exact inv_ne_zero s0
  have Dcot0 := FunctionHasDerivativeAt.cot L.fn (L.fn.cot_of _ s0) rfl
  have gcot0 : I.fn .cot (c + d * x) ≠ 0 := by rw [L.fn.cot_eq]; exact mul_ne_zero c0 (inv_ne_zero s0)
  have q0 := L.fn.sq (c + d * x)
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
  · generalize P.pow (e * P.pow (I.fn .cot (c + d * x)) p) (m) = Y0 at *
    generalize P.pow (I.fn .cot (c + d * x)) (p) = Y1 at *
    generalize P.pow (a + b * I.fn .csc (c + d * x)) (n) = Y2 at *
    generalize P.pow (e * I.fn .cot (c + d * x)) (m * p) = Y3 at *
    try simp only [zpow_neg, zpow_one, zpow_zero, mul_one, mul_zpow, inv_zpow]
    field_simp
    try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, inv_zpow, inv_mul_cancel₀, mul_inv_cancel₀, mul_one]
    try field_simp
    try ring1
    try grind [L.fn.sec_eq, L.fn.csc_eq]

theorem rubi04_05_01_04Rule024CotPowerTimesPowerOfLinearInCscRewritingAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_05_01_04Rule024CotPowerTimesPowerOfLinearInCscRewritingAwayFromBranchCuts.conditions rubi04_05_01_04Rule024CotPowerTimesPowerOfLinearInCscRewritingAwayFromBranchCuts.body rubi04_05_01_04Rule024CotPowerTimesPowerOfLinearInCscRewritingAwayFromBranchCuts.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := InterpretationLaws.complexWithHeads E
  slope_values [rubi04_05_01_04Rule024CotPowerTimesPowerOfLinearInCscRewritingAwayFromBranchCuts] at hc' hF
  simp only [rubi04_05_01_04Rule024CotPowerTimesPowerOfLinearInCscRewritingAwayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi04_05_01_04Rule024CotPowerTimesPowerOfLinearInCscRewritingAwayFromBranchCuts] at ⊢
      try first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
    ((hasNonzeroDerivativeNear_cotangent (E := E) (t := t) (a := (env "c")) (b := (env "d")) (by simp_all) (hF.mono fun v hv => by
      first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq])).const_mul (c := (env "e")) (by grind)).congr fun v => by
      slope_values [rubi04_05_01_04Rule024CotPowerTimesPowerOfLinearInCscRewritingAwayFromBranchCuts]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi04_05_01_04Rule024CotPowerTimesPowerOfLinearInCscRewritingAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_01_04Rule024CotPowerTimesPowerOfLinearInCscRewritingAwayFromBranchCuts.heads rubi04_05_01_04Rule024CotPowerTimesPowerOfLinearInCscRewritingAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_05_01_04Rule024CotPowerTimesPowerOfLinearInCscRewritingAwayFromBranchCuts.heads]) rubi04_05_01_04Rule024CotPowerTimesPowerOfLinearInCscRewritingAwayFromBranchCuts_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi04_05_01_04Rule024CotPowerTimesPowerOfLinearInCscRewritingAwayFromBranchCuts_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_05_01_04Rule024CotPowerTimesPowerOfLinearInCscRewritingAwayFromBranchCuts]))

end OSR.Rubi
