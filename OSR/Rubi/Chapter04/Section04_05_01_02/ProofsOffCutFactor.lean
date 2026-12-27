module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_01_02.StatedOffCutFactor
public import OSR.Toolkit.LocallyConstantBases
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantTrigonometric

@[expose] public section

/-! # Rubi section 4.5.1.2: a factor taken out of the integral, over ℂ off its branch cuts -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi04_05_01_02Rule063SqrtCscOverLinearInCscRewritingAwayFromBranchCuts_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    {F' : Expr} (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_05_01_02Rule063SqrtCscOverLinearInCscRewritingAwayFromBranchCuts.conditions rubi04_05_01_02Rule063SqrtCscOverLinearInCscRewritingAwayFromBranchCuts.body F'
      [((.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))), (.pow (.int 2) (.int (-1))))]) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_02Rule063SqrtCscOverLinearInCscRewritingAwayFromBranchCuts.conditions F' rubi04_05_01_02Rule063SqrtCscOverLinearInCscRewritingAwayFromBranchCuts.result
      rubi04_05_01_02Rule063SqrtCscOverLinearInCscRewritingAwayFromBranchCuts.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true] at hz
  slope_values [rubi04_05_01_02Rule063SqrtCscOverLinearInCscRewritingAwayFromBranchCuts] at hc hF hz ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f at *
  casesm* _ ∧ _
  have h1 : I.rootDefined (d * I.fn .csc (e + f * x)) 2 := by assumption
  have w1 : P.powDefined (d * I.sin (e + f * x)) (2⁻¹) := by assumption
  have z1 : I.rootDefined (d * I.sin (e + f * x)) 2 := L.root_of_half _ _ 1 w1 (by norm_num)
  have n1 : d * I.fn .csc (e + f * x) ≠ 0 := by
    have := L.root_sq _ h1
    first
      | grind
      | exact mul_ne_zero (by assumption) (by rw [L.fn.csc_eq]; exact inv_ne_zero (L.fn.csc_ne _ (by assumption)))
      | exact mul_ne_zero (by assumption) (by rw [L.fn.sec_eq]; exact inv_ne_zero (L.fn.sec_ne _ (by assumption)))
  have n2 : d * I.sin (e + f * x) ≠ 0 := L.pow.ne_zero _ _ w1
  have s0 : I.sin (e + f * x) ≠ 0 := L.fn.csc_ne _ (by assumption : I.fnDefined .csc (e + f * x))
  have Dcsc0 := FunctionHasDerivativeAt.csc L.fn (L.fn.csc_of _ s0) rfl
  have gcsc0 : I.fn .csc (e + f * x) ≠ 0 := by rw [L.fn.csc_eq]; exact inv_ne_zero s0
  have q0 := L.fn.sq (e + f * x)
  have u1 := L.root_ne_zero h1 n1
  have v1 := L.root_sq _ h1
  have u2 := L.root_ne_zero z1 n2
  have v2 := L.root_sq _ z1
  have o1 : b + a * I.sin (e + f * x) ≠ 0 := fun h => (by assumption : ¬a + b * I.fn .csc (e + f * x) = 0) (by
    rw [L.fn.csc_eq]; field_simp; linear_combination h)
  refine ⟨by grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of], by grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of], ?_, ?_⟩
  · try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
    field_simp
    first
      | ring1
      | grind
  · generalize I.root (d * I.fn .csc (e + f * x)) 2 = Y0 at *
    generalize I.root (d * I.sin (e + f * x)) 2 = Y1 at *
    try simp only [zpow_neg, zpow_one, zpow_zero, mul_one, mul_zpow, inv_zpow]
    field_simp
    try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, inv_zpow, inv_mul_cancel₀, mul_inv_cancel₀, mul_one]
    try field_simp
    try ring1
    try grind [L.fn.sec_eq, L.fn.csc_eq]

theorem rubi04_05_01_02Rule063SqrtCscOverLinearInCscRewritingAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_05_01_02Rule063SqrtCscOverLinearInCscRewritingAwayFromBranchCuts.conditions rubi04_05_01_02Rule063SqrtCscOverLinearInCscRewritingAwayFromBranchCuts.body rubi04_05_01_02Rule063SqrtCscOverLinearInCscRewritingAwayFromBranchCuts.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := InterpretationLaws.complexWithHeads E
  slope_values [rubi04_05_01_02Rule063SqrtCscOverLinearInCscRewritingAwayFromBranchCuts] at hc' hF
  simp only [rubi04_05_01_02Rule063SqrtCscOverLinearInCscRewritingAwayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi04_05_01_02Rule063SqrtCscOverLinearInCscRewritingAwayFromBranchCuts] at ⊢
      try first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
    ((hasNonzeroDerivativeNear_sine (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all)).const_mul (c := (env "d")) (by grind)).congr fun v => by
      slope_values [rubi04_05_01_02Rule063SqrtCscOverLinearInCscRewritingAwayFromBranchCuts]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi04_05_01_02Rule063SqrtCscOverLinearInCscRewritingAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_01_02Rule063SqrtCscOverLinearInCscRewritingAwayFromBranchCuts.heads rubi04_05_01_02Rule063SqrtCscOverLinearInCscRewritingAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_05_01_02Rule063SqrtCscOverLinearInCscRewritingAwayFromBranchCuts.heads]) rubi04_05_01_02Rule063SqrtCscOverLinearInCscRewritingAwayFromBranchCuts_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi04_05_01_02Rule063SqrtCscOverLinearInCscRewritingAwayFromBranchCuts_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_05_01_02Rule063SqrtCscOverLinearInCscRewritingAwayFromBranchCuts]))

theorem rubi04_05_01_02Rule086CosPowerTimesPowerOfLinearInSecRewritingAwayFromBranchCuts_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    {F' : Expr} (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_05_01_02Rule086CosPowerTimesPowerOfLinearInSecRewritingAwayFromBranchCuts.conditions rubi04_05_01_02Rule086CosPowerTimesPowerOfLinearInSecRewritingAwayFromBranchCuts.body F'
      [((.app2 .mul (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.var "d") (.int (-1)))), (.app2 .mul (.int (-1)) (.var "m")))]) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_02Rule086CosPowerTimesPowerOfLinearInSecRewritingAwayFromBranchCuts.conditions F' rubi04_05_01_02Rule086CosPowerTimesPowerOfLinearInSecRewritingAwayFromBranchCuts.result
      rubi04_05_01_02Rule086CosPowerTimesPowerOfLinearInSecRewritingAwayFromBranchCuts.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true] at hz
  slope_values [rubi04_05_01_02Rule086CosPowerTimesPowerOfLinearInSecRewritingAwayFromBranchCuts] at hc hF hz ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "p" = p at *
  generalize I.ext.fn "k" [m] = K at *
  casesm* _ ∧ _
  obtain ⟨j, rfl⟩ : ∃ j : ℤ, K = ↑j := by assumption
  have h1 : P.powDefined (d * I.cos (e + f * x)) (m) := by assumption
  have h2 : P.powDefined (a + b * I.fn .sec (e + f * x)) (p) := by assumption
  have z1 : P.powDefined (I.fn .sec (e + f * x) * d⁻¹) (-1 * m) := by assumption
  have n1 := L.pow.ne_zero _ _ h1
  have n2 := L.pow.ne_zero _ _ h2
  have n3 := L.pow.ne_zero _ _ z1
  have c0 : I.cos (e + f * x) ≠ 0 := L.fn.sec_ne _ (by assumption : I.fnDefined .sec (e + f * x))
  have Dsec0 := FunctionHasDerivativeAt.sec L.fn (L.fn.sec_of _ c0) rfl
  have gsec0 : I.fn .sec (e + f * x) ≠ 0 := by rw [L.fn.sec_eq]; exact inv_ne_zero c0
  have q0 := L.fn.sq (e + f * x)
  obtain ⟨d0, e0⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow (-1) 0 (-j) (m + -1 * ↑j) z1 z1 (by push_cast; ring)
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
    generalize P.pow (d * I.cos (e + f * x)) (m) = Y0 at *
    generalize P.pow (a + b * I.fn .sec (e + f * x)) (p) = Y1 at *
    generalize P.pow (I.fn .sec (e + f * x) * d⁻¹) (-1 * m) = Y2 at *
    try simp only [zpow_neg, zpow_one, zpow_zero, mul_one, mul_zpow, inv_zpow]
    field_simp
    try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, inv_zpow, inv_mul_cancel₀, mul_inv_cancel₀, mul_one]
    try field_simp
    try ring1
    try grind [L.fn.sec_eq, L.fn.csc_eq]

theorem rubi04_05_01_02Rule086CosPowerTimesPowerOfLinearInSecRewritingAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_05_01_02Rule086CosPowerTimesPowerOfLinearInSecRewritingAwayFromBranchCuts.conditions rubi04_05_01_02Rule086CosPowerTimesPowerOfLinearInSecRewritingAwayFromBranchCuts.body rubi04_05_01_02Rule086CosPowerTimesPowerOfLinearInSecRewritingAwayFromBranchCuts.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := InterpretationLaws.complexWithHeads E
  slope_values [rubi04_05_01_02Rule086CosPowerTimesPowerOfLinearInSecRewritingAwayFromBranchCuts] at hc' hF
  simp only [rubi04_05_01_02Rule086CosPowerTimesPowerOfLinearInSecRewritingAwayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi04_05_01_02Rule086CosPowerTimesPowerOfLinearInSecRewritingAwayFromBranchCuts] at ⊢
      try first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
    ((hasNonzeroDerivativeNear_secant (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all) (hF.mono fun v hv => by
      first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq])).const_mul (c := (env "d")⁻¹) (by grind)).congr fun v => by
      slope_values [rubi04_05_01_02Rule086CosPowerTimesPowerOfLinearInSecRewritingAwayFromBranchCuts]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi04_05_01_02Rule086CosPowerTimesPowerOfLinearInSecRewritingAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_01_02Rule086CosPowerTimesPowerOfLinearInSecRewritingAwayFromBranchCuts.heads rubi04_05_01_02Rule086CosPowerTimesPowerOfLinearInSecRewritingAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_05_01_02Rule086CosPowerTimesPowerOfLinearInSecRewritingAwayFromBranchCuts.heads]) rubi04_05_01_02Rule086CosPowerTimesPowerOfLinearInSecRewritingAwayFromBranchCuts_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi04_05_01_02Rule086CosPowerTimesPowerOfLinearInSecRewritingAwayFromBranchCuts_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_05_01_02Rule086CosPowerTimesPowerOfLinearInSecRewritingAwayFromBranchCuts]))

end OSR.Rubi
