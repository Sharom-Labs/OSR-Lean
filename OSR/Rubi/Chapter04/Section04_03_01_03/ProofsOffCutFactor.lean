module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_03_01_03.StatedOffCutFactor
public import OSR.Toolkit.LocallyConstantBases
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantTrigonometric

@[expose] public section

/-! # Rubi section 4.3.1.3: a factor taken out of the integral, over ℂ off its branch cuts -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi04_03_01_03Rule004CscPowerTimesPowerOfLinearInTanRewritingAwayFromBranchCuts_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    {F' : Expr} (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_03_01_03Rule004CscPowerTimesPowerOfLinearInTanRewritingAwayFromBranchCuts.conditions rubi04_03_01_03Rule004CscPowerTimesPowerOfLinearInTanRewritingAwayFromBranchCuts.body F'
      [((.app2 .mul (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.var "d") (.int (-1)))), (.var "m"))]) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_01_03Rule004CscPowerTimesPowerOfLinearInTanRewritingAwayFromBranchCuts.conditions F' rubi04_03_01_03Rule004CscPowerTimesPowerOfLinearInTanRewritingAwayFromBranchCuts.result
      rubi04_03_01_03Rule004CscPowerTimesPowerOfLinearInTanRewritingAwayFromBranchCuts.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true] at hz
  slope_values [rubi04_03_01_03Rule004CscPowerTimesPowerOfLinearInTanRewritingAwayFromBranchCuts] at hc hF hz ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  generalize I.ext.fn "k" [m] = K at *
  casesm* _ ∧ _
  obtain ⟨j, rfl⟩ : ∃ j : ℤ, K = ↑j := by assumption
  have h1 : P.powDefined (d * I.fn .csc (e + f * x)) (m) := by assumption
  have h2 : P.powDefined (a + b * I.tan (e + f * x)) (n) := by assumption
  have z1 : P.powDefined (I.sin (e + f * x) * d⁻¹) (m) := by assumption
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
    generalize P.pow (d * I.fn .csc (e + f * x)) (m) = Y0 at *
    generalize P.pow (a + b * I.tan (e + f * x)) (n) = Y1 at *
    generalize P.pow (I.sin (e + f * x) * d⁻¹) (m) = Y2 at *
    try simp only [zpow_neg, zpow_one, zpow_zero, mul_one, mul_zpow, inv_zpow]
    field_simp
    try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, inv_zpow, inv_mul_cancel₀, mul_inv_cancel₀, mul_one]
    try field_simp
    try ring1
    try grind [L.fn.sec_eq, L.fn.csc_eq]

theorem rubi04_03_01_03Rule004CscPowerTimesPowerOfLinearInTanRewritingAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_03_01_03Rule004CscPowerTimesPowerOfLinearInTanRewritingAwayFromBranchCuts.conditions rubi04_03_01_03Rule004CscPowerTimesPowerOfLinearInTanRewritingAwayFromBranchCuts.body rubi04_03_01_03Rule004CscPowerTimesPowerOfLinearInTanRewritingAwayFromBranchCuts.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := InterpretationLaws.complexWithHeads E
  slope_values [rubi04_03_01_03Rule004CscPowerTimesPowerOfLinearInTanRewritingAwayFromBranchCuts] at hc' hF
  simp only [rubi04_03_01_03Rule004CscPowerTimesPowerOfLinearInTanRewritingAwayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi04_03_01_03Rule004CscPowerTimesPowerOfLinearInTanRewritingAwayFromBranchCuts] at ⊢
      try first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
    ((hasNonzeroDerivativeNear_sine (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all)).const_mul (c := (env "d")⁻¹) (by grind)).congr fun v => by
      slope_values [rubi04_03_01_03Rule004CscPowerTimesPowerOfLinearInTanRewritingAwayFromBranchCuts]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi04_03_01_03Rule004CscPowerTimesPowerOfLinearInTanRewritingAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_03_01_03Rule004CscPowerTimesPowerOfLinearInTanRewritingAwayFromBranchCuts.heads rubi04_03_01_03Rule004CscPowerTimesPowerOfLinearInTanRewritingAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_03_01_03Rule004CscPowerTimesPowerOfLinearInTanRewritingAwayFromBranchCuts.heads]) rubi04_03_01_03Rule004CscPowerTimesPowerOfLinearInTanRewritingAwayFromBranchCuts_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi04_03_01_03Rule004CscPowerTimesPowerOfLinearInTanRewritingAwayFromBranchCuts_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_03_01_03Rule004CscPowerTimesPowerOfLinearInTanRewritingAwayFromBranchCuts]))

end OSR.Rubi
