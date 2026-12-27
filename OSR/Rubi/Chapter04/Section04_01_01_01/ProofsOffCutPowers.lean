module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_01_01.StatedOffCutPowers
public import OSR.Toolkit.LocallyConstantBases
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantTrigonometric

@[expose] public section

/-! # Rubi section 4.1.1.1: powers and roots of a new base, off the branch cuts -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi04_01_01_01Rule022PowerOfLinearInSinRewritingAwayFromBranchCuts_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    {F' : Expr} (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_01_01_01Rule022PowerOfLinearInSinRewritingAwayFromBranchCuts.conditions rubi04_01_01_01Rule022PowerOfLinearInSinRewritingAwayFromBranchCuts.body F'
      [((.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))), (.var "n"))]) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_01_01Rule022PowerOfLinearInSinRewritingAwayFromBranchCuts.conditions F' rubi04_01_01_01Rule022PowerOfLinearInSinRewritingAwayFromBranchCuts.result
      rubi04_01_01_01Rule022PowerOfLinearInSinRewritingAwayFromBranchCuts.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true] at hz
  slope_values [rubi04_01_01_01Rule022PowerOfLinearInSinRewritingAwayFromBranchCuts] at hc hF hz ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  generalize I.ext.fn "k" [n] = K at *
  casesm* _ ∧ _
  obtain ⟨j, rfl⟩ : ∃ j : ℤ, K = ↑j := by assumption
  have h1 : P.powDefined (a + b * I.sin (c + d * x)) (n) := by assumption
  have z1 : P.powDefined (1 + b * a⁻¹ * I.sin (c + d * x)) (n) := by assumption
  have n1 := L.pow.ne_zero _ _ h1
  have n2 := L.pow.ne_zero _ _ z1
  have q0 := L.fn.sq (c + d * x)
  obtain ⟨d0, e0⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 0 (-j) (n + -1 * ↑j) z1 z1 (by push_cast; ring)
  obtain ⟨d1, e1⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 0 (-j) (n + -1 * ↑j) h1 h1 (by push_cast; ring)
  have u1 := L.alg.ne_zero _ _ h1
  have u2 := L.alg.ne_zero _ _ z1
  have i0 : P.powDefined (a) (↑j) := by
    have := L.pow.int_defined (a) (j) (by first | assumption | grind)
    push_cast at this
    exact this
  have k0 : P.pow (a) (↑j) = (a) ^ ((j : ℤ)) := by
    rw [← L.pow.pow_int]
  have f0 := L.alg.ne_zero _ _ d0
  have f1 := L.alg.ne_zero _ _ d1
  refine ⟨by grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of], by grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of], ?_, ?_⟩
  · try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
    field_simp
    first
      | ring1
      | grind
  · rw [e0, e1]
    try simp only [k0, L.pow.pow_int]
    generalize P.pow (a + b * I.sin (c + d * x)) (n) = Y0 at *
    generalize P.pow (1 + b * a⁻¹ * I.sin (c + d * x)) (n) = Y1 at *
    try simp only [zpow_neg, zpow_one, zpow_zero, mul_one, mul_zpow, inv_zpow]
    field_simp
    try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, inv_zpow, inv_mul_cancel₀, mul_inv_cancel₀, mul_one]
    try field_simp
    try ring1
    try (rw [← mul_zpow]; congr 1; field_simp)
    try grind [L.fn.sec_eq, L.fn.csc_eq]

theorem rubi04_01_01_01Rule022PowerOfLinearInSinRewritingAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_01_01_01Rule022PowerOfLinearInSinRewritingAwayFromBranchCuts.conditions rubi04_01_01_01Rule022PowerOfLinearInSinRewritingAwayFromBranchCuts.body rubi04_01_01_01Rule022PowerOfLinearInSinRewritingAwayFromBranchCuts.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := InterpretationLaws.complexWithHeads E
  slope_values [rubi04_01_01_01Rule022PowerOfLinearInSinRewritingAwayFromBranchCuts] at hc' hF
  simp only [rubi04_01_01_01Rule022PowerOfLinearInSinRewritingAwayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi04_01_01_01Rule022PowerOfLinearInSinRewritingAwayFromBranchCuts] at ⊢
      try first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
    (((hasNonzeroDerivativeNear_sine (E := E) (t := t) (a := (env "c")) (b := (env "d")) (by simp_all)).const_mul (c := (env "b") * (env "a")⁻¹) (by grind)).const_add (1)).congr fun v => by
      slope_values [rubi04_01_01_01Rule022PowerOfLinearInSinRewritingAwayFromBranchCuts]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi04_01_01_01Rule022PowerOfLinearInSinRewritingAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_01_01Rule022PowerOfLinearInSinRewritingAwayFromBranchCuts.heads rubi04_01_01_01Rule022PowerOfLinearInSinRewritingAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_01_01_01Rule022PowerOfLinearInSinRewritingAwayFromBranchCuts.heads]) rubi04_01_01_01Rule022PowerOfLinearInSinRewritingAwayFromBranchCuts_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi04_01_01_01Rule022PowerOfLinearInSinRewritingAwayFromBranchCuts_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_01_01_01Rule022PowerOfLinearInSinRewritingAwayFromBranchCuts]))

end OSR.Rubi
