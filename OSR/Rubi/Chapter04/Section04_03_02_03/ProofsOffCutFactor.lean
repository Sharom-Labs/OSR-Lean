module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_03_02_03.StatedOffCutFactor
public import OSR.Toolkit.LocallyConstantBases
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantTrigonometric

@[expose] public section

/-! # Rubi section 4.3.2.3: a factor taken out of the integral, over ℂ off its branch cuts -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi04_03_02_03Rule004TanPowerTimesTwoPowersOfLinearInTanRewritingAwayFromBranchCuts_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    {F' : Expr} (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_03_02_03Rule004TanPowerTimesTwoPowersOfLinearInTanRewritingAwayFromBranchCuts.conditions rubi04_03_02_03Rule004TanPowerTimesTwoPowersOfLinearInTanRewritingAwayFromBranchCuts.body F'
      [((.app2 .mul (.var "g") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))), (.app2 .mul (.var "p") (.var "q")))]) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_02_03Rule004TanPowerTimesTwoPowersOfLinearInTanRewritingAwayFromBranchCuts.conditions F' rubi04_03_02_03Rule004TanPowerTimesTwoPowersOfLinearInTanRewritingAwayFromBranchCuts.result
      rubi04_03_02_03Rule004TanPowerTimesTwoPowersOfLinearInTanRewritingAwayFromBranchCuts.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true] at hz
  slope_values [rubi04_03_02_03Rule004TanPowerTimesTwoPowersOfLinearInTanRewritingAwayFromBranchCuts] at hc hF hz ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "m" = m, env "n" = n, env "p" = p, env "q" = q at *
  casesm* _ ∧ _
  have h1 : P.powDefined (g * P.pow (I.tan (e + f * x)) q) (p) := by assumption
  have h2 : P.powDefined (I.tan (e + f * x)) (q) := by assumption
  have h3 : P.powDefined (a + b * I.tan (e + f * x)) (m) := by assumption
  have h4 : P.powDefined (c + d * I.tan (e + f * x)) (n) := by assumption
  have z1 : P.powDefined (g * I.tan (e + f * x)) (p * q) := by assumption
  have n1 := L.pow.ne_zero _ _ h1
  have n2 := L.pow.ne_zero _ _ h2
  have n3 := L.pow.ne_zero _ _ h3
  have n4 := L.pow.ne_zero _ _ h4
  have n5 := L.pow.ne_zero _ _ z1
  have s0 : I.sin (e + f * x) ≠ 0 := fun h => n2 (by simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h])
  have c0 : I.cos (e + f * x) ≠ 0 := L.fn.tan_ne _ (by assumption : I.tanDefined (e + f * x))
  have Dtan0 := FunctionHasDerivativeAt.tan L.fn (L.fn.tan_of _ c0) rfl
  have gtan0 : I.tan (e + f * x) ≠ 0 := by rw [L.fn.tan_eq]; exact mul_ne_zero s0 (inv_ne_zero c0)
  have q0 := L.fn.sq (e + f * x)
  have u1 := L.alg.ne_zero _ _ h1
  have u2 := L.alg.ne_zero _ _ h2
  have u3 := L.alg.ne_zero _ _ h3
  have u4 := L.alg.ne_zero _ _ h4
  have u5 := L.alg.ne_zero _ _ z1
  refine ⟨by grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of], by grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of], ?_, ?_⟩
  · try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
    field_simp
    first
      | ring1
      | grind
  · generalize P.pow (g * P.pow (I.tan (e + f * x)) q) (p) = Y0 at *
    generalize P.pow (I.tan (e + f * x)) (q) = Y1 at *
    generalize P.pow (a + b * I.tan (e + f * x)) (m) = Y2 at *
    generalize P.pow (c + d * I.tan (e + f * x)) (n) = Y3 at *
    generalize P.pow (g * I.tan (e + f * x)) (p * q) = Y4 at *
    try simp only [zpow_neg, zpow_one, zpow_zero, mul_one, mul_zpow, inv_zpow]
    field_simp
    try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, inv_zpow, inv_mul_cancel₀, mul_inv_cancel₀, mul_one]
    try field_simp
    try ring1
    try grind [L.fn.sec_eq, L.fn.csc_eq]

theorem rubi04_03_02_03Rule004TanPowerTimesTwoPowersOfLinearInTanRewritingAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_03_02_03Rule004TanPowerTimesTwoPowersOfLinearInTanRewritingAwayFromBranchCuts.conditions rubi04_03_02_03Rule004TanPowerTimesTwoPowersOfLinearInTanRewritingAwayFromBranchCuts.body rubi04_03_02_03Rule004TanPowerTimesTwoPowersOfLinearInTanRewritingAwayFromBranchCuts.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := InterpretationLaws.complexWithHeads E
  slope_values [rubi04_03_02_03Rule004TanPowerTimesTwoPowersOfLinearInTanRewritingAwayFromBranchCuts] at hc' hF
  simp only [rubi04_03_02_03Rule004TanPowerTimesTwoPowersOfLinearInTanRewritingAwayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi04_03_02_03Rule004TanPowerTimesTwoPowersOfLinearInTanRewritingAwayFromBranchCuts] at ⊢
      try first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
    ((hasNonzeroDerivativeNear_tangent (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all) (hF.mono fun v hv => by
      first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq])).const_mul (c := (env "g")) (by grind)).congr fun v => by
      slope_values [rubi04_03_02_03Rule004TanPowerTimesTwoPowersOfLinearInTanRewritingAwayFromBranchCuts]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi04_03_02_03Rule004TanPowerTimesTwoPowersOfLinearInTanRewritingAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_03_02_03Rule004TanPowerTimesTwoPowersOfLinearInTanRewritingAwayFromBranchCuts.heads rubi04_03_02_03Rule004TanPowerTimesTwoPowersOfLinearInTanRewritingAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_03_02_03Rule004TanPowerTimesTwoPowersOfLinearInTanRewritingAwayFromBranchCuts.heads]) rubi04_03_02_03Rule004TanPowerTimesTwoPowersOfLinearInTanRewritingAwayFromBranchCuts_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi04_03_02_03Rule004TanPowerTimesTwoPowersOfLinearInTanRewritingAwayFromBranchCuts_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_03_02_03Rule004TanPowerTimesTwoPowersOfLinearInTanRewritingAwayFromBranchCuts]))

theorem rubi04_03_02_03Rule008TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewritingAwayFromBranchCuts_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    {F' : Expr} (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_03_02_03Rule008TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewritingAwayFromBranchCuts.conditions rubi04_03_02_03Rule008TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewritingAwayFromBranchCuts.body F'
      [((.app2 .mul (.var "g") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))), (.var "n")), ((.app2 .add (.var "d") (.app2 .mul (.var "c") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))), (.var "n"))]) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_02_03Rule008TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewritingAwayFromBranchCuts.conditions F' rubi04_03_02_03Rule008TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewritingAwayFromBranchCuts.result
      rubi04_03_02_03Rule008TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewritingAwayFromBranchCuts.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true] at hz
  slope_values [rubi04_03_02_03Rule008TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewritingAwayFromBranchCuts] at hc hF hz ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  casesm* _ ∧ _
  have h1 : P.powDefined (g * I.tan (e + f * x)) (p) := by assumption
  have h2 : P.powDefined (a + b * I.tan (e + f * x)) (m) := by assumption
  have h3 : P.powDefined (c + d * I.fn .cot (e + f * x)) (n) := by assumption
  have z1 : P.powDefined (g * I.tan (e + f * x)) (n) := by assumption
  have z2 : P.powDefined (d + c * I.tan (e + f * x)) (n) := by assumption
  have n1 := L.pow.ne_zero _ _ h1
  have n2 := L.pow.ne_zero _ _ h2
  have n3 := L.pow.ne_zero _ _ h3
  have n4 := L.pow.ne_zero _ _ z2
  have s0 : I.sin (e + f * x) ≠ 0 := L.fn.cot_ne _ (by assumption : I.fnDefined .cot (e + f * x))
  have c0 : I.cos (e + f * x) ≠ 0 := L.fn.tan_ne _ (by assumption : I.tanDefined (e + f * x))
  have Dtan0 := FunctionHasDerivativeAt.tan L.fn (L.fn.tan_of _ c0) rfl
  have gtan0 : I.tan (e + f * x) ≠ 0 := by rw [L.fn.tan_eq]; exact mul_ne_zero s0 (inv_ne_zero c0)
  have Dcot0 := FunctionHasDerivativeAt.cot L.fn (L.fn.cot_of _ s0) rfl
  have gcot0 : I.fn .cot (e + f * x) ≠ 0 := by rw [L.fn.cot_eq]; exact mul_ne_zero c0 (inv_ne_zero s0)
  have tc0 : I.fn .cot (e + f * x) = (I.tan (e + f * x))⁻¹ := by rw [L.fn.tan_eq, L.fn.cot_eq]; field_simp
  have q0 := L.fn.sq (e + f * x)
  obtain ⟨d0, e0⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 (-1) 0 (p + -1 * n) h1 z1 (by push_cast; ring)
  have u1 := L.alg.ne_zero _ _ h1
  have u2 := L.alg.ne_zero _ _ z1
  have u3 := L.alg.ne_zero _ _ h2
  have u4 := L.alg.ne_zero _ _ h3
  have u5 := L.alg.ne_zero _ _ z2
  have f0 := L.alg.ne_zero _ _ d0
  refine ⟨by grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of], by grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of], ?_, ?_⟩
  · simp only [L.fn.cot_eq, L.fn.tan_eq] at n3 n4 ⊢
    rw [show c + d * (I.cos (e + f * x) * (I.sin (e + f * x))⁻¹) = (d + c * (I.sin (e + f * x) * (I.cos (e + f * x))⁻¹)) * (I.cos (e + f * x) * (I.sin (e + f * x))⁻¹) by field_simp; ring]
    field_simp
    first
      | ring1
      | grind
  · rw [e0]
    generalize P.pow (g * I.tan (e + f * x)) (p) = Y0 at *
    generalize P.pow (g * I.tan (e + f * x)) (n) = Y1 at *
    generalize P.pow (a + b * I.tan (e + f * x)) (m) = Y2 at *
    generalize P.pow (c + d * I.fn .cot (e + f * x)) (n) = Y3 at *
    generalize P.pow (d + c * I.tan (e + f * x)) (n) = Y4 at *
    try simp only [zpow_neg, zpow_one, zpow_zero, mul_one, mul_zpow, inv_zpow]
    try simp only [tc0, inv_zpow]
    field_simp
    try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, inv_zpow, inv_mul_cancel₀, mul_inv_cancel₀, mul_one]
    try field_simp
    try ring1
    try grind [L.fn.sec_eq, L.fn.csc_eq]

theorem rubi04_03_02_03Rule008TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewritingAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_03_02_03Rule008TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewritingAwayFromBranchCuts.conditions rubi04_03_02_03Rule008TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewritingAwayFromBranchCuts.body rubi04_03_02_03Rule008TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewritingAwayFromBranchCuts.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := InterpretationLaws.complexWithHeads E
  slope_values [rubi04_03_02_03Rule008TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewritingAwayFromBranchCuts] at hc' hF
  simp only [rubi04_03_02_03Rule008TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewritingAwayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
        slope_values [rubi04_03_02_03Rule008TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewritingAwayFromBranchCuts] at ⊢
        try first
          | grind
          | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
      ((hasNonzeroDerivativeNear_tangent (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all) (hF.mono fun v hv => by
      first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq])).const_mul (c := (env "g")) (by grind)).congr fun v => by
        slope_values [rubi04_03_02_03Rule008TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewritingAwayFromBranchCuts]
        try ring⟩
  · exact ⟨hF.mono fun v hv => by
        slope_values [rubi04_03_02_03Rule008TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewritingAwayFromBranchCuts] at ⊢
        try first
          | grind
          | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
      (((hasNonzeroDerivativeNear_tangent (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all) (hF.mono fun v hv => by
      first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq])).const_mul (c := (env "c")) (by grind)).const_add ((env "d"))).congr fun v => by
        slope_values [rubi04_03_02_03Rule008TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewritingAwayFromBranchCuts]
        try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rubi04_03_02_03Rule008TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewritingAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_03_02_03Rule008TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewritingAwayFromBranchCuts.heads rubi04_03_02_03Rule008TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewritingAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_03_02_03Rule008TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewritingAwayFromBranchCuts.heads]) rubi04_03_02_03Rule008TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewritingAwayFromBranchCuts_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi04_03_02_03Rule008TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewritingAwayFromBranchCuts_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_03_02_03Rule008TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewritingAwayFromBranchCuts]))

end OSR.Rubi
