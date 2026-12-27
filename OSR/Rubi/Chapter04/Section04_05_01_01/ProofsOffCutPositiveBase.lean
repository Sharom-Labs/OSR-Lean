module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_01_01.StatedOffCutPositiveBase
public import OSR.Toolkit.BasePowers
public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.SubstitutionDomain
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantPairs
import OSR.Toolkit.LocallyConstantSubstitution
import OSR.Toolkit.LocallyConstantTrigonometric

@[expose] public section

/-! # Rubi section 4.5.1.1: a power with a positive factor a, off the branch cuts -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi04_05_01_01Rule013PowerOfLinearInCscSubstitutionAwayFromBranchCuts_holds_of_laws {F' : Expr} {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (U : PowerDefinedOfPositiveScaleLaw I P) (hM : NonzeroDerivativeMapsAreOpen 𝕜)
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_05_01_01Rule013PowerOfLinearInCscSubstitutionAwayFromBranchCuts.conditions rubi04_05_01_01Rule013PowerOfLinearInCscSubstitutionAwayFromBranchCuts.body F' [((.app2 .add (.int 1) (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))), (.pow (.int 2) (.int (-1)))), ((.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))), (.pow (.int 2) (.int (-1))))]) :
    SubstitutionHoldsForAllExponents I P "x" rubi04_05_01_01Rule013PowerOfLinearInCscSubstitutionAwayFromBranchCuts.conditions F' rubi04_05_01_01Rule013PowerOfLinearInCscSubstitutionAwayFromBranchCuts.result rubi04_05_01_01Rule013PowerOfLinearInCscSubstitutionAwayFromBranchCuts.integrals rubi04_05_01_01Rule013PowerOfLinearInCscSubstitutionAwayFromBranchCuts.substs := by
  refine L.substitution_holds_of_logarithmic_derivative hM hB _ _ (by rfl) (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hz
  slope_values [rubi04_05_01_01Rule013PowerOfLinearInCscSubstitutionAwayFromBranchCuts] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  obtain ⟨h2, ha, d0⟩ := hc
  obtain ⟨hs, hX⟩ := hF
  obtain ⟨z1, z2⟩ := hz
  have a0 : a ≠ 0 := (L.root_of_pos _ ha).2
  have s0 := L.fn.csc_ne _ hs
  have hct := L.fn.cot_of _ s0
  have D1 := FunctionHasDerivativeAt.cot L.fn hct rfl
  have D2 := FunctionHasDerivativeAt.csc L.fn hs rfl
  have q := L.fn.sq (c + d * x)
  have ut : I.fn .csc (c + d * x) ^ 2 = 1 + I.fn .cot (c + d * x) ^ 2 := by
    rw [L.fn.csc_eq, L.fn.cot_eq]
    field_simp
    linear_combination -q
  have u0 : I.fn .csc (c + d * x) ≠ 0 := by rw [L.fn.csc_eq]; exact inv_ne_zero s0
  have Z1 := L.pow.ne_zero _ _ z1
  have Z2 := L.pow.ne_zero _ _ z2
  have r1 := L.root_of_half _ _ 1 z1 (by norm_num)
  have r2 := L.root_of_half _ _ 1 z2 (by norm_num)
  have R1 := L.root_ne_zero r1 Z1
  have R2 := L.root_ne_zero r2 Z2
  have hXY : (1 + I.fn .csc (c + d * x)) * (1 + -1 * I.fn .csc (c + d * x)) = -1 * I.fn .cot (c + d * x) ^ 2 := by
    linear_combination -ut
  have t0 : I.fn .cot (c + d * x) ≠ 0 := fun h => mul_ne_zero Z1 Z2 (by rw [hXY, h]; ring)
  have sl := logarithmic_derivative_div_two_sqrt_eq_zero (X' := -(I.fn .csc (c + d * x) * I.fn .cot (c + d * x)) * d)
    (Y' := -1 * (-(I.fn .csc (c + d * x) * I.fn .cot (c + d * x)) * d))
    (t' := -(1 + I.fn .cot (c + d * x) ^ 2) * d) Z1 Z2 t0 hXY (by
      linear_combination (-2 * I.fn .cot (c + d * x) * d * -1) * ut)
  obtain ⟨V, W, hV, hW, v1, w1, hR, hVW⟩ : ∃ V W : 𝕜, 1 + b * I.fn .csc (c + d * x) * a⁻¹ = V ∧
      1 + -1 * b * I.fn .csc (c + d * x) * a⁻¹ = W ∧ P.powDefined V 2⁻¹ ∧ P.powDefined W 2⁻¹ ∧
      I.root (1 + I.fn .csc (c + d * x)) 2 * I.root (1 + -1 * I.fn .csc (c + d * x)) 2 = I.root V 2 * I.root W 2 ∧
      V * W = -1 * I.fn .cot (c + d * x) ^ 2 := by
    rcases mul_eq_zero.1 (show (b - a) * (b + a) = 0 by linear_combination -h2) with h | h
    · obtain rfl := sub_eq_zero.1 h
      exact ⟨_, _, by field_simp, by field_simp, z1, z2, rfl, hXY⟩
    · obtain rfl := eq_neg_of_add_eq_zero_left h
      exact ⟨1 + -1 * I.fn .csc (c + d * x), 1 + I.fn .csc (c + d * x), by field_simp, by field_simp, z2, z1, mul_comm _ _, by rw [mul_comm]; exact hXY⟩
  have V0 := L.pow.ne_zero _ _ v1
  have W0 := L.pow.ne_zero _ _ w1
  have rV := L.root_of_half _ _ 1 v1 (by norm_num)
  have rW := L.root_of_half _ _ 1 w1 (by norm_num)
  have RV := L.root_sq _ rV
  have RW := L.root_sq _ rW
  have RV0 := L.root_ne_zero rV V0
  have RW0 := L.root_ne_zero rW W0
  have F0 := L.alg.ne_zero _ _ hX
  have eX : a + b * I.fn .csc (c + d * x) = a * V := by rw [← hV]; field_simp
  rw [eX] at hX F0 ⊢
  obtain ⟨v2, e1⟩ := U.mul_pow_of_int_or_pos L.alg (.inr ha) hX
  have an := (L.alg.mul_base _ _ _ (.inr ha) hX v2).1
  obtain ⟨v3, e2⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 1 (-1) (n + -1 * 2⁻¹) v2 v1 (by push_cast; ring)
  simp only [mul_assoc d, hR]
  rw [hV, hW, e1]
  refine ⟨⟨hs, D2⟩, ⟨⟨a0, v3⟩, ⟨a0, rW⟩, mul_ne_zero u0 RW0⟩, ⟨⟨⟨a0, an⟩, hct, t0, D1⟩, ⟨d0, ⟨hs, Z1, D2⟩, r1⟩, ⟨hs, Z2, D2⟩, r2⟩,
    sl, ?_, .inl (by rw [← e1]; exact F0)⟩
  rw [e2, L.pow_half _ V0]
  simp only [zpow_one, zpow_neg]
  generalize P.pow V n = A at *
  generalize P.pow a n = B at *
  generalize I.root V 2 = G at *
  generalize I.root W 2 = H at *
  generalize I.fn .cot (c + d * x) = t at *
  generalize I.fn .csc (c + d * x) = u at *
  have key : G ^ 2 * H ^ 2 = -1 * t ^ 2 := by rw [RV, RW, hVW]
  rw [← RV]
  linear_combination (norm := (field_simp; ring)) (-(B * A) / (G ^ 2 * H ^ 2)) * key

theorem rubi04_05_01_01Rule013PowerOfLinearInCscSubstitutionAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_05_01_01Rule013PowerOfLinearInCscSubstitutionAwayFromBranchCuts.conditions rubi04_05_01_01Rule013PowerOfLinearInCscSubstitutionAwayFromBranchCuts.body rubi04_05_01_01Rule013PowerOfLinearInCscSubstitutionAwayFromBranchCuts.offCutComplex := by
  have L := InterpretationLaws.complexWithHeads E
  refine branchCutsAreThin_of_varying_bases fun env hc t _ hF e he => ?_
  slope_values [rubi04_05_01_01Rule013PowerOfLinearInCscSubstitutionAwayFromBranchCuts] at hc hF
  have hd := hF.mono fun v hv => (show (FieldInterpretation.complex.withHeadInterpretation E).fnDefined .csc (env "c" + env "d" * v) by tauto)
  have hv := hasNonzeroDerivativeNear_cosecant (E := E) (a := env "c") (show env "d" ≠ 0 by tauto) hd
  simp only [rubi04_05_01_01Rule013PowerOfLinearInCscSubstitutionAwayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hd.mono fun v hv => by slope_values [rubi04_05_01_01Rule013PowerOfLinearInCscSubstitutionAwayFromBranchCuts]; tauto, (hv.const_add 1).congr fun v => by slope_values [rubi04_05_01_01Rule013PowerOfLinearInCscSubstitutionAwayFromBranchCuts]⟩
  · exact ⟨hd.mono fun v hv => by slope_values [rubi04_05_01_01Rule013PowerOfLinearInCscSubstitutionAwayFromBranchCuts]; tauto, ((hv.const_mul (show (-1 : ℂ) ≠ 0 by norm_num)).const_add 1).congr fun v => by slope_values [rubi04_05_01_01Rule013PowerOfLinearInCscSubstitutionAwayFromBranchCuts]⟩

theorem rubi04_05_01_01Rule013PowerOfLinearInCscSubstitutionAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_01_01Rule013PowerOfLinearInCscSubstitutionAwayFromBranchCuts.heads rubi04_05_01_01Rule013PowerOfLinearInCscSubstitutionAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_substitution_off_cuts_without_excluded ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_05_01_01Rule013PowerOfLinearInCscSubstitutionAwayFromBranchCuts.heads]) rubi04_05_01_01Rule013PowerOfLinearInCscSubstitutionAwayFromBranchCuts_branch_cuts_thin_complex
    fun E => rubi04_05_01_01Rule013PowerOfLinearInCscSubstitutionAwayFromBranchCuts_holds_of_laws (InterpretationLaws.complexWithHeads E) PowerDefinedOfPositiveScaleLaw.complex nonzeroDerivativeMapsAreOpen_complex (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_05_01_01Rule013PowerOfLinearInCscSubstitutionAwayFromBranchCuts]))


/-- RUBI 4.5.1.1 #12, with a locally constant factor in place of a^n -/
def rubi04_05_01_01Rule013PowerOfLinearInCscSubstitutionLocallyConstant : CalculusRule where
  id := "integration.rubi04_05_01_01Rule013PowerOfLinearInCscSubstitutionLocallyConstant"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.1.1 (a+b sec)^n:12"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "n"))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "n")) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.var "a") (.int (-1))))) (.var "n")) (.int (-1)))) (.app1 .cot (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.app2 .root (.app2 .add (.int 1) (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.int 2))) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int 2))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b") (.var "x")) (.pow (.var "a") (.int (-1))))) (.app2 .add (.var "n") (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1)))))) (.pow (.app2 .mul (.var "x") (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "x")) (.pow (.var "a") (.int (-1))))) (.int 2))) (.int (-1)))))]
  substs := [("I1", (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))]
  independent := ["a", "b", "c", "d", "n"]
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "d") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))),
    (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))]
  priority := 204999
  description := "RUBI 4.5.1.1 #12, with a locally constant factor in place of a^n"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.5 Secant/4.5.1.1 (a+b sec)^n:12" "4 Trig functions/4.5 Secant/4.5.1.1 (a+b sec)^n.m#12"

/-- The heads `rubi04_05_01_01Rule013PowerOfLinearInCscSubstitutionLocallyConstant` uses, with their registered meanings. -/
noncomputable def rubi04_05_01_01Rule013PowerOfLinearInCscSubstitutionLocallyConstant.heads : List HeadSemantics := []

theorem rubi04_05_01_01Rule013PowerOfLinearInCscSubstitutionLocallyConstant_holds_of_laws {F' : Expr} {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (hM : NonzeroDerivativeMapsAreOpen 𝕜)
    (halfDefined : ∀ {V n : 𝕜}, P.powDefined V 2⁻¹ → P.powDefined V n)
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_05_01_01Rule013PowerOfLinearInCscSubstitutionLocallyConstant.conditions rubi04_05_01_01Rule013PowerOfLinearInCscSubstitutionLocallyConstant.body F' [((.app2 .add (.int 1) (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))), (.pow (.int 2) (.int (-1)))), ((.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))), (.pow (.int 2) (.int (-1))))]) :
    SubstitutionHoldsForAllExponents I P "x" rubi04_05_01_01Rule013PowerOfLinearInCscSubstitutionLocallyConstant.conditions F' rubi04_05_01_01Rule013PowerOfLinearInCscSubstitutionLocallyConstant.result rubi04_05_01_01Rule013PowerOfLinearInCscSubstitutionLocallyConstant.integrals rubi04_05_01_01Rule013PowerOfLinearInCscSubstitutionLocallyConstant.substs := by
  refine L.substitution_holds_of_logarithmic_derivative hM hB _ _ (by rfl) (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hz
  slope_values [rubi04_05_01_01Rule013PowerOfLinearInCscSubstitutionLocallyConstant] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  obtain ⟨h2, a0, d0⟩ := hc
  obtain ⟨hs, hX⟩ := hF
  obtain ⟨z1, z2⟩ := hz
  have s0 := L.fn.csc_ne _ hs
  have hct := L.fn.cot_of _ s0
  have D1 := FunctionHasDerivativeAt.cot L.fn hct rfl
  have D2 := FunctionHasDerivativeAt.csc L.fn hs rfl
  have q := L.fn.sq (c + d * x)
  have ut : I.fn .csc (c + d * x) ^ 2 = 1 + I.fn .cot (c + d * x) ^ 2 := by
    rw [L.fn.csc_eq, L.fn.cot_eq]
    field_simp
    linear_combination -q
  have u0 : I.fn .csc (c + d * x) ≠ 0 := by rw [L.fn.csc_eq]; exact inv_ne_zero s0
  have Z1 := L.pow.ne_zero _ _ z1
  have Z2 := L.pow.ne_zero _ _ z2
  have r1 := L.root_of_half _ _ 1 z1 (by norm_num)
  have r2 := L.root_of_half _ _ 1 z2 (by norm_num)
  have R1 := L.root_ne_zero r1 Z1
  have R2 := L.root_ne_zero r2 Z2
  have hXY : (1 + I.fn .csc (c + d * x)) * (1 + -1 * I.fn .csc (c + d * x)) = -1 * I.fn .cot (c + d * x) ^ 2 := by
    linear_combination -ut
  have t0 : I.fn .cot (c + d * x) ≠ 0 := fun h => mul_ne_zero Z1 Z2 (by rw [hXY, h]; ring)
  have sl := logarithmic_derivative_div_two_sqrt_eq_zero (X' := -(I.fn .csc (c + d * x) * I.fn .cot (c + d * x)) * d)
    (Y' := -1 * (-(I.fn .csc (c + d * x) * I.fn .cot (c + d * x)) * d))
    (t' := -(1 + I.fn .cot (c + d * x) ^ 2) * d) Z1 Z2 t0 hXY (by
      linear_combination (-2 * I.fn .cot (c + d * x) * d * -1) * ut)
  obtain ⟨V, W, hV, hW, v1, w1, hR, hVW⟩ : ∃ V W : 𝕜, 1 + b * I.fn .csc (c + d * x) * a⁻¹ = V ∧
      1 + -1 * b * I.fn .csc (c + d * x) * a⁻¹ = W ∧ P.powDefined V 2⁻¹ ∧ P.powDefined W 2⁻¹ ∧
      I.root (1 + I.fn .csc (c + d * x)) 2 * I.root (1 + -1 * I.fn .csc (c + d * x)) 2 = I.root V 2 * I.root W 2 ∧
      V * W = -1 * I.fn .cot (c + d * x) ^ 2 := by
    rcases mul_eq_zero.1 (show (b - a) * (b + a) = 0 by linear_combination -h2) with h | h
    · obtain rfl := sub_eq_zero.1 h
      exact ⟨_, _, by field_simp, by field_simp, z1, z2, rfl, hXY⟩
    · obtain rfl := eq_neg_of_add_eq_zero_left h
      exact ⟨1 + -1 * I.fn .csc (c + d * x), 1 + I.fn .csc (c + d * x), by field_simp, by field_simp, z2, z1, mul_comm _ _, by rw [mul_comm]; exact hXY⟩
  have V0 := L.pow.ne_zero _ _ v1
  have W0 := L.pow.ne_zero _ _ w1
  have rV := L.root_of_half _ _ 1 v1 (by norm_num)
  have rW := L.root_of_half _ _ 1 w1 (by norm_num)
  have RV := L.root_sq _ rV
  have RW := L.root_sq _ rW
  have RV0 := L.root_ne_zero rV V0
  have RW0 := L.root_ne_zero rW W0
  have F0 := L.alg.ne_zero _ _ hX
  have eX : a + b * I.fn .csc (c + d * x) = a * V := by rw [← hV]; field_simp
  have v2 : P.powDefined V n := halfDefined v1
  obtain ⟨v3, e2⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 1 (-1) (n + -1 * 2⁻¹) v2 v1 (by push_cast; ring)
  have A0 := L.alg.ne_zero _ _ v2
  have P0 := L.pow.ne_zero _ _ hX
  have hV' : 1 + b * I.fn .csc (c + d * x) * a⁻¹ ≠ 0 := by rw [hV]; exact V0
  have sm : n * (b * (-(I.fn .csc (c + d * x) * I.fn .cot (c + d * x)) * d) * (a + b * I.fn .csc (c + d * x))⁻¹) +
      -1 * (n * (b * (-(I.fn .csc (c + d * x) * I.fn .cot (c + d * x)) * d) * a⁻¹ * (1 + b * I.fn .csc (c + d * x) * a⁻¹)⁻¹)) = 0 := by
    rw [eX, ← hV]
    field_simp
    ring
  simp only [mul_assoc d, hR]
  rw [hV, hW]
  refine ⟨⟨hs, D2⟩, ⟨⟨a0, v3⟩, ⟨a0, rW⟩, mul_ne_zero u0 RW0⟩,
    ⟨⟨⟨⟨⟨hs, P0, D2⟩, hX⟩, ⟨⟨⟨hs, a0⟩, V0, D2⟩, v2⟩⟩, hct, t0, D1⟩,
      ⟨d0, ⟨hs, Z1, D2⟩, r1⟩, ⟨hs, Z2, D2⟩, r2⟩, ?_, ?_, .inl F0⟩
  · rw [← hV, sm, zero_add]
    exact sl
  · rw [e2, L.pow_half _ V0]
    simp only [zpow_one, zpow_neg]
    generalize P.pow V n = A at *
    generalize P.pow (a + b * I.fn .csc (c + d * x)) n = B at *
    generalize I.root V 2 = G at *
    generalize I.root W 2 = H at *
    generalize I.fn .cot (c + d * x) = t at *
    generalize I.fn .csc (c + d * x) = u at *
    have key : G ^ 2 * H ^ 2 = -1 * t ^ 2 := by rw [RV, RW, hVW]
    rw [← RV]
    linear_combination (norm := (field_simp [A0, u0, d0, RV0, RW0]; ring))
      (-B / (G ^ 2 * H ^ 2)) * key

theorem rubi04_05_01_01Rule013PowerOfLinearInCscSubstitutionLocallyConstant_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_05_01_01Rule013PowerOfLinearInCscSubstitutionLocallyConstant.conditions rubi04_05_01_01Rule013PowerOfLinearInCscSubstitutionLocallyConstant.body rubi04_05_01_01Rule013PowerOfLinearInCscSubstitutionLocallyConstant.offCutComplex := by
  have L := InterpretationLaws.complexWithHeads E
  refine branchCutsAreThin_of_varying_bases fun env hc t _ hF e he => ?_
  slope_values [rubi04_05_01_01Rule013PowerOfLinearInCscSubstitutionLocallyConstant] at hc hF
  have hd := hF.mono fun v hv => (show (FieldInterpretation.complex.withHeadInterpretation E).fnDefined .csc (env "c" + env "d" * v) by tauto)
  have hv := hasNonzeroDerivativeNear_cosecant (E := E) (a := env "c") (show env "d" ≠ 0 by tauto) hd
  simp only [rubi04_05_01_01Rule013PowerOfLinearInCscSubstitutionLocallyConstant, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hd.mono fun v hv => by slope_values [rubi04_05_01_01Rule013PowerOfLinearInCscSubstitutionLocallyConstant]; tauto, (hv.const_add 1).congr fun v => by slope_values [rubi04_05_01_01Rule013PowerOfLinearInCscSubstitutionLocallyConstant]⟩
  · exact ⟨hd.mono fun v hv => by slope_values [rubi04_05_01_01Rule013PowerOfLinearInCscSubstitutionLocallyConstant]; tauto, ((hv.const_mul (show (-1 : ℂ) ≠ 0 by norm_num)).const_add 1).congr fun v => by slope_values [rubi04_05_01_01Rule013PowerOfLinearInCscSubstitutionLocallyConstant]⟩

/-- Instance: `a = b = I`, `c = 0`, `d = 1`, `n = 1/2`, near `x = arcsin(1/(-2+I))`. -/
theorem rubi04_05_01_01Rule013PowerOfLinearInCscSubstitutionLocallyConstant_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_01_01Rule013PowerOfLinearInCscSubstitutionLocallyConstant.heads rubi04_05_01_01Rule013PowerOfLinearInCscSubstitutionLocallyConstant .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_substitution_off_cuts_without_excluded ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_05_01_01Rule013PowerOfLinearInCscSubstitutionLocallyConstant.heads]) rubi04_05_01_01Rule013PowerOfLinearInCscSubstitutionLocallyConstant_branch_cuts_thin_complex
    fun E => rubi04_05_01_01Rule013PowerOfLinearInCscSubstitutionLocallyConstant_holds_of_laws (InterpretationLaws.complexWithHeads E) nonzeroDerivativeMapsAreOpen_complex (by
      intro V n h
      change V ∈ Complex.slitPlane ∨ V ≠ 0 ∧ ∃ j : ℤ, (2 : ℂ)⁻¹ = j at h
      rcases h with h | ⟨_, j, hj⟩
      · exact .inl h
      · have h' : (1 : ℂ) = ((2 * j : ℤ) : ℂ) := by push_cast; linear_combination 2 * hj
        exact absurd h' (by exact_mod_cast (by omega : (1 : ℤ) ≠ 2 * j)))
      (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_05_01_01Rule013PowerOfLinearInCscSubstitutionLocallyConstant]))

end OSR.Rubi
