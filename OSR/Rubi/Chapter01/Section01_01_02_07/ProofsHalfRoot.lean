module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_07.StatedHalfRoot
public import OSR.Rubi.Chapter01.Section01_01_02_07.StatedRules038To067WithPowersOfLinear
import OSR.Toolkit.HalfRoot
import OSR.Toolkit.LocalSubstitution
import OSR.Toolkit.ReciprocalOfLinear
import OSR.Toolkit.RootQuotient
import OSR.Toolkit.SquareRootRatio
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-!
# Rubi section 1.1.2.7: the substitution of a square root of a linear function
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi01_01_02_07Rule059SqrtLinearOverSqrtQuadraticBinomialSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_07Rule059SqrtLinearOverSqrtQuadraticBinomialSubstitution.heads rubi01_01_02_07Rule059SqrtLinearOverSqrtQuadraticBinomialSubstitution .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_07Rule059SqrtLinearOverSqrtQuadraticBinomialSubstitution.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).substitution_holds_with_locally_constant_factor (fun _ => True) (by decide) (fun ρ h => ⟨((InterpretationLaws.realWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩)
    (fun ρ => ((InterpretationLaws.realWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).1) fun env hc t hF => ?_
  have L := InterpretationLaws.realWithHeads E
  simp only [rubi01_01_02_07Rule059SqrtLinearOverSqrtQuadraticBinomialSubstitution] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at hc hF ⊢
  have O := InterpretationLawsNearPoint.realWithHeads E
  obtain ⟨b1, a1, ⟨-, sd⟩, D1⟩ := hc
  replace a1 : 0 < a := a1
  have a0 := ne_of_gt a1
  have b0 : b ≠ 0 := fun z => absurd (show b * a⁻¹ < 0 from b1.2) (by rw [z]; simp)
  have s2 := L.root_sq _ sd
  have s0 : (FieldInterpretation.real.withHeadInterpretation E).root (-1 * b * a⁻¹) 2 ≠ 0 := (L.root_sq_eq_and_root_ne_zero ⟨sd, mul_ne_zero (mul_ne_zero (by norm_num) b0) (inv_ne_zero a0)⟩).2.2.2
  have s1 : 0 < (FieldInterpretation.real.withHeadInterpretation E).root (-1 * b * a⁻¹) 2 := lt_of_le_of_ne (Real.sqrt_nonneg _) s0.symm
  generalize (FieldInterpretation.real.withHeadInterpretation E).root (-1 * b * a⁻¹) 2 = s at *
  have s3 : a * s ^ 2 = -b := by rw [s2]; field_simp
  replace D1 : 0 < d + c * s := D1
  have D0 := ne_of_gt D1
  have ad := (O.root_of_pos _ a1).1
  have ra := (L.root_sq_eq_and_root_ne_zero ⟨ad, a0⟩).2.2.2
  have Pd := (O.eventually_linear_radicand_ne_zero (hF.mono fun v h => h.1) (by by_contra z; push Not at z; exact D0 (by rw [z.1, z.2]; ring))).mono fun v h => h.2
  have Xd : ∀ᶠ v in 𝓝 t, (FieldInterpretation.real.withHeadInterpretation E).rootDefined ((a + b * v ^ 2)) 2 ∧ (a + b * v ^ 2) ≠ 0 := hF.mono fun v h => L.radicand_ne_zero_of_root_ne_zero h.2
  have eR : ∀ v, (s * (c + d * v) * (d + c * s)⁻¹) = (s * (d + c * s)⁻¹) * (c + d * v) := fun v => by ring
  have Rd : ∀ᶠ v in 𝓝 t, (FieldInterpretation.real.withHeadInterpretation E).rootDefined ((s * (d + c * s)⁻¹) * (c + d * v)) 2 := Pd.mono fun v h => ⟨by simp [intValue?_eq_some_iff], (mul_pos (mul_pos s1 (inv_pos.2 D1)) (pos_of_rootDefined_real_of_ne_zero h.1 h.2)).le⟩
  have cP : ContinuousAt (fun v => (c + d * v)) t := by fun_prop
  have cX : ContinuousAt (fun v => (a + b * v ^ 2)) t := by fun_prop
  obtain ⟨ρ, ρ0, -, hρ⟩ := L.exists_eventually_root_const_mul_eq (mul_ne_zero s0 (inv_ne_zero D0)) cP Pd Rd

  have hU : ∀ᶠ v in 𝓝 t, ((FieldInterpretation.real.withHeadInterpretation E).rootDefined (((1 + -1 * s * v) * 2⁻¹)) 2 ∧ ((1 + -1 * s * v) * 2⁻¹) ≠ 0) ∧ ((FieldInterpretation.real.withHeadInterpretation E).rootDefined (1 + -1 * ((1 + -1 * s * v) * 2⁻¹)) 2 ∧ 1 + -1 * ((1 + -1 * s * v) * 2⁻¹) ≠ 0) ∧ (FieldInterpretation.real.withHeadInterpretation E).root ((a + b * v ^ 2)) 2 = 2 * (FieldInterpretation.real.withHeadInterpretation E).root (a) 2 * ((FieldInterpretation.real.withHeadInterpretation E).root (((1 + -1 * s * v) * 2⁻¹)) 2 * (FieldInterpretation.real.withHeadInterpretation E).root (1 + -1 * ((1 + -1 * s * v) * 2⁻¹)) 2) := by
    filter_upwards [Xd, Xd] with v h1 h2
    have e1 : (a + b * v ^ 2) = 4 * a * (((1 + -1 * s * v) * 2⁻¹) * (1 + -1 * ((1 + -1 * s * v) * 2⁻¹))) := by
      field_simp; linear_combination (4 * v ^ 2) * s3
    have l4 : (FieldInterpretation.real.withHeadInterpretation E).lt 0 4 := by simpa using O.lt_nat 4 (by norm_num)
    have h3 := (O.root_mul_eq_root_mul_root 4 a l4 (O.root_of_pos _ (O.lt_mul _ _ l4 a1)).1).2
    rw [O.sqrt_four_eq_two] at h3
    rw [e1] at h1 ⊢
    have := O.root_const_mul_mul_of_add_eq_one (O.lt_mul _ _ l4 a1) h1.1 (fun z => h1.2 (by rw [z, mul_zero])) (by ring)
    rwa [h3] at this
  have hs := L.eventually_hasStrictDerivAt_root_comp (u := fun v => ((1 + -1 * s * v) * 2⁻¹)) (u' := fun _ => (-1 * s * 2⁻¹)) (hU.mono fun v h => ⟨((((hasStrictDerivAt_id v).const_mul (-1 * s)).const_add 1).mul_const 2⁻¹).congr_deriv (by simp), h.1⟩)
  refine ⟨-2 * ((FieldInterpretation.real.withHeadInterpretation E).root (a) 2 * s * ρ)⁻¹, fun v => (-1 * s * 2⁻¹) * (2 * (FieldInterpretation.real.withHeadInterpretation E).root (((1 + -1 * s * v) * 2⁻¹)) 2)⁻¹, ?_⟩
  filter_upwards [hF, Pd, Xd, Rd, hρ, Xd, hU, hs] with v h ⟨P1, P0⟩ ⟨X1, X0⟩ hR hρ hσ ⟨⟨U1, U0⟩, ⟨V1, V0⟩, hUV⟩ ⟨r0, r2, dy⟩
  have rP := (L.root_sq_eq_and_root_ne_zero ⟨P1, P0⟩).2.2.2
  have rX := (L.root_sq_eq_and_root_ne_zero ⟨X1, X0⟩).2.2.2
  have rV := (L.root_sq_eq_and_root_ne_zero ⟨V1, V0⟩).2.2.2
  have R0 : (s * (d + c * s)⁻¹) * (c + d * v) ≠ 0 := mul_ne_zero (mul_ne_zero s0 (inv_ne_zero D0)) P0
  have t1 : 1 + -1 * 2 * d * (((1 + -1 * s * v) * 2⁻¹)) * (d + c * s)⁻¹ = (s * (d + c * s)⁻¹) * (c + d * v) := by
    have h9 := mul_inv_cancel₀ D0
    linear_combination -h9
  have h := h
  simp only [r2, t1, eR v, hρ]
  have n1 := mul_ne_zero ρ0 rP
  refine ⟨⟨?_, dy, mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) s0) (inv_ne_zero two_ne_zero)) (inv_ne_zero (mul_ne_zero two_ne_zero r0))⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · simp only [a0, sd, U1, not_false_eq_true, and_self, and_true, true_and, or_true, true_or, mul_eq_zero, or_false, two_ne_zero]
  · simp only [a0, sd, s0, D0, ad, ra, P1, hR, rP, n1, not_false_eq_true, and_self, and_true, true_and, or_true, true_or, mul_eq_zero, or_false, two_ne_zero]
  · generalize (FieldInterpretation.real.withHeadInterpretation E).root (((1 + -1 * s * v) * 2⁻¹)) 2 = gU at *
    generalize (FieldInterpretation.real.withHeadInterpretation E).root (1 + -1 * ((1 + -1 * s * v) * 2⁻¹)) 2 = gV at *
    generalize (FieldInterpretation.real.withHeadInterpretation E).root ((a + b * v ^ 2)) 2 = gX at *
    generalize (FieldInterpretation.real.withHeadInterpretation E).root ((c + d * v)) 2 = gP at *
    field_simp
  · simp only [a0, sd, D0, hR, n1, V1, rV, not_false_eq_true, and_self, and_true, true_and, or_true, true_or, mul_eq_zero, or_false, two_ne_zero]
  · rw [hUV]
    generalize (FieldInterpretation.real.withHeadInterpretation E).root (((1 + -1 * s * v) * 2⁻¹)) 2 = gU at *
    generalize (FieldInterpretation.real.withHeadInterpretation E).root (1 + -1 * ((1 + -1 * s * v) * 2⁻¹)) 2 = gV at *
    generalize (FieldInterpretation.real.withHeadInterpretation E).root ((a + b * v ^ 2)) 2 = gX at *
    generalize (FieldInterpretation.real.withHeadInterpretation E).root ((c + d * v)) 2 = gP at *
    field_simp
    try ring

theorem rubi01_01_02_07Rule059SqrtLinearOverSqrtQuadraticBinomialSubstitutionAwayFromBranchCuts_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_01_02_07Rule059SqrtLinearOverSqrtQuadraticBinomialSubstitutionAwayFromBranchCuts.heads rubi01_01_02_07Rule059SqrtLinearOverSqrtQuadraticBinomialSubstitutionAwayFromBranchCuts .complex := by
  refine holdsOffAllCutsWithHeads_substitution_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_01_02_07Rule059SqrtLinearOverSqrtQuadraticBinomialSubstitutionAwayFromBranchCuts.heads]) (fun E => ?_) fun E => ?_
  · have L := InterpretationLaws.complexWithHeads E
    refine branchCutsAreThin_of_varying_or_slitPlane_bases fun env hc t hF e he => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl
    all_goals simp only [rubi01_01_02_07Rule059SqrtLinearOverSqrtQuadraticBinomialSubstitutionAwayFromBranchCuts] at hc hF ⊢
    all_goals read_rule at hc hF ⊢
    all_goals have O := InterpretationLawsNearPoint.complexWithHeads E
    all_goals generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at hc hF ⊢
    · obtain ⟨b0, a1, -, ⟨-, sd⟩, D0⟩ := hc
      have a0 := ((InterpretationLawsNearPoint.complexWithHeads E).root_of_pos _ a1).2
      have s2 := L.root_sq _ sd
      have s0 : (FieldInterpretation.complex.withHeadInterpretation E).root (-1 * b * a⁻¹) 2 ≠ 0 := (L.root_sq_eq_and_root_ne_zero ⟨sd, mul_ne_zero (mul_ne_zero (by norm_num) b0) (inv_ne_zero a0)⟩).2.2.2
      generalize (FieldInterpretation.complex.withHeadInterpretation E).root (-1 * b * a⁻¹) 2 = s at *
      have s3 : a * s ^ 2 = -b := by rw [s2]; field_simp
      refine ⟨.of_forall fun _ => ?_, hasNonzeroDerivativeNear_linear_or_one (α := s * c * (d + c * s)⁻¹) (β := s * d * (d + c * s)⁻¹) (fun v => by ring) fun z => ?_⟩
      · simp only [a0, sd, D0, not_false_eq_true, and_self, and_true, true_and, or_true, true_or, mul_eq_zero, or_false, two_ne_zero]
      have e0 : d = 0 := (mul_eq_zero.1 ((mul_eq_zero.1 z).resolve_right (inv_ne_zero D0))).resolve_left s0
      subst e0
      have d0 : c ≠ 0 := fun z => D0 (by rw [z]; ring)
      rw [show 0 + c * s = s * c by ring]
      field_simp
  refine (InterpretationLaws.complexWithHeads E).substitution_holds_with_locally_constant_factor _ (by decide) (fun ρ h => termIsDefined_and_mem_slitPlane_of_undefinedOnBranchCutsOf E _ _ ρ h) (fun ρ => ?_) fun env hc t hF => ?_
  · rw [evalWithPowers_undefinedOnBranchCutsOf, ((InterpretationLaws.complexWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
  have L := InterpretationLaws.complexWithHeads E
  simp only [rubi01_01_02_07Rule059SqrtLinearOverSqrtQuadraticBinomialSubstitutionAwayFromBranchCuts] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at hc hF ⊢
  have O := InterpretationLawsNearPoint.complexWithHeads E
  obtain ⟨b0, a1, -, ⟨-, sd⟩, D0⟩ := hc
  have a0 := ((InterpretationLawsNearPoint.complexWithHeads E).root_of_pos _ a1).2
  have s2 := L.root_sq _ sd
  have s0 : (FieldInterpretation.complex.withHeadInterpretation E).root (-1 * b * a⁻¹) 2 ≠ 0 := (L.root_sq_eq_and_root_ne_zero ⟨sd, mul_ne_zero (mul_ne_zero (by norm_num) b0) (inv_ne_zero a0)⟩).2.2.2
  generalize (FieldInterpretation.complex.withHeadInterpretation E).root (-1 * b * a⁻¹) 2 = s at *
  have s3 : a * s ^ 2 = -b := by rw [s2]; field_simp
  have ad := (O.root_of_pos _ a1).1
  have ra := (L.root_sq_eq_and_root_ne_zero ⟨ad, a0⟩).2.2.2
  have Pd := (O.eventually_linear_radicand_ne_zero (hF.mono fun v h => h.1.1) (by by_contra z; push Not at z; exact D0 (by rw [z.1, z.2]; ring))).mono fun v h => h.2
  have Xd : ∀ᶠ v in 𝓝 t, (FieldInterpretation.complex.withHeadInterpretation E).rootDefined ((a + b * v ^ 2)) 2 ∧ (a + b * v ^ 2) ≠ 0 := hF.mono fun v h => L.radicand_ne_zero_of_root_ne_zero h.1.2
  have eR : ∀ v, (s * (c + d * v) * (d + c * s)⁻¹) = (s * (d + c * s)⁻¹) * (c + d * v) := fun v => by ring
  have Rd : ∀ᶠ v in 𝓝 t, (FieldInterpretation.complex.withHeadInterpretation E).rootDefined ((s * (d + c * s)⁻¹) * (c + d * v)) 2 := hF.mono fun v h => by rw [← eR]; exact rootDefined_complex_of_mem_slitPlane E h.2
  have cP : ContinuousAt (fun v => (c + d * v)) t := by fun_prop
  have cX : ContinuousAt (fun v => (a + b * v ^ 2)) t := by fun_prop
  obtain ⟨ρ, ρ0, -, hρ⟩ := L.exists_eventually_root_const_mul_eq (mul_ne_zero s0 (inv_ne_zero D0)) cP Pd Rd

  have hU : ∀ᶠ v in 𝓝 t, ((FieldInterpretation.complex.withHeadInterpretation E).rootDefined (((1 + -1 * s * v) * 2⁻¹)) 2 ∧ ((1 + -1 * s * v) * 2⁻¹) ≠ 0) ∧ ((FieldInterpretation.complex.withHeadInterpretation E).rootDefined (1 + -1 * ((1 + -1 * s * v) * 2⁻¹)) 2 ∧ 1 + -1 * ((1 + -1 * s * v) * 2⁻¹) ≠ 0) ∧ (FieldInterpretation.complex.withHeadInterpretation E).root ((a + b * v ^ 2)) 2 = 2 * (FieldInterpretation.complex.withHeadInterpretation E).root (a) 2 * ((FieldInterpretation.complex.withHeadInterpretation E).root (((1 + -1 * s * v) * 2⁻¹)) 2 * (FieldInterpretation.complex.withHeadInterpretation E).root (1 + -1 * ((1 + -1 * s * v) * 2⁻¹)) 2) := by
    filter_upwards [Xd, Xd] with v h1 h2
    have e1 : (a + b * v ^ 2) = 4 * a * (((1 + -1 * s * v) * 2⁻¹) * (1 + -1 * ((1 + -1 * s * v) * 2⁻¹))) := by
      field_simp; linear_combination (4 * v ^ 2) * s3
    have l4 : (FieldInterpretation.complex.withHeadInterpretation E).lt 0 4 := by simpa using O.lt_nat 4 (by norm_num)
    have h3 := (O.root_mul_eq_root_mul_root 4 a l4 (O.root_of_pos _ (O.lt_mul _ _ l4 a1)).1).2
    rw [O.sqrt_four_eq_two] at h3
    rw [e1] at h1 ⊢
    have := O.root_const_mul_mul_of_add_eq_one (O.lt_mul _ _ l4 a1) h1.1 (fun z => h1.2 (by rw [z, mul_zero])) (by ring)
    rwa [h3] at this
  have hs := L.eventually_hasStrictDerivAt_root_comp (u := fun v => ((1 + -1 * s * v) * 2⁻¹)) (u' := fun _ => (-1 * s * 2⁻¹)) (hU.mono fun v h => ⟨((((hasStrictDerivAt_id v).const_mul (-1 * s)).const_add 1).mul_const 2⁻¹).congr_deriv (by simp), h.1⟩)
  refine ⟨-2 * ((FieldInterpretation.complex.withHeadInterpretation E).root (a) 2 * s * ρ)⁻¹, fun v => (-1 * s * 2⁻¹) * (2 * (FieldInterpretation.complex.withHeadInterpretation E).root (((1 + -1 * s * v) * 2⁻¹)) 2)⁻¹, ?_⟩
  filter_upwards [hF, Pd, Xd, Rd, hρ, Xd, hU, hs] with v h ⟨P1, P0⟩ ⟨X1, X0⟩ hR hρ hσ ⟨⟨U1, U0⟩, ⟨V1, V0⟩, hUV⟩ ⟨r0, r2, dy⟩
  have rP := (L.root_sq_eq_and_root_ne_zero ⟨P1, P0⟩).2.2.2
  have rX := (L.root_sq_eq_and_root_ne_zero ⟨X1, X0⟩).2.2.2
  have rV := (L.root_sq_eq_and_root_ne_zero ⟨V1, V0⟩).2.2.2
  have R0 : (s * (d + c * s)⁻¹) * (c + d * v) ≠ 0 := mul_ne_zero (mul_ne_zero s0 (inv_ne_zero D0)) P0
  have t1 : 1 + -1 * 2 * d * (((1 + -1 * s * v) * 2⁻¹)) * (d + c * s)⁻¹ = (s * (d + c * s)⁻¹) * (c + d * v) := by
    have h9 := mul_inv_cancel₀ D0
    linear_combination -h9
  have h := h.1
  simp only [r2, t1, eR v, hρ]
  have n1 := mul_ne_zero ρ0 rP
  refine ⟨⟨?_, dy, mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) s0) (inv_ne_zero two_ne_zero)) (inv_ne_zero (mul_ne_zero two_ne_zero r0))⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · simp only [a0, sd, U1, not_false_eq_true, and_self, and_true, true_and, or_true, true_or, mul_eq_zero, or_false, two_ne_zero]
  · simp only [a0, sd, s0, D0, ad, ra, P1, hR, rP, n1, not_false_eq_true, and_self, and_true, true_and, or_true, true_or, mul_eq_zero, or_false, two_ne_zero]
  · generalize (FieldInterpretation.complex.withHeadInterpretation E).root (((1 + -1 * s * v) * 2⁻¹)) 2 = gU at *
    generalize (FieldInterpretation.complex.withHeadInterpretation E).root (1 + -1 * ((1 + -1 * s * v) * 2⁻¹)) 2 = gV at *
    generalize (FieldInterpretation.complex.withHeadInterpretation E).root ((a + b * v ^ 2)) 2 = gX at *
    generalize (FieldInterpretation.complex.withHeadInterpretation E).root ((c + d * v)) 2 = gP at *
    field_simp
  · simp only [a0, sd, D0, hR, n1, V1, rV, not_false_eq_true, and_self, and_true, true_and, or_true, true_or, mul_eq_zero, or_false, two_ne_zero]
  · rw [hUV]
    generalize (FieldInterpretation.complex.withHeadInterpretation E).root (((1 + -1 * s * v) * 2⁻¹)) 2 = gU at *
    generalize (FieldInterpretation.complex.withHeadInterpretation E).root (1 + -1 * ((1 + -1 * s * v) * 2⁻¹)) 2 = gV at *
    generalize (FieldInterpretation.complex.withHeadInterpretation E).root ((a + b * v ^ 2)) 2 = gX at *
    generalize (FieldInterpretation.complex.withHeadInterpretation E).root ((c + d * v)) 2 = gP at *
    field_simp
    try ring

theorem rubi01_01_02_07Rule062OneOverProductOfSqrtLinearAndSqrtQuadraticBinomialSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_07Rule062OneOverProductOfSqrtLinearAndSqrtQuadraticBinomialSubstitution.heads rubi01_01_02_07Rule062OneOverProductOfSqrtLinearAndSqrtQuadraticBinomialSubstitution .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_07Rule062OneOverProductOfSqrtLinearAndSqrtQuadraticBinomialSubstitution.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).substitution_holds_with_locally_constant_factor (fun _ => True) (by decide) (fun ρ h => ⟨((InterpretationLaws.realWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩)
    (fun ρ => ((InterpretationLaws.realWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).1) fun env hc t hF => ?_
  have L := InterpretationLaws.realWithHeads E
  simp only [rubi01_01_02_07Rule062OneOverProductOfSqrtLinearAndSqrtQuadraticBinomialSubstitution] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at hc hF ⊢
  have O := InterpretationLawsNearPoint.realWithHeads E
  obtain ⟨b1, a1, ⟨-, sd⟩, D1⟩ := hc
  replace a1 : 0 < a := a1
  have a0 := ne_of_gt a1
  have b0 : b ≠ 0 := fun z => absurd (show b * a⁻¹ < 0 from b1.2) (by rw [z]; simp)
  have s2 := L.root_sq _ sd
  have s0 : (FieldInterpretation.real.withHeadInterpretation E).root (-1 * b * a⁻¹) 2 ≠ 0 := (L.root_sq_eq_and_root_ne_zero ⟨sd, mul_ne_zero (mul_ne_zero (by norm_num) b0) (inv_ne_zero a0)⟩).2.2.2
  have s1 : 0 < (FieldInterpretation.real.withHeadInterpretation E).root (-1 * b * a⁻¹) 2 := lt_of_le_of_ne (Real.sqrt_nonneg _) s0.symm
  generalize (FieldInterpretation.real.withHeadInterpretation E).root (-1 * b * a⁻¹) 2 = s at *
  have s3 : a * s ^ 2 = -b := by rw [s2]; field_simp
  replace D1 : 0 < d + c * s := D1
  have D0 := ne_of_gt D1
  have ad := (O.root_of_pos _ a1).1
  have ra := (L.root_sq_eq_and_root_ne_zero ⟨ad, a0⟩).2.2.2
  have Pd := (O.eventually_linear_radicand_ne_zero (hF.mono fun v h => h.1.1) (by by_contra z; push Not at z; exact D0 (by rw [z.1, z.2]; ring))).mono fun v h => h.2
  have Xd : ∀ᶠ v in 𝓝 t, (FieldInterpretation.real.withHeadInterpretation E).rootDefined ((a + b * v ^ 2)) 2 ∧ (a + b * v ^ 2) ≠ 0 := hF.mono fun v h => L.radicand_ne_zero_of_root_ne_zero ⟨h.1.2, right_ne_zero_of_mul h.2⟩
  have eR : ∀ v, (s * (c + d * v) * (d + c * s)⁻¹) = (s * (d + c * s)⁻¹) * (c + d * v) := fun v => by ring
  have Rd : ∀ᶠ v in 𝓝 t, (FieldInterpretation.real.withHeadInterpretation E).rootDefined ((s * (d + c * s)⁻¹) * (c + d * v)) 2 := Pd.mono fun v h => ⟨by simp [intValue?_eq_some_iff], (mul_pos (mul_pos s1 (inv_pos.2 D1)) (pos_of_rootDefined_real_of_ne_zero h.1 h.2)).le⟩
  have cP : ContinuousAt (fun v => (c + d * v)) t := by fun_prop
  have cX : ContinuousAt (fun v => (a + b * v ^ 2)) t := by fun_prop
  obtain ⟨ρ, ρ0, -, hρ⟩ := L.exists_eventually_root_const_mul_eq (mul_ne_zero s0 (inv_ne_zero D0)) cP Pd Rd

  have hU : ∀ᶠ v in 𝓝 t, ((FieldInterpretation.real.withHeadInterpretation E).rootDefined (((1 + -1 * s * v) * 2⁻¹)) 2 ∧ ((1 + -1 * s * v) * 2⁻¹) ≠ 0) ∧ ((FieldInterpretation.real.withHeadInterpretation E).rootDefined (1 + -1 * ((1 + -1 * s * v) * 2⁻¹)) 2 ∧ 1 + -1 * ((1 + -1 * s * v) * 2⁻¹) ≠ 0) ∧ (FieldInterpretation.real.withHeadInterpretation E).root ((a + b * v ^ 2)) 2 = 2 * (FieldInterpretation.real.withHeadInterpretation E).root (a) 2 * ((FieldInterpretation.real.withHeadInterpretation E).root (((1 + -1 * s * v) * 2⁻¹)) 2 * (FieldInterpretation.real.withHeadInterpretation E).root (1 + -1 * ((1 + -1 * s * v) * 2⁻¹)) 2) := by
    filter_upwards [Xd, Xd] with v h1 h2
    have e1 : (a + b * v ^ 2) = 4 * a * (((1 + -1 * s * v) * 2⁻¹) * (1 + -1 * ((1 + -1 * s * v) * 2⁻¹))) := by
      field_simp; linear_combination (4 * v ^ 2) * s3
    have l4 : (FieldInterpretation.real.withHeadInterpretation E).lt 0 4 := by simpa using O.lt_nat 4 (by norm_num)
    have h3 := (O.root_mul_eq_root_mul_root 4 a l4 (O.root_of_pos _ (O.lt_mul _ _ l4 a1)).1).2
    rw [O.sqrt_four_eq_two] at h3
    rw [e1] at h1 ⊢
    have := O.root_const_mul_mul_of_add_eq_one (O.lt_mul _ _ l4 a1) h1.1 (fun z => h1.2 (by rw [z, mul_zero])) (by ring)
    rwa [h3] at this
  have hs := L.eventually_hasStrictDerivAt_root_comp (u := fun v => ((1 + -1 * s * v) * 2⁻¹)) (u' := fun _ => (-1 * s * 2⁻¹)) (hU.mono fun v h => ⟨((((hasStrictDerivAt_id v).const_mul (-1 * s)).const_add 1).mul_const 2⁻¹).congr_deriv (by simp), h.1⟩)
  refine ⟨-2 * ρ * ((FieldInterpretation.real.withHeadInterpretation E).root (a) 2 * s)⁻¹, fun v => (-1 * s * 2⁻¹) * (2 * (FieldInterpretation.real.withHeadInterpretation E).root (((1 + -1 * s * v) * 2⁻¹)) 2)⁻¹, ?_⟩
  filter_upwards [hF, Pd, Xd, Rd, hρ, Xd, hU, hs] with v h ⟨P1, P0⟩ ⟨X1, X0⟩ hR hρ hσ ⟨⟨U1, U0⟩, ⟨V1, V0⟩, hUV⟩ ⟨r0, r2, dy⟩
  have rP := (L.root_sq_eq_and_root_ne_zero ⟨P1, P0⟩).2.2.2
  have rX := (L.root_sq_eq_and_root_ne_zero ⟨X1, X0⟩).2.2.2
  have rV := (L.root_sq_eq_and_root_ne_zero ⟨V1, V0⟩).2.2.2
  have R0 : (s * (d + c * s)⁻¹) * (c + d * v) ≠ 0 := mul_ne_zero (mul_ne_zero s0 (inv_ne_zero D0)) P0
  have t1 : 1 + -1 * 2 * d * (((1 + -1 * s * v) * 2⁻¹)) * (d + c * s)⁻¹ = (s * (d + c * s)⁻¹) * (c + d * v) := by
    have h9 := mul_inv_cancel₀ D0
    linear_combination -h9
  have h := h
  simp only [r2, t1, eR v, hρ]
  have n1 := mul_ne_zero ρ0 rP
  refine ⟨⟨?_, dy, mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) s0) (inv_ne_zero two_ne_zero)) (inv_ne_zero (mul_ne_zero two_ne_zero r0))⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · simp only [a0, sd, U1, not_false_eq_true, and_self, and_true, true_and, or_true, true_or, mul_eq_zero, or_false, two_ne_zero]
  · simp only [a0, sd, s0, D0, ad, ra, P1, hR, rP, n1, not_false_eq_true, and_self, and_true, true_and, or_true, true_or, mul_eq_zero, or_false, two_ne_zero]
  · generalize (FieldInterpretation.real.withHeadInterpretation E).root (((1 + -1 * s * v) * 2⁻¹)) 2 = gU at *
    generalize (FieldInterpretation.real.withHeadInterpretation E).root (1 + -1 * ((1 + -1 * s * v) * 2⁻¹)) 2 = gV at *
    generalize (FieldInterpretation.real.withHeadInterpretation E).root ((a + b * v ^ 2)) 2 = gX at *
    generalize (FieldInterpretation.real.withHeadInterpretation E).root ((c + d * v)) 2 = gP at *
    field_simp
  · simp only [a0, sd, D0, hR, n1, V1, rV, not_false_eq_true, and_self, and_true, true_and, or_true, true_or, mul_eq_zero, or_false, two_ne_zero]
  · rw [hUV]
    generalize (FieldInterpretation.real.withHeadInterpretation E).root (((1 + -1 * s * v) * 2⁻¹)) 2 = gU at *
    generalize (FieldInterpretation.real.withHeadInterpretation E).root (1 + -1 * ((1 + -1 * s * v) * 2⁻¹)) 2 = gV at *
    generalize (FieldInterpretation.real.withHeadInterpretation E).root ((a + b * v ^ 2)) 2 = gX at *
    generalize (FieldInterpretation.real.withHeadInterpretation E).root ((c + d * v)) 2 = gP at *
    field_simp
    try ring

theorem rubi01_01_02_07Rule062OneOverProductOfSqrtLinearAndSqrtQuadraticBinomialSubstitutionAwayFromBranchCuts_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_01_02_07Rule062OneOverProductOfSqrtLinearAndSqrtQuadraticBinomialSubstitutionAwayFromBranchCuts.heads rubi01_01_02_07Rule062OneOverProductOfSqrtLinearAndSqrtQuadraticBinomialSubstitutionAwayFromBranchCuts .complex := by
  refine holdsOffAllCutsWithHeads_substitution_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_01_02_07Rule062OneOverProductOfSqrtLinearAndSqrtQuadraticBinomialSubstitutionAwayFromBranchCuts.heads]) (fun E => ?_) fun E => ?_
  · have L := InterpretationLaws.complexWithHeads E
    refine branchCutsAreThin_of_varying_or_slitPlane_bases fun env hc t hF e he => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl
    all_goals simp only [rubi01_01_02_07Rule062OneOverProductOfSqrtLinearAndSqrtQuadraticBinomialSubstitutionAwayFromBranchCuts] at hc hF ⊢
    all_goals read_rule at hc hF ⊢
    all_goals have O := InterpretationLawsNearPoint.complexWithHeads E
    all_goals generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at hc hF ⊢
    · obtain ⟨b0, a1, -, ⟨-, sd⟩, D0⟩ := hc
      have a0 := ((InterpretationLawsNearPoint.complexWithHeads E).root_of_pos _ a1).2
      have s2 := L.root_sq _ sd
      have s0 : (FieldInterpretation.complex.withHeadInterpretation E).root (-1 * b * a⁻¹) 2 ≠ 0 := (L.root_sq_eq_and_root_ne_zero ⟨sd, mul_ne_zero (mul_ne_zero (by norm_num) b0) (inv_ne_zero a0)⟩).2.2.2
      generalize (FieldInterpretation.complex.withHeadInterpretation E).root (-1 * b * a⁻¹) 2 = s at *
      have s3 : a * s ^ 2 = -b := by rw [s2]; field_simp
      refine ⟨.of_forall fun _ => ?_, hasNonzeroDerivativeNear_linear_or_one (α := s * c * (d + c * s)⁻¹) (β := s * d * (d + c * s)⁻¹) (fun v => by ring) fun z => ?_⟩
      · simp only [a0, sd, D0, not_false_eq_true, and_self, and_true, true_and, or_true, true_or, mul_eq_zero, or_false, two_ne_zero]
      have e0 : d = 0 := (mul_eq_zero.1 ((mul_eq_zero.1 z).resolve_right (inv_ne_zero D0))).resolve_left s0
      subst e0
      have d0 : c ≠ 0 := fun z => D0 (by rw [z]; ring)
      rw [show 0 + c * s = s * c by ring]
      field_simp
  refine (InterpretationLaws.complexWithHeads E).substitution_holds_with_locally_constant_factor _ (by decide) (fun ρ h => termIsDefined_and_mem_slitPlane_of_undefinedOnBranchCutsOf E _ _ ρ h) (fun ρ => ?_) fun env hc t hF => ?_
  · rw [evalWithPowers_undefinedOnBranchCutsOf, ((InterpretationLaws.complexWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
  have L := InterpretationLaws.complexWithHeads E
  simp only [rubi01_01_02_07Rule062OneOverProductOfSqrtLinearAndSqrtQuadraticBinomialSubstitutionAwayFromBranchCuts] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at hc hF ⊢
  have O := InterpretationLawsNearPoint.complexWithHeads E
  obtain ⟨b0, a1, -, ⟨-, sd⟩, D0⟩ := hc
  have a0 := ((InterpretationLawsNearPoint.complexWithHeads E).root_of_pos _ a1).2
  have s2 := L.root_sq _ sd
  have s0 : (FieldInterpretation.complex.withHeadInterpretation E).root (-1 * b * a⁻¹) 2 ≠ 0 := (L.root_sq_eq_and_root_ne_zero ⟨sd, mul_ne_zero (mul_ne_zero (by norm_num) b0) (inv_ne_zero a0)⟩).2.2.2
  generalize (FieldInterpretation.complex.withHeadInterpretation E).root (-1 * b * a⁻¹) 2 = s at *
  have s3 : a * s ^ 2 = -b := by rw [s2]; field_simp
  have ad := (O.root_of_pos _ a1).1
  have ra := (L.root_sq_eq_and_root_ne_zero ⟨ad, a0⟩).2.2.2
  have Pd := (O.eventually_linear_radicand_ne_zero (hF.mono fun v h => h.1.1.1) (by by_contra z; push Not at z; exact D0 (by rw [z.1, z.2]; ring))).mono fun v h => h.2
  have Xd : ∀ᶠ v in 𝓝 t, (FieldInterpretation.complex.withHeadInterpretation E).rootDefined ((a + b * v ^ 2)) 2 ∧ (a + b * v ^ 2) ≠ 0 := hF.mono fun v h => L.radicand_ne_zero_of_root_ne_zero ⟨h.1.1.2, right_ne_zero_of_mul h.1.2⟩
  have eR : ∀ v, (s * (c + d * v) * (d + c * s)⁻¹) = (s * (d + c * s)⁻¹) * (c + d * v) := fun v => by ring
  have Rd : ∀ᶠ v in 𝓝 t, (FieldInterpretation.complex.withHeadInterpretation E).rootDefined ((s * (d + c * s)⁻¹) * (c + d * v)) 2 := hF.mono fun v h => by rw [← eR]; exact rootDefined_complex_of_mem_slitPlane E h.2
  have cP : ContinuousAt (fun v => (c + d * v)) t := by fun_prop
  have cX : ContinuousAt (fun v => (a + b * v ^ 2)) t := by fun_prop
  obtain ⟨ρ, ρ0, -, hρ⟩ := L.exists_eventually_root_const_mul_eq (mul_ne_zero s0 (inv_ne_zero D0)) cP Pd Rd

  have hU : ∀ᶠ v in 𝓝 t, ((FieldInterpretation.complex.withHeadInterpretation E).rootDefined (((1 + -1 * s * v) * 2⁻¹)) 2 ∧ ((1 + -1 * s * v) * 2⁻¹) ≠ 0) ∧ ((FieldInterpretation.complex.withHeadInterpretation E).rootDefined (1 + -1 * ((1 + -1 * s * v) * 2⁻¹)) 2 ∧ 1 + -1 * ((1 + -1 * s * v) * 2⁻¹) ≠ 0) ∧ (FieldInterpretation.complex.withHeadInterpretation E).root ((a + b * v ^ 2)) 2 = 2 * (FieldInterpretation.complex.withHeadInterpretation E).root (a) 2 * ((FieldInterpretation.complex.withHeadInterpretation E).root (((1 + -1 * s * v) * 2⁻¹)) 2 * (FieldInterpretation.complex.withHeadInterpretation E).root (1 + -1 * ((1 + -1 * s * v) * 2⁻¹)) 2) := by
    filter_upwards [Xd, Xd] with v h1 h2
    have e1 : (a + b * v ^ 2) = 4 * a * (((1 + -1 * s * v) * 2⁻¹) * (1 + -1 * ((1 + -1 * s * v) * 2⁻¹))) := by
      field_simp; linear_combination (4 * v ^ 2) * s3
    have l4 : (FieldInterpretation.complex.withHeadInterpretation E).lt 0 4 := by simpa using O.lt_nat 4 (by norm_num)
    have h3 := (O.root_mul_eq_root_mul_root 4 a l4 (O.root_of_pos _ (O.lt_mul _ _ l4 a1)).1).2
    rw [O.sqrt_four_eq_two] at h3
    rw [e1] at h1 ⊢
    have := O.root_const_mul_mul_of_add_eq_one (O.lt_mul _ _ l4 a1) h1.1 (fun z => h1.2 (by rw [z, mul_zero])) (by ring)
    rwa [h3] at this
  have hs := L.eventually_hasStrictDerivAt_root_comp (u := fun v => ((1 + -1 * s * v) * 2⁻¹)) (u' := fun _ => (-1 * s * 2⁻¹)) (hU.mono fun v h => ⟨((((hasStrictDerivAt_id v).const_mul (-1 * s)).const_add 1).mul_const 2⁻¹).congr_deriv (by simp), h.1⟩)
  refine ⟨-2 * ρ * ((FieldInterpretation.complex.withHeadInterpretation E).root (a) 2 * s)⁻¹, fun v => (-1 * s * 2⁻¹) * (2 * (FieldInterpretation.complex.withHeadInterpretation E).root (((1 + -1 * s * v) * 2⁻¹)) 2)⁻¹, ?_⟩
  filter_upwards [hF, Pd, Xd, Rd, hρ, Xd, hU, hs] with v h ⟨P1, P0⟩ ⟨X1, X0⟩ hR hρ hσ ⟨⟨U1, U0⟩, ⟨V1, V0⟩, hUV⟩ ⟨r0, r2, dy⟩
  have rP := (L.root_sq_eq_and_root_ne_zero ⟨P1, P0⟩).2.2.2
  have rX := (L.root_sq_eq_and_root_ne_zero ⟨X1, X0⟩).2.2.2
  have rV := (L.root_sq_eq_and_root_ne_zero ⟨V1, V0⟩).2.2.2
  have R0 : (s * (d + c * s)⁻¹) * (c + d * v) ≠ 0 := mul_ne_zero (mul_ne_zero s0 (inv_ne_zero D0)) P0
  have t1 : 1 + -1 * 2 * d * (((1 + -1 * s * v) * 2⁻¹)) * (d + c * s)⁻¹ = (s * (d + c * s)⁻¹) * (c + d * v) := by
    have h9 := mul_inv_cancel₀ D0
    linear_combination -h9
  have h := h.1
  simp only [r2, t1, eR v, hρ]
  have n1 := mul_ne_zero ρ0 rP
  refine ⟨⟨?_, dy, mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) s0) (inv_ne_zero two_ne_zero)) (inv_ne_zero (mul_ne_zero two_ne_zero r0))⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · simp only [a0, sd, U1, not_false_eq_true, and_self, and_true, true_and, or_true, true_or, mul_eq_zero, or_false, two_ne_zero]
  · simp only [a0, sd, s0, D0, ad, ra, P1, hR, rP, n1, not_false_eq_true, and_self, and_true, true_and, or_true, true_or, mul_eq_zero, or_false, two_ne_zero]
  · generalize (FieldInterpretation.complex.withHeadInterpretation E).root (((1 + -1 * s * v) * 2⁻¹)) 2 = gU at *
    generalize (FieldInterpretation.complex.withHeadInterpretation E).root (1 + -1 * ((1 + -1 * s * v) * 2⁻¹)) 2 = gV at *
    generalize (FieldInterpretation.complex.withHeadInterpretation E).root ((a + b * v ^ 2)) 2 = gX at *
    generalize (FieldInterpretation.complex.withHeadInterpretation E).root ((c + d * v)) 2 = gP at *
    field_simp
  · simp only [a0, sd, D0, hR, n1, V1, rV, not_false_eq_true, and_self, and_true, true_and, or_true, true_or, mul_eq_zero, or_false, two_ne_zero]
  · rw [hUV]
    generalize (FieldInterpretation.complex.withHeadInterpretation E).root (((1 + -1 * s * v) * 2⁻¹)) 2 = gU at *
    generalize (FieldInterpretation.complex.withHeadInterpretation E).root (1 + -1 * ((1 + -1 * s * v) * 2⁻¹)) 2 = gV at *
    generalize (FieldInterpretation.complex.withHeadInterpretation E).root ((a + b * v ^ 2)) 2 = gX at *
    generalize (FieldInterpretation.complex.withHeadInterpretation E).root ((c + d * v)) 2 = gP at *
    field_simp
    try ring

end OSR.Rubi
