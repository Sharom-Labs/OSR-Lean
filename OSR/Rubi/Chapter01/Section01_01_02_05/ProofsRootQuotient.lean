module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_05.StatedRules001To040
public import OSR.Rubi.Chapter01.Section01_01_02_05.StatedRootQuotient
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocalSubstitution
import OSR.Toolkit.QuotientByRoot
import OSR.Toolkit.ReciprocalOfLinear
import OSR.Toolkit.RootQuotient
import OSR.Toolkit.SquareRootRatio
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-!
# Rubi section 1.1.2.5: the substitution of a quotient of square roots
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi01_01_02_05Rule033OneOverThreeSqrtsOfQuadraticBinomialSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_05Rule033OneOverThreeSqrtsOfQuadraticBinomialSubstitution.heads rubi01_01_02_05Rule033OneOverThreeSqrtsOfQuadraticBinomialSubstitution .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_05Rule033OneOverThreeSqrtsOfQuadraticBinomialSubstitution.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).substitution_holds_with_locally_constant_factor (fun _ => True) (by decide) (fun ρ h => ⟨((InterpretationLaws.realWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩)
    (fun ρ => ((InterpretationLaws.realWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).1) fun env hc t hF => ?_
  have L := InterpretationLaws.realWithHeads E
  simp only [rubi01_01_02_05Rule033OneOverThreeSqrtsOfQuadraticBinomialSubstitution] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at hc hF ⊢
  have n1 := left_ne_zero_of_mul hc.1.ne'
  have n2 := right_ne_zero_of_mul hc.1.ne'
  have n3 := right_ne_zero_of_mul hc.2.ne'
  obtain ⟨p1, p2⟩ := hc
  have O := InterpretationLawsNearPoint.realWithHeads E
  have hA := O.eventually_quadratic_radicand_ne_zero (hF.mono fun v h => h.1.1.1) n1
  have hC := O.eventually_quadratic_radicand_ne_zero (hF.mono fun v h => h.1.1.2) n2
  have hE := O.eventually_quadratic_radicand_ne_zero (hF.mono fun v h => h.1.2) n3
  have q1 : ∀ᶠ v in 𝓝 t, (FieldInterpretation.real.withHeadInterpretation E).rootDefined (a * (c + d * v ^ 2) * (c * (a + b * v ^ 2))⁻¹) 2 ∧ a * (c + d * v ^ 2) * (c * (a + b * v ^ 2))⁻¹ ≠ 0 := by
    filter_upwards [hC, hA] with v h1 h2
    exact rootDefined_real_quotient_of_pos p1 (pos_of_rootDefined_real_of_ne_zero h1.2.1 h1.2.2) (pos_of_rootDefined_real_of_ne_zero h2.2.1 h2.2.2)
  have q2 : ∀ᶠ v in 𝓝 t, (FieldInterpretation.real.withHeadInterpretation E).rootDefined (a * (e + f * v ^ 2) * (e * (a + b * v ^ 2))⁻¹) 2 ∧ a * (e + f * v ^ 2) * (e * (a + b * v ^ 2))⁻¹ ≠ 0 := by
    filter_upwards [hE, hA] with v h1 h2
    exact rootDefined_real_quotient_of_pos p2 (pos_of_rootDefined_real_of_ne_zero h1.2.1 h1.2.2) (pos_of_rootDefined_real_of_ne_zero h2.2.1 h2.2.2)
  have kA := (hA.self_of_nhds.1).hasDerivAt.continuousAt
  have sA := L.eventually_hasStrictDerivAt_root_comp hA
  have kC := (hC.self_of_nhds.1).hasDerivAt.continuousAt
  have sC := L.eventually_hasStrictDerivAt_root_comp hC
  have kE := (hE.self_of_nhds.1).hasDerivAt.continuousAt
  have sE := L.eventually_hasStrictDerivAt_root_comp hE
  have c1 := L.continuousAt_root_comp (u := fun v => a * (c + d * v ^ 2) * (c * (a + b * v ^ 2))⁻¹) ((continuousAt_const.mul kC).mul ((continuousAt_const.mul kA).inv₀ (mul_ne_zero n2 hA.self_of_nhds.2.2))) q1.self_of_nhds
  replace q1 := q1.mono fun v h => L.root_sq_eq_and_root_ne_zero h
  have c2 := L.continuousAt_root_comp (u := fun v => a * (e + f * v ^ 2) * (e * (a + b * v ^ 2))⁻¹) ((continuousAt_const.mul kE).mul ((continuousAt_const.mul kA).inv₀ (mul_ne_zero n3 hA.self_of_nhds.2.2))) q2.self_of_nhds
  replace q2 := q2.mono fun v h => L.root_sq_eq_and_root_ne_zero h
  have cA := sA.self_of_nhds.2.2.hasDerivAt.continuousAt
  have eA : ∀ v, (FieldInterpretation.real.withHeadInterpretation E).root (a + b * v ^ 2) 2 = (FieldInterpretation.real.withHeadInterpretation E).root (a + b * v ^ 2) 2 := fun _ => rfl
  have cC := sC.self_of_nhds.2.2.hasDerivAt.continuousAt
  have eC : ∀ v, (FieldInterpretation.real.withHeadInterpretation E).root (c + d * v ^ 2) 2 = (FieldInterpretation.real.withHeadInterpretation E).root (c + d * v ^ 2) 2 := fun _ => rfl
  have cE := sE.self_of_nhds.2.2.hasDerivAt.continuousAt
  have eE : ∀ v, (FieldInterpretation.real.withHeadInterpretation E).root (e + f * v ^ 2) 2 = (FieldInterpretation.real.withHeadInterpretation E).root (e + f * v ^ 2) 2 := fun _ => rfl
  have hκ := eventually_const_of_sq (κ := fun v => (FieldInterpretation.real.withHeadInterpretation E).root (c + d * v ^ 2) 2 * (FieldInterpretation.real.withHeadInterpretation E).root (a * (e + f * v ^ 2) * (e * (a + b * v ^ 2))⁻¹) 2 * (c * (FieldInterpretation.real.withHeadInterpretation E).root (e + f * v ^ 2) 2 * (FieldInterpretation.real.withHeadInterpretation E).root (a * (c + d * v ^ 2) * (c * (a + b * v ^ 2))⁻¹) 2)⁻¹) (t := t)
      (K := (c * e)⁻¹) ((cC.mul c2).mul (((continuousAt_const.mul cE).mul c1).inv₀ (mul_ne_zero (mul_ne_zero n2 sE.self_of_nhds.1) q1.self_of_nhds.2.2.2)))
      (by exact inv_ne_zero (mul_ne_zero n2 n3)) (by
    filter_upwards [hF, hA, hC, hE, sA, sC, sE, q1, q2] with v hv hA hC hE sA sC sE q1 q2
    obtain ⟨-, -, A0⟩ := hA
    obtain ⟨-, -, C0⟩ := hC
    obtain ⟨-, -, E0⟩ := hE
    simp only [mul_pow, inv_pow, sA.2.1, sC.2.1, sE.2.1, q1.2.2.1, q2.2.2.1]
    generalize (a + b * v ^ 2) = A at A0 ⊢
    generalize (c + d * v ^ 2) = C at C0 ⊢
    generalize (e + f * v ^ 2) = E at E0 ⊢
    field_simp
    try ring)
  refine ⟨(FieldInterpretation.real.withHeadInterpretation E).root (c + d * t ^ 2) 2 * (FieldInterpretation.real.withHeadInterpretation E).root (a * (e + f * t ^ 2) * (e * (a + b * t ^ 2))⁻¹) 2 * (c * (FieldInterpretation.real.withHeadInterpretation E).root (e + f * t ^ 2) 2 * (FieldInterpretation.real.withHeadInterpretation E).root (a * (c + d * t ^ 2) * (c * (a + b * t ^ 2))⁻¹) 2)⁻¹, fun v => a * ((a + b * v ^ 2) * (FieldInterpretation.real.withHeadInterpretation E).root (a + b * v ^ 2) 2)⁻¹, ?_⟩
  filter_upwards [hF, hA, hC, hE, sA, sC, sE, q1, q2, hκ] with v hv hA hC hE sA sC sE q1 q2 hκ
  have y2 : (v * ((FieldInterpretation.real.withHeadInterpretation E).root (a + b * v ^ 2) 2)⁻¹) ^ 2 = v ^ 2 * (a + b * v ^ 2)⁻¹ := by
    rw [mul_pow, inv_pow, sA.2.1]
  obtain ⟨-, rA, A0⟩ := hA
  obtain ⟨-, rC, C0⟩ := hC
  obtain ⟨-, rE, E0⟩ := hE
  have dy := hasStrictDerivAt_div_root_quadratic (r := fun v => (FieldInterpretation.real.withHeadInterpretation E).root (a + b * v ^ 2) 2) sA
  obtain ⟨a0, a2, -⟩ := sA
  obtain ⟨c0, c2, -⟩ := sC
  obtain ⟨e0, e2, -⟩ := sE
  obtain ⟨d1, -, z1, r1⟩ := q1
  obtain ⟨d2, -, z2, r2⟩ := q2
  have t1 : 1 + -1 * (b * c + -1 * a * d) * (v ^ 2 * (a + b * v ^ 2)⁻¹) * c⁻¹ = a * (c + d * v ^ 2) * (c * (a + b * v ^ 2))⁻¹ := one_add_mul_ratio_eq_quotient n2 A0 (by ring)
  have t2 : 1 + -1 * (b * e + -1 * a * f) * (v ^ 2 * (a + b * v ^ 2)⁻¹) * e⁻¹ = a * (e + f * v ^ 2) * (e * (a + b * v ^ 2))⁻¹ := one_add_mul_ratio_eq_quotient n3 A0 (by ring)
  simp only [y2, t1, t2]
  refine ⟨⟨?_, dy, ?_⟩, ⟨?_, hκ⟩, ?_, ?_⟩
  · simp only [n1, n2, n3, A0, C0, E0, rA, rC, rE, a0, c0, e0, d1, d2, r1, r2, mul_eq_zero, inv_eq_zero, neg_eq_zero, or_false, not_false_eq_true, and_self, true_and, and_true]
  · exact mul_ne_zero n1 (inv_ne_zero (mul_ne_zero A0 a0))
  · simp only [n1, n2, n3, A0, C0, E0, rA, rC, rE, a0, c0, e0, d1, d2, r1, r2, mul_eq_zero, inv_eq_zero, neg_eq_zero, or_false, not_false_eq_true, and_self, true_and, and_true, neg_ne_zero, one_ne_zero]
  · simp only [n1, n2, n3, A0, C0, E0, rA, rC, rE, a0, c0, e0, d1, d2, r1, r2, mul_eq_zero, inv_eq_zero, neg_eq_zero, or_false, not_false_eq_true, and_self, true_and, and_true, one_mul]
  · rw [← hκ]
    replace z1 := sq_mul_eq_of_sq_eq_quotient n2 A0 z1
    replace z2 := sq_mul_eq_of_sq_eq_quotient n3 A0 z2
    generalize (FieldInterpretation.real.withHeadInterpretation E).root (a * (c + d * v ^ 2) * (c * (a + b * v ^ 2))⁻¹) 2 = R1 at z1 r1 ⊢
    generalize (FieldInterpretation.real.withHeadInterpretation E).root (a * (e + f * v ^ 2) * (e * (a + b * v ^ 2))⁻¹) 2 = R2 at z2 r2 ⊢
    generalize (FieldInterpretation.real.withHeadInterpretation E).root (a + b * v ^ 2) 2 = RA at a0 a2 ⊢
    generalize (FieldInterpretation.real.withHeadInterpretation E).root (c + d * v ^ 2) 2 = RC at c0 c2 ⊢
    generalize (FieldInterpretation.real.withHeadInterpretation E).root (e + f * v ^ 2) 2 = RE at e0 e2 ⊢
    generalize (a + b * v ^ 2) = A at *
    field_simp
    linear_combination z1 - a * c2

theorem rubi01_01_02_05Rule033OneOverThreeSqrtsOfQuadraticBinomialSubstitutionAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_05Rule033OneOverThreeSqrtsOfQuadraticBinomialSubstitutionAwayFromBranchCuts.heads rubi01_01_02_05Rule033OneOverThreeSqrtsOfQuadraticBinomialSubstitutionAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_substitution_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_01_02_05Rule033OneOverThreeSqrtsOfQuadraticBinomialSubstitutionAwayFromBranchCuts.heads]) (fun E => ?_) fun E => ?_
  · have L := InterpretationLaws.complexWithHeads E
    refine branchCutsAreThin_of_varying_or_slitPlane_bases fun env hc t hF e he => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    all_goals simp only [rubi01_01_02_05Rule033OneOverThreeSqrtsOfQuadraticBinomialSubstitutionAwayFromBranchCuts] at hc hF ⊢
    all_goals read_rule at hc hF ⊢
    all_goals generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at hc hF ⊢
    · obtain ⟨n1, n2, n3⟩ := hc
      have hA := (InterpretationLawsNearPoint.complexWithHeads E).eventually_quadratic_radicand_ne_zero (hF.mono fun v h => (h.1.1.1)) n1
      have := hasNonzeroDerivativeNear_or_mem_slitPlane_linear_ratio (s := fun v => v ^ 2) (k := a) (m := c) (p := -1 * (b * c + -1 * a * d)) (a := a) (b := b) (c := c) (d := d) (x₀ := 0) (x₁ := 1) (hasNonzeroDerivativeNear_square t) n2
        (hA.mono fun v h => h.2.2) (by ring) (by ring) (by simpa using n1)
      exact ⟨this.1, this.2⟩
    · obtain ⟨n1, n2, n3⟩ := hc
      have hA := (InterpretationLawsNearPoint.complexWithHeads E).eventually_quadratic_radicand_ne_zero (hF.mono fun v h => (h.1.1.1)) n1
      have := hasNonzeroDerivativeNear_or_mem_slitPlane_linear_ratio (s := fun v => v ^ 2) (k := a) (m := e) (p := -1 * (b * e + -1 * a * f)) (a := a) (b := b) (c := e) (d := f) (x₀ := 0) (x₁ := 1) (hasNonzeroDerivativeNear_square t) n3
        (hA.mono fun v h => h.2.2) (by ring) (by ring) (by simpa using n1)
      exact ⟨this.1, this.2⟩
  refine (InterpretationLaws.complexWithHeads E).substitution_holds_with_locally_constant_factor _ (by decide) (fun ρ h => termIsDefined_and_mem_slitPlane_of_undefinedOnBranchCutsOf_pair E _ _ _ ρ h) (fun ρ => ?_) fun env hc t hF => ?_
  · rw [evalWithPowers_undefinedOnBranchCutsOf, ((InterpretationLaws.complexWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
  have L := InterpretationLaws.complexWithHeads E
  simp only [rubi01_01_02_05Rule033OneOverThreeSqrtsOfQuadraticBinomialSubstitutionAwayFromBranchCuts] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at hc hF ⊢
  obtain ⟨n1, n2, n3⟩ := hc
  have O := InterpretationLawsNearPoint.complexWithHeads E
  have hA := O.eventually_quadratic_radicand_ne_zero (hF.mono fun v h => h.1.1.1.1) n1
  have hC := O.eventually_quadratic_radicand_ne_zero (hF.mono fun v h => h.1.1.1.2) n2
  have hE := O.eventually_quadratic_radicand_ne_zero (hF.mono fun v h => h.1.1.2) n3
  have q1 : ∀ᶠ v in 𝓝 t, (FieldInterpretation.complex.withHeadInterpretation E).rootDefined (a * (c + d * v ^ 2) * (c * (a + b * v ^ 2))⁻¹) 2 ∧ a * (c + d * v ^ 2) * (c * (a + b * v ^ 2))⁻¹ ≠ 0 := hF.mono fun v h =>
    ⟨rootDefined_complex_of_mem_slitPlane E h.2.1, Complex.slitPlane_ne_zero h.2.1⟩
  have q2 : ∀ᶠ v in 𝓝 t, (FieldInterpretation.complex.withHeadInterpretation E).rootDefined (a * (e + f * v ^ 2) * (e * (a + b * v ^ 2))⁻¹) 2 ∧ a * (e + f * v ^ 2) * (e * (a + b * v ^ 2))⁻¹ ≠ 0 := hF.mono fun v h =>
    ⟨rootDefined_complex_of_mem_slitPlane E h.2.2, Complex.slitPlane_ne_zero h.2.2⟩
  have kA := (hA.self_of_nhds.1).hasDerivAt.continuousAt
  have sA := L.eventually_hasStrictDerivAt_root_comp hA
  have kC := (hC.self_of_nhds.1).hasDerivAt.continuousAt
  have sC := L.eventually_hasStrictDerivAt_root_comp hC
  have kE := (hE.self_of_nhds.1).hasDerivAt.continuousAt
  have sE := L.eventually_hasStrictDerivAt_root_comp hE
  have c1 := L.continuousAt_root_comp (u := fun v => a * (c + d * v ^ 2) * (c * (a + b * v ^ 2))⁻¹) ((continuousAt_const.mul kC).mul ((continuousAt_const.mul kA).inv₀ (mul_ne_zero n2 hA.self_of_nhds.2.2))) q1.self_of_nhds
  replace q1 := q1.mono fun v h => L.root_sq_eq_and_root_ne_zero h
  have c2 := L.continuousAt_root_comp (u := fun v => a * (e + f * v ^ 2) * (e * (a + b * v ^ 2))⁻¹) ((continuousAt_const.mul kE).mul ((continuousAt_const.mul kA).inv₀ (mul_ne_zero n3 hA.self_of_nhds.2.2))) q2.self_of_nhds
  replace q2 := q2.mono fun v h => L.root_sq_eq_and_root_ne_zero h
  have cA := sA.self_of_nhds.2.2.hasDerivAt.continuousAt
  have eA : ∀ v, (FieldInterpretation.complex.withHeadInterpretation E).root (a + b * v ^ 2) 2 = (FieldInterpretation.complex.withHeadInterpretation E).root (a + b * v ^ 2) 2 := fun _ => rfl
  have cC := sC.self_of_nhds.2.2.hasDerivAt.continuousAt
  have eC : ∀ v, (FieldInterpretation.complex.withHeadInterpretation E).root (c + d * v ^ 2) 2 = (FieldInterpretation.complex.withHeadInterpretation E).root (c + d * v ^ 2) 2 := fun _ => rfl
  have cE := sE.self_of_nhds.2.2.hasDerivAt.continuousAt
  have eE : ∀ v, (FieldInterpretation.complex.withHeadInterpretation E).root (e + f * v ^ 2) 2 = (FieldInterpretation.complex.withHeadInterpretation E).root (e + f * v ^ 2) 2 := fun _ => rfl
  have hκ := eventually_const_of_sq (κ := fun v => (FieldInterpretation.complex.withHeadInterpretation E).root (c + d * v ^ 2) 2 * (FieldInterpretation.complex.withHeadInterpretation E).root (a * (e + f * v ^ 2) * (e * (a + b * v ^ 2))⁻¹) 2 * (c * (FieldInterpretation.complex.withHeadInterpretation E).root (e + f * v ^ 2) 2 * (FieldInterpretation.complex.withHeadInterpretation E).root (a * (c + d * v ^ 2) * (c * (a + b * v ^ 2))⁻¹) 2)⁻¹) (t := t)
      (K := (c * e)⁻¹) ((cC.mul c2).mul (((continuousAt_const.mul cE).mul c1).inv₀ (mul_ne_zero (mul_ne_zero n2 sE.self_of_nhds.1) q1.self_of_nhds.2.2.2)))
      (by exact inv_ne_zero (mul_ne_zero n2 n3)) (by
    filter_upwards [hF, hA, hC, hE, sA, sC, sE, q1, q2] with v hv hA hC hE sA sC sE q1 q2
    obtain ⟨-, -, A0⟩ := hA
    obtain ⟨-, -, C0⟩ := hC
    obtain ⟨-, -, E0⟩ := hE
    simp only [mul_pow, inv_pow, sA.2.1, sC.2.1, sE.2.1, q1.2.2.1, q2.2.2.1]
    generalize (a + b * v ^ 2) = A at A0 ⊢
    generalize (c + d * v ^ 2) = C at C0 ⊢
    generalize (e + f * v ^ 2) = E at E0 ⊢
    field_simp
    try ring)
  refine ⟨(FieldInterpretation.complex.withHeadInterpretation E).root (c + d * t ^ 2) 2 * (FieldInterpretation.complex.withHeadInterpretation E).root (a * (e + f * t ^ 2) * (e * (a + b * t ^ 2))⁻¹) 2 * (c * (FieldInterpretation.complex.withHeadInterpretation E).root (e + f * t ^ 2) 2 * (FieldInterpretation.complex.withHeadInterpretation E).root (a * (c + d * t ^ 2) * (c * (a + b * t ^ 2))⁻¹) 2)⁻¹, fun v => a * ((a + b * v ^ 2) * (FieldInterpretation.complex.withHeadInterpretation E).root (a + b * v ^ 2) 2)⁻¹, ?_⟩
  filter_upwards [hF, hA, hC, hE, sA, sC, sE, q1, q2, hκ] with v hv hA hC hE sA sC sE q1 q2 hκ
  have y2 : (v * ((FieldInterpretation.complex.withHeadInterpretation E).root (a + b * v ^ 2) 2)⁻¹) ^ 2 = v ^ 2 * (a + b * v ^ 2)⁻¹ := by
    rw [mul_pow, inv_pow, sA.2.1]
  obtain ⟨-, rA, A0⟩ := hA
  obtain ⟨-, rC, C0⟩ := hC
  obtain ⟨-, rE, E0⟩ := hE
  have dy := hasStrictDerivAt_div_root_quadratic (r := fun v => (FieldInterpretation.complex.withHeadInterpretation E).root (a + b * v ^ 2) 2) sA
  obtain ⟨a0, a2, -⟩ := sA
  obtain ⟨c0, c2, -⟩ := sC
  obtain ⟨e0, e2, -⟩ := sE
  obtain ⟨d1, -, z1, r1⟩ := q1
  obtain ⟨d2, -, z2, r2⟩ := q2
  have t1 : 1 + -1 * (b * c + -1 * a * d) * (v ^ 2 * (a + b * v ^ 2)⁻¹) * c⁻¹ = a * (c + d * v ^ 2) * (c * (a + b * v ^ 2))⁻¹ := one_add_mul_ratio_eq_quotient n2 A0 (by ring)
  have t2 : 1 + -1 * (b * e + -1 * a * f) * (v ^ 2 * (a + b * v ^ 2)⁻¹) * e⁻¹ = a * (e + f * v ^ 2) * (e * (a + b * v ^ 2))⁻¹ := one_add_mul_ratio_eq_quotient n3 A0 (by ring)
  simp only [y2, t1, t2]
  refine ⟨⟨?_, dy, ?_⟩, ⟨?_, hκ⟩, ?_, ?_⟩
  · simp only [n1, n2, n3, A0, C0, E0, rA, rC, rE, a0, c0, e0, d1, d2, r1, r2, mul_eq_zero, inv_eq_zero, neg_eq_zero, or_false, not_false_eq_true, and_self, true_and, and_true]
  · exact mul_ne_zero n1 (inv_ne_zero (mul_ne_zero A0 a0))
  · simp only [n1, n2, n3, A0, C0, E0, rA, rC, rE, a0, c0, e0, d1, d2, r1, r2, mul_eq_zero, inv_eq_zero, neg_eq_zero, or_false, not_false_eq_true, and_self, true_and, and_true, neg_ne_zero, one_ne_zero]
  · simp only [n1, n2, n3, A0, C0, E0, rA, rC, rE, a0, c0, e0, d1, d2, r1, r2, mul_eq_zero, inv_eq_zero, neg_eq_zero, or_false, not_false_eq_true, and_self, true_and, and_true, one_mul]
  · rw [← hκ]
    replace z1 := sq_mul_eq_of_sq_eq_quotient n2 A0 z1
    replace z2 := sq_mul_eq_of_sq_eq_quotient n3 A0 z2
    generalize (FieldInterpretation.complex.withHeadInterpretation E).root (a * (c + d * v ^ 2) * (c * (a + b * v ^ 2))⁻¹) 2 = R1 at z1 r1 ⊢
    generalize (FieldInterpretation.complex.withHeadInterpretation E).root (a * (e + f * v ^ 2) * (e * (a + b * v ^ 2))⁻¹) 2 = R2 at z2 r2 ⊢
    generalize (FieldInterpretation.complex.withHeadInterpretation E).root (a + b * v ^ 2) 2 = RA at a0 a2 ⊢
    generalize (FieldInterpretation.complex.withHeadInterpretation E).root (c + d * v ^ 2) 2 = RC at c0 c2 ⊢
    generalize (FieldInterpretation.complex.withHeadInterpretation E).root (e + f * v ^ 2) 2 = RE at e0 e2 ⊢
    generalize (a + b * v ^ 2) = A at *
    field_simp
    linear_combination z1 - a * c2

theorem rubi01_01_02_05Rule034SqrtQuadraticBinomialOverTwoSqrtsOfQuadraticBinomialSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_05Rule034SqrtQuadraticBinomialOverTwoSqrtsOfQuadraticBinomialSubstitution.heads rubi01_01_02_05Rule034SqrtQuadraticBinomialOverTwoSqrtsOfQuadraticBinomialSubstitution .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_05Rule034SqrtQuadraticBinomialOverTwoSqrtsOfQuadraticBinomialSubstitution.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).substitution_holds_with_locally_constant_factor (fun _ => True) (by decide) (fun ρ h => ⟨((InterpretationLaws.realWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩)
    (fun ρ => ((InterpretationLaws.realWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).1) fun env hc t hF => ?_
  have L := InterpretationLaws.realWithHeads E
  simp only [rubi01_01_02_05Rule034SqrtQuadraticBinomialOverTwoSqrtsOfQuadraticBinomialSubstitution] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at hc hF ⊢
  have n1 := left_ne_zero_of_mul hc.1.ne'
  have n2 := right_ne_zero_of_mul hc.1.ne'
  have n3 := right_ne_zero_of_mul hc.2.ne'
  obtain ⟨p1, p2⟩ := hc
  have O := InterpretationLawsNearPoint.realWithHeads E
  have hA := O.eventually_quadratic_radicand_ne_zero (hF.mono fun v h => h.1) n1
  have hC := O.eventually_quadratic_radicand_ne_zero (hF.mono fun v h => h.2.1.1) n2
  have hE := O.eventually_quadratic_radicand_ne_zero (hF.mono fun v h => h.2.1.2) n3
  have q1 : ∀ᶠ v in 𝓝 t, (FieldInterpretation.real.withHeadInterpretation E).rootDefined (a * (c + d * v ^ 2) * (c * (a + b * v ^ 2))⁻¹) 2 ∧ a * (c + d * v ^ 2) * (c * (a + b * v ^ 2))⁻¹ ≠ 0 := by
    filter_upwards [hC, hA] with v h1 h2
    exact rootDefined_real_quotient_of_pos p1 (pos_of_rootDefined_real_of_ne_zero h1.2.1 h1.2.2) (pos_of_rootDefined_real_of_ne_zero h2.2.1 h2.2.2)
  have q2 : ∀ᶠ v in 𝓝 t, (FieldInterpretation.real.withHeadInterpretation E).rootDefined (a * (e + f * v ^ 2) * (e * (a + b * v ^ 2))⁻¹) 2 ∧ a * (e + f * v ^ 2) * (e * (a + b * v ^ 2))⁻¹ ≠ 0 := by
    filter_upwards [hE, hA] with v h1 h2
    exact rootDefined_real_quotient_of_pos p2 (pos_of_rootDefined_real_of_ne_zero h1.2.1 h1.2.2) (pos_of_rootDefined_real_of_ne_zero h2.2.1 h2.2.2)
  have kA := (hA.self_of_nhds.1).hasDerivAt.continuousAt
  have sA := L.eventually_hasStrictDerivAt_root_comp hA
  have kC := (hC.self_of_nhds.1).hasDerivAt.continuousAt
  have sC := L.eventually_hasStrictDerivAt_root_comp hC
  have kE := (hE.self_of_nhds.1).hasDerivAt.continuousAt
  have sE := L.eventually_hasStrictDerivAt_root_comp hE
  have c1 := L.continuousAt_root_comp (u := fun v => a * (c + d * v ^ 2) * (c * (a + b * v ^ 2))⁻¹) ((continuousAt_const.mul kC).mul ((continuousAt_const.mul kA).inv₀ (mul_ne_zero n2 hA.self_of_nhds.2.2))) q1.self_of_nhds
  replace q1 := q1.mono fun v h => L.root_sq_eq_and_root_ne_zero h
  have c2 := L.continuousAt_root_comp (u := fun v => a * (e + f * v ^ 2) * (e * (a + b * v ^ 2))⁻¹) ((continuousAt_const.mul kE).mul ((continuousAt_const.mul kA).inv₀ (mul_ne_zero n3 hA.self_of_nhds.2.2))) q2.self_of_nhds
  replace q2 := q2.mono fun v h => L.root_sq_eq_and_root_ne_zero h
  have cA := sA.self_of_nhds.2.2.hasDerivAt.continuousAt
  have eA : ∀ v, (FieldInterpretation.real.withHeadInterpretation E).root (a + b * v ^ 2) 2 = (FieldInterpretation.real.withHeadInterpretation E).root (a + b * v ^ 2) 2 := fun _ => rfl
  have cC := sC.self_of_nhds.2.2.hasDerivAt.continuousAt
  have eC : ∀ v, (FieldInterpretation.real.withHeadInterpretation E).root (c + d * v ^ 2) 2 = (FieldInterpretation.real.withHeadInterpretation E).root (c + d * v ^ 2) 2 := fun _ => rfl
  have cE := sE.self_of_nhds.2.2.hasDerivAt.continuousAt
  have eE : ∀ v, (FieldInterpretation.real.withHeadInterpretation E).root (e + f * v ^ 2) 2 = (FieldInterpretation.real.withHeadInterpretation E).root (e + f * v ^ 2) 2 := fun _ => rfl
  have hκ := eventually_const_of_sq (κ := fun v => a * (FieldInterpretation.real.withHeadInterpretation E).root (c + d * v ^ 2) 2 * (FieldInterpretation.real.withHeadInterpretation E).root (a * (e + f * v ^ 2) * (e * (a + b * v ^ 2))⁻¹) 2 * (c * (FieldInterpretation.real.withHeadInterpretation E).root (e + f * v ^ 2) 2 * (FieldInterpretation.real.withHeadInterpretation E).root (a * (c + d * v ^ 2) * (c * (a + b * v ^ 2))⁻¹) 2)⁻¹) (t := t)
      (K := a ^ 2 * (c * e)⁻¹) (((continuousAt_const.mul cC).mul c2).mul (((continuousAt_const.mul cE).mul c1).inv₀ (mul_ne_zero (mul_ne_zero n2 sE.self_of_nhds.1) q1.self_of_nhds.2.2.2)))
      (by exact mul_ne_zero (pow_ne_zero 2 n1) (inv_ne_zero (mul_ne_zero n2 n3))) (by
    filter_upwards [hF, hA, hC, hE, sA, sC, sE, q1, q2] with v hv hA hC hE sA sC sE q1 q2
    obtain ⟨-, -, A0⟩ := hA
    obtain ⟨-, -, C0⟩ := hC
    obtain ⟨-, -, E0⟩ := hE
    simp only [mul_pow, inv_pow, sA.2.1, sC.2.1, sE.2.1, q1.2.2.1, q2.2.2.1]
    generalize (a + b * v ^ 2) = A at A0 ⊢
    generalize (c + d * v ^ 2) = C at C0 ⊢
    generalize (e + f * v ^ 2) = E at E0 ⊢
    field_simp
    try ring)
  refine ⟨a * (FieldInterpretation.real.withHeadInterpretation E).root (c + d * t ^ 2) 2 * (FieldInterpretation.real.withHeadInterpretation E).root (a * (e + f * t ^ 2) * (e * (a + b * t ^ 2))⁻¹) 2 * (c * (FieldInterpretation.real.withHeadInterpretation E).root (e + f * t ^ 2) 2 * (FieldInterpretation.real.withHeadInterpretation E).root (a * (c + d * t ^ 2) * (c * (a + b * t ^ 2))⁻¹) 2)⁻¹, fun v => a * ((a + b * v ^ 2) * (FieldInterpretation.real.withHeadInterpretation E).root (a + b * v ^ 2) 2)⁻¹, ?_⟩
  filter_upwards [hF, hA, hC, hE, sA, sC, sE, q1, q2, hκ] with v hv hA hC hE sA sC sE q1 q2 hκ
  have y2 : (v * ((FieldInterpretation.real.withHeadInterpretation E).root (a + b * v ^ 2) 2)⁻¹) ^ 2 = v ^ 2 * (a + b * v ^ 2)⁻¹ := by
    rw [mul_pow, inv_pow, sA.2.1]
  obtain ⟨-, rA, A0⟩ := hA
  obtain ⟨-, rC, C0⟩ := hC
  obtain ⟨-, rE, E0⟩ := hE
  have dy := hasStrictDerivAt_div_root_quadratic (r := fun v => (FieldInterpretation.real.withHeadInterpretation E).root (a + b * v ^ 2) 2) sA
  obtain ⟨a0, a2, -⟩ := sA
  obtain ⟨c0, c2, -⟩ := sC
  obtain ⟨e0, e2, -⟩ := sE
  obtain ⟨d1, -, z1, r1⟩ := q1
  obtain ⟨d2, -, z2, r2⟩ := q2
  have t1 : 1 + -1 * (b * c + -1 * a * d) * (v ^ 2 * (a + b * v ^ 2)⁻¹) * c⁻¹ = a * (c + d * v ^ 2) * (c * (a + b * v ^ 2))⁻¹ := one_add_mul_ratio_eq_quotient n2 A0 (by ring)
  have t2 : 1 + -1 * (b * e + -1 * a * f) * (v ^ 2 * (a + b * v ^ 2)⁻¹) * e⁻¹ = a * (e + f * v ^ 2) * (e * (a + b * v ^ 2))⁻¹ := one_add_mul_ratio_eq_quotient n3 A0 (by ring)
  have sl : 1 + -1 * b * (v ^ 2 * (a + b * v ^ 2)⁻¹) = a * (a + b * v ^ 2)⁻¹ := by field_simp; ring
  have sn := mul_ne_zero n1 (inv_ne_zero A0)
  simp only [y2, t1, t2, sl]
  refine ⟨⟨?_, dy, ?_⟩, ⟨?_, hκ⟩, ?_, ?_⟩
  · simp only [n1, n2, n3, A0, C0, E0, rA, rC, rE, a0, c0, e0, d1, d2, r1, r2, sn, mul_eq_zero, inv_eq_zero, neg_eq_zero, or_false, not_false_eq_true, and_self, true_and, and_true]
  · exact mul_ne_zero n1 (inv_ne_zero (mul_ne_zero A0 a0))
  · simp only [n1, n2, n3, A0, C0, E0, rA, rC, rE, a0, c0, e0, d1, d2, r1, r2, sn, mul_eq_zero, inv_eq_zero, neg_eq_zero, or_false, not_false_eq_true, and_self, true_and, and_true, neg_ne_zero, one_ne_zero]
  · simp only [n1, n2, n3, A0, C0, E0, rA, rC, rE, a0, c0, e0, d1, d2, r1, r2, sn, mul_eq_zero, inv_eq_zero, neg_eq_zero, or_false, not_false_eq_true, and_self, true_and, and_true, one_mul]
  · rw [← hκ]
    replace z1 := sq_mul_eq_of_sq_eq_quotient n2 A0 z1
    replace z2 := sq_mul_eq_of_sq_eq_quotient n3 A0 z2
    generalize (FieldInterpretation.real.withHeadInterpretation E).root (a * (c + d * v ^ 2) * (c * (a + b * v ^ 2))⁻¹) 2 = R1 at z1 r1 ⊢
    generalize (FieldInterpretation.real.withHeadInterpretation E).root (a * (e + f * v ^ 2) * (e * (a + b * v ^ 2))⁻¹) 2 = R2 at z2 r2 ⊢
    generalize (FieldInterpretation.real.withHeadInterpretation E).root (a + b * v ^ 2) 2 = RA at a0 a2 ⊢
    generalize (FieldInterpretation.real.withHeadInterpretation E).root (c + d * v ^ 2) 2 = RC at c0 c2 ⊢
    generalize (FieldInterpretation.real.withHeadInterpretation E).root (e + f * v ^ 2) 2 = RE at e0 e2 ⊢
    generalize (a + b * v ^ 2) = A at *
    field_simp
    linear_combination z1 - a * c2 + c * R1 ^ 2 * a2

theorem rubi01_01_02_05Rule034SqrtQuadraticBinomialOverTwoSqrtsOfQuadraticBinomialSubstitutionAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_05Rule034SqrtQuadraticBinomialOverTwoSqrtsOfQuadraticBinomialSubstitutionAwayFromBranchCuts.heads rubi01_01_02_05Rule034SqrtQuadraticBinomialOverTwoSqrtsOfQuadraticBinomialSubstitutionAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_substitution_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_01_02_05Rule034SqrtQuadraticBinomialOverTwoSqrtsOfQuadraticBinomialSubstitutionAwayFromBranchCuts.heads]) (fun E => ?_) fun E => ?_
  · have L := InterpretationLaws.complexWithHeads E
    refine branchCutsAreThin_of_varying_or_slitPlane_bases fun env hc t hF e he => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    all_goals simp only [rubi01_01_02_05Rule034SqrtQuadraticBinomialOverTwoSqrtsOfQuadraticBinomialSubstitutionAwayFromBranchCuts] at hc hF ⊢
    all_goals read_rule at hc hF ⊢
    all_goals generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at hc hF ⊢
    · obtain ⟨n1, n2, n3⟩ := hc
      have hA := (InterpretationLawsNearPoint.complexWithHeads E).eventually_quadratic_radicand_ne_zero (hF.mono fun v h => (h.1)) n1
      have := hasNonzeroDerivativeNear_or_mem_slitPlane_linear_ratio (s := fun v => v ^ 2) (k := a) (m := c) (p := -1 * (b * c + -1 * a * d)) (a := a) (b := b) (c := c) (d := d) (x₀ := 0) (x₁ := 1) (hasNonzeroDerivativeNear_square t) n2
        (hA.mono fun v h => h.2.2) (by ring) (by ring) (by simpa using n1)
      exact ⟨this.1, this.2⟩
    · obtain ⟨n1, n2, n3⟩ := hc
      have hA := (InterpretationLawsNearPoint.complexWithHeads E).eventually_quadratic_radicand_ne_zero (hF.mono fun v h => (h.1)) n1
      have := hasNonzeroDerivativeNear_or_mem_slitPlane_linear_ratio (s := fun v => v ^ 2) (k := a) (m := e) (p := -1 * (b * e + -1 * a * f)) (a := a) (b := b) (c := e) (d := f) (x₀ := 0) (x₁ := 1) (hasNonzeroDerivativeNear_square t) n3
        (hA.mono fun v h => h.2.2) (by ring) (by ring) (by simpa using n1)
      exact ⟨this.1, this.2⟩
  refine (InterpretationLaws.complexWithHeads E).substitution_holds_with_locally_constant_factor _ (by decide) (fun ρ h => termIsDefined_and_mem_slitPlane_of_undefinedOnBranchCutsOf_pair E _ _ _ ρ h) (fun ρ => ?_) fun env hc t hF => ?_
  · rw [evalWithPowers_undefinedOnBranchCutsOf, ((InterpretationLaws.complexWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
  have L := InterpretationLaws.complexWithHeads E
  simp only [rubi01_01_02_05Rule034SqrtQuadraticBinomialOverTwoSqrtsOfQuadraticBinomialSubstitutionAwayFromBranchCuts] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at hc hF ⊢
  obtain ⟨n1, n2, n3⟩ := hc
  have O := InterpretationLawsNearPoint.complexWithHeads E
  have hA := O.eventually_quadratic_radicand_ne_zero (hF.mono fun v h => h.1.1) n1
  have hC := O.eventually_quadratic_radicand_ne_zero (hF.mono fun v h => h.1.2.1.1) n2
  have hE := O.eventually_quadratic_radicand_ne_zero (hF.mono fun v h => h.1.2.1.2) n3
  have q1 : ∀ᶠ v in 𝓝 t, (FieldInterpretation.complex.withHeadInterpretation E).rootDefined (a * (c + d * v ^ 2) * (c * (a + b * v ^ 2))⁻¹) 2 ∧ a * (c + d * v ^ 2) * (c * (a + b * v ^ 2))⁻¹ ≠ 0 := hF.mono fun v h =>
    ⟨rootDefined_complex_of_mem_slitPlane E h.2.1, Complex.slitPlane_ne_zero h.2.1⟩
  have q2 : ∀ᶠ v in 𝓝 t, (FieldInterpretation.complex.withHeadInterpretation E).rootDefined (a * (e + f * v ^ 2) * (e * (a + b * v ^ 2))⁻¹) 2 ∧ a * (e + f * v ^ 2) * (e * (a + b * v ^ 2))⁻¹ ≠ 0 := hF.mono fun v h =>
    ⟨rootDefined_complex_of_mem_slitPlane E h.2.2, Complex.slitPlane_ne_zero h.2.2⟩
  have kA := (hA.self_of_nhds.1).hasDerivAt.continuousAt
  have sA := L.eventually_hasStrictDerivAt_root_comp hA
  have kC := (hC.self_of_nhds.1).hasDerivAt.continuousAt
  have sC := L.eventually_hasStrictDerivAt_root_comp hC
  have kE := (hE.self_of_nhds.1).hasDerivAt.continuousAt
  have sE := L.eventually_hasStrictDerivAt_root_comp hE
  have c1 := L.continuousAt_root_comp (u := fun v => a * (c + d * v ^ 2) * (c * (a + b * v ^ 2))⁻¹) ((continuousAt_const.mul kC).mul ((continuousAt_const.mul kA).inv₀ (mul_ne_zero n2 hA.self_of_nhds.2.2))) q1.self_of_nhds
  replace q1 := q1.mono fun v h => L.root_sq_eq_and_root_ne_zero h
  have c2 := L.continuousAt_root_comp (u := fun v => a * (e + f * v ^ 2) * (e * (a + b * v ^ 2))⁻¹) ((continuousAt_const.mul kE).mul ((continuousAt_const.mul kA).inv₀ (mul_ne_zero n3 hA.self_of_nhds.2.2))) q2.self_of_nhds
  replace q2 := q2.mono fun v h => L.root_sq_eq_and_root_ne_zero h
  have cA := sA.self_of_nhds.2.2.hasDerivAt.continuousAt
  have eA : ∀ v, (FieldInterpretation.complex.withHeadInterpretation E).root (a + b * v ^ 2) 2 = (FieldInterpretation.complex.withHeadInterpretation E).root (a + b * v ^ 2) 2 := fun _ => rfl
  have cC := sC.self_of_nhds.2.2.hasDerivAt.continuousAt
  have eC : ∀ v, (FieldInterpretation.complex.withHeadInterpretation E).root (c + d * v ^ 2) 2 = (FieldInterpretation.complex.withHeadInterpretation E).root (c + d * v ^ 2) 2 := fun _ => rfl
  have cE := sE.self_of_nhds.2.2.hasDerivAt.continuousAt
  have eE : ∀ v, (FieldInterpretation.complex.withHeadInterpretation E).root (e + f * v ^ 2) 2 = (FieldInterpretation.complex.withHeadInterpretation E).root (e + f * v ^ 2) 2 := fun _ => rfl
  have hκ := eventually_const_of_sq (κ := fun v => a * (FieldInterpretation.complex.withHeadInterpretation E).root (c + d * v ^ 2) 2 * (FieldInterpretation.complex.withHeadInterpretation E).root (a * (e + f * v ^ 2) * (e * (a + b * v ^ 2))⁻¹) 2 * (c * (FieldInterpretation.complex.withHeadInterpretation E).root (e + f * v ^ 2) 2 * (FieldInterpretation.complex.withHeadInterpretation E).root (a * (c + d * v ^ 2) * (c * (a + b * v ^ 2))⁻¹) 2)⁻¹) (t := t)
      (K := a ^ 2 * (c * e)⁻¹) (((continuousAt_const.mul cC).mul c2).mul (((continuousAt_const.mul cE).mul c1).inv₀ (mul_ne_zero (mul_ne_zero n2 sE.self_of_nhds.1) q1.self_of_nhds.2.2.2)))
      (by exact mul_ne_zero (pow_ne_zero 2 n1) (inv_ne_zero (mul_ne_zero n2 n3))) (by
    filter_upwards [hF, hA, hC, hE, sA, sC, sE, q1, q2] with v hv hA hC hE sA sC sE q1 q2
    obtain ⟨-, -, A0⟩ := hA
    obtain ⟨-, -, C0⟩ := hC
    obtain ⟨-, -, E0⟩ := hE
    simp only [mul_pow, inv_pow, sA.2.1, sC.2.1, sE.2.1, q1.2.2.1, q2.2.2.1]
    generalize (a + b * v ^ 2) = A at A0 ⊢
    generalize (c + d * v ^ 2) = C at C0 ⊢
    generalize (e + f * v ^ 2) = E at E0 ⊢
    field_simp
    try ring)
  refine ⟨a * (FieldInterpretation.complex.withHeadInterpretation E).root (c + d * t ^ 2) 2 * (FieldInterpretation.complex.withHeadInterpretation E).root (a * (e + f * t ^ 2) * (e * (a + b * t ^ 2))⁻¹) 2 * (c * (FieldInterpretation.complex.withHeadInterpretation E).root (e + f * t ^ 2) 2 * (FieldInterpretation.complex.withHeadInterpretation E).root (a * (c + d * t ^ 2) * (c * (a + b * t ^ 2))⁻¹) 2)⁻¹, fun v => a * ((a + b * v ^ 2) * (FieldInterpretation.complex.withHeadInterpretation E).root (a + b * v ^ 2) 2)⁻¹, ?_⟩
  filter_upwards [hF, hA, hC, hE, sA, sC, sE, q1, q2, hκ] with v hv hA hC hE sA sC sE q1 q2 hκ
  have y2 : (v * ((FieldInterpretation.complex.withHeadInterpretation E).root (a + b * v ^ 2) 2)⁻¹) ^ 2 = v ^ 2 * (a + b * v ^ 2)⁻¹ := by
    rw [mul_pow, inv_pow, sA.2.1]
  obtain ⟨-, rA, A0⟩ := hA
  obtain ⟨-, rC, C0⟩ := hC
  obtain ⟨-, rE, E0⟩ := hE
  have dy := hasStrictDerivAt_div_root_quadratic (r := fun v => (FieldInterpretation.complex.withHeadInterpretation E).root (a + b * v ^ 2) 2) sA
  obtain ⟨a0, a2, -⟩ := sA
  obtain ⟨c0, c2, -⟩ := sC
  obtain ⟨e0, e2, -⟩ := sE
  obtain ⟨d1, -, z1, r1⟩ := q1
  obtain ⟨d2, -, z2, r2⟩ := q2
  have t1 : 1 + -1 * (b * c + -1 * a * d) * (v ^ 2 * (a + b * v ^ 2)⁻¹) * c⁻¹ = a * (c + d * v ^ 2) * (c * (a + b * v ^ 2))⁻¹ := one_add_mul_ratio_eq_quotient n2 A0 (by ring)
  have t2 : 1 + -1 * (b * e + -1 * a * f) * (v ^ 2 * (a + b * v ^ 2)⁻¹) * e⁻¹ = a * (e + f * v ^ 2) * (e * (a + b * v ^ 2))⁻¹ := one_add_mul_ratio_eq_quotient n3 A0 (by ring)
  have sl : 1 + -1 * b * (v ^ 2 * (a + b * v ^ 2)⁻¹) = a * (a + b * v ^ 2)⁻¹ := by field_simp; ring
  have sn := mul_ne_zero n1 (inv_ne_zero A0)
  simp only [y2, t1, t2, sl]
  refine ⟨⟨?_, dy, ?_⟩, ⟨?_, hκ⟩, ?_, ?_⟩
  · simp only [n1, n2, n3, A0, C0, E0, rA, rC, rE, a0, c0, e0, d1, d2, r1, r2, sn, mul_eq_zero, inv_eq_zero, neg_eq_zero, or_false, not_false_eq_true, and_self, true_and, and_true]
  · exact mul_ne_zero n1 (inv_ne_zero (mul_ne_zero A0 a0))
  · simp only [n1, n2, n3, A0, C0, E0, rA, rC, rE, a0, c0, e0, d1, d2, r1, r2, sn, mul_eq_zero, inv_eq_zero, neg_eq_zero, or_false, not_false_eq_true, and_self, true_and, and_true, neg_ne_zero, one_ne_zero]
  · simp only [n1, n2, n3, A0, C0, E0, rA, rC, rE, a0, c0, e0, d1, d2, r1, r2, sn, mul_eq_zero, inv_eq_zero, neg_eq_zero, or_false, not_false_eq_true, and_self, true_and, and_true, one_mul]
  · rw [← hκ]
    replace z1 := sq_mul_eq_of_sq_eq_quotient n2 A0 z1
    replace z2 := sq_mul_eq_of_sq_eq_quotient n3 A0 z2
    generalize (FieldInterpretation.complex.withHeadInterpretation E).root (a * (c + d * v ^ 2) * (c * (a + b * v ^ 2))⁻¹) 2 = R1 at z1 r1 ⊢
    generalize (FieldInterpretation.complex.withHeadInterpretation E).root (a * (e + f * v ^ 2) * (e * (a + b * v ^ 2))⁻¹) 2 = R2 at z2 r2 ⊢
    generalize (FieldInterpretation.complex.withHeadInterpretation E).root (a + b * v ^ 2) 2 = RA at a0 a2 ⊢
    generalize (FieldInterpretation.complex.withHeadInterpretation E).root (c + d * v ^ 2) 2 = RC at c0 c2 ⊢
    generalize (FieldInterpretation.complex.withHeadInterpretation E).root (e + f * v ^ 2) 2 = RE at e0 e2 ⊢
    generalize (a + b * v ^ 2) = A at *
    field_simp
    linear_combination z1 - a * c2 + c * R1 ^ 2 * a2

theorem rubi01_01_02_05Rule035ThreeQuadraticBinomialPowersSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_05Rule035ThreeQuadraticBinomialPowersSubstitution.heads rubi01_01_02_05Rule035ThreeQuadraticBinomialPowersSubstitution .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_05Rule035ThreeQuadraticBinomialPowersSubstitution.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).substitution_holds_with_locally_constant_factor (fun _ => True) (by decide) (fun ρ h => ⟨((InterpretationLaws.realWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩)
    (fun ρ => ((InterpretationLaws.realWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).1) fun env hc t hF => ?_
  have L := InterpretationLaws.realWithHeads E
  simp only [rubi01_01_02_05Rule035ThreeQuadraticBinomialPowersSubstitution] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at hc hF ⊢
  have n1 := left_ne_zero_of_mul hc.1.ne'
  have n2 := right_ne_zero_of_mul hc.1.ne'
  have n3 := right_ne_zero_of_mul hc.2.ne'
  obtain ⟨p1, p2⟩ := hc
  have O := InterpretationLawsNearPoint.realWithHeads E
  have hA := O.eventually_quadratic_radicand_ne_zero (hF.mono fun v h => (L.pow_three_halves_eq_mul_root h.2.1.1).1) n1
  have hC := O.eventually_quadratic_radicand_ne_zero (hF.mono fun v h => h.1) n2
  have hE := O.eventually_quadratic_radicand_ne_zero (hF.mono fun v h => h.2.1.2) n3
  have q1 : ∀ᶠ v in 𝓝 t, (FieldInterpretation.real.withHeadInterpretation E).rootDefined (a * (c + d * v ^ 2) * (c * (a + b * v ^ 2))⁻¹) 2 ∧ a * (c + d * v ^ 2) * (c * (a + b * v ^ 2))⁻¹ ≠ 0 := by
    filter_upwards [hC, hA] with v h1 h2
    exact rootDefined_real_quotient_of_pos p1 (pos_of_rootDefined_real_of_ne_zero h1.2.1 h1.2.2) (pos_of_rootDefined_real_of_ne_zero h2.2.1 h2.2.2)
  have q2 : ∀ᶠ v in 𝓝 t, (FieldInterpretation.real.withHeadInterpretation E).rootDefined (a * (e + f * v ^ 2) * (e * (a + b * v ^ 2))⁻¹) 2 ∧ a * (e + f * v ^ 2) * (e * (a + b * v ^ 2))⁻¹ ≠ 0 := by
    filter_upwards [hE, hA] with v h1 h2
    exact rootDefined_real_quotient_of_pos p2 (pos_of_rootDefined_real_of_ne_zero h1.2.1 h1.2.2) (pos_of_rootDefined_real_of_ne_zero h2.2.1 h2.2.2)
  have kA := (hA.self_of_nhds.1).hasDerivAt.continuousAt
  have sA := L.eventually_hasStrictDerivAt_root_comp hA
  have kC := (hC.self_of_nhds.1).hasDerivAt.continuousAt
  have sC := L.eventually_hasStrictDerivAt_root_comp hC
  have kE := (hE.self_of_nhds.1).hasDerivAt.continuousAt
  have sE := L.eventually_hasStrictDerivAt_root_comp hE
  have c1 := L.continuousAt_root_comp (u := fun v => a * (c + d * v ^ 2) * (c * (a + b * v ^ 2))⁻¹) ((continuousAt_const.mul kC).mul ((continuousAt_const.mul kA).inv₀ (mul_ne_zero n2 hA.self_of_nhds.2.2))) q1.self_of_nhds
  replace q1 := q1.mono fun v h => L.root_sq_eq_and_root_ne_zero h
  have c2 := L.continuousAt_root_comp (u := fun v => a * (e + f * v ^ 2) * (e * (a + b * v ^ 2))⁻¹) ((continuousAt_const.mul kE).mul ((continuousAt_const.mul kA).inv₀ (mul_ne_zero n3 hA.self_of_nhds.2.2))) q2.self_of_nhds
  replace q2 := q2.mono fun v h => L.root_sq_eq_and_root_ne_zero h
  have cA := sA.self_of_nhds.2.2.hasDerivAt.continuousAt
  have eA : ∀ v, (FieldInterpretation.real.withHeadInterpretation E).root (a + b * v ^ 2) 2 = (FieldInterpretation.real.withHeadInterpretation E).root (a + b * v ^ 2) 2 := fun _ => rfl
  have cC := sC.self_of_nhds.2.2.hasDerivAt.continuousAt
  have eC : ∀ v, (FieldInterpretation.real.withHeadInterpretation E).root (c + d * v ^ 2) 2 = (FieldInterpretation.real.withHeadInterpretation E).root (c + d * v ^ 2) 2 := fun _ => rfl
  have cE := sE.self_of_nhds.2.2.hasDerivAt.continuousAt
  have eE : ∀ v, (FieldInterpretation.real.withHeadInterpretation E).root (e + f * v ^ 2) 2 = (FieldInterpretation.real.withHeadInterpretation E).root (e + f * v ^ 2) 2 := fun _ => rfl
  have hκ := eventually_const_of_sq (κ := fun v => (FieldInterpretation.real.withHeadInterpretation E).root (c + d * v ^ 2) 2 * (FieldInterpretation.real.withHeadInterpretation E).root (a * (e + f * v ^ 2) * (e * (a + b * v ^ 2))⁻¹) 2 * (a * (FieldInterpretation.real.withHeadInterpretation E).root (e + f * v ^ 2) 2 * (FieldInterpretation.real.withHeadInterpretation E).root (a * (c + d * v ^ 2) * (c * (a + b * v ^ 2))⁻¹) 2)⁻¹) (t := t)
      (K := c * (a ^ 2 * e)⁻¹) ((cC.mul c2).mul (((continuousAt_const.mul cE).mul c1).inv₀ (mul_ne_zero (mul_ne_zero n1 sE.self_of_nhds.1) q1.self_of_nhds.2.2.2)))
      (by exact mul_ne_zero n2 (inv_ne_zero (mul_ne_zero (pow_ne_zero 2 n1) n3))) (by
    filter_upwards [hF, hA, hC, hE, sA, sC, sE, q1, q2] with v hv hA hC hE sA sC sE q1 q2
    obtain ⟨-, -, A0⟩ := hA
    obtain ⟨-, -, C0⟩ := hC
    obtain ⟨-, -, E0⟩ := hE
    simp only [mul_pow, inv_pow, sA.2.1, sC.2.1, sE.2.1, q1.2.2.1, q2.2.2.1]
    generalize (a + b * v ^ 2) = A at A0 ⊢
    generalize (c + d * v ^ 2) = C at C0 ⊢
    generalize (e + f * v ^ 2) = E at E0 ⊢
    field_simp
    try ring)
  refine ⟨(FieldInterpretation.real.withHeadInterpretation E).root (c + d * t ^ 2) 2 * (FieldInterpretation.real.withHeadInterpretation E).root (a * (e + f * t ^ 2) * (e * (a + b * t ^ 2))⁻¹) 2 * (a * (FieldInterpretation.real.withHeadInterpretation E).root (e + f * t ^ 2) 2 * (FieldInterpretation.real.withHeadInterpretation E).root (a * (c + d * t ^ 2) * (c * (a + b * t ^ 2))⁻¹) 2)⁻¹, fun v => a * ((a + b * v ^ 2) * (FieldInterpretation.real.withHeadInterpretation E).root (a + b * v ^ 2) 2)⁻¹, ?_⟩
  filter_upwards [hF, hA, hC, hE, sA, sC, sE, q1, q2, hκ] with v hv hA hC hE sA sC sE q1 q2 hκ
  have y2 : (v * ((FieldInterpretation.real.withHeadInterpretation E).root (a + b * v ^ 2) 2)⁻¹) ^ 2 = v ^ 2 * (a + b * v ^ 2)⁻¹ := by
    rw [mul_pow, inv_pow, sA.2.1]
  obtain ⟨-, rA, A0⟩ := hA
  obtain ⟨-, rC, C0⟩ := hC
  obtain ⟨-, rE, E0⟩ := hE
  have dy := hasStrictDerivAt_div_root_quadratic (r := fun v => (FieldInterpretation.real.withHeadInterpretation E).root (a + b * v ^ 2) 2) sA
  obtain ⟨a0, a2, -⟩ := sA
  obtain ⟨c0, c2, -⟩ := sC
  obtain ⟨e0, e2, -⟩ := sE
  obtain ⟨d1, -, z1, r1⟩ := q1
  obtain ⟨d2, -, z2, r2⟩ := q2
  have t1 : 1 + -1 * (b * c + -1 * a * d) * (v ^ 2 * (a + b * v ^ 2)⁻¹) * c⁻¹ = a * (c + d * v ^ 2) * (c * (a + b * v ^ 2))⁻¹ := one_add_mul_ratio_eq_quotient n2 A0 (by ring)
  have t2 : 1 + -1 * (b * e + -1 * a * f) * (v ^ 2 * (a + b * v ^ 2)⁻¹) * e⁻¹ = a * (e + f * v ^ 2) * (e * (a + b * v ^ 2))⁻¹ := one_add_mul_ratio_eq_quotient n3 A0 (by ring)
  obtain ⟨-, p3, p4, p5⟩ := L.pow_three_halves_eq_mul_root hv.2.1.1
  simp only [y2, t1, t2]
  refine ⟨⟨?_, dy, ?_⟩, ⟨?_, hκ⟩, ?_, ?_⟩
  · simp only [n1, n2, n3, A0, C0, E0, rA, rC, rE, a0, c0, e0, d1, d2, r1, r2, mul_eq_zero, inv_eq_zero, neg_eq_zero, or_false, not_false_eq_true, and_self, true_and, and_true, p3, p5]
  · exact mul_ne_zero n1 (inv_ne_zero (mul_ne_zero A0 a0))
  · simp only [n1, n2, n3, A0, C0, E0, rA, rC, rE, a0, c0, e0, d1, d2, r1, r2, mul_eq_zero, inv_eq_zero, neg_eq_zero, or_false, not_false_eq_true, and_self, true_and, and_true, p3, p5, neg_ne_zero, one_ne_zero]
  · simp only [n1, n2, n3, A0, C0, E0, rA, rC, rE, a0, c0, e0, d1, d2, r1, r2, mul_eq_zero, inv_eq_zero, neg_eq_zero, or_false, not_false_eq_true, and_self, true_and, and_true, p3, p5, one_mul]
  · rw [← hκ, p4]
    replace z1 := sq_mul_eq_of_sq_eq_quotient n2 A0 z1
    replace z2 := sq_mul_eq_of_sq_eq_quotient n3 A0 z2
    generalize (FieldInterpretation.real.withHeadInterpretation E).root (a * (c + d * v ^ 2) * (c * (a + b * v ^ 2))⁻¹) 2 = R1 at z1 r1 ⊢
    generalize (FieldInterpretation.real.withHeadInterpretation E).root (a * (e + f * v ^ 2) * (e * (a + b * v ^ 2))⁻¹) 2 = R2 at z2 r2 ⊢
    generalize (FieldInterpretation.real.withHeadInterpretation E).root (a + b * v ^ 2) 2 = RA at a0 a2 ⊢
    generalize (FieldInterpretation.real.withHeadInterpretation E).root (c + d * v ^ 2) 2 = RC at c0 c2 ⊢
    generalize (FieldInterpretation.real.withHeadInterpretation E).root (e + f * v ^ 2) 2 = RE at e0 e2 ⊢
    generalize (a + b * v ^ 2) = A at *
    field_simp
    done

theorem rubi01_01_02_05Rule035ThreeQuadraticBinomialPowersSubstitutionAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_05Rule035ThreeQuadraticBinomialPowersSubstitutionAwayFromBranchCuts.heads rubi01_01_02_05Rule035ThreeQuadraticBinomialPowersSubstitutionAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_substitution_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_01_02_05Rule035ThreeQuadraticBinomialPowersSubstitutionAwayFromBranchCuts.heads]) (fun E => ?_) fun E => ?_
  · have L := InterpretationLaws.complexWithHeads E
    refine branchCutsAreThin_of_varying_or_slitPlane_bases fun env hc t hF e he => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    all_goals simp only [rubi01_01_02_05Rule035ThreeQuadraticBinomialPowersSubstitutionAwayFromBranchCuts] at hc hF ⊢
    all_goals read_rule at hc hF ⊢
    all_goals generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at hc hF ⊢
    · obtain ⟨n1, n2, n3⟩ := hc
      have hA := (InterpretationLawsNearPoint.complexWithHeads E).eventually_quadratic_radicand_ne_zero (hF.mono fun v h => (L.pow_three_halves_eq_mul_root h.2.1.1).1) n1
      have := hasNonzeroDerivativeNear_or_mem_slitPlane_linear_ratio (s := fun v => v ^ 2) (k := a) (m := c) (p := -1 * (b * c + -1 * a * d)) (a := a) (b := b) (c := c) (d := d) (x₀ := 0) (x₁ := 1) (hasNonzeroDerivativeNear_square t) n2
        (hA.mono fun v h => h.2.2) (by ring) (by ring) (by simpa using n1)
      exact ⟨this.1, this.2⟩
    · obtain ⟨n1, n2, n3⟩ := hc
      have hA := (InterpretationLawsNearPoint.complexWithHeads E).eventually_quadratic_radicand_ne_zero (hF.mono fun v h => (L.pow_three_halves_eq_mul_root h.2.1.1).1) n1
      have := hasNonzeroDerivativeNear_or_mem_slitPlane_linear_ratio (s := fun v => v ^ 2) (k := a) (m := e) (p := -1 * (b * e + -1 * a * f)) (a := a) (b := b) (c := e) (d := f) (x₀ := 0) (x₁ := 1) (hasNonzeroDerivativeNear_square t) n3
        (hA.mono fun v h => h.2.2) (by ring) (by ring) (by simpa using n1)
      exact ⟨this.1, this.2⟩
  refine (InterpretationLaws.complexWithHeads E).substitution_holds_with_locally_constant_factor _ (by decide) (fun ρ h => termIsDefined_and_mem_slitPlane_of_undefinedOnBranchCutsOf_pair E _ _ _ ρ h) (fun ρ => ?_) fun env hc t hF => ?_
  · rw [evalWithPowers_undefinedOnBranchCutsOf, ((InterpretationLaws.complexWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
  have L := InterpretationLaws.complexWithHeads E
  simp only [rubi01_01_02_05Rule035ThreeQuadraticBinomialPowersSubstitutionAwayFromBranchCuts] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at hc hF ⊢
  obtain ⟨n1, n2, n3⟩ := hc
  have O := InterpretationLawsNearPoint.complexWithHeads E
  have hA := O.eventually_quadratic_radicand_ne_zero (hF.mono fun v h => (L.pow_three_halves_eq_mul_root h.1.2.1.1).1) n1
  have hC := O.eventually_quadratic_radicand_ne_zero (hF.mono fun v h => h.1.1) n2
  have hE := O.eventually_quadratic_radicand_ne_zero (hF.mono fun v h => h.1.2.1.2) n3
  have q1 : ∀ᶠ v in 𝓝 t, (FieldInterpretation.complex.withHeadInterpretation E).rootDefined (a * (c + d * v ^ 2) * (c * (a + b * v ^ 2))⁻¹) 2 ∧ a * (c + d * v ^ 2) * (c * (a + b * v ^ 2))⁻¹ ≠ 0 := hF.mono fun v h =>
    ⟨rootDefined_complex_of_mem_slitPlane E h.2.1, Complex.slitPlane_ne_zero h.2.1⟩
  have q2 : ∀ᶠ v in 𝓝 t, (FieldInterpretation.complex.withHeadInterpretation E).rootDefined (a * (e + f * v ^ 2) * (e * (a + b * v ^ 2))⁻¹) 2 ∧ a * (e + f * v ^ 2) * (e * (a + b * v ^ 2))⁻¹ ≠ 0 := hF.mono fun v h =>
    ⟨rootDefined_complex_of_mem_slitPlane E h.2.2, Complex.slitPlane_ne_zero h.2.2⟩
  have kA := (hA.self_of_nhds.1).hasDerivAt.continuousAt
  have sA := L.eventually_hasStrictDerivAt_root_comp hA
  have kC := (hC.self_of_nhds.1).hasDerivAt.continuousAt
  have sC := L.eventually_hasStrictDerivAt_root_comp hC
  have kE := (hE.self_of_nhds.1).hasDerivAt.continuousAt
  have sE := L.eventually_hasStrictDerivAt_root_comp hE
  have c1 := L.continuousAt_root_comp (u := fun v => a * (c + d * v ^ 2) * (c * (a + b * v ^ 2))⁻¹) ((continuousAt_const.mul kC).mul ((continuousAt_const.mul kA).inv₀ (mul_ne_zero n2 hA.self_of_nhds.2.2))) q1.self_of_nhds
  replace q1 := q1.mono fun v h => L.root_sq_eq_and_root_ne_zero h
  have c2 := L.continuousAt_root_comp (u := fun v => a * (e + f * v ^ 2) * (e * (a + b * v ^ 2))⁻¹) ((continuousAt_const.mul kE).mul ((continuousAt_const.mul kA).inv₀ (mul_ne_zero n3 hA.self_of_nhds.2.2))) q2.self_of_nhds
  replace q2 := q2.mono fun v h => L.root_sq_eq_and_root_ne_zero h
  have cA := sA.self_of_nhds.2.2.hasDerivAt.continuousAt
  have eA : ∀ v, (FieldInterpretation.complex.withHeadInterpretation E).root (a + b * v ^ 2) 2 = (FieldInterpretation.complex.withHeadInterpretation E).root (a + b * v ^ 2) 2 := fun _ => rfl
  have cC := sC.self_of_nhds.2.2.hasDerivAt.continuousAt
  have eC : ∀ v, (FieldInterpretation.complex.withHeadInterpretation E).root (c + d * v ^ 2) 2 = (FieldInterpretation.complex.withHeadInterpretation E).root (c + d * v ^ 2) 2 := fun _ => rfl
  have cE := sE.self_of_nhds.2.2.hasDerivAt.continuousAt
  have eE : ∀ v, (FieldInterpretation.complex.withHeadInterpretation E).root (e + f * v ^ 2) 2 = (FieldInterpretation.complex.withHeadInterpretation E).root (e + f * v ^ 2) 2 := fun _ => rfl
  have hκ := eventually_const_of_sq (κ := fun v => (FieldInterpretation.complex.withHeadInterpretation E).root (c + d * v ^ 2) 2 * (FieldInterpretation.complex.withHeadInterpretation E).root (a * (e + f * v ^ 2) * (e * (a + b * v ^ 2))⁻¹) 2 * (a * (FieldInterpretation.complex.withHeadInterpretation E).root (e + f * v ^ 2) 2 * (FieldInterpretation.complex.withHeadInterpretation E).root (a * (c + d * v ^ 2) * (c * (a + b * v ^ 2))⁻¹) 2)⁻¹) (t := t)
      (K := c * (a ^ 2 * e)⁻¹) ((cC.mul c2).mul (((continuousAt_const.mul cE).mul c1).inv₀ (mul_ne_zero (mul_ne_zero n1 sE.self_of_nhds.1) q1.self_of_nhds.2.2.2)))
      (by exact mul_ne_zero n2 (inv_ne_zero (mul_ne_zero (pow_ne_zero 2 n1) n3))) (by
    filter_upwards [hF, hA, hC, hE, sA, sC, sE, q1, q2] with v hv hA hC hE sA sC sE q1 q2
    obtain ⟨-, -, A0⟩ := hA
    obtain ⟨-, -, C0⟩ := hC
    obtain ⟨-, -, E0⟩ := hE
    simp only [mul_pow, inv_pow, sA.2.1, sC.2.1, sE.2.1, q1.2.2.1, q2.2.2.1]
    generalize (a + b * v ^ 2) = A at A0 ⊢
    generalize (c + d * v ^ 2) = C at C0 ⊢
    generalize (e + f * v ^ 2) = E at E0 ⊢
    field_simp
    try ring)
  refine ⟨(FieldInterpretation.complex.withHeadInterpretation E).root (c + d * t ^ 2) 2 * (FieldInterpretation.complex.withHeadInterpretation E).root (a * (e + f * t ^ 2) * (e * (a + b * t ^ 2))⁻¹) 2 * (a * (FieldInterpretation.complex.withHeadInterpretation E).root (e + f * t ^ 2) 2 * (FieldInterpretation.complex.withHeadInterpretation E).root (a * (c + d * t ^ 2) * (c * (a + b * t ^ 2))⁻¹) 2)⁻¹, fun v => a * ((a + b * v ^ 2) * (FieldInterpretation.complex.withHeadInterpretation E).root (a + b * v ^ 2) 2)⁻¹, ?_⟩
  filter_upwards [hF, hA, hC, hE, sA, sC, sE, q1, q2, hκ] with v hv hA hC hE sA sC sE q1 q2 hκ
  have y2 : (v * ((FieldInterpretation.complex.withHeadInterpretation E).root (a + b * v ^ 2) 2)⁻¹) ^ 2 = v ^ 2 * (a + b * v ^ 2)⁻¹ := by
    rw [mul_pow, inv_pow, sA.2.1]
  obtain ⟨-, rA, A0⟩ := hA
  obtain ⟨-, rC, C0⟩ := hC
  obtain ⟨-, rE, E0⟩ := hE
  have dy := hasStrictDerivAt_div_root_quadratic (r := fun v => (FieldInterpretation.complex.withHeadInterpretation E).root (a + b * v ^ 2) 2) sA
  obtain ⟨a0, a2, -⟩ := sA
  obtain ⟨c0, c2, -⟩ := sC
  obtain ⟨e0, e2, -⟩ := sE
  obtain ⟨d1, -, z1, r1⟩ := q1
  obtain ⟨d2, -, z2, r2⟩ := q2
  have t1 : 1 + -1 * (b * c + -1 * a * d) * (v ^ 2 * (a + b * v ^ 2)⁻¹) * c⁻¹ = a * (c + d * v ^ 2) * (c * (a + b * v ^ 2))⁻¹ := one_add_mul_ratio_eq_quotient n2 A0 (by ring)
  have t2 : 1 + -1 * (b * e + -1 * a * f) * (v ^ 2 * (a + b * v ^ 2)⁻¹) * e⁻¹ = a * (e + f * v ^ 2) * (e * (a + b * v ^ 2))⁻¹ := one_add_mul_ratio_eq_quotient n3 A0 (by ring)
  obtain ⟨-, p3, p4, p5⟩ := L.pow_three_halves_eq_mul_root hv.1.2.1.1
  simp only [y2, t1, t2]
  refine ⟨⟨?_, dy, ?_⟩, ⟨?_, hκ⟩, ?_, ?_⟩
  · simp only [n1, n2, n3, A0, C0, E0, rA, rC, rE, a0, c0, e0, d1, d2, r1, r2, mul_eq_zero, inv_eq_zero, neg_eq_zero, or_false, not_false_eq_true, and_self, true_and, and_true, p3, p5]
  · exact mul_ne_zero n1 (inv_ne_zero (mul_ne_zero A0 a0))
  · simp only [n1, n2, n3, A0, C0, E0, rA, rC, rE, a0, c0, e0, d1, d2, r1, r2, mul_eq_zero, inv_eq_zero, neg_eq_zero, or_false, not_false_eq_true, and_self, true_and, and_true, p3, p5, neg_ne_zero, one_ne_zero]
  · simp only [n1, n2, n3, A0, C0, E0, rA, rC, rE, a0, c0, e0, d1, d2, r1, r2, mul_eq_zero, inv_eq_zero, neg_eq_zero, or_false, not_false_eq_true, and_self, true_and, and_true, p3, p5, one_mul]
  · rw [← hκ, p4]
    replace z1 := sq_mul_eq_of_sq_eq_quotient n2 A0 z1
    replace z2 := sq_mul_eq_of_sq_eq_quotient n3 A0 z2
    generalize (FieldInterpretation.complex.withHeadInterpretation E).root (a * (c + d * v ^ 2) * (c * (a + b * v ^ 2))⁻¹) 2 = R1 at z1 r1 ⊢
    generalize (FieldInterpretation.complex.withHeadInterpretation E).root (a * (e + f * v ^ 2) * (e * (a + b * v ^ 2))⁻¹) 2 = R2 at z2 r2 ⊢
    generalize (FieldInterpretation.complex.withHeadInterpretation E).root (a + b * v ^ 2) 2 = RA at a0 a2 ⊢
    generalize (FieldInterpretation.complex.withHeadInterpretation E).root (c + d * v ^ 2) 2 = RC at c0 c2 ⊢
    generalize (FieldInterpretation.complex.withHeadInterpretation E).root (e + f * v ^ 2) 2 = RE at e0 e2 ⊢
    generalize (a + b * v ^ 2) = A at *
    field_simp
    done

end OSR.Rubi
