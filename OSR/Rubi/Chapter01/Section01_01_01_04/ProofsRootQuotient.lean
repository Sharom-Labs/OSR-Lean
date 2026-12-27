module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_01_04.StatedRootQuotient
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocalSubstitution
import OSR.Toolkit.QuotientByRoot
import OSR.Toolkit.ReciprocalOfLinear
import OSR.Toolkit.RootQuotient
import OSR.Toolkit.SquareRootRatio
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-!
# Rubi section 1.1.1.4: the substitution of a quotient of square roots
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi01_01_01_04Version4_16Rule025SqrtLinearOverThreeSqrtsOfLinearSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_04Version4_16Rule025SqrtLinearOverThreeSqrtsOfLinearSubstitution.heads rubi01_01_01_04Version4_16Rule025SqrtLinearOverThreeSqrtsOfLinearSubstitution .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_04Version4_16Rule025SqrtLinearOverThreeSqrtsOfLinearSubstitution.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).substitution_holds_with_locally_constant_factor (fun _ => True) (by decide) (fun ρ h => ⟨((InterpretationLaws.realWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩)
    (fun ρ => ((InterpretationLaws.realWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).1) fun env hc t hF => ?_
  have L := InterpretationLaws.realWithHeads E
  simp only [rubi01_01_01_04Version4_16Rule025SqrtLinearOverThreeSqrtsOfLinearSubstitution] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "h" = h at hc hF ⊢
  have n1 := left_ne_zero_of_mul hc.1.ne'
  have n2 := right_ne_zero_of_mul hc.1.ne'
  have n3 := right_ne_zero_of_mul hc.2.ne'
  obtain ⟨p1, p2⟩ := hc
  have O := InterpretationLawsNearPoint.realWithHeads E
  have hA := O.eventually_linear_radicand_ne_zero (hF.mono fun v h => h.1) (by by_contra z; push Not at z; exact n1 (by rw [z.1, z.2]; ring))
  have hC := O.eventually_linear_radicand_ne_zero (hF.mono fun v h => h.2.1.1.1) (by by_contra z; push Not at z; exact n2 (by rw [z.1, z.2]; ring))
  have hE := O.eventually_linear_radicand_ne_zero (hF.mono fun v h => h.2.1.1.2) (by by_contra z; push Not at z; exact n3 (by rw [z.1, z.2]; ring))
  have hG := O.eventually_linear_radicand_ne_zero (hF.mono fun v h => h.2.1.2) (by by_contra z; push Not at z; exact n1 (by rw [z.1, z.2]; ring))
  have q1 : ∀ᶠ v in 𝓝 t, (FieldInterpretation.real.withHeadInterpretation E).rootDefined ((b * g + -1 * a * h) * (c + d * v) * ((d * g + -1 * c * h) * (a + b * v))⁻¹) 2 ∧ (b * g + -1 * a * h) * (c + d * v) * ((d * g + -1 * c * h) * (a + b * v))⁻¹ ≠ 0 := by
    filter_upwards [hC, hA] with v h1 h2
    exact rootDefined_real_quotient_of_pos p1 (pos_of_rootDefined_real_of_ne_zero h1.2.1 h1.2.2) (pos_of_rootDefined_real_of_ne_zero h2.2.1 h2.2.2)
  have q2 : ∀ᶠ v in 𝓝 t, (FieldInterpretation.real.withHeadInterpretation E).rootDefined ((b * g + -1 * a * h) * (e + f * v) * ((f * g + -1 * e * h) * (a + b * v))⁻¹) 2 ∧ (b * g + -1 * a * h) * (e + f * v) * ((f * g + -1 * e * h) * (a + b * v))⁻¹ ≠ 0 := by
    filter_upwards [hE, hA] with v h1 h2
    exact rootDefined_real_quotient_of_pos p2 (pos_of_rootDefined_real_of_ne_zero h1.2.1 h1.2.2) (pos_of_rootDefined_real_of_ne_zero h2.2.1 h2.2.2)
  have kA := (hA.self_of_nhds.1).hasDerivAt.continuousAt
  have sA := L.eventually_hasStrictDerivAt_root_comp hA
  have kC := (hC.self_of_nhds.1).hasDerivAt.continuousAt
  have sC := L.eventually_hasStrictDerivAt_root_comp hC
  have kE := (hE.self_of_nhds.1).hasDerivAt.continuousAt
  have sE := L.eventually_hasStrictDerivAt_root_comp hE
  have kG := (hG.self_of_nhds.1).hasDerivAt.continuousAt
  have sG := L.eventually_hasStrictDerivAt_root_comp hG
  have c1 := L.continuousAt_root_comp (u := fun v => (b * g + -1 * a * h) * (c + d * v) * ((d * g + -1 * c * h) * (a + b * v))⁻¹) ((continuousAt_const.mul kC).mul ((continuousAt_const.mul kA).inv₀ (mul_ne_zero n2 hA.self_of_nhds.2.2))) q1.self_of_nhds
  replace q1 := q1.mono fun v h => L.root_sq_eq_and_root_ne_zero h
  have c2 := L.continuousAt_root_comp (u := fun v => (b * g + -1 * a * h) * (e + f * v) * ((f * g + -1 * e * h) * (a + b * v))⁻¹) ((continuousAt_const.mul kE).mul ((continuousAt_const.mul kA).inv₀ (mul_ne_zero n3 hA.self_of_nhds.2.2))) q2.self_of_nhds
  replace q2 := q2.mono fun v h => L.root_sq_eq_and_root_ne_zero h
  have cA := sA.self_of_nhds.2.2.hasDerivAt.continuousAt
  have eA : ∀ v, (FieldInterpretation.real.withHeadInterpretation E).root (a + b * v) 2 = (FieldInterpretation.real.withHeadInterpretation E).root (a + b * v) 2 := fun _ => rfl
  have cC := sC.self_of_nhds.2.2.hasDerivAt.continuousAt
  have eC : ∀ v, (FieldInterpretation.real.withHeadInterpretation E).root (c + d * v) 2 = (FieldInterpretation.real.withHeadInterpretation E).root (c + d * v) 2 := fun _ => rfl
  have cE := sE.self_of_nhds.2.2.hasDerivAt.continuousAt
  have eE : ∀ v, (FieldInterpretation.real.withHeadInterpretation E).root (e + f * v) 2 = (FieldInterpretation.real.withHeadInterpretation E).root (e + f * v) 2 := fun _ => rfl
  have cG := sG.self_of_nhds.2.2.hasDerivAt.continuousAt
  have eG : ∀ v, (FieldInterpretation.real.withHeadInterpretation E).root (g + h * v) 2 = (FieldInterpretation.real.withHeadInterpretation E).root (g + h * v) 2 := fun _ => rfl
  have hκ := eventually_const_of_sq (κ := fun v => 2 * (a + b * v) * (FieldInterpretation.real.withHeadInterpretation E).root ((b * g + -1 * a * h) * (c + d * v) * ((d * g + -1 * c * h) * (a + b * v))⁻¹) 2 * (FieldInterpretation.real.withHeadInterpretation E).root ((b * g + -1 * a * h) * (e + f * v) * ((f * g + -1 * e * h) * (a + b * v))⁻¹) 2 * ((FieldInterpretation.real.withHeadInterpretation E).root (c + d * v) 2 * (FieldInterpretation.real.withHeadInterpretation E).root (e + f * v) 2)⁻¹) (t := t)
      (K := 4 * (b * g + -1 * a * h) ^ 2 * ((d * g + -1 * c * h) * (f * g + -1 * e * h))⁻¹) ((((continuousAt_const.mul kA).mul c1).mul c2).mul ((cC.mul cE).inv₀ (mul_ne_zero sC.self_of_nhds.1 sE.self_of_nhds.1)))
      (by exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 n1)) (inv_ne_zero (mul_ne_zero n2 n3))) (by
    filter_upwards [hF, hA, hC, hE, hG, sA, sC, sE, sG, q1, q2] with v hv hA hC hE hG sA sC sE sG q1 q2
    obtain ⟨-, -, A0⟩ := hA
    obtain ⟨-, -, C0⟩ := hC
    obtain ⟨-, -, E0⟩ := hE
    obtain ⟨-, -, G0⟩ := hG
    simp only [mul_pow, inv_pow, sA.2.1, sC.2.1, sE.2.1, sG.2.1, q1.2.2.1, q2.2.2.1]
    generalize (a + b * v) = A at A0 ⊢
    generalize (c + d * v) = C at C0 ⊢
    generalize (e + f * v) = E at E0 ⊢
    generalize (g + h * v) = G at G0 ⊢
    generalize (b * g + -1 * a * h) = N1 at n1 ⊢
    generalize (d * g + -1 * c * h) = N2 at n2 ⊢
    generalize (f * g + -1 * e * h) = N3 at n3 ⊢
    field_simp
    try ring)
  refine ⟨2 * (a + b * t) * (FieldInterpretation.real.withHeadInterpretation E).root ((b * g + -1 * a * h) * (c + d * t) * ((d * g + -1 * c * h) * (a + b * t))⁻¹) 2 * (FieldInterpretation.real.withHeadInterpretation E).root ((b * g + -1 * a * h) * (e + f * t) * ((f * g + -1 * e * h) * (a + b * t))⁻¹) 2 * ((FieldInterpretation.real.withHeadInterpretation E).root (c + d * t) 2 * (FieldInterpretation.real.withHeadInterpretation E).root (e + f * t) 2)⁻¹, fun v => (h * (a + b * v) - (g + h * v) * b) * (2 * (a + b * v) * (FieldInterpretation.real.withHeadInterpretation E).root (a + b * v) 2 * (FieldInterpretation.real.withHeadInterpretation E).root (g + h * v) 2)⁻¹, ?_⟩
  filter_upwards [hF, hA, hC, hE, hG, sA, sC, sE, sG, q1, q2, hκ] with v hv hA hC hE hG sA sC sE sG q1 q2 hκ
  have y2 : ((FieldInterpretation.real.withHeadInterpretation E).root (g + h * v) 2 * ((FieldInterpretation.real.withHeadInterpretation E).root (a + b * v) 2)⁻¹) ^ 2 = (g + h * v) * (a + b * v)⁻¹ := by
    rw [mul_pow, inv_pow, sG.2.1, sA.2.1]
  obtain ⟨-, rA, A0⟩ := hA
  obtain ⟨-, rC, C0⟩ := hC
  obtain ⟨-, rE, E0⟩ := hE
  obtain ⟨-, rG, G0⟩ := hG
  have dy := hasStrictDerivAt_root_div_root (rN := fun v => (FieldInterpretation.real.withHeadInterpretation E).root (g + h * v) 2) (rD := fun v => (FieldInterpretation.real.withHeadInterpretation E).root (a + b * v) 2) sG sA
  obtain ⟨a0, a2, -⟩ := sA
  obtain ⟨c0, c2, -⟩ := sC
  obtain ⟨e0, e2, -⟩ := sE
  obtain ⟨g0, g2, -⟩ := sG
  obtain ⟨d1, -, z1, r1⟩ := q1
  obtain ⟨d2, -, z2, r2⟩ := q2
  have dn : (h * (a + b * v) - (g + h * v) * b) ≠ 0 := by
    intro z
    exact n1 (by linear_combination -z)
  have t1 : 1 + (b * c + -1 * a * d) * ((g + h * v) * (a + b * v)⁻¹) * (d * g + -1 * c * h)⁻¹ = (b * g + -1 * a * h) * (c + d * v) * ((d * g + -1 * c * h) * (a + b * v))⁻¹ := one_add_mul_ratio_eq_quotient n2 A0 (by ring)
  have t2 : 1 + (b * e + -1 * a * f) * ((g + h * v) * (a + b * v)⁻¹) * (f * g + -1 * e * h)⁻¹ = (b * g + -1 * a * h) * (e + f * v) * ((f * g + -1 * e * h) * (a + b * v))⁻¹ := one_add_mul_ratio_eq_quotient n3 A0 (by ring)
  have sl : h + -1 * b * ((g + h * v) * (a + b * v)⁻¹) = (h * (a + b * v) - (g + h * v) * b) * (a + b * v)⁻¹ := by field_simp; ring
  have sn := mul_ne_zero dn (inv_ne_zero A0)
  simp only [y2, t1, t2, sl]
  refine ⟨⟨?_, dy, ?_⟩, ⟨?_, hκ⟩, ?_, ?_⟩
  · simp only [n1, n2, n3, A0, C0, E0, G0, rA, rC, rE, rG, a0, c0, e0, g0, d1, d2, r1, r2, sn, mul_eq_zero, inv_eq_zero, neg_eq_zero, or_false, not_false_eq_true, and_self, true_and, and_true]
  · exact mul_ne_zero (dn) (inv_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero A0) a0) g0))
  · simp only [n1, n2, n3, A0, C0, E0, G0, rA, rC, rE, rG, a0, c0, e0, g0, d1, d2, r1, r2, sn, mul_eq_zero, inv_eq_zero, neg_eq_zero, or_false, not_false_eq_true, and_self, true_and, and_true, neg_ne_zero, one_ne_zero]
  · simp only [n1, n2, n3, A0, C0, E0, G0, rA, rC, rE, rG, a0, c0, e0, g0, d1, d2, r1, r2, sn, mul_eq_zero, inv_eq_zero, neg_eq_zero, or_false, not_false_eq_true, and_self, true_and, and_true, one_mul]
  · rw [← hκ]
    replace z1 := sq_mul_eq_of_sq_eq_quotient n2 A0 z1
    replace z2 := sq_mul_eq_of_sq_eq_quotient n3 A0 z2
    generalize (FieldInterpretation.real.withHeadInterpretation E).root ((b * g + -1 * a * h) * (c + d * v) * ((d * g + -1 * c * h) * (a + b * v))⁻¹) 2 = R1 at z1 r1 ⊢
    generalize (FieldInterpretation.real.withHeadInterpretation E).root ((b * g + -1 * a * h) * (e + f * v) * ((f * g + -1 * e * h) * (a + b * v))⁻¹) 2 = R2 at z2 r2 ⊢
    generalize (FieldInterpretation.real.withHeadInterpretation E).root (a + b * v) 2 = RA at a0 a2 ⊢
    generalize (FieldInterpretation.real.withHeadInterpretation E).root (c + d * v) 2 = RC at c0 c2 ⊢
    generalize (FieldInterpretation.real.withHeadInterpretation E).root (e + f * v) 2 = RE at e0 e2 ⊢
    generalize (FieldInterpretation.real.withHeadInterpretation E).root (g + h * v) 2 = RG at g0 g2 ⊢
    have dk : (h * (a + b * v) - (g + h * v) * b) = -1 * (b * g + -1 * a * h) := by ring
    rw [dk]
    generalize (b * g + -1 * a * h) = N1 at n1 z1 z2 ⊢
    generalize (d * g + -1 * c * h) = N2 at n2 z1 ⊢
    generalize (f * g + -1 * e * h) = N3 at n3 z2 ⊢
    generalize (a + b * v) = A at *
    field_simp
    linear_combination a2

theorem rubi01_01_01_04Version4_16Rule025SqrtLinearOverThreeSqrtsOfLinearSubstitutionAwayFromBranchCuts_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_01_01_04Version4_16Rule025SqrtLinearOverThreeSqrtsOfLinearSubstitutionAwayFromBranchCuts.heads rubi01_01_01_04Version4_16Rule025SqrtLinearOverThreeSqrtsOfLinearSubstitutionAwayFromBranchCuts .complex := by
  refine holdsOffAllCutsWithHeads_substitution_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_01_01_04Version4_16Rule025SqrtLinearOverThreeSqrtsOfLinearSubstitutionAwayFromBranchCuts.heads]) (fun E => ?_) fun E => ?_
  · have L := InterpretationLaws.complexWithHeads E
    refine branchCutsAreThin_of_varying_or_slitPlane_bases fun env hc t hF e he => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    all_goals simp only [rubi01_01_01_04Version4_16Rule025SqrtLinearOverThreeSqrtsOfLinearSubstitutionAwayFromBranchCuts] at hc hF ⊢
    all_goals read_rule at hc hF ⊢
    all_goals generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "h" = h at hc hF ⊢
    · obtain ⟨n1, n2, n3⟩ := hc
      have hA := (InterpretationLawsNearPoint.complexWithHeads E).eventually_linear_radicand_ne_zero (hF.mono fun v h => (h.1)) (by by_contra z; push Not at z; exact n1 (by rw [z.1, z.2]; ring))
      have := hasNonzeroDerivativeNear_or_mem_slitPlane_linear_ratio (s := fun v => v) (k := (b * g + -1 * a * h)) (m := (d * g + -1 * c * h)) (p := (b * c + -1 * a * d)) (a := a) (b := b) (c := c) (d := d) (x₀ := g) (x₁ := h) (HasNonzeroDerivativeNear.var t) n2
        (hA.mono fun v h => h.2.2) (by ring) (by ring) (fun z => n1 (by linear_combination -z))
      exact ⟨this.1, this.2⟩
    · obtain ⟨n1, n2, n3⟩ := hc
      have hA := (InterpretationLawsNearPoint.complexWithHeads E).eventually_linear_radicand_ne_zero (hF.mono fun v h => (h.1)) (by by_contra z; push Not at z; exact n1 (by rw [z.1, z.2]; ring))
      have := hasNonzeroDerivativeNear_or_mem_slitPlane_linear_ratio (s := fun v => v) (k := (b * g + -1 * a * h)) (m := (f * g + -1 * e * h)) (p := (b * e + -1 * a * f)) (a := a) (b := b) (c := e) (d := f) (x₀ := g) (x₁ := h) (HasNonzeroDerivativeNear.var t) n3
        (hA.mono fun v h => h.2.2) (by ring) (by ring) (fun z => n1 (by linear_combination -z))
      exact ⟨this.1, this.2⟩
  refine (InterpretationLaws.complexWithHeads E).substitution_holds_with_locally_constant_factor _ (by decide) (fun ρ h => termIsDefined_and_mem_slitPlane_of_undefinedOnBranchCutsOf_pair E _ _ _ ρ h) (fun ρ => ?_) fun env hc t hF => ?_
  · rw [evalWithPowers_undefinedOnBranchCutsOf, ((InterpretationLaws.complexWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
  have L := InterpretationLaws.complexWithHeads E
  simp only [rubi01_01_01_04Version4_16Rule025SqrtLinearOverThreeSqrtsOfLinearSubstitutionAwayFromBranchCuts] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "h" = h at hc hF ⊢
  obtain ⟨n1, n2, n3⟩ := hc
  have O := InterpretationLawsNearPoint.complexWithHeads E
  have hA := O.eventually_linear_radicand_ne_zero (hF.mono fun v h => h.1.1) (by by_contra z; push Not at z; exact n1 (by rw [z.1, z.2]; ring))
  have hC := O.eventually_linear_radicand_ne_zero (hF.mono fun v h => h.1.2.1.1.1) (by by_contra z; push Not at z; exact n2 (by rw [z.1, z.2]; ring))
  have hE := O.eventually_linear_radicand_ne_zero (hF.mono fun v h => h.1.2.1.1.2) (by by_contra z; push Not at z; exact n3 (by rw [z.1, z.2]; ring))
  have hG := O.eventually_linear_radicand_ne_zero (hF.mono fun v h => h.1.2.1.2) (by by_contra z; push Not at z; exact n1 (by rw [z.1, z.2]; ring))
  have q1 : ∀ᶠ v in 𝓝 t, (FieldInterpretation.complex.withHeadInterpretation E).rootDefined ((b * g + -1 * a * h) * (c + d * v) * ((d * g + -1 * c * h) * (a + b * v))⁻¹) 2 ∧ (b * g + -1 * a * h) * (c + d * v) * ((d * g + -1 * c * h) * (a + b * v))⁻¹ ≠ 0 := hF.mono fun v h =>
    ⟨rootDefined_complex_of_mem_slitPlane E h.2.1, Complex.slitPlane_ne_zero h.2.1⟩
  have q2 : ∀ᶠ v in 𝓝 t, (FieldInterpretation.complex.withHeadInterpretation E).rootDefined ((b * g + -1 * a * h) * (e + f * v) * ((f * g + -1 * e * h) * (a + b * v))⁻¹) 2 ∧ (b * g + -1 * a * h) * (e + f * v) * ((f * g + -1 * e * h) * (a + b * v))⁻¹ ≠ 0 := hF.mono fun v h =>
    ⟨rootDefined_complex_of_mem_slitPlane E h.2.2, Complex.slitPlane_ne_zero h.2.2⟩
  have kA := (hA.self_of_nhds.1).hasDerivAt.continuousAt
  have sA := L.eventually_hasStrictDerivAt_root_comp hA
  have kC := (hC.self_of_nhds.1).hasDerivAt.continuousAt
  have sC := L.eventually_hasStrictDerivAt_root_comp hC
  have kE := (hE.self_of_nhds.1).hasDerivAt.continuousAt
  have sE := L.eventually_hasStrictDerivAt_root_comp hE
  have kG := (hG.self_of_nhds.1).hasDerivAt.continuousAt
  have sG := L.eventually_hasStrictDerivAt_root_comp hG
  have c1 := L.continuousAt_root_comp (u := fun v => (b * g + -1 * a * h) * (c + d * v) * ((d * g + -1 * c * h) * (a + b * v))⁻¹) ((continuousAt_const.mul kC).mul ((continuousAt_const.mul kA).inv₀ (mul_ne_zero n2 hA.self_of_nhds.2.2))) q1.self_of_nhds
  replace q1 := q1.mono fun v h => L.root_sq_eq_and_root_ne_zero h
  have c2 := L.continuousAt_root_comp (u := fun v => (b * g + -1 * a * h) * (e + f * v) * ((f * g + -1 * e * h) * (a + b * v))⁻¹) ((continuousAt_const.mul kE).mul ((continuousAt_const.mul kA).inv₀ (mul_ne_zero n3 hA.self_of_nhds.2.2))) q2.self_of_nhds
  replace q2 := q2.mono fun v h => L.root_sq_eq_and_root_ne_zero h
  have cA := sA.self_of_nhds.2.2.hasDerivAt.continuousAt
  have eA : ∀ v, (FieldInterpretation.complex.withHeadInterpretation E).root (a + b * v) 2 = (FieldInterpretation.complex.withHeadInterpretation E).root (a + b * v) 2 := fun _ => rfl
  have cC := sC.self_of_nhds.2.2.hasDerivAt.continuousAt
  have eC : ∀ v, (FieldInterpretation.complex.withHeadInterpretation E).root (c + d * v) 2 = (FieldInterpretation.complex.withHeadInterpretation E).root (c + d * v) 2 := fun _ => rfl
  have cE := sE.self_of_nhds.2.2.hasDerivAt.continuousAt
  have eE : ∀ v, (FieldInterpretation.complex.withHeadInterpretation E).root (e + f * v) 2 = (FieldInterpretation.complex.withHeadInterpretation E).root (e + f * v) 2 := fun _ => rfl
  have cG := sG.self_of_nhds.2.2.hasDerivAt.continuousAt
  have eG : ∀ v, (FieldInterpretation.complex.withHeadInterpretation E).root (g + h * v) 2 = (FieldInterpretation.complex.withHeadInterpretation E).root (g + h * v) 2 := fun _ => rfl
  have hκ := eventually_const_of_sq (κ := fun v => 2 * (a + b * v) * (FieldInterpretation.complex.withHeadInterpretation E).root ((b * g + -1 * a * h) * (c + d * v) * ((d * g + -1 * c * h) * (a + b * v))⁻¹) 2 * (FieldInterpretation.complex.withHeadInterpretation E).root ((b * g + -1 * a * h) * (e + f * v) * ((f * g + -1 * e * h) * (a + b * v))⁻¹) 2 * ((FieldInterpretation.complex.withHeadInterpretation E).root (c + d * v) 2 * (FieldInterpretation.complex.withHeadInterpretation E).root (e + f * v) 2)⁻¹) (t := t)
      (K := 4 * (b * g + -1 * a * h) ^ 2 * ((d * g + -1 * c * h) * (f * g + -1 * e * h))⁻¹) ((((continuousAt_const.mul kA).mul c1).mul c2).mul ((cC.mul cE).inv₀ (mul_ne_zero sC.self_of_nhds.1 sE.self_of_nhds.1)))
      (by exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 n1)) (inv_ne_zero (mul_ne_zero n2 n3))) (by
    filter_upwards [hF, hA, hC, hE, hG, sA, sC, sE, sG, q1, q2] with v hv hA hC hE hG sA sC sE sG q1 q2
    obtain ⟨-, -, A0⟩ := hA
    obtain ⟨-, -, C0⟩ := hC
    obtain ⟨-, -, E0⟩ := hE
    obtain ⟨-, -, G0⟩ := hG
    simp only [mul_pow, inv_pow, sA.2.1, sC.2.1, sE.2.1, sG.2.1, q1.2.2.1, q2.2.2.1]
    generalize (a + b * v) = A at A0 ⊢
    generalize (c + d * v) = C at C0 ⊢
    generalize (e + f * v) = E at E0 ⊢
    generalize (g + h * v) = G at G0 ⊢
    generalize (b * g + -1 * a * h) = N1 at n1 ⊢
    generalize (d * g + -1 * c * h) = N2 at n2 ⊢
    generalize (f * g + -1 * e * h) = N3 at n3 ⊢
    field_simp
    try ring)
  refine ⟨2 * (a + b * t) * (FieldInterpretation.complex.withHeadInterpretation E).root ((b * g + -1 * a * h) * (c + d * t) * ((d * g + -1 * c * h) * (a + b * t))⁻¹) 2 * (FieldInterpretation.complex.withHeadInterpretation E).root ((b * g + -1 * a * h) * (e + f * t) * ((f * g + -1 * e * h) * (a + b * t))⁻¹) 2 * ((FieldInterpretation.complex.withHeadInterpretation E).root (c + d * t) 2 * (FieldInterpretation.complex.withHeadInterpretation E).root (e + f * t) 2)⁻¹, fun v => (h * (a + b * v) - (g + h * v) * b) * (2 * (a + b * v) * (FieldInterpretation.complex.withHeadInterpretation E).root (a + b * v) 2 * (FieldInterpretation.complex.withHeadInterpretation E).root (g + h * v) 2)⁻¹, ?_⟩
  filter_upwards [hF, hA, hC, hE, hG, sA, sC, sE, sG, q1, q2, hκ] with v hv hA hC hE hG sA sC sE sG q1 q2 hκ
  have y2 : ((FieldInterpretation.complex.withHeadInterpretation E).root (g + h * v) 2 * ((FieldInterpretation.complex.withHeadInterpretation E).root (a + b * v) 2)⁻¹) ^ 2 = (g + h * v) * (a + b * v)⁻¹ := by
    rw [mul_pow, inv_pow, sG.2.1, sA.2.1]
  obtain ⟨-, rA, A0⟩ := hA
  obtain ⟨-, rC, C0⟩ := hC
  obtain ⟨-, rE, E0⟩ := hE
  obtain ⟨-, rG, G0⟩ := hG
  have dy := hasStrictDerivAt_root_div_root (rN := fun v => (FieldInterpretation.complex.withHeadInterpretation E).root (g + h * v) 2) (rD := fun v => (FieldInterpretation.complex.withHeadInterpretation E).root (a + b * v) 2) sG sA
  obtain ⟨a0, a2, -⟩ := sA
  obtain ⟨c0, c2, -⟩ := sC
  obtain ⟨e0, e2, -⟩ := sE
  obtain ⟨g0, g2, -⟩ := sG
  obtain ⟨d1, -, z1, r1⟩ := q1
  obtain ⟨d2, -, z2, r2⟩ := q2
  have dn : (h * (a + b * v) - (g + h * v) * b) ≠ 0 := by
    intro z
    exact n1 (by linear_combination -z)
  have t1 : 1 + (b * c + -1 * a * d) * ((g + h * v) * (a + b * v)⁻¹) * (d * g + -1 * c * h)⁻¹ = (b * g + -1 * a * h) * (c + d * v) * ((d * g + -1 * c * h) * (a + b * v))⁻¹ := one_add_mul_ratio_eq_quotient n2 A0 (by ring)
  have t2 : 1 + (b * e + -1 * a * f) * ((g + h * v) * (a + b * v)⁻¹) * (f * g + -1 * e * h)⁻¹ = (b * g + -1 * a * h) * (e + f * v) * ((f * g + -1 * e * h) * (a + b * v))⁻¹ := one_add_mul_ratio_eq_quotient n3 A0 (by ring)
  have sl : h + -1 * b * ((g + h * v) * (a + b * v)⁻¹) = (h * (a + b * v) - (g + h * v) * b) * (a + b * v)⁻¹ := by field_simp; ring
  have sn := mul_ne_zero dn (inv_ne_zero A0)
  simp only [y2, t1, t2, sl]
  refine ⟨⟨?_, dy, ?_⟩, ⟨?_, hκ⟩, ?_, ?_⟩
  · simp only [n1, n2, n3, A0, C0, E0, G0, rA, rC, rE, rG, a0, c0, e0, g0, d1, d2, r1, r2, sn, mul_eq_zero, inv_eq_zero, neg_eq_zero, or_false, not_false_eq_true, and_self, true_and, and_true]
  · exact mul_ne_zero (dn) (inv_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero A0) a0) g0))
  · simp only [n1, n2, n3, A0, C0, E0, G0, rA, rC, rE, rG, a0, c0, e0, g0, d1, d2, r1, r2, sn, mul_eq_zero, inv_eq_zero, neg_eq_zero, or_false, not_false_eq_true, and_self, true_and, and_true, neg_ne_zero, one_ne_zero]
  · simp only [n1, n2, n3, A0, C0, E0, G0, rA, rC, rE, rG, a0, c0, e0, g0, d1, d2, r1, r2, sn, mul_eq_zero, inv_eq_zero, neg_eq_zero, or_false, not_false_eq_true, and_self, true_and, and_true, one_mul]
  · rw [← hκ]
    replace z1 := sq_mul_eq_of_sq_eq_quotient n2 A0 z1
    replace z2 := sq_mul_eq_of_sq_eq_quotient n3 A0 z2
    generalize (FieldInterpretation.complex.withHeadInterpretation E).root ((b * g + -1 * a * h) * (c + d * v) * ((d * g + -1 * c * h) * (a + b * v))⁻¹) 2 = R1 at z1 r1 ⊢
    generalize (FieldInterpretation.complex.withHeadInterpretation E).root ((b * g + -1 * a * h) * (e + f * v) * ((f * g + -1 * e * h) * (a + b * v))⁻¹) 2 = R2 at z2 r2 ⊢
    generalize (FieldInterpretation.complex.withHeadInterpretation E).root (a + b * v) 2 = RA at a0 a2 ⊢
    generalize (FieldInterpretation.complex.withHeadInterpretation E).root (c + d * v) 2 = RC at c0 c2 ⊢
    generalize (FieldInterpretation.complex.withHeadInterpretation E).root (e + f * v) 2 = RE at e0 e2 ⊢
    generalize (FieldInterpretation.complex.withHeadInterpretation E).root (g + h * v) 2 = RG at g0 g2 ⊢
    have dk : (h * (a + b * v) - (g + h * v) * b) = -1 * (b * g + -1 * a * h) := by ring
    rw [dk]
    generalize (b * g + -1 * a * h) = N1 at n1 z1 z2 ⊢
    generalize (d * g + -1 * c * h) = N2 at n2 z1 ⊢
    generalize (f * g + -1 * e * h) = N3 at n3 z2 ⊢
    generalize (a + b * v) = A at *
    field_simp
    linear_combination a2

theorem rubi01_01_01_04Version4_16Rule025SqrtLinearOverThreeSqrtsOfLinearSubstitutionAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_04Version4_16Rule025SqrtLinearOverThreeSqrtsOfLinearSubstitutionAwayFromBranchCuts.heads rubi01_01_01_04Version4_16Rule025SqrtLinearOverThreeSqrtsOfLinearSubstitutionAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) rubi01_01_01_04Version4_16Rule025SqrtLinearOverThreeSqrtsOfLinearSubstitutionAwayFromBranchCuts_holds_off_all_cuts

theorem rubi01_01_01_04Version4_16Rule030OneOverFourSqrtsOfLinearSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_04Version4_16Rule030OneOverFourSqrtsOfLinearSubstitution.heads rubi01_01_01_04Version4_16Rule030OneOverFourSqrtsOfLinearSubstitution .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_04Version4_16Rule030OneOverFourSqrtsOfLinearSubstitution.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).substitution_holds_with_locally_constant_factor (fun _ => True) (by decide) (fun ρ h => ⟨((InterpretationLaws.realWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩)
    (fun ρ => ((InterpretationLaws.realWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).1) fun env hc t hF => ?_
  have L := InterpretationLaws.realWithHeads E
  simp only [rubi01_01_01_04Version4_16Rule030OneOverFourSqrtsOfLinearSubstitution] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "h" = h at hc hF ⊢
  have n1 := left_ne_zero_of_mul hc.1.ne'
  have n2 := right_ne_zero_of_mul hc.1.ne'
  have n3 := right_ne_zero_of_mul hc.2.ne'
  obtain ⟨p1, p2⟩ := hc
  have O := InterpretationLawsNearPoint.realWithHeads E
  have hA := O.eventually_linear_radicand_ne_zero (hF.mono fun v h => h.1.1.1.1) (by by_contra z; push Not at z; exact n1 (by rw [z.1, z.2]; ring))
  have hC := O.eventually_linear_radicand_ne_zero (hF.mono fun v h => h.1.1.1.2) (by by_contra z; push Not at z; exact n2 (by rw [z.1, z.2]; ring))
  have hE := O.eventually_linear_radicand_ne_zero (hF.mono fun v h => h.1.1.2) (by by_contra z; push Not at z; exact n1 (by rw [z.1, z.2]; ring))
  have hG := O.eventually_linear_radicand_ne_zero (hF.mono fun v h => h.1.2) (by by_contra z; push Not at z; exact n3 (by rw [z.1, z.2]; ring))
  have q1 : ∀ᶠ v in 𝓝 t, (FieldInterpretation.real.withHeadInterpretation E).rootDefined ((b * e + -1 * a * f) * (c + d * v) * ((d * e + -1 * c * f) * (a + b * v))⁻¹) 2 ∧ (b * e + -1 * a * f) * (c + d * v) * ((d * e + -1 * c * f) * (a + b * v))⁻¹ ≠ 0 := by
    filter_upwards [hC, hA] with v h1 h2
    exact rootDefined_real_quotient_of_pos p1 (pos_of_rootDefined_real_of_ne_zero h1.2.1 h1.2.2) (pos_of_rootDefined_real_of_ne_zero h2.2.1 h2.2.2)
  have q2 : ∀ᶠ v in 𝓝 t, (FieldInterpretation.real.withHeadInterpretation E).rootDefined ((-1 * (b * e + -1 * a * f)) * (g + h * v) * ((f * g + -1 * e * h) * (a + b * v))⁻¹) 2 ∧ (-1 * (b * e + -1 * a * f)) * (g + h * v) * ((f * g + -1 * e * h) * (a + b * v))⁻¹ ≠ 0 := by
    filter_upwards [hG, hA] with v h1 h2
    exact rootDefined_real_quotient_of_pos p2 (pos_of_rootDefined_real_of_ne_zero h1.2.1 h1.2.2) (pos_of_rootDefined_real_of_ne_zero h2.2.1 h2.2.2)
  have kA := (hA.self_of_nhds.1).hasDerivAt.continuousAt
  have sA := L.eventually_hasStrictDerivAt_root_comp hA
  have kC := (hC.self_of_nhds.1).hasDerivAt.continuousAt
  have sC := L.eventually_hasStrictDerivAt_root_comp hC
  have kE := (hE.self_of_nhds.1).hasDerivAt.continuousAt
  have sE := L.eventually_hasStrictDerivAt_root_comp hE
  have kG := (hG.self_of_nhds.1).hasDerivAt.continuousAt
  have sG := L.eventually_hasStrictDerivAt_root_comp hG
  have c1 := L.continuousAt_root_comp (u := fun v => (b * e + -1 * a * f) * (c + d * v) * ((d * e + -1 * c * f) * (a + b * v))⁻¹) ((continuousAt_const.mul kC).mul ((continuousAt_const.mul kA).inv₀ (mul_ne_zero n2 hA.self_of_nhds.2.2))) q1.self_of_nhds
  replace q1 := q1.mono fun v h => L.root_sq_eq_and_root_ne_zero h
  have c2 := L.continuousAt_root_comp (u := fun v => (-1 * (b * e + -1 * a * f)) * (g + h * v) * ((f * g + -1 * e * h) * (a + b * v))⁻¹) ((continuousAt_const.mul kG).mul ((continuousAt_const.mul kA).inv₀ (mul_ne_zero n3 hA.self_of_nhds.2.2))) q2.self_of_nhds
  replace q2 := q2.mono fun v h => L.root_sq_eq_and_root_ne_zero h
  have cA := sA.self_of_nhds.2.2.hasDerivAt.continuousAt
  have eA : ∀ v, (FieldInterpretation.real.withHeadInterpretation E).root (a + b * v) 2 = (FieldInterpretation.real.withHeadInterpretation E).root (a + b * v) 2 := fun _ => rfl
  have cC := sC.self_of_nhds.2.2.hasDerivAt.continuousAt
  have eC : ∀ v, (FieldInterpretation.real.withHeadInterpretation E).root (c + d * v) 2 = (FieldInterpretation.real.withHeadInterpretation E).root (c + d * v) 2 := fun _ => rfl
  have cE := sE.self_of_nhds.2.2.hasDerivAt.continuousAt
  have eE : ∀ v, (FieldInterpretation.real.withHeadInterpretation E).root (e + f * v) 2 = (FieldInterpretation.real.withHeadInterpretation E).root (e + f * v) 2 := fun _ => rfl
  have cG := sG.self_of_nhds.2.2.hasDerivAt.continuousAt
  have eG : ∀ v, (FieldInterpretation.real.withHeadInterpretation E).root (g + h * v) 2 = (FieldInterpretation.real.withHeadInterpretation E).root (g + h * v) 2 := fun _ => rfl
  have hκ := eventually_const_of_sq (κ := fun v => 2 * (FieldInterpretation.real.withHeadInterpretation E).root (g + h * v) 2 * (FieldInterpretation.real.withHeadInterpretation E).root ((b * e + -1 * a * f) * (c + d * v) * ((d * e + -1 * c * f) * (a + b * v))⁻¹) 2 * ((f * g + -1 * e * h) * (FieldInterpretation.real.withHeadInterpretation E).root (c + d * v) 2 * (FieldInterpretation.real.withHeadInterpretation E).root ((-1 * (b * e + -1 * a * f)) * (g + h * v) * ((f * g + -1 * e * h) * (a + b * v))⁻¹) 2)⁻¹) (t := t)
      (K := -4 * ((f * g + -1 * e * h) * (d * e + -1 * c * f))⁻¹) (((continuousAt_const.mul cG).mul c1).mul (((continuousAt_const.mul cC).mul c2).inv₀ (mul_ne_zero (mul_ne_zero n3 sC.self_of_nhds.1) q2.self_of_nhds.2.2.2)))
      (by exact mul_ne_zero (by norm_num) (inv_ne_zero (mul_ne_zero n3 n2))) (by
    filter_upwards [hF, hA, hC, hE, hG, sA, sC, sE, sG, q1, q2] with v hv hA hC hE hG sA sC sE sG q1 q2
    obtain ⟨-, -, A0⟩ := hA
    obtain ⟨-, -, C0⟩ := hC
    obtain ⟨-, -, E0⟩ := hE
    obtain ⟨-, -, G0⟩ := hG
    simp only [mul_pow, inv_pow, sA.2.1, sC.2.1, sE.2.1, sG.2.1, q1.2.2.1, q2.2.2.1]
    generalize (a + b * v) = A at A0 ⊢
    generalize (c + d * v) = C at C0 ⊢
    generalize (e + f * v) = E at E0 ⊢
    generalize (g + h * v) = G at G0 ⊢
    generalize (b * e + -1 * a * f) = N1 at n1 ⊢
    generalize (d * e + -1 * c * f) = N2 at n2 ⊢
    generalize (f * g + -1 * e * h) = N3 at n3 ⊢
    field_simp
    try ring)
  refine ⟨2 * (FieldInterpretation.real.withHeadInterpretation E).root (g + h * t) 2 * (FieldInterpretation.real.withHeadInterpretation E).root ((b * e + -1 * a * f) * (c + d * t) * ((d * e + -1 * c * f) * (a + b * t))⁻¹) 2 * ((f * g + -1 * e * h) * (FieldInterpretation.real.withHeadInterpretation E).root (c + d * t) 2 * (FieldInterpretation.real.withHeadInterpretation E).root ((-1 * (b * e + -1 * a * f)) * (g + h * t) * ((f * g + -1 * e * h) * (a + b * t))⁻¹) 2)⁻¹, fun v => (f * (a + b * v) - (e + f * v) * b) * (2 * (a + b * v) * (FieldInterpretation.real.withHeadInterpretation E).root (a + b * v) 2 * (FieldInterpretation.real.withHeadInterpretation E).root (e + f * v) 2)⁻¹, ?_⟩
  filter_upwards [hF, hA, hC, hE, hG, sA, sC, sE, sG, q1, q2, hκ] with v hv hA hC hE hG sA sC sE sG q1 q2 hκ
  have y2 : ((FieldInterpretation.real.withHeadInterpretation E).root (e + f * v) 2 * ((FieldInterpretation.real.withHeadInterpretation E).root (a + b * v) 2)⁻¹) ^ 2 = (e + f * v) * (a + b * v)⁻¹ := by
    rw [mul_pow, inv_pow, sE.2.1, sA.2.1]
  obtain ⟨-, rA, A0⟩ := hA
  obtain ⟨-, rC, C0⟩ := hC
  obtain ⟨-, rE, E0⟩ := hE
  obtain ⟨-, rG, G0⟩ := hG
  have dy := hasStrictDerivAt_root_div_root (rN := fun v => (FieldInterpretation.real.withHeadInterpretation E).root (e + f * v) 2) (rD := fun v => (FieldInterpretation.real.withHeadInterpretation E).root (a + b * v) 2) sE sA
  obtain ⟨a0, a2, -⟩ := sA
  obtain ⟨c0, c2, -⟩ := sC
  obtain ⟨e0, e2, -⟩ := sE
  obtain ⟨g0, g2, -⟩ := sG
  obtain ⟨d1, -, z1, r1⟩ := q1
  obtain ⟨d2, -, z2, r2⟩ := q2
  have dn : (f * (a + b * v) - (e + f * v) * b) ≠ 0 := by
    intro z
    exact n1 (by linear_combination -z)
  have t1 : 1 + (b * c + -1 * a * d) * ((e + f * v) * (a + b * v)⁻¹) * (d * e + -1 * c * f)⁻¹ = (b * e + -1 * a * f) * (c + d * v) * ((d * e + -1 * c * f) * (a + b * v))⁻¹ := one_add_mul_ratio_eq_quotient n2 A0 (by ring)
  have t2 : 1 + -1 * (b * g + -1 * a * h) * ((e + f * v) * (a + b * v)⁻¹) * (f * g + -1 * e * h)⁻¹ = (-1 * (b * e + -1 * a * f)) * (g + h * v) * ((f * g + -1 * e * h) * (a + b * v))⁻¹ := one_add_mul_ratio_eq_quotient n3 A0 (by ring)
  simp only [y2, t1, t2]
  refine ⟨⟨?_, dy, ?_⟩, ⟨?_, hκ⟩, ?_, ?_⟩
  · simp only [n1, n2, n3, A0, C0, E0, G0, rA, rC, rE, rG, a0, c0, e0, g0, d1, d2, r1, r2, mul_eq_zero, inv_eq_zero, neg_eq_zero, or_false, not_false_eq_true, and_self, true_and, and_true]
  · exact mul_ne_zero (dn) (inv_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero A0) a0) e0))
  · simp only [n1, n2, n3, A0, C0, E0, G0, rA, rC, rE, rG, a0, c0, e0, g0, d1, d2, r1, r2, mul_eq_zero, inv_eq_zero, neg_eq_zero, or_false, not_false_eq_true, and_self, true_and, and_true, neg_ne_zero, one_ne_zero]
  · simp only [n1, n2, n3, A0, C0, E0, G0, rA, rC, rE, rG, a0, c0, e0, g0, d1, d2, r1, r2, mul_eq_zero, inv_eq_zero, neg_eq_zero, or_false, not_false_eq_true, and_self, true_and, and_true, one_mul]
  · rw [← hκ]
    replace z1 := sq_mul_eq_of_sq_eq_quotient n2 A0 z1
    replace z2 := sq_mul_eq_of_sq_eq_quotient n3 A0 z2
    generalize (FieldInterpretation.real.withHeadInterpretation E).root ((b * e + -1 * a * f) * (c + d * v) * ((d * e + -1 * c * f) * (a + b * v))⁻¹) 2 = R1 at z1 r1 ⊢
    generalize (FieldInterpretation.real.withHeadInterpretation E).root ((-1 * (b * e + -1 * a * f)) * (g + h * v) * ((f * g + -1 * e * h) * (a + b * v))⁻¹) 2 = R2 at z2 r2 ⊢
    generalize (FieldInterpretation.real.withHeadInterpretation E).root (a + b * v) 2 = RA at a0 a2 ⊢
    generalize (FieldInterpretation.real.withHeadInterpretation E).root (c + d * v) 2 = RC at c0 c2 ⊢
    generalize (FieldInterpretation.real.withHeadInterpretation E).root (e + f * v) 2 = RE at e0 e2 ⊢
    generalize (FieldInterpretation.real.withHeadInterpretation E).root (g + h * v) 2 = RG at g0 g2 ⊢
    have dk : (f * (a + b * v) - (e + f * v) * b) = -1 * (b * e + -1 * a * f) := by ring
    rw [dk]
    generalize (b * e + -1 * a * f) = N1 at n1 z1 z2 ⊢
    generalize (d * e + -1 * c * f) = N2 at n2 z1 ⊢
    generalize (f * g + -1 * e * h) = N3 at n3 z2 ⊢
    generalize (a + b * v) = A at *
    field_simp
    linear_combination z2 + N1 * g2

theorem rubi01_01_01_04Version4_16Rule030OneOverFourSqrtsOfLinearSubstitutionAwayFromBranchCuts_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_01_01_04Version4_16Rule030OneOverFourSqrtsOfLinearSubstitutionAwayFromBranchCuts.heads rubi01_01_01_04Version4_16Rule030OneOverFourSqrtsOfLinearSubstitutionAwayFromBranchCuts .complex := by
  refine holdsOffAllCutsWithHeads_substitution_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_01_01_04Version4_16Rule030OneOverFourSqrtsOfLinearSubstitutionAwayFromBranchCuts.heads]) (fun E => ?_) fun E => ?_
  · have L := InterpretationLaws.complexWithHeads E
    refine branchCutsAreThin_of_varying_or_slitPlane_bases fun env hc t hF e he => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    all_goals simp only [rubi01_01_01_04Version4_16Rule030OneOverFourSqrtsOfLinearSubstitutionAwayFromBranchCuts] at hc hF ⊢
    all_goals read_rule at hc hF ⊢
    all_goals generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "h" = h at hc hF ⊢
    · obtain ⟨n1, n2, n3⟩ := hc
      have hA := (InterpretationLawsNearPoint.complexWithHeads E).eventually_linear_radicand_ne_zero (hF.mono fun v h => (h.1.1.1.1)) (by by_contra z; push Not at z; exact n1 (by rw [z.1, z.2]; ring))
      have := hasNonzeroDerivativeNear_or_mem_slitPlane_linear_ratio (s := fun v => v) (k := (b * e + -1 * a * f)) (m := (d * e + -1 * c * f)) (p := (b * c + -1 * a * d)) (a := a) (b := b) (c := c) (d := d) (x₀ := e) (x₁ := f) (HasNonzeroDerivativeNear.var t) n2
        (hA.mono fun v h => h.2.2) (by ring) (by ring) (fun z => n1 (by linear_combination -z))
      exact ⟨this.1, this.2⟩
    · obtain ⟨n1, n2, n3⟩ := hc
      have hA := (InterpretationLawsNearPoint.complexWithHeads E).eventually_linear_radicand_ne_zero (hF.mono fun v h => (h.1.1.1.1)) (by by_contra z; push Not at z; exact n1 (by rw [z.1, z.2]; ring))
      have := hasNonzeroDerivativeNear_or_mem_slitPlane_linear_ratio (s := fun v => v) (k := (-1 * (b * e + -1 * a * f))) (m := (f * g + -1 * e * h)) (p := -1 * (b * g + -1 * a * h)) (a := a) (b := b) (c := g) (d := h) (x₀ := e) (x₁ := f) (HasNonzeroDerivativeNear.var t) n3
        (hA.mono fun v h => h.2.2) (by ring) (by ring) (fun z => n1 (by linear_combination -z))
      exact ⟨this.1, this.2⟩
  refine (InterpretationLaws.complexWithHeads E).substitution_holds_with_locally_constant_factor _ (by decide) (fun ρ h => termIsDefined_and_mem_slitPlane_of_undefinedOnBranchCutsOf_pair E _ _ _ ρ h) (fun ρ => ?_) fun env hc t hF => ?_
  · rw [evalWithPowers_undefinedOnBranchCutsOf, ((InterpretationLaws.complexWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
  have L := InterpretationLaws.complexWithHeads E
  simp only [rubi01_01_01_04Version4_16Rule030OneOverFourSqrtsOfLinearSubstitutionAwayFromBranchCuts] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "h" = h at hc hF ⊢
  obtain ⟨n1, n2, n3⟩ := hc
  have O := InterpretationLawsNearPoint.complexWithHeads E
  have hA := O.eventually_linear_radicand_ne_zero (hF.mono fun v h => h.1.1.1.1.1) (by by_contra z; push Not at z; exact n1 (by rw [z.1, z.2]; ring))
  have hC := O.eventually_linear_radicand_ne_zero (hF.mono fun v h => h.1.1.1.1.2) (by by_contra z; push Not at z; exact n2 (by rw [z.1, z.2]; ring))
  have hE := O.eventually_linear_radicand_ne_zero (hF.mono fun v h => h.1.1.1.2) (by by_contra z; push Not at z; exact n1 (by rw [z.1, z.2]; ring))
  have hG := O.eventually_linear_radicand_ne_zero (hF.mono fun v h => h.1.1.2) (by by_contra z; push Not at z; exact n3 (by rw [z.1, z.2]; ring))
  have q1 : ∀ᶠ v in 𝓝 t, (FieldInterpretation.complex.withHeadInterpretation E).rootDefined ((b * e + -1 * a * f) * (c + d * v) * ((d * e + -1 * c * f) * (a + b * v))⁻¹) 2 ∧ (b * e + -1 * a * f) * (c + d * v) * ((d * e + -1 * c * f) * (a + b * v))⁻¹ ≠ 0 := hF.mono fun v h =>
    ⟨rootDefined_complex_of_mem_slitPlane E h.2.1, Complex.slitPlane_ne_zero h.2.1⟩
  have q2 : ∀ᶠ v in 𝓝 t, (FieldInterpretation.complex.withHeadInterpretation E).rootDefined ((-1 * (b * e + -1 * a * f)) * (g + h * v) * ((f * g + -1 * e * h) * (a + b * v))⁻¹) 2 ∧ (-1 * (b * e + -1 * a * f)) * (g + h * v) * ((f * g + -1 * e * h) * (a + b * v))⁻¹ ≠ 0 := hF.mono fun v h =>
    ⟨rootDefined_complex_of_mem_slitPlane E h.2.2, Complex.slitPlane_ne_zero h.2.2⟩
  have kA := (hA.self_of_nhds.1).hasDerivAt.continuousAt
  have sA := L.eventually_hasStrictDerivAt_root_comp hA
  have kC := (hC.self_of_nhds.1).hasDerivAt.continuousAt
  have sC := L.eventually_hasStrictDerivAt_root_comp hC
  have kE := (hE.self_of_nhds.1).hasDerivAt.continuousAt
  have sE := L.eventually_hasStrictDerivAt_root_comp hE
  have kG := (hG.self_of_nhds.1).hasDerivAt.continuousAt
  have sG := L.eventually_hasStrictDerivAt_root_comp hG
  have c1 := L.continuousAt_root_comp (u := fun v => (b * e + -1 * a * f) * (c + d * v) * ((d * e + -1 * c * f) * (a + b * v))⁻¹) ((continuousAt_const.mul kC).mul ((continuousAt_const.mul kA).inv₀ (mul_ne_zero n2 hA.self_of_nhds.2.2))) q1.self_of_nhds
  replace q1 := q1.mono fun v h => L.root_sq_eq_and_root_ne_zero h
  have c2 := L.continuousAt_root_comp (u := fun v => (-1 * (b * e + -1 * a * f)) * (g + h * v) * ((f * g + -1 * e * h) * (a + b * v))⁻¹) ((continuousAt_const.mul kG).mul ((continuousAt_const.mul kA).inv₀ (mul_ne_zero n3 hA.self_of_nhds.2.2))) q2.self_of_nhds
  replace q2 := q2.mono fun v h => L.root_sq_eq_and_root_ne_zero h
  have cA := sA.self_of_nhds.2.2.hasDerivAt.continuousAt
  have eA : ∀ v, (FieldInterpretation.complex.withHeadInterpretation E).root (a + b * v) 2 = (FieldInterpretation.complex.withHeadInterpretation E).root (a + b * v) 2 := fun _ => rfl
  have cC := sC.self_of_nhds.2.2.hasDerivAt.continuousAt
  have eC : ∀ v, (FieldInterpretation.complex.withHeadInterpretation E).root (c + d * v) 2 = (FieldInterpretation.complex.withHeadInterpretation E).root (c + d * v) 2 := fun _ => rfl
  have cE := sE.self_of_nhds.2.2.hasDerivAt.continuousAt
  have eE : ∀ v, (FieldInterpretation.complex.withHeadInterpretation E).root (e + f * v) 2 = (FieldInterpretation.complex.withHeadInterpretation E).root (e + f * v) 2 := fun _ => rfl
  have cG := sG.self_of_nhds.2.2.hasDerivAt.continuousAt
  have eG : ∀ v, (FieldInterpretation.complex.withHeadInterpretation E).root (g + h * v) 2 = (FieldInterpretation.complex.withHeadInterpretation E).root (g + h * v) 2 := fun _ => rfl
  have hκ := eventually_const_of_sq (κ := fun v => 2 * (FieldInterpretation.complex.withHeadInterpretation E).root (g + h * v) 2 * (FieldInterpretation.complex.withHeadInterpretation E).root ((b * e + -1 * a * f) * (c + d * v) * ((d * e + -1 * c * f) * (a + b * v))⁻¹) 2 * ((f * g + -1 * e * h) * (FieldInterpretation.complex.withHeadInterpretation E).root (c + d * v) 2 * (FieldInterpretation.complex.withHeadInterpretation E).root ((-1 * (b * e + -1 * a * f)) * (g + h * v) * ((f * g + -1 * e * h) * (a + b * v))⁻¹) 2)⁻¹) (t := t)
      (K := -4 * ((f * g + -1 * e * h) * (d * e + -1 * c * f))⁻¹) (((continuousAt_const.mul cG).mul c1).mul (((continuousAt_const.mul cC).mul c2).inv₀ (mul_ne_zero (mul_ne_zero n3 sC.self_of_nhds.1) q2.self_of_nhds.2.2.2)))
      (by exact mul_ne_zero (by norm_num) (inv_ne_zero (mul_ne_zero n3 n2))) (by
    filter_upwards [hF, hA, hC, hE, hG, sA, sC, sE, sG, q1, q2] with v hv hA hC hE hG sA sC sE sG q1 q2
    obtain ⟨-, -, A0⟩ := hA
    obtain ⟨-, -, C0⟩ := hC
    obtain ⟨-, -, E0⟩ := hE
    obtain ⟨-, -, G0⟩ := hG
    simp only [mul_pow, inv_pow, sA.2.1, sC.2.1, sE.2.1, sG.2.1, q1.2.2.1, q2.2.2.1]
    generalize (a + b * v) = A at A0 ⊢
    generalize (c + d * v) = C at C0 ⊢
    generalize (e + f * v) = E at E0 ⊢
    generalize (g + h * v) = G at G0 ⊢
    generalize (b * e + -1 * a * f) = N1 at n1 ⊢
    generalize (d * e + -1 * c * f) = N2 at n2 ⊢
    generalize (f * g + -1 * e * h) = N3 at n3 ⊢
    field_simp
    try ring)
  refine ⟨2 * (FieldInterpretation.complex.withHeadInterpretation E).root (g + h * t) 2 * (FieldInterpretation.complex.withHeadInterpretation E).root ((b * e + -1 * a * f) * (c + d * t) * ((d * e + -1 * c * f) * (a + b * t))⁻¹) 2 * ((f * g + -1 * e * h) * (FieldInterpretation.complex.withHeadInterpretation E).root (c + d * t) 2 * (FieldInterpretation.complex.withHeadInterpretation E).root ((-1 * (b * e + -1 * a * f)) * (g + h * t) * ((f * g + -1 * e * h) * (a + b * t))⁻¹) 2)⁻¹, fun v => (f * (a + b * v) - (e + f * v) * b) * (2 * (a + b * v) * (FieldInterpretation.complex.withHeadInterpretation E).root (a + b * v) 2 * (FieldInterpretation.complex.withHeadInterpretation E).root (e + f * v) 2)⁻¹, ?_⟩
  filter_upwards [hF, hA, hC, hE, hG, sA, sC, sE, sG, q1, q2, hκ] with v hv hA hC hE hG sA sC sE sG q1 q2 hκ
  have y2 : ((FieldInterpretation.complex.withHeadInterpretation E).root (e + f * v) 2 * ((FieldInterpretation.complex.withHeadInterpretation E).root (a + b * v) 2)⁻¹) ^ 2 = (e + f * v) * (a + b * v)⁻¹ := by
    rw [mul_pow, inv_pow, sE.2.1, sA.2.1]
  obtain ⟨-, rA, A0⟩ := hA
  obtain ⟨-, rC, C0⟩ := hC
  obtain ⟨-, rE, E0⟩ := hE
  obtain ⟨-, rG, G0⟩ := hG
  have dy := hasStrictDerivAt_root_div_root (rN := fun v => (FieldInterpretation.complex.withHeadInterpretation E).root (e + f * v) 2) (rD := fun v => (FieldInterpretation.complex.withHeadInterpretation E).root (a + b * v) 2) sE sA
  obtain ⟨a0, a2, -⟩ := sA
  obtain ⟨c0, c2, -⟩ := sC
  obtain ⟨e0, e2, -⟩ := sE
  obtain ⟨g0, g2, -⟩ := sG
  obtain ⟨d1, -, z1, r1⟩ := q1
  obtain ⟨d2, -, z2, r2⟩ := q2
  have dn : (f * (a + b * v) - (e + f * v) * b) ≠ 0 := by
    intro z
    exact n1 (by linear_combination -z)
  have t1 : 1 + (b * c + -1 * a * d) * ((e + f * v) * (a + b * v)⁻¹) * (d * e + -1 * c * f)⁻¹ = (b * e + -1 * a * f) * (c + d * v) * ((d * e + -1 * c * f) * (a + b * v))⁻¹ := one_add_mul_ratio_eq_quotient n2 A0 (by ring)
  have t2 : 1 + -1 * (b * g + -1 * a * h) * ((e + f * v) * (a + b * v)⁻¹) * (f * g + -1 * e * h)⁻¹ = (-1 * (b * e + -1 * a * f)) * (g + h * v) * ((f * g + -1 * e * h) * (a + b * v))⁻¹ := one_add_mul_ratio_eq_quotient n3 A0 (by ring)
  simp only [y2, t1, t2]
  refine ⟨⟨?_, dy, ?_⟩, ⟨?_, hκ⟩, ?_, ?_⟩
  · simp only [n1, n2, n3, A0, C0, E0, G0, rA, rC, rE, rG, a0, c0, e0, g0, d1, d2, r1, r2, mul_eq_zero, inv_eq_zero, neg_eq_zero, or_false, not_false_eq_true, and_self, true_and, and_true]
  · exact mul_ne_zero (dn) (inv_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero A0) a0) e0))
  · simp only [n1, n2, n3, A0, C0, E0, G0, rA, rC, rE, rG, a0, c0, e0, g0, d1, d2, r1, r2, mul_eq_zero, inv_eq_zero, neg_eq_zero, or_false, not_false_eq_true, and_self, true_and, and_true, neg_ne_zero, one_ne_zero]
  · simp only [n1, n2, n3, A0, C0, E0, G0, rA, rC, rE, rG, a0, c0, e0, g0, d1, d2, r1, r2, mul_eq_zero, inv_eq_zero, neg_eq_zero, or_false, not_false_eq_true, and_self, true_and, and_true, one_mul]
  · rw [← hκ]
    replace z1 := sq_mul_eq_of_sq_eq_quotient n2 A0 z1
    replace z2 := sq_mul_eq_of_sq_eq_quotient n3 A0 z2
    generalize (FieldInterpretation.complex.withHeadInterpretation E).root ((b * e + -1 * a * f) * (c + d * v) * ((d * e + -1 * c * f) * (a + b * v))⁻¹) 2 = R1 at z1 r1 ⊢
    generalize (FieldInterpretation.complex.withHeadInterpretation E).root ((-1 * (b * e + -1 * a * f)) * (g + h * v) * ((f * g + -1 * e * h) * (a + b * v))⁻¹) 2 = R2 at z2 r2 ⊢
    generalize (FieldInterpretation.complex.withHeadInterpretation E).root (a + b * v) 2 = RA at a0 a2 ⊢
    generalize (FieldInterpretation.complex.withHeadInterpretation E).root (c + d * v) 2 = RC at c0 c2 ⊢
    generalize (FieldInterpretation.complex.withHeadInterpretation E).root (e + f * v) 2 = RE at e0 e2 ⊢
    generalize (FieldInterpretation.complex.withHeadInterpretation E).root (g + h * v) 2 = RG at g0 g2 ⊢
    have dk : (f * (a + b * v) - (e + f * v) * b) = -1 * (b * e + -1 * a * f) := by ring
    rw [dk]
    generalize (b * e + -1 * a * f) = N1 at n1 z1 z2 ⊢
    generalize (d * e + -1 * c * f) = N2 at n2 z1 ⊢
    generalize (f * g + -1 * e * h) = N3 at n3 z2 ⊢
    generalize (a + b * v) = A at *
    field_simp
    linear_combination z2 + N1 * g2

theorem rubi01_01_01_04Version4_16Rule030OneOverFourSqrtsOfLinearSubstitutionAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_04Version4_16Rule030OneOverFourSqrtsOfLinearSubstitutionAwayFromBranchCuts.heads rubi01_01_01_04Version4_16Rule030OneOverFourSqrtsOfLinearSubstitutionAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) rubi01_01_01_04Version4_16Rule030OneOverFourSqrtsOfLinearSubstitutionAwayFromBranchCuts_holds_off_all_cuts

theorem rubi01_01_01_04Version4_16Rule036SqrtLinearOverProductOfLinearToThreeHalvesAndTwoSqrtsOfLinearSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_04Version4_16Rule036SqrtLinearOverProductOfLinearToThreeHalvesAndTwoSqrtsOfLinearSubstitution.heads rubi01_01_01_04Version4_16Rule036SqrtLinearOverProductOfLinearToThreeHalvesAndTwoSqrtsOfLinearSubstitution .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_04Version4_16Rule036SqrtLinearOverProductOfLinearToThreeHalvesAndTwoSqrtsOfLinearSubstitution.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).substitution_holds_with_locally_constant_factor (fun _ => True) (by decide) (fun ρ h => ⟨((InterpretationLaws.realWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩)
    (fun ρ => ((InterpretationLaws.realWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).1) fun env hc t hF => ?_
  have L := InterpretationLaws.realWithHeads E
  simp only [rubi01_01_01_04Version4_16Rule036SqrtLinearOverProductOfLinearToThreeHalvesAndTwoSqrtsOfLinearSubstitution] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "h" = h at hc hF ⊢
  have n1 := left_ne_zero_of_mul hc.1.ne'
  have n2 := right_ne_zero_of_mul hc.1.ne'
  have n3 := right_ne_zero_of_mul hc.2.ne'
  obtain ⟨p1, p2⟩ := hc
  have O := InterpretationLawsNearPoint.realWithHeads E
  have hA := O.eventually_linear_radicand_ne_zero (hF.mono fun v h => (L.pow_three_halves_eq_mul_root h.2.1.1.1).1) (by by_contra z; push Not at z; exact n1 (by rw [z.1, z.2]; ring))
  have hC := O.eventually_linear_radicand_ne_zero (hF.mono fun v h => h.1) (by by_contra z; push Not at z; exact n2 (by rw [z.1, z.2]; ring))
  have hE := O.eventually_linear_radicand_ne_zero (hF.mono fun v h => h.2.1.1.2) (by by_contra z; push Not at z; exact n1 (by rw [z.1, z.2]; ring))
  have hG := O.eventually_linear_radicand_ne_zero (hF.mono fun v h => h.2.1.2) (by by_contra z; push Not at z; exact n3 (by rw [z.1, z.2]; ring))
  have q1 : ∀ᶠ v in 𝓝 t, (FieldInterpretation.real.withHeadInterpretation E).rootDefined ((b * e + -1 * a * f) * (c + d * v) * ((d * e + -1 * c * f) * (a + b * v))⁻¹) 2 ∧ (b * e + -1 * a * f) * (c + d * v) * ((d * e + -1 * c * f) * (a + b * v))⁻¹ ≠ 0 := by
    filter_upwards [hC, hA] with v h1 h2
    exact rootDefined_real_quotient_of_pos p1 (pos_of_rootDefined_real_of_ne_zero h1.2.1 h1.2.2) (pos_of_rootDefined_real_of_ne_zero h2.2.1 h2.2.2)
  have q2 : ∀ᶠ v in 𝓝 t, (FieldInterpretation.real.withHeadInterpretation E).rootDefined ((-1 * (b * e + -1 * a * f)) * (g + h * v) * ((f * g + -1 * e * h) * (a + b * v))⁻¹) 2 ∧ (-1 * (b * e + -1 * a * f)) * (g + h * v) * ((f * g + -1 * e * h) * (a + b * v))⁻¹ ≠ 0 := by
    filter_upwards [hG, hA] with v h1 h2
    exact rootDefined_real_quotient_of_pos p2 (pos_of_rootDefined_real_of_ne_zero h1.2.1 h1.2.2) (pos_of_rootDefined_real_of_ne_zero h2.2.1 h2.2.2)
  have kA := (hA.self_of_nhds.1).hasDerivAt.continuousAt
  have sA := L.eventually_hasStrictDerivAt_root_comp hA
  have kC := (hC.self_of_nhds.1).hasDerivAt.continuousAt
  have sC := L.eventually_hasStrictDerivAt_root_comp hC
  have kE := (hE.self_of_nhds.1).hasDerivAt.continuousAt
  have sE := L.eventually_hasStrictDerivAt_root_comp hE
  have kG := (hG.self_of_nhds.1).hasDerivAt.continuousAt
  have sG := L.eventually_hasStrictDerivAt_root_comp hG
  have c1 := L.continuousAt_root_comp (u := fun v => (b * e + -1 * a * f) * (c + d * v) * ((d * e + -1 * c * f) * (a + b * v))⁻¹) ((continuousAt_const.mul kC).mul ((continuousAt_const.mul kA).inv₀ (mul_ne_zero n2 hA.self_of_nhds.2.2))) q1.self_of_nhds
  replace q1 := q1.mono fun v h => L.root_sq_eq_and_root_ne_zero h
  have c2 := L.continuousAt_root_comp (u := fun v => (-1 * (b * e + -1 * a * f)) * (g + h * v) * ((f * g + -1 * e * h) * (a + b * v))⁻¹) ((continuousAt_const.mul kG).mul ((continuousAt_const.mul kA).inv₀ (mul_ne_zero n3 hA.self_of_nhds.2.2))) q2.self_of_nhds
  replace q2 := q2.mono fun v h => L.root_sq_eq_and_root_ne_zero h
  have cA := sA.self_of_nhds.2.2.hasDerivAt.continuousAt
  have eA : ∀ v, (FieldInterpretation.real.withHeadInterpretation E).root (a + b * v) 2 = (FieldInterpretation.real.withHeadInterpretation E).root (a + b * v) 2 := fun _ => rfl
  have cC := sC.self_of_nhds.2.2.hasDerivAt.continuousAt
  have eC : ∀ v, (FieldInterpretation.real.withHeadInterpretation E).root (c + d * v) 2 = (FieldInterpretation.real.withHeadInterpretation E).root (c + d * v) 2 := fun _ => rfl
  have cE := sE.self_of_nhds.2.2.hasDerivAt.continuousAt
  have eE : ∀ v, (FieldInterpretation.real.withHeadInterpretation E).root (e + f * v) 2 = (FieldInterpretation.real.withHeadInterpretation E).root (e + f * v) 2 := fun _ => rfl
  have cG := sG.self_of_nhds.2.2.hasDerivAt.continuousAt
  have eG : ∀ v, (FieldInterpretation.real.withHeadInterpretation E).root (g + h * v) 2 = (FieldInterpretation.real.withHeadInterpretation E).root (g + h * v) 2 := fun _ => rfl
  have hκ := eventually_const_of_sq (κ := fun v => -2 * (FieldInterpretation.real.withHeadInterpretation E).root (c + d * v) 2 * (FieldInterpretation.real.withHeadInterpretation E).root ((-1 * (b * e + -1 * a * f)) * (g + h * v) * ((f * g + -1 * e * h) * (a + b * v))⁻¹) 2 * ((b * e + -1 * a * f) * (FieldInterpretation.real.withHeadInterpretation E).root (g + h * v) 2 * (FieldInterpretation.real.withHeadInterpretation E).root ((b * e + -1 * a * f) * (c + d * v) * ((d * e + -1 * c * f) * (a + b * v))⁻¹) 2)⁻¹) (t := t)
      (K := -4 * (d * e + -1 * c * f) * ((b * e + -1 * a * f) ^ 2 * (f * g + -1 * e * h))⁻¹) (((continuousAt_const.mul cC).mul c2).mul (((continuousAt_const.mul cG).mul c1).inv₀ (mul_ne_zero (mul_ne_zero n1 sG.self_of_nhds.1) q1.self_of_nhds.2.2.2)))
      (by exact mul_ne_zero (mul_ne_zero (by norm_num) n2) (inv_ne_zero (mul_ne_zero (pow_ne_zero 2 n1) n3))) (by
    filter_upwards [hF, hA, hC, hE, hG, sA, sC, sE, sG, q1, q2] with v hv hA hC hE hG sA sC sE sG q1 q2
    obtain ⟨-, -, A0⟩ := hA
    obtain ⟨-, -, C0⟩ := hC
    obtain ⟨-, -, E0⟩ := hE
    obtain ⟨-, -, G0⟩ := hG
    simp only [mul_pow, inv_pow, sA.2.1, sC.2.1, sE.2.1, sG.2.1, q1.2.2.1, q2.2.2.1]
    generalize (a + b * v) = A at A0 ⊢
    generalize (c + d * v) = C at C0 ⊢
    generalize (e + f * v) = E at E0 ⊢
    generalize (g + h * v) = G at G0 ⊢
    generalize (b * e + -1 * a * f) = N1 at n1 ⊢
    generalize (d * e + -1 * c * f) = N2 at n2 ⊢
    generalize (f * g + -1 * e * h) = N3 at n3 ⊢
    field_simp
    try ring)
  refine ⟨-2 * (FieldInterpretation.real.withHeadInterpretation E).root (c + d * t) 2 * (FieldInterpretation.real.withHeadInterpretation E).root ((-1 * (b * e + -1 * a * f)) * (g + h * t) * ((f * g + -1 * e * h) * (a + b * t))⁻¹) 2 * ((b * e + -1 * a * f) * (FieldInterpretation.real.withHeadInterpretation E).root (g + h * t) 2 * (FieldInterpretation.real.withHeadInterpretation E).root ((b * e + -1 * a * f) * (c + d * t) * ((d * e + -1 * c * f) * (a + b * t))⁻¹) 2)⁻¹, fun v => (f * (a + b * v) - (e + f * v) * b) * (2 * (a + b * v) * (FieldInterpretation.real.withHeadInterpretation E).root (a + b * v) 2 * (FieldInterpretation.real.withHeadInterpretation E).root (e + f * v) 2)⁻¹, ?_⟩
  filter_upwards [hF, hA, hC, hE, hG, sA, sC, sE, sG, q1, q2, hκ] with v hv hA hC hE hG sA sC sE sG q1 q2 hκ
  have y2 : ((FieldInterpretation.real.withHeadInterpretation E).root (e + f * v) 2 * ((FieldInterpretation.real.withHeadInterpretation E).root (a + b * v) 2)⁻¹) ^ 2 = (e + f * v) * (a + b * v)⁻¹ := by
    rw [mul_pow, inv_pow, sE.2.1, sA.2.1]
  obtain ⟨-, rA, A0⟩ := hA
  obtain ⟨-, rC, C0⟩ := hC
  obtain ⟨-, rE, E0⟩ := hE
  obtain ⟨-, rG, G0⟩ := hG
  have dy := hasStrictDerivAt_root_div_root (rN := fun v => (FieldInterpretation.real.withHeadInterpretation E).root (e + f * v) 2) (rD := fun v => (FieldInterpretation.real.withHeadInterpretation E).root (a + b * v) 2) sE sA
  obtain ⟨a0, a2, -⟩ := sA
  obtain ⟨c0, c2, -⟩ := sC
  obtain ⟨e0, e2, -⟩ := sE
  obtain ⟨g0, g2, -⟩ := sG
  obtain ⟨d1, -, z1, r1⟩ := q1
  obtain ⟨d2, -, z2, r2⟩ := q2
  have dn : (f * (a + b * v) - (e + f * v) * b) ≠ 0 := by
    intro z
    exact n1 (by linear_combination -z)
  have t1 : 1 + (b * c + -1 * a * d) * ((e + f * v) * (a + b * v)⁻¹) * (d * e + -1 * c * f)⁻¹ = (b * e + -1 * a * f) * (c + d * v) * ((d * e + -1 * c * f) * (a + b * v))⁻¹ := one_add_mul_ratio_eq_quotient n2 A0 (by ring)
  have t2 : 1 + -1 * (b * g + -1 * a * h) * ((e + f * v) * (a + b * v)⁻¹) * (f * g + -1 * e * h)⁻¹ = (-1 * (b * e + -1 * a * f)) * (g + h * v) * ((f * g + -1 * e * h) * (a + b * v))⁻¹ := one_add_mul_ratio_eq_quotient n3 A0 (by ring)
  obtain ⟨-, p3, p4, p5⟩ := L.pow_three_halves_eq_mul_root hv.2.1.1.1
  simp only [y2, t1, t2]
  refine ⟨⟨?_, dy, ?_⟩, ⟨?_, hκ⟩, ?_, ?_⟩
  · simp only [n1, n2, n3, A0, C0, E0, G0, rA, rC, rE, rG, a0, c0, e0, g0, d1, d2, r1, r2, mul_eq_zero, inv_eq_zero, neg_eq_zero, or_false, not_false_eq_true, and_self, true_and, and_true, p3, p5]
  · exact mul_ne_zero (dn) (inv_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero A0) a0) e0))
  · simp only [n1, n2, n3, A0, C0, E0, G0, rA, rC, rE, rG, a0, c0, e0, g0, d1, d2, r1, r2, mul_eq_zero, inv_eq_zero, neg_eq_zero, or_false, not_false_eq_true, and_self, true_and, and_true, p3, p5, neg_ne_zero, one_ne_zero]
  · simp only [n1, n2, n3, A0, C0, E0, G0, rA, rC, rE, rG, a0, c0, e0, g0, d1, d2, r1, r2, mul_eq_zero, inv_eq_zero, neg_eq_zero, or_false, not_false_eq_true, and_self, true_and, and_true, p3, p5, one_mul]
  · rw [← hκ, p4]
    replace z1 := sq_mul_eq_of_sq_eq_quotient n2 A0 z1
    replace z2 := sq_mul_eq_of_sq_eq_quotient n3 A0 z2
    generalize (FieldInterpretation.real.withHeadInterpretation E).root ((b * e + -1 * a * f) * (c + d * v) * ((d * e + -1 * c * f) * (a + b * v))⁻¹) 2 = R1 at z1 r1 ⊢
    generalize (FieldInterpretation.real.withHeadInterpretation E).root ((-1 * (b * e + -1 * a * f)) * (g + h * v) * ((f * g + -1 * e * h) * (a + b * v))⁻¹) 2 = R2 at z2 r2 ⊢
    generalize (FieldInterpretation.real.withHeadInterpretation E).root (a + b * v) 2 = RA at a0 a2 ⊢
    generalize (FieldInterpretation.real.withHeadInterpretation E).root (c + d * v) 2 = RC at c0 c2 ⊢
    generalize (FieldInterpretation.real.withHeadInterpretation E).root (e + f * v) 2 = RE at e0 e2 ⊢
    generalize (FieldInterpretation.real.withHeadInterpretation E).root (g + h * v) 2 = RG at g0 g2 ⊢
    have dk : (f * (a + b * v) - (e + f * v) * b) = -1 * (b * e + -1 * a * f) := by ring
    rw [dk]
    generalize (b * e + -1 * a * f) = N1 at n1 z1 z2 ⊢
    generalize (d * e + -1 * c * f) = N2 at n2 z1 ⊢
    generalize (f * g + -1 * e * h) = N3 at n3 z2 ⊢
    generalize (a + b * v) = A at *
    field_simp
    done

theorem rubi01_01_01_04Version4_16Rule036SqrtLinearOverProductOfLinearToThreeHalvesAndTwoSqrtsOfLinearSubstitutionAwayFromBranchCuts_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_01_01_04Version4_16Rule036SqrtLinearOverProductOfLinearToThreeHalvesAndTwoSqrtsOfLinearSubstitutionAwayFromBranchCuts.heads rubi01_01_01_04Version4_16Rule036SqrtLinearOverProductOfLinearToThreeHalvesAndTwoSqrtsOfLinearSubstitutionAwayFromBranchCuts .complex := by
  refine holdsOffAllCutsWithHeads_substitution_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_01_01_04Version4_16Rule036SqrtLinearOverProductOfLinearToThreeHalvesAndTwoSqrtsOfLinearSubstitutionAwayFromBranchCuts.heads]) (fun E => ?_) fun E => ?_
  · have L := InterpretationLaws.complexWithHeads E
    refine branchCutsAreThin_of_varying_or_slitPlane_bases fun env hc t hF e he => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    all_goals simp only [rubi01_01_01_04Version4_16Rule036SqrtLinearOverProductOfLinearToThreeHalvesAndTwoSqrtsOfLinearSubstitutionAwayFromBranchCuts] at hc hF ⊢
    all_goals read_rule at hc hF ⊢
    all_goals generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "h" = h at hc hF ⊢
    · obtain ⟨n1, n2, n3⟩ := hc
      have hA := (InterpretationLawsNearPoint.complexWithHeads E).eventually_linear_radicand_ne_zero (hF.mono fun v h => (L.pow_three_halves_eq_mul_root h.2.1.1.1).1) (by by_contra z; push Not at z; exact n1 (by rw [z.1, z.2]; ring))
      have := hasNonzeroDerivativeNear_or_mem_slitPlane_linear_ratio (s := fun v => v) (k := (b * e + -1 * a * f)) (m := (d * e + -1 * c * f)) (p := (b * c + -1 * a * d)) (a := a) (b := b) (c := c) (d := d) (x₀ := e) (x₁ := f) (HasNonzeroDerivativeNear.var t) n2
        (hA.mono fun v h => h.2.2) (by ring) (by ring) (fun z => n1 (by linear_combination -z))
      exact ⟨this.1, this.2⟩
    · obtain ⟨n1, n2, n3⟩ := hc
      have hA := (InterpretationLawsNearPoint.complexWithHeads E).eventually_linear_radicand_ne_zero (hF.mono fun v h => (L.pow_three_halves_eq_mul_root h.2.1.1.1).1) (by by_contra z; push Not at z; exact n1 (by rw [z.1, z.2]; ring))
      have := hasNonzeroDerivativeNear_or_mem_slitPlane_linear_ratio (s := fun v => v) (k := (-1 * (b * e + -1 * a * f))) (m := (f * g + -1 * e * h)) (p := -1 * (b * g + -1 * a * h)) (a := a) (b := b) (c := g) (d := h) (x₀ := e) (x₁ := f) (HasNonzeroDerivativeNear.var t) n3
        (hA.mono fun v h => h.2.2) (by ring) (by ring) (fun z => n1 (by linear_combination -z))
      exact ⟨this.1, this.2⟩
  refine (InterpretationLaws.complexWithHeads E).substitution_holds_with_locally_constant_factor _ (by decide) (fun ρ h => termIsDefined_and_mem_slitPlane_of_undefinedOnBranchCutsOf_pair E _ _ _ ρ h) (fun ρ => ?_) fun env hc t hF => ?_
  · rw [evalWithPowers_undefinedOnBranchCutsOf, ((InterpretationLaws.complexWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
  have L := InterpretationLaws.complexWithHeads E
  simp only [rubi01_01_01_04Version4_16Rule036SqrtLinearOverProductOfLinearToThreeHalvesAndTwoSqrtsOfLinearSubstitutionAwayFromBranchCuts] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "h" = h at hc hF ⊢
  obtain ⟨n1, n2, n3⟩ := hc
  have O := InterpretationLawsNearPoint.complexWithHeads E
  have hA := O.eventually_linear_radicand_ne_zero (hF.mono fun v h => (L.pow_three_halves_eq_mul_root h.1.2.1.1.1).1) (by by_contra z; push Not at z; exact n1 (by rw [z.1, z.2]; ring))
  have hC := O.eventually_linear_radicand_ne_zero (hF.mono fun v h => h.1.1) (by by_contra z; push Not at z; exact n2 (by rw [z.1, z.2]; ring))
  have hE := O.eventually_linear_radicand_ne_zero (hF.mono fun v h => h.1.2.1.1.2) (by by_contra z; push Not at z; exact n1 (by rw [z.1, z.2]; ring))
  have hG := O.eventually_linear_radicand_ne_zero (hF.mono fun v h => h.1.2.1.2) (by by_contra z; push Not at z; exact n3 (by rw [z.1, z.2]; ring))
  have q1 : ∀ᶠ v in 𝓝 t, (FieldInterpretation.complex.withHeadInterpretation E).rootDefined ((b * e + -1 * a * f) * (c + d * v) * ((d * e + -1 * c * f) * (a + b * v))⁻¹) 2 ∧ (b * e + -1 * a * f) * (c + d * v) * ((d * e + -1 * c * f) * (a + b * v))⁻¹ ≠ 0 := hF.mono fun v h =>
    ⟨rootDefined_complex_of_mem_slitPlane E h.2.1, Complex.slitPlane_ne_zero h.2.1⟩
  have q2 : ∀ᶠ v in 𝓝 t, (FieldInterpretation.complex.withHeadInterpretation E).rootDefined ((-1 * (b * e + -1 * a * f)) * (g + h * v) * ((f * g + -1 * e * h) * (a + b * v))⁻¹) 2 ∧ (-1 * (b * e + -1 * a * f)) * (g + h * v) * ((f * g + -1 * e * h) * (a + b * v))⁻¹ ≠ 0 := hF.mono fun v h =>
    ⟨rootDefined_complex_of_mem_slitPlane E h.2.2, Complex.slitPlane_ne_zero h.2.2⟩
  have kA := (hA.self_of_nhds.1).hasDerivAt.continuousAt
  have sA := L.eventually_hasStrictDerivAt_root_comp hA
  have kC := (hC.self_of_nhds.1).hasDerivAt.continuousAt
  have sC := L.eventually_hasStrictDerivAt_root_comp hC
  have kE := (hE.self_of_nhds.1).hasDerivAt.continuousAt
  have sE := L.eventually_hasStrictDerivAt_root_comp hE
  have kG := (hG.self_of_nhds.1).hasDerivAt.continuousAt
  have sG := L.eventually_hasStrictDerivAt_root_comp hG
  have c1 := L.continuousAt_root_comp (u := fun v => (b * e + -1 * a * f) * (c + d * v) * ((d * e + -1 * c * f) * (a + b * v))⁻¹) ((continuousAt_const.mul kC).mul ((continuousAt_const.mul kA).inv₀ (mul_ne_zero n2 hA.self_of_nhds.2.2))) q1.self_of_nhds
  replace q1 := q1.mono fun v h => L.root_sq_eq_and_root_ne_zero h
  have c2 := L.continuousAt_root_comp (u := fun v => (-1 * (b * e + -1 * a * f)) * (g + h * v) * ((f * g + -1 * e * h) * (a + b * v))⁻¹) ((continuousAt_const.mul kG).mul ((continuousAt_const.mul kA).inv₀ (mul_ne_zero n3 hA.self_of_nhds.2.2))) q2.self_of_nhds
  replace q2 := q2.mono fun v h => L.root_sq_eq_and_root_ne_zero h
  have cA := sA.self_of_nhds.2.2.hasDerivAt.continuousAt
  have eA : ∀ v, (FieldInterpretation.complex.withHeadInterpretation E).root (a + b * v) 2 = (FieldInterpretation.complex.withHeadInterpretation E).root (a + b * v) 2 := fun _ => rfl
  have cC := sC.self_of_nhds.2.2.hasDerivAt.continuousAt
  have eC : ∀ v, (FieldInterpretation.complex.withHeadInterpretation E).root (c + d * v) 2 = (FieldInterpretation.complex.withHeadInterpretation E).root (c + d * v) 2 := fun _ => rfl
  have cE := sE.self_of_nhds.2.2.hasDerivAt.continuousAt
  have eE : ∀ v, (FieldInterpretation.complex.withHeadInterpretation E).root (e + f * v) 2 = (FieldInterpretation.complex.withHeadInterpretation E).root (e + f * v) 2 := fun _ => rfl
  have cG := sG.self_of_nhds.2.2.hasDerivAt.continuousAt
  have eG : ∀ v, (FieldInterpretation.complex.withHeadInterpretation E).root (g + h * v) 2 = (FieldInterpretation.complex.withHeadInterpretation E).root (g + h * v) 2 := fun _ => rfl
  have hκ := eventually_const_of_sq (κ := fun v => -2 * (FieldInterpretation.complex.withHeadInterpretation E).root (c + d * v) 2 * (FieldInterpretation.complex.withHeadInterpretation E).root ((-1 * (b * e + -1 * a * f)) * (g + h * v) * ((f * g + -1 * e * h) * (a + b * v))⁻¹) 2 * ((b * e + -1 * a * f) * (FieldInterpretation.complex.withHeadInterpretation E).root (g + h * v) 2 * (FieldInterpretation.complex.withHeadInterpretation E).root ((b * e + -1 * a * f) * (c + d * v) * ((d * e + -1 * c * f) * (a + b * v))⁻¹) 2)⁻¹) (t := t)
      (K := -4 * (d * e + -1 * c * f) * ((b * e + -1 * a * f) ^ 2 * (f * g + -1 * e * h))⁻¹) (((continuousAt_const.mul cC).mul c2).mul (((continuousAt_const.mul cG).mul c1).inv₀ (mul_ne_zero (mul_ne_zero n1 sG.self_of_nhds.1) q1.self_of_nhds.2.2.2)))
      (by exact mul_ne_zero (mul_ne_zero (by norm_num) n2) (inv_ne_zero (mul_ne_zero (pow_ne_zero 2 n1) n3))) (by
    filter_upwards [hF, hA, hC, hE, hG, sA, sC, sE, sG, q1, q2] with v hv hA hC hE hG sA sC sE sG q1 q2
    obtain ⟨-, -, A0⟩ := hA
    obtain ⟨-, -, C0⟩ := hC
    obtain ⟨-, -, E0⟩ := hE
    obtain ⟨-, -, G0⟩ := hG
    simp only [mul_pow, inv_pow, sA.2.1, sC.2.1, sE.2.1, sG.2.1, q1.2.2.1, q2.2.2.1]
    generalize (a + b * v) = A at A0 ⊢
    generalize (c + d * v) = C at C0 ⊢
    generalize (e + f * v) = E at E0 ⊢
    generalize (g + h * v) = G at G0 ⊢
    generalize (b * e + -1 * a * f) = N1 at n1 ⊢
    generalize (d * e + -1 * c * f) = N2 at n2 ⊢
    generalize (f * g + -1 * e * h) = N3 at n3 ⊢
    field_simp
    try ring)
  refine ⟨-2 * (FieldInterpretation.complex.withHeadInterpretation E).root (c + d * t) 2 * (FieldInterpretation.complex.withHeadInterpretation E).root ((-1 * (b * e + -1 * a * f)) * (g + h * t) * ((f * g + -1 * e * h) * (a + b * t))⁻¹) 2 * ((b * e + -1 * a * f) * (FieldInterpretation.complex.withHeadInterpretation E).root (g + h * t) 2 * (FieldInterpretation.complex.withHeadInterpretation E).root ((b * e + -1 * a * f) * (c + d * t) * ((d * e + -1 * c * f) * (a + b * t))⁻¹) 2)⁻¹, fun v => (f * (a + b * v) - (e + f * v) * b) * (2 * (a + b * v) * (FieldInterpretation.complex.withHeadInterpretation E).root (a + b * v) 2 * (FieldInterpretation.complex.withHeadInterpretation E).root (e + f * v) 2)⁻¹, ?_⟩
  filter_upwards [hF, hA, hC, hE, hG, sA, sC, sE, sG, q1, q2, hκ] with v hv hA hC hE hG sA sC sE sG q1 q2 hκ
  have y2 : ((FieldInterpretation.complex.withHeadInterpretation E).root (e + f * v) 2 * ((FieldInterpretation.complex.withHeadInterpretation E).root (a + b * v) 2)⁻¹) ^ 2 = (e + f * v) * (a + b * v)⁻¹ := by
    rw [mul_pow, inv_pow, sE.2.1, sA.2.1]
  obtain ⟨-, rA, A0⟩ := hA
  obtain ⟨-, rC, C0⟩ := hC
  obtain ⟨-, rE, E0⟩ := hE
  obtain ⟨-, rG, G0⟩ := hG
  have dy := hasStrictDerivAt_root_div_root (rN := fun v => (FieldInterpretation.complex.withHeadInterpretation E).root (e + f * v) 2) (rD := fun v => (FieldInterpretation.complex.withHeadInterpretation E).root (a + b * v) 2) sE sA
  obtain ⟨a0, a2, -⟩ := sA
  obtain ⟨c0, c2, -⟩ := sC
  obtain ⟨e0, e2, -⟩ := sE
  obtain ⟨g0, g2, -⟩ := sG
  obtain ⟨d1, -, z1, r1⟩ := q1
  obtain ⟨d2, -, z2, r2⟩ := q2
  have dn : (f * (a + b * v) - (e + f * v) * b) ≠ 0 := by
    intro z
    exact n1 (by linear_combination -z)
  have t1 : 1 + (b * c + -1 * a * d) * ((e + f * v) * (a + b * v)⁻¹) * (d * e + -1 * c * f)⁻¹ = (b * e + -1 * a * f) * (c + d * v) * ((d * e + -1 * c * f) * (a + b * v))⁻¹ := one_add_mul_ratio_eq_quotient n2 A0 (by ring)
  have t2 : 1 + -1 * (b * g + -1 * a * h) * ((e + f * v) * (a + b * v)⁻¹) * (f * g + -1 * e * h)⁻¹ = (-1 * (b * e + -1 * a * f)) * (g + h * v) * ((f * g + -1 * e * h) * (a + b * v))⁻¹ := one_add_mul_ratio_eq_quotient n3 A0 (by ring)
  obtain ⟨-, p3, p4, p5⟩ := L.pow_three_halves_eq_mul_root hv.1.2.1.1.1
  simp only [y2, t1, t2]
  refine ⟨⟨?_, dy, ?_⟩, ⟨?_, hκ⟩, ?_, ?_⟩
  · simp only [n1, n2, n3, A0, C0, E0, G0, rA, rC, rE, rG, a0, c0, e0, g0, d1, d2, r1, r2, mul_eq_zero, inv_eq_zero, neg_eq_zero, or_false, not_false_eq_true, and_self, true_and, and_true, p3, p5]
  · exact mul_ne_zero (dn) (inv_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero A0) a0) e0))
  · simp only [n1, n2, n3, A0, C0, E0, G0, rA, rC, rE, rG, a0, c0, e0, g0, d1, d2, r1, r2, mul_eq_zero, inv_eq_zero, neg_eq_zero, or_false, not_false_eq_true, and_self, true_and, and_true, p3, p5, neg_ne_zero, one_ne_zero]
  · simp only [n1, n2, n3, A0, C0, E0, G0, rA, rC, rE, rG, a0, c0, e0, g0, d1, d2, r1, r2, mul_eq_zero, inv_eq_zero, neg_eq_zero, or_false, not_false_eq_true, and_self, true_and, and_true, p3, p5, one_mul]
  · rw [← hκ, p4]
    replace z1 := sq_mul_eq_of_sq_eq_quotient n2 A0 z1
    replace z2 := sq_mul_eq_of_sq_eq_quotient n3 A0 z2
    generalize (FieldInterpretation.complex.withHeadInterpretation E).root ((b * e + -1 * a * f) * (c + d * v) * ((d * e + -1 * c * f) * (a + b * v))⁻¹) 2 = R1 at z1 r1 ⊢
    generalize (FieldInterpretation.complex.withHeadInterpretation E).root ((-1 * (b * e + -1 * a * f)) * (g + h * v) * ((f * g + -1 * e * h) * (a + b * v))⁻¹) 2 = R2 at z2 r2 ⊢
    generalize (FieldInterpretation.complex.withHeadInterpretation E).root (a + b * v) 2 = RA at a0 a2 ⊢
    generalize (FieldInterpretation.complex.withHeadInterpretation E).root (c + d * v) 2 = RC at c0 c2 ⊢
    generalize (FieldInterpretation.complex.withHeadInterpretation E).root (e + f * v) 2 = RE at e0 e2 ⊢
    generalize (FieldInterpretation.complex.withHeadInterpretation E).root (g + h * v) 2 = RG at g0 g2 ⊢
    have dk : (f * (a + b * v) - (e + f * v) * b) = -1 * (b * e + -1 * a * f) := by ring
    rw [dk]
    generalize (b * e + -1 * a * f) = N1 at n1 z1 z2 ⊢
    generalize (d * e + -1 * c * f) = N2 at n2 z1 ⊢
    generalize (f * g + -1 * e * h) = N3 at n3 z2 ⊢
    generalize (a + b * v) = A at *
    field_simp
    done

theorem rubi01_01_01_04Version4_16Rule036SqrtLinearOverProductOfLinearToThreeHalvesAndTwoSqrtsOfLinearSubstitutionAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_04Version4_16Rule036SqrtLinearOverProductOfLinearToThreeHalvesAndTwoSqrtsOfLinearSubstitutionAwayFromBranchCuts.heads rubi01_01_01_04Version4_16Rule036SqrtLinearOverProductOfLinearToThreeHalvesAndTwoSqrtsOfLinearSubstitutionAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) rubi01_01_01_04Version4_16Rule036SqrtLinearOverProductOfLinearToThreeHalvesAndTwoSqrtsOfLinearSubstitutionAwayFromBranchCuts_holds_off_all_cuts

theorem rubi01_01_01_04Rule025SqrtLinearOverThreeSqrtsOfLinearSubstitutionAwayFromBranchCuts_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_04Rule025SqrtLinearOverThreeSqrtsOfLinearSubstitutionAwayFromBranchCuts.heads
      rubi01_01_01_04Rule025SqrtLinearOverThreeSqrtsOfLinearSubstitutionAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_01_04Version4_16Rule025SqrtLinearOverThreeSqrtsOfLinearSubstitutionAwayFromBranchCuts_holds_off_all_cuts

theorem rubi01_01_01_04Rule031OneOverFourSqrtsOfLinearSubstitutionAwayFromBranchCuts_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_04Rule031OneOverFourSqrtsOfLinearSubstitutionAwayFromBranchCuts.heads
      rubi01_01_01_04Rule031OneOverFourSqrtsOfLinearSubstitutionAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_01_04Version4_16Rule030OneOverFourSqrtsOfLinearSubstitutionAwayFromBranchCuts_holds_off_all_cuts

theorem rubi01_01_01_04Rule038SqrtLinearOverProductOfLinearToThreeHalvesAndTwoSqrtsOfLinearSubstitutionAwayFromBranchCuts_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_04Rule038SqrtLinearOverProductOfLinearToThreeHalvesAndTwoSqrtsOfLinearSubstitutionAwayFromBranchCuts.heads
      rubi01_01_01_04Rule038SqrtLinearOverProductOfLinearToThreeHalvesAndTwoSqrtsOfLinearSubstitutionAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_01_04Version4_16Rule036SqrtLinearOverProductOfLinearToThreeHalvesAndTwoSqrtsOfLinearSubstitutionAwayFromBranchCuts_holds_off_all_cuts

theorem rubi01_01_01_04Rule038SqrtLinearOverProductOfLinearToThreeHalvesAndTwoSqrtsOfLinearSubstitutionNondegenerate_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_04Rule038SqrtLinearOverProductOfLinearToThreeHalvesAndTwoSqrtsOfLinearSubstitutionNondegenerate.heads
      rubi01_01_01_04Rule038SqrtLinearOverProductOfLinearToThreeHalvesAndTwoSqrtsOfLinearSubstitutionNondegenerate .real :=
  rubi01_01_01_04Version4_16Rule036SqrtLinearOverProductOfLinearToThreeHalvesAndTwoSqrtsOfLinearSubstitution_holds_real

end OSR.Rubi
