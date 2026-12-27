module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_09.StatedRootQuotient
public import OSR.Rubi.Chapter01.Section01_01_02_09.StatedRules091To116WithPowersOfLinear
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocalSubstitution
import OSR.Toolkit.ReciprocalOfLinear
import OSR.Toolkit.RootQuotient
import OSR.Toolkit.SquareRootRatio
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-!
# Rubi section 1.1.2.9: the substitution of a quotient of square roots
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi01_01_02_09Rule102OneOverProductOfTwoSqrtsOfLinearAndSqrtQuadraticBinomialSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_09Rule102OneOverProductOfTwoSqrtsOfLinearAndSqrtQuadraticBinomialSubstitution.heads rubi01_01_02_09Rule102OneOverProductOfTwoSqrtsOfLinearAndSqrtQuadraticBinomialSubstitution .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_09Rule102OneOverProductOfTwoSqrtsOfLinearAndSqrtQuadraticBinomialSubstitution.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).substitution_holds_with_locally_constant_factor (fun _ => True) (by decide) (fun ρ h => ⟨((InterpretationLaws.realWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩)
    (fun ρ => ((InterpretationLaws.realWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).1) fun env hc t hF => ?_
  have L := InterpretationLaws.realWithHeads E
  simp only [rubi01_01_02_09Rule102OneOverProductOfTwoSqrtsOfLinearAndSqrtQuadraticBinomialSubstitution] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at hc hF ⊢
  obtain ⟨n1, hN⟩ := hc
  have n2 := ne_of_gt hN
  have hP := (InterpretationLawsNearPoint.realWithHeads E).eventually_linear_radicand_ne_zero (hF.mono fun v h => h.1.1.1) (by by_contra z; push Not at z; exact n1 (by rw [z.1, z.2]; ring))
  have hQ := (InterpretationLawsNearPoint.realWithHeads E).eventually_linear_radicand_ne_zero (hF.mono fun v h => h.1.1.2) (by by_contra z; push Not at z; exact n1 (by rw [z.1, z.2]; ring))
  have hX : ∀ᶠ v in 𝓝 t, HasStrictDerivAt (fun v => (a + b * v ^ 2)) (b * (2 * v)) v ∧ (FieldInterpretation.real.withHeadInterpretation E).rootDefined (a + b * v ^ 2) 2 ∧ (a + b * v ^ 2) ≠ 0 := hF.mono fun v h => by
    refine ⟨?_, h.1.2, fun z => ?_⟩
    · exact (((hasStrictDerivAt_pow 2 v).const_mul b).const_add a).congr_deriv (by simp)
    · have k := h.2
      have k1 := L.root_sq _ h.1.2
      rw [z] at k k1
      exact k (by rw [pow_eq_zero_iff two_ne_zero |>.1 k1, mul_zero])
  have q : ∀ᶠ v in 𝓝 t, (FieldInterpretation.real.withHeadInterpretation E).rootDefined ((d * e + -1 * c * f) ^ 2 * (a + b * v ^ 2) * ((b * e ^ 2 + a * f ^ 2) * (c + d * v) ^ 2)⁻¹) 2 ∧ (d * e + -1 * c * f) ^ 2 * (a + b * v ^ 2) * ((b * e ^ 2 + a * f ^ 2) * (c + d * v) ^ 2)⁻¹ ≠ 0 := by
    filter_upwards [hX, hP] with v h1 h2
    have h3 := pos_of_rootDefined_real_of_ne_zero h1.2.1 h1.2.2
    have h4 := h2.2.2
    have h5 : 0 < (d * e + -1 * c * f) ^ 2 * (a + b * v ^ 2) * ((b * e ^ 2 + a * f ^ 2) * (c + d * v) ^ 2)⁻¹ := mul_pos (mul_pos (by positivity) h3) (inv_pos.2 (mul_pos hN (by positivity)))
    exact ⟨⟨by simp [intValue?_eq_some_iff], h5.le⟩, h5.ne'⟩
  have sP := L.eventually_hasStrictDerivAt_root_comp hP
  have sQ := L.eventually_hasStrictDerivAt_root_comp hQ
  have sX := L.eventually_hasStrictDerivAt_root_comp hX
  have cq := L.continuousAt_root_comp (u := fun v => (d * e + -1 * c * f) ^ 2 * (a + b * v ^ 2) * ((b * e ^ 2 + a * f ^ 2) * (c + d * v) ^ 2)⁻¹) ((continuousAt_const.mul hX.self_of_nhds.1.hasDerivAt.continuousAt).mul ((continuousAt_const.mul (hP.self_of_nhds.1.hasDerivAt.continuousAt.pow 2)).inv₀ (mul_ne_zero n2 (pow_ne_zero 2 hP.self_of_nhds.2.2)))) q.self_of_nhds
  replace q := q.mono fun v h => L.root_sq_eq_and_root_ne_zero h
  have hκ := eventually_const_of_sq (κ := fun v => -2 * (c + d * v) * (FieldInterpretation.real.withHeadInterpretation E).root ((d * e + -1 * c * f) ^ 2 * (a + b * v ^ 2) * ((b * e ^ 2 + a * f ^ 2) * (c + d * v) ^ 2)⁻¹) 2 * ((d * e + -1 * c * f) * (FieldInterpretation.real.withHeadInterpretation E).root (a + b * v ^ 2) 2)⁻¹) (t := t)
      (K := 4 * (b * e ^ 2 + a * f ^ 2)⁻¹) (((continuousAt_const.mul hP.self_of_nhds.1.hasDerivAt.continuousAt).mul cq).mul ((continuousAt_const.mul sX.self_of_nhds.2.2.hasDerivAt.continuousAt).inv₀ (mul_ne_zero n1 sX.self_of_nhds.1)))
      (mul_ne_zero (by norm_num) (inv_ne_zero n2)) (by
    filter_upwards [hP, hX, sX, q] with v hP hX sX q
    obtain ⟨-, -, P0⟩ := hP
    obtain ⟨-, -, X0⟩ := hX
    simp only [mul_pow, inv_pow, sX.2.1, q.2.2.1]
    generalize (c + d * v) = P at P0 ⊢
    generalize (a + b * v ^ 2) = X at X0 ⊢
    generalize (d * e + -1 * c * f) = δ at n1 ⊢
    generalize (b * e ^ 2 + a * f ^ 2) = N at n2 ⊢
    field_simp
    try norm_num)
  refine ⟨-2 * (c + d * t) * (FieldInterpretation.real.withHeadInterpretation E).root ((d * e + -1 * c * f) ^ 2 * (a + b * t ^ 2) * ((b * e ^ 2 + a * f ^ 2) * (c + d * t) ^ 2)⁻¹) 2 * ((d * e + -1 * c * f) * (FieldInterpretation.real.withHeadInterpretation E).root (a + b * t ^ 2) 2)⁻¹, fun v => (f * (c + d * v) - (e + f * v) * d) * (2 * (c + d * v) * (FieldInterpretation.real.withHeadInterpretation E).root (c + d * v) 2 * (FieldInterpretation.real.withHeadInterpretation E).root (e + f * v) 2)⁻¹, ?_⟩
  filter_upwards [hF, hP, hQ, hX, sP, sQ, sX, q, hκ] with v hv hP hQ hX sP sQ sX q hκ
  have y2 : ((FieldInterpretation.real.withHeadInterpretation E).root (e + f * v) 2 * ((FieldInterpretation.real.withHeadInterpretation E).root (c + d * v) 2)⁻¹) ^ 2 = (e + f * v) * (c + d * v)⁻¹ := by
    rw [mul_pow, inv_pow, sP.2.1, sQ.2.1]
  have y4 : ((FieldInterpretation.real.withHeadInterpretation E).root (e + f * v) 2 * ((FieldInterpretation.real.withHeadInterpretation E).root (c + d * v) 2)⁻¹) ^ 4 = ((e + f * v) * (c + d * v)⁻¹) ^ 2 := by
    rw [← y2]; ring
  obtain ⟨-, rP, P0⟩ := hP
  obtain ⟨-, rQ, Q0⟩ := hQ
  obtain ⟨-, rX, X0⟩ := hX
  have dy := hasStrictDerivAt_root_div_root (rN := fun v => (FieldInterpretation.real.withHeadInterpretation E).root (e + f * v) 2) (rD := fun v => (FieldInterpretation.real.withHeadInterpretation E).root (c + d * v) 2) sQ sP
  obtain ⟨p0, p2, -⟩ := sP
  obtain ⟨q0, q2, -⟩ := sQ
  obtain ⟨x0, x2, -⟩ := sX
  obtain ⟨d1, -, z1, r1⟩ := q
  have dk : f * (c + d * v) - (e + f * v) * d = -1 * (d * e + -1 * c * f) := by ring
  have t1 : 1 + -1 * (2 * b * c * e + 2 * a * d * f) * ((e + f * v) * (c + d * v)⁻¹) * (b * e ^ 2 + a * f ^ 2)⁻¹ + (b * c ^ 2 + a * d ^ 2) * ((e + f * v) * (c + d * v)⁻¹) ^ 2 * (b * e ^ 2 + a * f ^ 2)⁻¹ = (d * e + -1 * c * f) ^ 2 * (a + b * v ^ 2) * ((b * e ^ 2 + a * f ^ 2) * (c + d * v) ^ 2)⁻¹ :=
    one_add_trinomial_ratio_eq_quotient n2 P0 (by ring)
  simp only [y2, y4, t1]
  rw [dk] at dy ⊢
  refine ⟨⟨?_, dy, ?_⟩, ⟨?_, hκ⟩, ?_, ?_⟩
  · simp only [rP, rQ, p0, not_false_eq_true, and_self]
  · exact mul_ne_zero (mul_ne_zero (by norm_num) n1) (inv_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero P0) p0) q0))
  · simp only [n1, n2, P0, rX, x0, d1, mul_eq_zero, pow_eq_zero_iff two_ne_zero, or_false, not_false_eq_true, and_self]
  · simp only [n2, d1, r1, not_false_eq_true, and_self]
  · rw [← hκ]
    generalize (FieldInterpretation.real.withHeadInterpretation E).root ((d * e + -1 * c * f) ^ 2 * (a + b * v ^ 2) * ((b * e ^ 2 + a * f ^ 2) * (c + d * v) ^ 2)⁻¹) 2 = R1 at r1 ⊢
    generalize (FieldInterpretation.real.withHeadInterpretation E).root (c + d * v) 2 = RP at p0 ⊢
    generalize (FieldInterpretation.real.withHeadInterpretation E).root (e + f * v) 2 = RQ at q0 ⊢
    generalize (FieldInterpretation.real.withHeadInterpretation E).root (a + b * v ^ 2) 2 = RX at x0 ⊢
    generalize (d * e + -1 * c * f) = δ at n1 ⊢
    generalize (c + d * v) = P at P0 ⊢
    field_simp

theorem rubi01_01_02_09Rule102OneOverProductOfTwoSqrtsOfLinearAndSqrtQuadraticBinomialSubstitutionAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_09Rule102OneOverProductOfTwoSqrtsOfLinearAndSqrtQuadraticBinomialSubstitutionAwayFromBranchCuts.heads rubi01_01_02_09Rule102OneOverProductOfTwoSqrtsOfLinearAndSqrtQuadraticBinomialSubstitutionAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_substitution_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_01_02_09Rule102OneOverProductOfTwoSqrtsOfLinearAndSqrtQuadraticBinomialSubstitutionAwayFromBranchCuts.heads]) (fun E => ?_) fun E => ?_
  · have L := InterpretationLaws.complexWithHeads E
    refine branchCutsAreThin_of_varying_or_slitPlane_bases fun env hc t hF e he => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl
    all_goals simp only [rubi01_01_02_09Rule102OneOverProductOfTwoSqrtsOfLinearAndSqrtQuadraticBinomialSubstitutionAwayFromBranchCuts] at hc hF ⊢
    all_goals read_rule at hc hF ⊢
    all_goals generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at hc hF ⊢
    obtain ⟨n1, n2⟩ := hc
    have hP := (InterpretationLawsNearPoint.complexWithHeads E).eventually_linear_radicand_ne_zero (hF.mono fun v h => h.1.1.1) (by by_contra z; push Not at z; exact n1 (by rw [z.1, z.2]; ring))
    refine ⟨hP.mono fun v h => mul_ne_zero n2 (pow_ne_zero 2 h.2.2), ?_⟩
    refine hasNonzeroDerivativeNear_or_mem_slitPlane_quartic_radicand (β := -1 * (2 * b * c * e + 2 * a * d * f)) (γ := (b * c ^ 2 + a * d ^ 2)) (N := (b * e ^ 2 + a * f ^ 2)) (p₀ := c) (p₁ := d) (q₀ := e) (q₁ := f) (hP.mono fun v h => h.2.2) (fun z => n1 (by linear_combination -z)) (hP.mono fun v h => ?_)
    rw [← one_add_trinomial_ratio_eq_quotient (β := -1 * (2 * b * c * e + 2 * a * d * f)) (γ := (b * c ^ 2 + a * d ^ 2)) (Q := (e + f * v)) n2 h.2.2 (by ring)]
    ring
  refine (InterpretationLaws.complexWithHeads E).substitution_holds_with_locally_constant_factor _ (by decide) (fun ρ h => termIsDefined_and_mem_slitPlane_of_undefinedOnBranchCutsOf E _ _ ρ h) (fun ρ => ?_) fun env hc t hF => ?_
  · rw [evalWithPowers_undefinedOnBranchCutsOf, ((InterpretationLaws.complexWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
  have L := InterpretationLaws.complexWithHeads E
  simp only [rubi01_01_02_09Rule102OneOverProductOfTwoSqrtsOfLinearAndSqrtQuadraticBinomialSubstitutionAwayFromBranchCuts] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at hc hF ⊢
  obtain ⟨n1, n2⟩ := hc
  have hP := (InterpretationLawsNearPoint.complexWithHeads E).eventually_linear_radicand_ne_zero (hF.mono fun v h => h.1.1.1.1) (by by_contra z; push Not at z; exact n1 (by rw [z.1, z.2]; ring))
  have hQ := (InterpretationLawsNearPoint.complexWithHeads E).eventually_linear_radicand_ne_zero (hF.mono fun v h => h.1.1.1.2) (by by_contra z; push Not at z; exact n1 (by rw [z.1, z.2]; ring))
  have hX : ∀ᶠ v in 𝓝 t, HasStrictDerivAt (fun v => (a + b * v ^ 2)) (b * (2 * v)) v ∧ (FieldInterpretation.complex.withHeadInterpretation E).rootDefined (a + b * v ^ 2) 2 ∧ (a + b * v ^ 2) ≠ 0 := hF.mono fun v h => by
    refine ⟨?_, h.1.1.2, fun z => ?_⟩
    · exact (((hasStrictDerivAt_pow 2 v).const_mul b).const_add a).congr_deriv (by simp)
    · have k := h.1.2
      have k1 := L.root_sq _ h.1.1.2
      rw [z] at k k1
      exact k (by rw [pow_eq_zero_iff two_ne_zero |>.1 k1, mul_zero])
  have q : ∀ᶠ v in 𝓝 t, (FieldInterpretation.complex.withHeadInterpretation E).rootDefined ((d * e + -1 * c * f) ^ 2 * (a + b * v ^ 2) * ((b * e ^ 2 + a * f ^ 2) * (c + d * v) ^ 2)⁻¹) 2 ∧ (d * e + -1 * c * f) ^ 2 * (a + b * v ^ 2) * ((b * e ^ 2 + a * f ^ 2) * (c + d * v) ^ 2)⁻¹ ≠ 0 := hF.mono fun v h =>
    ⟨rootDefined_complex_of_mem_slitPlane E h.2, Complex.slitPlane_ne_zero h.2⟩
  have sP := L.eventually_hasStrictDerivAt_root_comp hP
  have sQ := L.eventually_hasStrictDerivAt_root_comp hQ
  have sX := L.eventually_hasStrictDerivAt_root_comp hX
  have cq := L.continuousAt_root_comp (u := fun v => (d * e + -1 * c * f) ^ 2 * (a + b * v ^ 2) * ((b * e ^ 2 + a * f ^ 2) * (c + d * v) ^ 2)⁻¹) ((continuousAt_const.mul hX.self_of_nhds.1.hasDerivAt.continuousAt).mul ((continuousAt_const.mul (hP.self_of_nhds.1.hasDerivAt.continuousAt.pow 2)).inv₀ (mul_ne_zero n2 (pow_ne_zero 2 hP.self_of_nhds.2.2)))) q.self_of_nhds
  replace q := q.mono fun v h => L.root_sq_eq_and_root_ne_zero h
  have hκ := eventually_const_of_sq (κ := fun v => -2 * (c + d * v) * (FieldInterpretation.complex.withHeadInterpretation E).root ((d * e + -1 * c * f) ^ 2 * (a + b * v ^ 2) * ((b * e ^ 2 + a * f ^ 2) * (c + d * v) ^ 2)⁻¹) 2 * ((d * e + -1 * c * f) * (FieldInterpretation.complex.withHeadInterpretation E).root (a + b * v ^ 2) 2)⁻¹) (t := t)
      (K := 4 * (b * e ^ 2 + a * f ^ 2)⁻¹) (((continuousAt_const.mul hP.self_of_nhds.1.hasDerivAt.continuousAt).mul cq).mul ((continuousAt_const.mul sX.self_of_nhds.2.2.hasDerivAt.continuousAt).inv₀ (mul_ne_zero n1 sX.self_of_nhds.1)))
      (mul_ne_zero (by norm_num) (inv_ne_zero n2)) (by
    filter_upwards [hP, hX, sX, q] with v hP hX sX q
    obtain ⟨-, -, P0⟩ := hP
    obtain ⟨-, -, X0⟩ := hX
    simp only [mul_pow, inv_pow, sX.2.1, q.2.2.1]
    generalize (c + d * v) = P at P0 ⊢
    generalize (a + b * v ^ 2) = X at X0 ⊢
    generalize (d * e + -1 * c * f) = δ at n1 ⊢
    generalize (b * e ^ 2 + a * f ^ 2) = N at n2 ⊢
    field_simp
    try norm_num)
  refine ⟨-2 * (c + d * t) * (FieldInterpretation.complex.withHeadInterpretation E).root ((d * e + -1 * c * f) ^ 2 * (a + b * t ^ 2) * ((b * e ^ 2 + a * f ^ 2) * (c + d * t) ^ 2)⁻¹) 2 * ((d * e + -1 * c * f) * (FieldInterpretation.complex.withHeadInterpretation E).root (a + b * t ^ 2) 2)⁻¹, fun v => (f * (c + d * v) - (e + f * v) * d) * (2 * (c + d * v) * (FieldInterpretation.complex.withHeadInterpretation E).root (c + d * v) 2 * (FieldInterpretation.complex.withHeadInterpretation E).root (e + f * v) 2)⁻¹, ?_⟩
  filter_upwards [hF, hP, hQ, hX, sP, sQ, sX, q, hκ] with v hv hP hQ hX sP sQ sX q hκ
  have y2 : ((FieldInterpretation.complex.withHeadInterpretation E).root (e + f * v) 2 * ((FieldInterpretation.complex.withHeadInterpretation E).root (c + d * v) 2)⁻¹) ^ 2 = (e + f * v) * (c + d * v)⁻¹ := by
    rw [mul_pow, inv_pow, sP.2.1, sQ.2.1]
  have y4 : ((FieldInterpretation.complex.withHeadInterpretation E).root (e + f * v) 2 * ((FieldInterpretation.complex.withHeadInterpretation E).root (c + d * v) 2)⁻¹) ^ 4 = ((e + f * v) * (c + d * v)⁻¹) ^ 2 := by
    rw [← y2]; ring
  obtain ⟨-, rP, P0⟩ := hP
  obtain ⟨-, rQ, Q0⟩ := hQ
  obtain ⟨-, rX, X0⟩ := hX
  have dy := hasStrictDerivAt_root_div_root (rN := fun v => (FieldInterpretation.complex.withHeadInterpretation E).root (e + f * v) 2) (rD := fun v => (FieldInterpretation.complex.withHeadInterpretation E).root (c + d * v) 2) sQ sP
  obtain ⟨p0, p2, -⟩ := sP
  obtain ⟨q0, q2, -⟩ := sQ
  obtain ⟨x0, x2, -⟩ := sX
  obtain ⟨d1, -, z1, r1⟩ := q
  have dk : f * (c + d * v) - (e + f * v) * d = -1 * (d * e + -1 * c * f) := by ring
  have t1 : 1 + -1 * (2 * b * c * e + 2 * a * d * f) * ((e + f * v) * (c + d * v)⁻¹) * (b * e ^ 2 + a * f ^ 2)⁻¹ + (b * c ^ 2 + a * d ^ 2) * ((e + f * v) * (c + d * v)⁻¹) ^ 2 * (b * e ^ 2 + a * f ^ 2)⁻¹ = (d * e + -1 * c * f) ^ 2 * (a + b * v ^ 2) * ((b * e ^ 2 + a * f ^ 2) * (c + d * v) ^ 2)⁻¹ :=
    one_add_trinomial_ratio_eq_quotient n2 P0 (by ring)
  simp only [y2, y4, t1]
  rw [dk] at dy ⊢
  refine ⟨⟨?_, dy, ?_⟩, ⟨?_, hκ⟩, ?_, ?_⟩
  · simp only [rP, rQ, p0, not_false_eq_true, and_self]
  · exact mul_ne_zero (mul_ne_zero (by norm_num) n1) (inv_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero P0) p0) q0))
  · simp only [n1, n2, P0, rX, x0, d1, mul_eq_zero, pow_eq_zero_iff two_ne_zero, or_false, not_false_eq_true, and_self]
  · simp only [n2, d1, r1, not_false_eq_true, and_self]
  · rw [← hκ]
    generalize (FieldInterpretation.complex.withHeadInterpretation E).root ((d * e + -1 * c * f) ^ 2 * (a + b * v ^ 2) * ((b * e ^ 2 + a * f ^ 2) * (c + d * v) ^ 2)⁻¹) 2 = R1 at r1 ⊢
    generalize (FieldInterpretation.complex.withHeadInterpretation E).root (c + d * v) 2 = RP at p0 ⊢
    generalize (FieldInterpretation.complex.withHeadInterpretation E).root (e + f * v) 2 = RQ at q0 ⊢
    generalize (FieldInterpretation.complex.withHeadInterpretation E).root (a + b * v ^ 2) 2 = RX at x0 ⊢
    generalize (d * e + -1 * c * f) = δ at n1 ⊢
    generalize (c + d * v) = P at P0 ⊢
    field_simp

end OSR.Rubi
