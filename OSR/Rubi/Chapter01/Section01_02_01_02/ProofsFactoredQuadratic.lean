module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedFactoredQuadratic
public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedRules078To088AndUnreleasedRules129To137AndVersion4_16Rules001To002WithRootsOfQuadratic
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.FactoredSubstitution
import OSR.Toolkit.LocalSubstitution
import OSR.Toolkit.LocallyConstantBases
import OSR.Toolkit.QuotientByRoot
import OSR.Toolkit.SquareRootCalc
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-!
# Rubi section 1.2.1.2: a quadratic power split into two linear factors
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi01_02_01_02Rule087LinearPowerTimesQuadraticPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Rule087LinearPowerTimesQuadraticPowerSubstitution.heads rubi01_02_01_02Rule087LinearPowerTimesQuadraticPowerSubstitution .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_02Rule087LinearPowerTimesQuadraticPowerSubstitution.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).substitution_holds_with_locally_constant_factor (fun _ => True) (by decide) (fun ρ h => ⟨((InterpretationLaws.realWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩)
    (fun ρ => ((InterpretationLaws.realWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).1) fun env hc t hF => ?_
  have L := InterpretationLaws.realWithHeads E
  have Q := SquareRootLaws.real E
  simp only [rubi01_02_01_02Rule087LinearPowerTimesQuadraticPowerSubstitution] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "p" = p at hc hF ⊢
  have pn : (PowerExtension.realWithHeads E).pow b 2 = b ^ 2 := by
    simpa using L.pow.pow_int b (2)
  obtain ⟨hN, e0, l0, hl, hp, hs⟩ := hc
  replace hs := hs.2
  rw [pn] at hs
  have hs1 := hs
  have sq := Q.sq _ hs
  generalize (FieldInterpretation.real.withHeadInterpretation E).root (b ^ 2 + -1 * 4 * a * c) 2 = s at sq hF ⊢
  have h1 : c * ((d + -1 * e * (b + -1 * s) * (2 * c)⁻¹) * (d + -1 * e * (b + s) * (2 * c)⁻¹)) = c * d ^ 2 + -1 * b * d * e + a * e ^ 2 := by field_simp; linear_combination (-e ^ 2) * sq
  have A0 : d + -1 * e * (b + -1 * s) * (2 * c)⁻¹ ≠ 0 := fun h => hN (by rw [← h1, h]; ring)
  have B0 : d + -1 * e * (b + s) * (2 * c)⁻¹ ≠ 0 := fun h => hN (by rw [← h1, h]; ring)
  have hQ : ∀ v, a + b * v + c * v ^ 2 = (c * d ^ 2 + -1 * b * d * e + a * e ^ 2) * (e ^ 2)⁻¹ * ((1 + -1 * (d + e * v) * (d + -1 * e * (b + -1 * s) * (2 * c)⁻¹)⁻¹) * (1 + -1 * (d + e * v) * (d + -1 * e * (b + s) * (2 * c)⁻¹)⁻¹)) := fun v =>
    quadratic_eq_mul_one_sub_div_factors A0 B0 e0 h1 (by field_simp; linear_combination (-e ^ 2) * sq)
  have K0 : (c * d ^ 2 + -1 * b * d * e + a * e ^ 2) * (e ^ 2)⁻¹ ≠ 0 := mul_ne_zero hN (inv_ne_zero (pow_ne_zero 2 e0))
  have hd : ∀ᶠ v in 𝓝 t, (PowerExtension.realWithHeads E).powDefined (1 + -1 * (d + e * v) * (d + -1 * e * (b + -1 * s) * (2 * c)⁻¹)⁻¹) p ∧ (PowerExtension.realWithHeads E).powDefined (1 + -1 * (d + e * v) * (d + -1 * e * (b + s) * (2 * c)⁻¹)⁻¹) p := by
    filter_upwards [hF] with v h
    exact pow_defined_one_sub_div_factors E e0 h1 (hQ v) hl hp h.2
  have hC := eventually_pow_div_mul_pow_eq L (Q := fun v => a + b * v + c * v ^ 2) (p := p) K0 (by
    filter_upwards [hF, hd] with v h ⟨u1, v1⟩
    exact ⟨hQ v, hasStrictDerivAt_one_sub_linear_div _ _ _ v, hasStrictDerivAt_one_sub_linear_div _ _ _ v, h.2, u1, v1⟩) e
  refine ⟨(PowerExtension.realWithHeads E).pow (a + b * t + c * t ^ 2) p * (e * (PowerExtension.realWithHeads E).pow (1 + -1 * (d + e * t) * (d + -1 * e * (b + -1 * s) * (2 * c)⁻¹)⁻¹) p * (PowerExtension.realWithHeads E).pow (1 + -1 * (d + e * t) * (d + -1 * e * (b + s) * (2 * c)⁻¹)⁻¹) p)⁻¹, fun _ => e, ?_⟩
  filter_upwards [hF, hd, hC] with v h ⟨u1, v1⟩ hC
  have u2 := L.alg.ne_zero _ _ u1
  have v2 := L.alg.ne_zero _ _ v1
  have hy : HasStrictDerivAt (fun w => d + e * w) e v := (((hasStrictDerivAt_id v).const_mul e).const_add d).congr_deriv (by simp)
  have m0 := L.alg.ne_zero _ _ h.1
  have c2 : 2 * c ≠ 0 := mul_ne_zero two_ne_zero l0
  refine ⟨⟨hy, e0⟩, ⟨?_, hC⟩, ?_, ?_⟩
  · simp only [h, u1, v1, u2, v2, A0, B0, l0, hs1, c2, e0, mul_eq_zero, or_false, not_false_eq_true, and_self]
  · simp only [h, u1, v1, u2, v2, m0, A0, B0, l0, hs1, c2, e0, mul_eq_zero, or_false, not_false_eq_true, and_self]
  · rw [← hC]
    generalize (PowerExtension.realWithHeads E).pow (1 + -1 * (d + e * v) * (d + -1 * e * (b + -1 * s) * (2 * c)⁻¹)⁻¹) p = X at u2 ⊢
    generalize (PowerExtension.realWithHeads E).pow (1 + -1 * (d + e * v) * (d + -1 * e * (b + s) * (2 * c)⁻¹)⁻¹) p = Y at v2 ⊢
    field_simp

theorem rubi01_02_01_02Rule087LinearPowerTimesQuadraticPowerSubstitutionAbsoluteValueForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Rule087LinearPowerTimesQuadraticPowerSubstitutionAbsoluteValueForm.heads rubi01_02_01_02Rule087LinearPowerTimesQuadraticPowerSubstitutionAbsoluteValueForm .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_02Rule087LinearPowerTimesQuadraticPowerSubstitutionAbsoluteValueForm.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).substitution_holds_with_locally_constant_factor (fun _ => True) (by decide) (fun ρ h => ⟨((InterpretationLaws.realWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩)
    (fun ρ => ((InterpretationLaws.realWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).1) fun env hc t hF => ?_
  have L := InterpretationLaws.realWithHeads E
  have Q := SquareRootLaws.real E
  simp only [rubi01_02_01_02Rule087LinearPowerTimesQuadraticPowerSubstitutionAbsoluteValueForm] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "p" = p at hc hF ⊢
  simp only [withHeadInterpretation_abs, withHeadInterpretation_abs_defined] at hF ⊢
  have pn : (PowerExtension.realWithHeads E).pow b 2 = b ^ 2 := by
    simpa using L.pow.pow_int b (2)
  obtain ⟨hN, e0, l0, hs⟩ := hc
  replace hs := hs.2
  rw [pn] at hs
  have hs1 := hs
  have sq := Q.sq _ hs
  generalize (FieldInterpretation.real.withHeadInterpretation E).root (b ^ 2 + -1 * 4 * a * c) 2 = s at sq hF ⊢
  have h1 : c * ((d + -1 * e * (b + -1 * s) * (2 * c)⁻¹) * (d + -1 * e * (b + s) * (2 * c)⁻¹)) = c * d ^ 2 + -1 * b * d * e + a * e ^ 2 := by field_simp; linear_combination (-e ^ 2) * sq
  have A0 : d + -1 * e * (b + -1 * s) * (2 * c)⁻¹ ≠ 0 := fun h => hN (by rw [← h1, h]; ring)
  have B0 : d + -1 * e * (b + s) * (2 * c)⁻¹ ≠ 0 := fun h => hN (by rw [← h1, h]; ring)
  have hQ : ∀ v, a + b * v + c * v ^ 2 = (c * d ^ 2 + -1 * b * d * e + a * e ^ 2) * (e ^ 2)⁻¹ * ((1 + -1 * (d + e * v) * (d + -1 * e * (b + -1 * s) * (2 * c)⁻¹)⁻¹) * (1 + -1 * (d + e * v) * (d + -1 * e * (b + s) * (2 * c)⁻¹)⁻¹)) := fun v =>
    quadratic_eq_mul_one_sub_div_factors A0 B0 e0 h1 (by field_simp; linear_combination (-e ^ 2) * sq)
  have K0 : (c * d ^ 2 + -1 * b * d * e + a * e ^ 2) * (e ^ 2)⁻¹ ≠ 0 := mul_ne_zero hN (inv_ne_zero (pow_ne_zero 2 e0))
  have hC := eventually_pow_div_mul_abs_pow_eq E (Q := fun v => a + b * v + c * v ^ 2) (p := p) K0 (by
    filter_upwards [hF] with v h
    exact ⟨hQ v, hasStrictDerivAt_one_sub_linear_div _ _ _ v, hasStrictDerivAt_one_sub_linear_div _ _ _ v, h.2⟩) e
  refine ⟨(PowerExtension.realWithHeads E).pow (a + b * t + c * t ^ 2) p * (e * (PowerExtension.realWithHeads E).pow |1 + -1 * (d + e * t) * (d + -1 * e * (b + -1 * s) * (2 * c)⁻¹)⁻¹| p * (PowerExtension.realWithHeads E).pow |1 + -1 * (d + e * t) * (d + -1 * e * (b + s) * (2 * c)⁻¹)⁻¹| p)⁻¹, fun _ => e, ?_⟩
  filter_upwards [hF, hC] with v h ⟨u1, v1, hC⟩
  have u2 := L.alg.ne_zero _ _ u1
  have v2 := L.alg.ne_zero _ _ v1
  have hy : HasStrictDerivAt (fun w => d + e * w) e v := (((hasStrictDerivAt_id v).const_mul e).const_add d).congr_deriv (by simp)
  have m0 := L.alg.ne_zero _ _ h.1
  have c2 : 2 * c ≠ 0 := mul_ne_zero two_ne_zero l0
  refine ⟨⟨hy, e0⟩, ⟨?_, hC⟩, ?_, ?_⟩
  · simp only [h, u1, v1, u2, v2, A0, B0, l0, hs1, c2, e0, mul_eq_zero, or_false, not_false_eq_true, and_self]
  · simp only [h, u1, v1, u2, v2, m0, A0, B0, l0, hs1, c2, e0, mul_eq_zero, or_false, not_false_eq_true, and_self]
  · rw [← hC]
    generalize (PowerExtension.realWithHeads E).pow |1 + -1 * (d + e * v) * (d + -1 * e * (b + -1 * s) * (2 * c)⁻¹)⁻¹| p = X at u2 ⊢
    generalize (PowerExtension.realWithHeads E).pow |1 + -1 * (d + e * v) * (d + -1 * e * (b + s) * (2 * c)⁻¹)⁻¹| p = Y at v2 ⊢
    field_simp

theorem rubi01_02_01_02Rule087LinearPowerTimesQuadraticPowerSubstitutionAwayFromBranchCuts_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_02_01_02Rule087LinearPowerTimesQuadraticPowerSubstitutionAwayFromBranchCuts.heads rubi01_02_01_02Rule087LinearPowerTimesQuadraticPowerSubstitutionAwayFromBranchCuts .complex := by
  refine holdsOffAllCutsWithHeads_substitution_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_01_02Rule087LinearPowerTimesQuadraticPowerSubstitutionAwayFromBranchCuts.heads]) (fun E => ?_) fun E => ?_
  · have L := InterpretationLaws.complexWithHeads E
    have Q := SquareRootLaws.complex E
    refine branchCutsAreThin_of_varying_bases fun env hc t _ hF e he => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    all_goals simp only [rubi01_02_01_02Rule087LinearPowerTimesQuadraticPowerSubstitutionAwayFromBranchCuts] at hc hF ⊢
    all_goals read_rule at hc hF ⊢
    all_goals generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "p" = p at hc hF ⊢
    · have pn : (PowerExtension.complexWithHeads E).pow b 2 = b ^ 2 := by
        simpa using L.pow.pow_int b (2)
      obtain ⟨hN, e0, l0, hs⟩ := hc
      replace hs := hs.2
      rw [pn] at hs
      have sq := Q.sq _ hs
      generalize (FieldInterpretation.complex.withHeadInterpretation E).root (b ^ 2 + -1 * 4 * a * c) 2 = s at sq hF ⊢
      have h1 : c * ((d + -1 * e * (b + -1 * s) * (2 * c)⁻¹) * (d + -1 * e * (b + s) * (2 * c)⁻¹)) = c * d ^ 2 + -1 * b * d * e + a * e ^ 2 := by field_simp; linear_combination (-e ^ 2) * sq
      have A0 : d + -1 * e * (b + -1 * s) * (2 * c)⁻¹ ≠ 0 := fun h => hN (by rw [← h1, h]; ring)
      have B0 : d + -1 * e * (b + s) * (2 * c)⁻¹ ≠ 0 := fun h => hN (by rw [← h1, h]; ring)
      exact ⟨.of_forall fun v => ⟨⟨hs, mul_ne_zero two_ne_zero l0⟩, A0⟩, hasNonzeroDerivativeNear_one_sub_linear_div e0 A0⟩
    · have pn : (PowerExtension.complexWithHeads E).pow b 2 = b ^ 2 := by
        simpa using L.pow.pow_int b (2)
      obtain ⟨hN, e0, l0, hs⟩ := hc
      replace hs := hs.2
      rw [pn] at hs
      have sq := Q.sq _ hs
      generalize (FieldInterpretation.complex.withHeadInterpretation E).root (b ^ 2 + -1 * 4 * a * c) 2 = s at sq hF ⊢
      have h1 : c * ((d + -1 * e * (b + -1 * s) * (2 * c)⁻¹) * (d + -1 * e * (b + s) * (2 * c)⁻¹)) = c * d ^ 2 + -1 * b * d * e + a * e ^ 2 := by field_simp; linear_combination (-e ^ 2) * sq
      have A0 : d + -1 * e * (b + -1 * s) * (2 * c)⁻¹ ≠ 0 := fun h => hN (by rw [← h1, h]; ring)
      have B0 : d + -1 * e * (b + s) * (2 * c)⁻¹ ≠ 0 := fun h => hN (by rw [← h1, h]; ring)
      exact ⟨.of_forall fun v => ⟨⟨hs, mul_ne_zero two_ne_zero l0⟩, B0⟩, hasNonzeroDerivativeNear_one_sub_linear_div e0 B0⟩
  refine (InterpretationLaws.complexWithHeads E).substitution_holds_with_locally_constant_factor _ (by decide) (fun ρ h => termIsDefined_and_mem_slitPlane_of_undefinedOnBranchCutsOf_pair E _ _ _ ρ h) (fun ρ => ?_) fun env hc t hF => ?_
  · rw [evalWithPowers_undefinedOnBranchCutsOf, ((InterpretationLaws.complexWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
  have L := InterpretationLaws.complexWithHeads E
  have Q := SquareRootLaws.complex E
  simp only [rubi01_02_01_02Rule087LinearPowerTimesQuadraticPowerSubstitutionAwayFromBranchCuts] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "p" = p at hc hF ⊢
  have pn : (PowerExtension.complexWithHeads E).pow b 2 = b ^ 2 := by
    simpa using L.pow.pow_int b (2)
  obtain ⟨hN, e0, l0, hs⟩ := hc
  replace hs := hs.2
  rw [pn] at hs
  have hs1 := hs
  have sq := Q.sq _ hs
  generalize (FieldInterpretation.complex.withHeadInterpretation E).root (b ^ 2 + -1 * 4 * a * c) 2 = s at sq hF ⊢
  have h1 : c * ((d + -1 * e * (b + -1 * s) * (2 * c)⁻¹) * (d + -1 * e * (b + s) * (2 * c)⁻¹)) = c * d ^ 2 + -1 * b * d * e + a * e ^ 2 := by field_simp; linear_combination (-e ^ 2) * sq
  have A0 : d + -1 * e * (b + -1 * s) * (2 * c)⁻¹ ≠ 0 := fun h => hN (by rw [← h1, h]; ring)
  have B0 : d + -1 * e * (b + s) * (2 * c)⁻¹ ≠ 0 := fun h => hN (by rw [← h1, h]; ring)
  have hQ : ∀ v, a + b * v + c * v ^ 2 = (c * d ^ 2 + -1 * b * d * e + a * e ^ 2) * (e ^ 2)⁻¹ * ((1 + -1 * (d + e * v) * (d + -1 * e * (b + -1 * s) * (2 * c)⁻¹)⁻¹) * (1 + -1 * (d + e * v) * (d + -1 * e * (b + s) * (2 * c)⁻¹)⁻¹)) := fun v =>
    quadratic_eq_mul_one_sub_div_factors A0 B0 e0 h1 (by field_simp; linear_combination (-e ^ 2) * sq)
  have K0 : (c * d ^ 2 + -1 * b * d * e + a * e ^ 2) * (e ^ 2)⁻¹ ≠ 0 := mul_ne_zero hN (inv_ne_zero (pow_ne_zero 2 e0))
  have hd : ∀ᶠ v in 𝓝 t, (PowerExtension.complexWithHeads E).powDefined (1 + -1 * (d + e * v) * (d + -1 * e * (b + -1 * s) * (2 * c)⁻¹)⁻¹) p ∧ (PowerExtension.complexWithHeads E).powDefined (1 + -1 * (d + e * v) * (d + -1 * e * (b + s) * (2 * c)⁻¹)⁻¹) p := by
    filter_upwards [hF] with v h
    exact ⟨.inl h.2.1, .inl h.2.2⟩
  have hC := eventually_pow_div_mul_pow_eq L (Q := fun v => a + b * v + c * v ^ 2) (p := p) K0 (by
    filter_upwards [hF, hd] with v h ⟨u1, v1⟩
    exact ⟨hQ v, hasStrictDerivAt_one_sub_linear_div _ _ _ v, hasStrictDerivAt_one_sub_linear_div _ _ _ v, h.1.2, u1, v1⟩) e
  refine ⟨(PowerExtension.complexWithHeads E).pow (a + b * t + c * t ^ 2) p * (e * (PowerExtension.complexWithHeads E).pow (1 + -1 * (d + e * t) * (d + -1 * e * (b + -1 * s) * (2 * c)⁻¹)⁻¹) p * (PowerExtension.complexWithHeads E).pow (1 + -1 * (d + e * t) * (d + -1 * e * (b + s) * (2 * c)⁻¹)⁻¹) p)⁻¹, fun _ => e, ?_⟩
  filter_upwards [hF, hd, hC] with v h ⟨u1, v1⟩ hC
  have u2 := L.alg.ne_zero _ _ u1
  have v2 := L.alg.ne_zero _ _ v1
  have hy : HasStrictDerivAt (fun w => d + e * w) e v := (((hasStrictDerivAt_id v).const_mul e).const_add d).congr_deriv (by simp)
  have m0 := L.alg.ne_zero _ _ h.1.1
  have c2 : 2 * c ≠ 0 := mul_ne_zero two_ne_zero l0
  refine ⟨⟨hy, e0⟩, ⟨?_, hC⟩, ?_, ?_⟩
  · simp only [h.1, u1, v1, u2, v2, A0, B0, l0, hs1, c2, e0, mul_eq_zero, or_false, not_false_eq_true, and_self]
  · simp only [h.1, u1, v1, u2, v2, m0, A0, B0, l0, hs1, c2, e0, mul_eq_zero, or_false, not_false_eq_true, and_self]
  · rw [← hC]
    generalize (PowerExtension.complexWithHeads E).pow (1 + -1 * (d + e * v) * (d + -1 * e * (b + -1 * s) * (2 * c)⁻¹)⁻¹) p = X at u2 ⊢
    generalize (PowerExtension.complexWithHeads E).pow (1 + -1 * (d + e * v) * (d + -1 * e * (b + s) * (2 * c)⁻¹)⁻¹) p = Y at v2 ⊢
    field_simp

theorem rubi01_02_01_02UnreleasedRule136LinearPowerTimesQuadraticPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02UnreleasedRule136LinearPowerTimesQuadraticPowerSubstitution.heads rubi01_02_01_02UnreleasedRule136LinearPowerTimesQuadraticPowerSubstitution .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_02UnreleasedRule136LinearPowerTimesQuadraticPowerSubstitution.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).substitution_holds_with_locally_constant_factor (fun _ => True) (by decide) (fun ρ h => ⟨((InterpretationLaws.realWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩)
    (fun ρ => ((InterpretationLaws.realWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).1) fun env hc t hF => ?_
  have L := InterpretationLaws.realWithHeads E
  have Q := SquareRootLaws.real E
  simp only [rubi01_02_01_02UnreleasedRule136LinearPowerTimesQuadraticPowerSubstitution] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "p" = p at hc hF ⊢
  have pn : (PowerExtension.realWithHeads E).pow b 2 = b ^ 2 := by
    simpa using L.pow.pow_int b (2)
  obtain ⟨hN, e0, l0, hl, hp, hs⟩ := hc
  replace hs := hs.2
  rw [pn] at hs
  have hs1 := hs
  have sq := Q.sq _ hs
  generalize (FieldInterpretation.real.withHeadInterpretation E).root (b ^ 2 + -1 * 4 * a * c) 2 = s at sq hF ⊢
  have h1 : c * ((d + -1 * e * (b + -1 * s) * (2 * c)⁻¹) * (d + -1 * e * (b + s) * (2 * c)⁻¹)) = c * d ^ 2 + -1 * b * d * e + a * e ^ 2 := by field_simp; linear_combination (-e ^ 2) * sq
  have A0 : d + -1 * e * (b + -1 * s) * (2 * c)⁻¹ ≠ 0 := fun h => hN (by rw [← h1, h]; ring)
  have B0 : d + -1 * e * (b + s) * (2 * c)⁻¹ ≠ 0 := fun h => hN (by rw [← h1, h]; ring)
  have hQ : ∀ v, a + b * v + c * v ^ 2 = (c * d ^ 2 + -1 * b * d * e + a * e ^ 2) * (e ^ 2)⁻¹ * ((1 + -1 * (d + e * v) * (d + -1 * e * (b + -1 * s) * (2 * c)⁻¹)⁻¹) * (1 + -1 * (d + e * v) * (d + -1 * e * (b + s) * (2 * c)⁻¹)⁻¹)) := fun v =>
    quadratic_eq_mul_one_sub_div_factors A0 B0 e0 h1 (by field_simp; linear_combination (-e ^ 2) * sq)
  have K0 : (c * d ^ 2 + -1 * b * d * e + a * e ^ 2) * (e ^ 2)⁻¹ ≠ 0 := mul_ne_zero hN (inv_ne_zero (pow_ne_zero 2 e0))
  have hd : ∀ᶠ v in 𝓝 t, (PowerExtension.realWithHeads E).powDefined (1 + -1 * (d + e * v) * (d + -1 * e * (b + -1 * s) * (2 * c)⁻¹)⁻¹) p ∧ (PowerExtension.realWithHeads E).powDefined (1 + -1 * (d + e * v) * (d + -1 * e * (b + s) * (2 * c)⁻¹)⁻¹) p := by
    filter_upwards [hF] with v h
    exact pow_defined_one_sub_div_factors E e0 h1 (hQ v) hl hp h.2
  have hC := eventually_pow_div_mul_pow_eq L (Q := fun v => a + b * v + c * v ^ 2) (p := p) K0 (by
    filter_upwards [hF, hd] with v h ⟨u1, v1⟩
    exact ⟨hQ v, hasStrictDerivAt_one_sub_linear_div _ _ _ v, hasStrictDerivAt_one_sub_linear_div _ _ _ v, h.2, u1, v1⟩) e
  refine ⟨(PowerExtension.realWithHeads E).pow (a + b * t + c * t ^ 2) p * (e * (PowerExtension.realWithHeads E).pow (1 + -1 * (d + e * t) * (d + -1 * e * (b + -1 * s) * (2 * c)⁻¹)⁻¹) p * (PowerExtension.realWithHeads E).pow (1 + -1 * (d + e * t) * (d + -1 * e * (b + s) * (2 * c)⁻¹)⁻¹) p)⁻¹, fun _ => e, ?_⟩
  filter_upwards [hF, hd, hC] with v h ⟨u1, v1⟩ hC
  have u2 := L.alg.ne_zero _ _ u1
  have v2 := L.alg.ne_zero _ _ v1
  have hy : HasStrictDerivAt (fun w => d + e * w) e v := (((hasStrictDerivAt_id v).const_mul e).const_add d).congr_deriv (by simp)
  have m0 := L.alg.ne_zero _ _ h.1
  have c2 : 2 * c ≠ 0 := mul_ne_zero two_ne_zero l0
  refine ⟨⟨hy, e0⟩, ⟨?_, hC⟩, ?_, ?_⟩
  · simp only [h, u1, v1, u2, v2, A0, B0, l0, hs1, c2, e0, mul_eq_zero, or_false, not_false_eq_true, and_self]
  · simp only [h, u1, v1, u2, v2, m0, A0, B0, l0, hs1, c2, e0, mul_eq_zero, or_false, not_false_eq_true, and_self]
  · rw [← hC]
    generalize (PowerExtension.realWithHeads E).pow (1 + -1 * (d + e * v) * (d + -1 * e * (b + -1 * s) * (2 * c)⁻¹)⁻¹) p = X at u2 ⊢
    generalize (PowerExtension.realWithHeads E).pow (1 + -1 * (d + e * v) * (d + -1 * e * (b + s) * (2 * c)⁻¹)⁻¹) p = Y at v2 ⊢
    field_simp

theorem rubi01_02_01_02UnreleasedRule136LinearPowerTimesQuadraticPowerSubstitutionAbsoluteValueForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02UnreleasedRule136LinearPowerTimesQuadraticPowerSubstitutionAbsoluteValueForm.heads rubi01_02_01_02UnreleasedRule136LinearPowerTimesQuadraticPowerSubstitutionAbsoluteValueForm .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_02UnreleasedRule136LinearPowerTimesQuadraticPowerSubstitutionAbsoluteValueForm.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).substitution_holds_with_locally_constant_factor (fun _ => True) (by decide) (fun ρ h => ⟨((InterpretationLaws.realWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩)
    (fun ρ => ((InterpretationLaws.realWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).1) fun env hc t hF => ?_
  have L := InterpretationLaws.realWithHeads E
  have Q := SquareRootLaws.real E
  simp only [rubi01_02_01_02UnreleasedRule136LinearPowerTimesQuadraticPowerSubstitutionAbsoluteValueForm] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "p" = p at hc hF ⊢
  simp only [withHeadInterpretation_abs, withHeadInterpretation_abs_defined] at hF ⊢
  have pn : (PowerExtension.realWithHeads E).pow b 2 = b ^ 2 := by
    simpa using L.pow.pow_int b (2)
  obtain ⟨hN, e0, l0, hs⟩ := hc
  replace hs := hs.2
  rw [pn] at hs
  have hs1 := hs
  have sq := Q.sq _ hs
  generalize (FieldInterpretation.real.withHeadInterpretation E).root (b ^ 2 + -1 * 4 * a * c) 2 = s at sq hF ⊢
  have h1 : c * ((d + -1 * e * (b + -1 * s) * (2 * c)⁻¹) * (d + -1 * e * (b + s) * (2 * c)⁻¹)) = c * d ^ 2 + -1 * b * d * e + a * e ^ 2 := by field_simp; linear_combination (-e ^ 2) * sq
  have A0 : d + -1 * e * (b + -1 * s) * (2 * c)⁻¹ ≠ 0 := fun h => hN (by rw [← h1, h]; ring)
  have B0 : d + -1 * e * (b + s) * (2 * c)⁻¹ ≠ 0 := fun h => hN (by rw [← h1, h]; ring)
  have hQ : ∀ v, a + b * v + c * v ^ 2 = (c * d ^ 2 + -1 * b * d * e + a * e ^ 2) * (e ^ 2)⁻¹ * ((1 + -1 * (d + e * v) * (d + -1 * e * (b + -1 * s) * (2 * c)⁻¹)⁻¹) * (1 + -1 * (d + e * v) * (d + -1 * e * (b + s) * (2 * c)⁻¹)⁻¹)) := fun v =>
    quadratic_eq_mul_one_sub_div_factors A0 B0 e0 h1 (by field_simp; linear_combination (-e ^ 2) * sq)
  have K0 : (c * d ^ 2 + -1 * b * d * e + a * e ^ 2) * (e ^ 2)⁻¹ ≠ 0 := mul_ne_zero hN (inv_ne_zero (pow_ne_zero 2 e0))
  have hC := eventually_pow_div_mul_abs_pow_eq E (Q := fun v => a + b * v + c * v ^ 2) (p := p) K0 (by
    filter_upwards [hF] with v h
    exact ⟨hQ v, hasStrictDerivAt_one_sub_linear_div _ _ _ v, hasStrictDerivAt_one_sub_linear_div _ _ _ v, h.2⟩) e
  refine ⟨(PowerExtension.realWithHeads E).pow (a + b * t + c * t ^ 2) p * (e * (PowerExtension.realWithHeads E).pow |1 + -1 * (d + e * t) * (d + -1 * e * (b + -1 * s) * (2 * c)⁻¹)⁻¹| p * (PowerExtension.realWithHeads E).pow |1 + -1 * (d + e * t) * (d + -1 * e * (b + s) * (2 * c)⁻¹)⁻¹| p)⁻¹, fun _ => e, ?_⟩
  filter_upwards [hF, hC] with v h ⟨u1, v1, hC⟩
  have u2 := L.alg.ne_zero _ _ u1
  have v2 := L.alg.ne_zero _ _ v1
  have hy : HasStrictDerivAt (fun w => d + e * w) e v := (((hasStrictDerivAt_id v).const_mul e).const_add d).congr_deriv (by simp)
  have m0 := L.alg.ne_zero _ _ h.1
  have c2 : 2 * c ≠ 0 := mul_ne_zero two_ne_zero l0
  refine ⟨⟨hy, e0⟩, ⟨?_, hC⟩, ?_, ?_⟩
  · simp only [h, u1, v1, u2, v2, A0, B0, l0, hs1, c2, e0, mul_eq_zero, or_false, not_false_eq_true, and_self]
  · simp only [h, u1, v1, u2, v2, m0, A0, B0, l0, hs1, c2, e0, mul_eq_zero, or_false, not_false_eq_true, and_self]
  · rw [← hC]
    generalize (PowerExtension.realWithHeads E).pow |1 + -1 * (d + e * v) * (d + -1 * e * (b + -1 * s) * (2 * c)⁻¹)⁻¹| p = X at u2 ⊢
    generalize (PowerExtension.realWithHeads E).pow |1 + -1 * (d + e * v) * (d + -1 * e * (b + s) * (2 * c)⁻¹)⁻¹| p = Y at v2 ⊢
    field_simp

theorem rubi01_02_01_02UnreleasedRule136LinearPowerTimesQuadraticPowerSubstitutionAwayFromBranchCuts_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_02_01_02UnreleasedRule136LinearPowerTimesQuadraticPowerSubstitutionAwayFromBranchCuts.heads rubi01_02_01_02UnreleasedRule136LinearPowerTimesQuadraticPowerSubstitutionAwayFromBranchCuts .complex := by
  refine holdsOffAllCutsWithHeads_substitution_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_01_02UnreleasedRule136LinearPowerTimesQuadraticPowerSubstitutionAwayFromBranchCuts.heads]) (fun E => ?_) fun E => ?_
  · have L := InterpretationLaws.complexWithHeads E
    have Q := SquareRootLaws.complex E
    refine branchCutsAreThin_of_varying_bases fun env hc t _ hF e he => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    all_goals simp only [rubi01_02_01_02UnreleasedRule136LinearPowerTimesQuadraticPowerSubstitutionAwayFromBranchCuts] at hc hF ⊢
    all_goals read_rule at hc hF ⊢
    all_goals generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "p" = p at hc hF ⊢
    · have pn : (PowerExtension.complexWithHeads E).pow b 2 = b ^ 2 := by
        simpa using L.pow.pow_int b (2)
      obtain ⟨hN, e0, l0, hs⟩ := hc
      replace hs := hs.2
      rw [pn] at hs
      have sq := Q.sq _ hs
      generalize (FieldInterpretation.complex.withHeadInterpretation E).root (b ^ 2 + -1 * 4 * a * c) 2 = s at sq hF ⊢
      have h1 : c * ((d + -1 * e * (b + -1 * s) * (2 * c)⁻¹) * (d + -1 * e * (b + s) * (2 * c)⁻¹)) = c * d ^ 2 + -1 * b * d * e + a * e ^ 2 := by field_simp; linear_combination (-e ^ 2) * sq
      have A0 : d + -1 * e * (b + -1 * s) * (2 * c)⁻¹ ≠ 0 := fun h => hN (by rw [← h1, h]; ring)
      have B0 : d + -1 * e * (b + s) * (2 * c)⁻¹ ≠ 0 := fun h => hN (by rw [← h1, h]; ring)
      exact ⟨.of_forall fun v => ⟨⟨hs, mul_ne_zero two_ne_zero l0⟩, A0⟩, hasNonzeroDerivativeNear_one_sub_linear_div e0 A0⟩
    · have pn : (PowerExtension.complexWithHeads E).pow b 2 = b ^ 2 := by
        simpa using L.pow.pow_int b (2)
      obtain ⟨hN, e0, l0, hs⟩ := hc
      replace hs := hs.2
      rw [pn] at hs
      have sq := Q.sq _ hs
      generalize (FieldInterpretation.complex.withHeadInterpretation E).root (b ^ 2 + -1 * 4 * a * c) 2 = s at sq hF ⊢
      have h1 : c * ((d + -1 * e * (b + -1 * s) * (2 * c)⁻¹) * (d + -1 * e * (b + s) * (2 * c)⁻¹)) = c * d ^ 2 + -1 * b * d * e + a * e ^ 2 := by field_simp; linear_combination (-e ^ 2) * sq
      have A0 : d + -1 * e * (b + -1 * s) * (2 * c)⁻¹ ≠ 0 := fun h => hN (by rw [← h1, h]; ring)
      have B0 : d + -1 * e * (b + s) * (2 * c)⁻¹ ≠ 0 := fun h => hN (by rw [← h1, h]; ring)
      exact ⟨.of_forall fun v => ⟨⟨hs, mul_ne_zero two_ne_zero l0⟩, B0⟩, hasNonzeroDerivativeNear_one_sub_linear_div e0 B0⟩
  refine (InterpretationLaws.complexWithHeads E).substitution_holds_with_locally_constant_factor _ (by decide) (fun ρ h => termIsDefined_and_mem_slitPlane_of_undefinedOnBranchCutsOf_pair E _ _ _ ρ h) (fun ρ => ?_) fun env hc t hF => ?_
  · rw [evalWithPowers_undefinedOnBranchCutsOf, ((InterpretationLaws.complexWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
  have L := InterpretationLaws.complexWithHeads E
  have Q := SquareRootLaws.complex E
  simp only [rubi01_02_01_02UnreleasedRule136LinearPowerTimesQuadraticPowerSubstitutionAwayFromBranchCuts] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "p" = p at hc hF ⊢
  have pn : (PowerExtension.complexWithHeads E).pow b 2 = b ^ 2 := by
    simpa using L.pow.pow_int b (2)
  obtain ⟨hN, e0, l0, hs⟩ := hc
  replace hs := hs.2
  rw [pn] at hs
  have hs1 := hs
  have sq := Q.sq _ hs
  generalize (FieldInterpretation.complex.withHeadInterpretation E).root (b ^ 2 + -1 * 4 * a * c) 2 = s at sq hF ⊢
  have h1 : c * ((d + -1 * e * (b + -1 * s) * (2 * c)⁻¹) * (d + -1 * e * (b + s) * (2 * c)⁻¹)) = c * d ^ 2 + -1 * b * d * e + a * e ^ 2 := by field_simp; linear_combination (-e ^ 2) * sq
  have A0 : d + -1 * e * (b + -1 * s) * (2 * c)⁻¹ ≠ 0 := fun h => hN (by rw [← h1, h]; ring)
  have B0 : d + -1 * e * (b + s) * (2 * c)⁻¹ ≠ 0 := fun h => hN (by rw [← h1, h]; ring)
  have hQ : ∀ v, a + b * v + c * v ^ 2 = (c * d ^ 2 + -1 * b * d * e + a * e ^ 2) * (e ^ 2)⁻¹ * ((1 + -1 * (d + e * v) * (d + -1 * e * (b + -1 * s) * (2 * c)⁻¹)⁻¹) * (1 + -1 * (d + e * v) * (d + -1 * e * (b + s) * (2 * c)⁻¹)⁻¹)) := fun v =>
    quadratic_eq_mul_one_sub_div_factors A0 B0 e0 h1 (by field_simp; linear_combination (-e ^ 2) * sq)
  have K0 : (c * d ^ 2 + -1 * b * d * e + a * e ^ 2) * (e ^ 2)⁻¹ ≠ 0 := mul_ne_zero hN (inv_ne_zero (pow_ne_zero 2 e0))
  have hd : ∀ᶠ v in 𝓝 t, (PowerExtension.complexWithHeads E).powDefined (1 + -1 * (d + e * v) * (d + -1 * e * (b + -1 * s) * (2 * c)⁻¹)⁻¹) p ∧ (PowerExtension.complexWithHeads E).powDefined (1 + -1 * (d + e * v) * (d + -1 * e * (b + s) * (2 * c)⁻¹)⁻¹) p := by
    filter_upwards [hF] with v h
    exact ⟨.inl h.2.1, .inl h.2.2⟩
  have hC := eventually_pow_div_mul_pow_eq L (Q := fun v => a + b * v + c * v ^ 2) (p := p) K0 (by
    filter_upwards [hF, hd] with v h ⟨u1, v1⟩
    exact ⟨hQ v, hasStrictDerivAt_one_sub_linear_div _ _ _ v, hasStrictDerivAt_one_sub_linear_div _ _ _ v, h.1.2, u1, v1⟩) e
  refine ⟨(PowerExtension.complexWithHeads E).pow (a + b * t + c * t ^ 2) p * (e * (PowerExtension.complexWithHeads E).pow (1 + -1 * (d + e * t) * (d + -1 * e * (b + -1 * s) * (2 * c)⁻¹)⁻¹) p * (PowerExtension.complexWithHeads E).pow (1 + -1 * (d + e * t) * (d + -1 * e * (b + s) * (2 * c)⁻¹)⁻¹) p)⁻¹, fun _ => e, ?_⟩
  filter_upwards [hF, hd, hC] with v h ⟨u1, v1⟩ hC
  have u2 := L.alg.ne_zero _ _ u1
  have v2 := L.alg.ne_zero _ _ v1
  have hy : HasStrictDerivAt (fun w => d + e * w) e v := (((hasStrictDerivAt_id v).const_mul e).const_add d).congr_deriv (by simp)
  have m0 := L.alg.ne_zero _ _ h.1.1
  have c2 : 2 * c ≠ 0 := mul_ne_zero two_ne_zero l0
  refine ⟨⟨hy, e0⟩, ⟨?_, hC⟩, ?_, ?_⟩
  · simp only [h.1, u1, v1, u2, v2, A0, B0, l0, hs1, c2, e0, mul_eq_zero, or_false, not_false_eq_true, and_self]
  · simp only [h.1, u1, v1, u2, v2, m0, A0, B0, l0, hs1, c2, e0, mul_eq_zero, or_false, not_false_eq_true, and_self]
  · rw [← hC]
    generalize (PowerExtension.complexWithHeads E).pow (1 + -1 * (d + e * v) * (d + -1 * e * (b + -1 * s) * (2 * c)⁻¹)⁻¹) p = X at u2 ⊢
    generalize (PowerExtension.complexWithHeads E).pow (1 + -1 * (d + e * v) * (d + -1 * e * (b + s) * (2 * c)⁻¹)⁻¹) p = Y at v2 ⊢
    field_simp

theorem rubi01_02_01_02UnreleasedRule137LinearPowerTimesQuadraticBinomialPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02UnreleasedRule137LinearPowerTimesQuadraticBinomialPowerSubstitution.heads rubi01_02_01_02UnreleasedRule137LinearPowerTimesQuadraticBinomialPowerSubstitution .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_02UnreleasedRule137LinearPowerTimesQuadraticBinomialPowerSubstitution.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).substitution_holds_with_locally_constant_factor (fun _ => True) (by decide) (fun ρ h => ⟨((InterpretationLaws.realWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩)
    (fun ρ => ((InterpretationLaws.realWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).1) fun env hc t hF => ?_
  have L := InterpretationLaws.realWithHeads E
  have Q := SquareRootLaws.real E
  simp only [rubi01_02_01_02UnreleasedRule137LinearPowerTimesQuadraticBinomialPowerSubstitution] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "p" = p at hc hF ⊢
  obtain ⟨hN, e0, l0, hl, hp, hs⟩ := hc
  have hs1 := hs
  have sq := Q.sq _ hs
  generalize (FieldInterpretation.real.withHeadInterpretation E).root (-1 * a * c) 2 = s at sq hF ⊢
  have h1 : c * ((d + e * s * c⁻¹) * (d + -1 * e * s * c⁻¹)) = c * d ^ 2 + a * e ^ 2 := by field_simp; linear_combination (-e ^ 2) * sq
  have A0 : d + e * s * c⁻¹ ≠ 0 := fun h => hN (by rw [← h1, h]; ring)
  have B0 : d + -1 * e * s * c⁻¹ ≠ 0 := fun h => hN (by rw [← h1, h]; ring)
  have hQ : ∀ v, a + c * v ^ 2 = (c * d ^ 2 + a * e ^ 2) * (e ^ 2)⁻¹ * ((1 + -1 * (d + e * v) * (d + e * s * c⁻¹)⁻¹) * (1 + -1 * (d + e * v) * (d + -1 * e * s * c⁻¹)⁻¹)) := fun v =>
    quadratic_eq_mul_one_sub_div_factors A0 B0 e0 h1 (by field_simp; linear_combination (-e ^ 2) * sq)
  have K0 : (c * d ^ 2 + a * e ^ 2) * (e ^ 2)⁻¹ ≠ 0 := mul_ne_zero hN (inv_ne_zero (pow_ne_zero 2 e0))
  have hd : ∀ᶠ v in 𝓝 t, (PowerExtension.realWithHeads E).powDefined (1 + -1 * (d + e * v) * (d + e * s * c⁻¹)⁻¹) p ∧ (PowerExtension.realWithHeads E).powDefined (1 + -1 * (d + e * v) * (d + -1 * e * s * c⁻¹)⁻¹) p := by
    filter_upwards [hF] with v h
    exact pow_defined_one_sub_div_factors E e0 h1 (hQ v) hl hp h.2
  have hC := eventually_pow_div_mul_pow_eq L (Q := fun v => a + c * v ^ 2) (p := p) K0 (by
    filter_upwards [hF, hd] with v h ⟨u1, v1⟩
    exact ⟨hQ v, hasStrictDerivAt_one_sub_linear_div _ _ _ v, hasStrictDerivAt_one_sub_linear_div _ _ _ v, h.2, u1, v1⟩) e
  refine ⟨(PowerExtension.realWithHeads E).pow (a + c * t ^ 2) p * (e * (PowerExtension.realWithHeads E).pow (1 + -1 * (d + e * t) * (d + e * s * c⁻¹)⁻¹) p * (PowerExtension.realWithHeads E).pow (1 + -1 * (d + e * t) * (d + -1 * e * s * c⁻¹)⁻¹) p)⁻¹, fun _ => e, ?_⟩
  filter_upwards [hF, hd, hC] with v h ⟨u1, v1⟩ hC
  have u2 := L.alg.ne_zero _ _ u1
  have v2 := L.alg.ne_zero _ _ v1
  have hy : HasStrictDerivAt (fun w => d + e * w) e v := (((hasStrictDerivAt_id v).const_mul e).const_add d).congr_deriv (by simp)
  have m0 := L.alg.ne_zero _ _ h.1
  have c2 : 2 * c ≠ 0 := mul_ne_zero two_ne_zero l0
  refine ⟨⟨hy, e0⟩, ⟨?_, hC⟩, ?_, ?_⟩
  · simp only [h, u1, v1, u2, v2, A0, B0, l0, hs1, c2, e0, mul_eq_zero, or_false, not_false_eq_true, and_self]
  · simp only [h, u1, v1, u2, v2, m0, A0, B0, l0, hs1, c2, e0, mul_eq_zero, or_false, not_false_eq_true, and_self]
  · rw [← hC]
    generalize (PowerExtension.realWithHeads E).pow (1 + -1 * (d + e * v) * (d + e * s * c⁻¹)⁻¹) p = X at u2 ⊢
    generalize (PowerExtension.realWithHeads E).pow (1 + -1 * (d + e * v) * (d + -1 * e * s * c⁻¹)⁻¹) p = Y at v2 ⊢
    field_simp

theorem rubi01_02_01_02UnreleasedRule137LinearPowerTimesQuadraticBinomialPowerSubstitutionAbsoluteValueForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02UnreleasedRule137LinearPowerTimesQuadraticBinomialPowerSubstitutionAbsoluteValueForm.heads rubi01_02_01_02UnreleasedRule137LinearPowerTimesQuadraticBinomialPowerSubstitutionAbsoluteValueForm .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_02UnreleasedRule137LinearPowerTimesQuadraticBinomialPowerSubstitutionAbsoluteValueForm.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).substitution_holds_with_locally_constant_factor (fun _ => True) (by decide) (fun ρ h => ⟨((InterpretationLaws.realWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩)
    (fun ρ => ((InterpretationLaws.realWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).1) fun env hc t hF => ?_
  have L := InterpretationLaws.realWithHeads E
  have Q := SquareRootLaws.real E
  simp only [rubi01_02_01_02UnreleasedRule137LinearPowerTimesQuadraticBinomialPowerSubstitutionAbsoluteValueForm] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "p" = p at hc hF ⊢
  simp only [withHeadInterpretation_abs, withHeadInterpretation_abs_defined] at hF ⊢
  obtain ⟨hN, e0, l0, hs⟩ := hc
  have hs1 := hs
  have sq := Q.sq _ hs
  generalize (FieldInterpretation.real.withHeadInterpretation E).root (-1 * a * c) 2 = s at sq hF ⊢
  have h1 : c * ((d + e * s * c⁻¹) * (d + -1 * e * s * c⁻¹)) = c * d ^ 2 + a * e ^ 2 := by field_simp; linear_combination (-e ^ 2) * sq
  have A0 : d + e * s * c⁻¹ ≠ 0 := fun h => hN (by rw [← h1, h]; ring)
  have B0 : d + -1 * e * s * c⁻¹ ≠ 0 := fun h => hN (by rw [← h1, h]; ring)
  have hQ : ∀ v, a + c * v ^ 2 = (c * d ^ 2 + a * e ^ 2) * (e ^ 2)⁻¹ * ((1 + -1 * (d + e * v) * (d + e * s * c⁻¹)⁻¹) * (1 + -1 * (d + e * v) * (d + -1 * e * s * c⁻¹)⁻¹)) := fun v =>
    quadratic_eq_mul_one_sub_div_factors A0 B0 e0 h1 (by field_simp; linear_combination (-e ^ 2) * sq)
  have K0 : (c * d ^ 2 + a * e ^ 2) * (e ^ 2)⁻¹ ≠ 0 := mul_ne_zero hN (inv_ne_zero (pow_ne_zero 2 e0))
  have hC := eventually_pow_div_mul_abs_pow_eq E (Q := fun v => a + c * v ^ 2) (p := p) K0 (by
    filter_upwards [hF] with v h
    exact ⟨hQ v, hasStrictDerivAt_one_sub_linear_div _ _ _ v, hasStrictDerivAt_one_sub_linear_div _ _ _ v, h.2⟩) e
  refine ⟨(PowerExtension.realWithHeads E).pow (a + c * t ^ 2) p * (e * (PowerExtension.realWithHeads E).pow |1 + -1 * (d + e * t) * (d + e * s * c⁻¹)⁻¹| p * (PowerExtension.realWithHeads E).pow |1 + -1 * (d + e * t) * (d + -1 * e * s * c⁻¹)⁻¹| p)⁻¹, fun _ => e, ?_⟩
  filter_upwards [hF, hC] with v h ⟨u1, v1, hC⟩
  have u2 := L.alg.ne_zero _ _ u1
  have v2 := L.alg.ne_zero _ _ v1
  have hy : HasStrictDerivAt (fun w => d + e * w) e v := (((hasStrictDerivAt_id v).const_mul e).const_add d).congr_deriv (by simp)
  have m0 := L.alg.ne_zero _ _ h.1
  have c2 : 2 * c ≠ 0 := mul_ne_zero two_ne_zero l0
  refine ⟨⟨hy, e0⟩, ⟨?_, hC⟩, ?_, ?_⟩
  · simp only [h, u1, v1, u2, v2, A0, B0, l0, hs1, c2, e0, mul_eq_zero, or_false, not_false_eq_true, and_self]
  · simp only [h, u1, v1, u2, v2, m0, A0, B0, l0, hs1, c2, e0, mul_eq_zero, or_false, not_false_eq_true, and_self]
  · rw [← hC]
    generalize (PowerExtension.realWithHeads E).pow |1 + -1 * (d + e * v) * (d + e * s * c⁻¹)⁻¹| p = X at u2 ⊢
    generalize (PowerExtension.realWithHeads E).pow |1 + -1 * (d + e * v) * (d + -1 * e * s * c⁻¹)⁻¹| p = Y at v2 ⊢
    field_simp

theorem rubi01_02_01_02UnreleasedRule137LinearPowerTimesQuadraticBinomialPowerSubstitutionAwayFromBranchCuts_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_02_01_02UnreleasedRule137LinearPowerTimesQuadraticBinomialPowerSubstitutionAwayFromBranchCuts.heads rubi01_02_01_02UnreleasedRule137LinearPowerTimesQuadraticBinomialPowerSubstitutionAwayFromBranchCuts .complex := by
  refine holdsOffAllCutsWithHeads_substitution_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_01_02UnreleasedRule137LinearPowerTimesQuadraticBinomialPowerSubstitutionAwayFromBranchCuts.heads]) (fun E => ?_) fun E => ?_
  · have L := InterpretationLaws.complexWithHeads E
    have Q := SquareRootLaws.complex E
    refine branchCutsAreThin_of_varying_bases fun env hc t _ hF e he => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    all_goals simp only [rubi01_02_01_02UnreleasedRule137LinearPowerTimesQuadraticBinomialPowerSubstitutionAwayFromBranchCuts] at hc hF ⊢
    all_goals read_rule at hc hF ⊢
    all_goals generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "p" = p at hc hF ⊢
    · obtain ⟨hN, e0, l0, hs⟩ := hc
      have sq := Q.sq _ hs
      generalize (FieldInterpretation.complex.withHeadInterpretation E).root (-1 * a * c) 2 = s at sq hF ⊢
      have h1 : c * ((d + e * s * c⁻¹) * (d + -1 * e * s * c⁻¹)) = c * d ^ 2 + a * e ^ 2 := by field_simp; linear_combination (-e ^ 2) * sq
      have A0 : d + e * s * c⁻¹ ≠ 0 := fun h => hN (by rw [← h1, h]; ring)
      have B0 : d + -1 * e * s * c⁻¹ ≠ 0 := fun h => hN (by rw [← h1, h]; ring)
      exact ⟨.of_forall fun v => ⟨⟨hs, l0⟩, A0⟩, hasNonzeroDerivativeNear_one_sub_linear_div e0 A0⟩
    · obtain ⟨hN, e0, l0, hs⟩ := hc
      have sq := Q.sq _ hs
      generalize (FieldInterpretation.complex.withHeadInterpretation E).root (-1 * a * c) 2 = s at sq hF ⊢
      have h1 : c * ((d + e * s * c⁻¹) * (d + -1 * e * s * c⁻¹)) = c * d ^ 2 + a * e ^ 2 := by field_simp; linear_combination (-e ^ 2) * sq
      have A0 : d + e * s * c⁻¹ ≠ 0 := fun h => hN (by rw [← h1, h]; ring)
      have B0 : d + -1 * e * s * c⁻¹ ≠ 0 := fun h => hN (by rw [← h1, h]; ring)
      exact ⟨.of_forall fun v => ⟨⟨hs, l0⟩, B0⟩, hasNonzeroDerivativeNear_one_sub_linear_div e0 B0⟩
  refine (InterpretationLaws.complexWithHeads E).substitution_holds_with_locally_constant_factor _ (by decide) (fun ρ h => termIsDefined_and_mem_slitPlane_of_undefinedOnBranchCutsOf_pair E _ _ _ ρ h) (fun ρ => ?_) fun env hc t hF => ?_
  · rw [evalWithPowers_undefinedOnBranchCutsOf, ((InterpretationLaws.complexWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
  have L := InterpretationLaws.complexWithHeads E
  have Q := SquareRootLaws.complex E
  simp only [rubi01_02_01_02UnreleasedRule137LinearPowerTimesQuadraticBinomialPowerSubstitutionAwayFromBranchCuts] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "p" = p at hc hF ⊢
  obtain ⟨hN, e0, l0, hs⟩ := hc
  have hs1 := hs
  have sq := Q.sq _ hs
  generalize (FieldInterpretation.complex.withHeadInterpretation E).root (-1 * a * c) 2 = s at sq hF ⊢
  have h1 : c * ((d + e * s * c⁻¹) * (d + -1 * e * s * c⁻¹)) = c * d ^ 2 + a * e ^ 2 := by field_simp; linear_combination (-e ^ 2) * sq
  have A0 : d + e * s * c⁻¹ ≠ 0 := fun h => hN (by rw [← h1, h]; ring)
  have B0 : d + -1 * e * s * c⁻¹ ≠ 0 := fun h => hN (by rw [← h1, h]; ring)
  have hQ : ∀ v, a + c * v ^ 2 = (c * d ^ 2 + a * e ^ 2) * (e ^ 2)⁻¹ * ((1 + -1 * (d + e * v) * (d + e * s * c⁻¹)⁻¹) * (1 + -1 * (d + e * v) * (d + -1 * e * s * c⁻¹)⁻¹)) := fun v =>
    quadratic_eq_mul_one_sub_div_factors A0 B0 e0 h1 (by field_simp; linear_combination (-e ^ 2) * sq)
  have K0 : (c * d ^ 2 + a * e ^ 2) * (e ^ 2)⁻¹ ≠ 0 := mul_ne_zero hN (inv_ne_zero (pow_ne_zero 2 e0))
  have hd : ∀ᶠ v in 𝓝 t, (PowerExtension.complexWithHeads E).powDefined (1 + -1 * (d + e * v) * (d + e * s * c⁻¹)⁻¹) p ∧ (PowerExtension.complexWithHeads E).powDefined (1 + -1 * (d + e * v) * (d + -1 * e * s * c⁻¹)⁻¹) p := by
    filter_upwards [hF] with v h
    exact ⟨.inl h.2.1, .inl h.2.2⟩
  have hC := eventually_pow_div_mul_pow_eq L (Q := fun v => a + c * v ^ 2) (p := p) K0 (by
    filter_upwards [hF, hd] with v h ⟨u1, v1⟩
    exact ⟨hQ v, hasStrictDerivAt_one_sub_linear_div _ _ _ v, hasStrictDerivAt_one_sub_linear_div _ _ _ v, h.1.2, u1, v1⟩) e
  refine ⟨(PowerExtension.complexWithHeads E).pow (a + c * t ^ 2) p * (e * (PowerExtension.complexWithHeads E).pow (1 + -1 * (d + e * t) * (d + e * s * c⁻¹)⁻¹) p * (PowerExtension.complexWithHeads E).pow (1 + -1 * (d + e * t) * (d + -1 * e * s * c⁻¹)⁻¹) p)⁻¹, fun _ => e, ?_⟩
  filter_upwards [hF, hd, hC] with v h ⟨u1, v1⟩ hC
  have u2 := L.alg.ne_zero _ _ u1
  have v2 := L.alg.ne_zero _ _ v1
  have hy : HasStrictDerivAt (fun w => d + e * w) e v := (((hasStrictDerivAt_id v).const_mul e).const_add d).congr_deriv (by simp)
  have m0 := L.alg.ne_zero _ _ h.1.1
  have c2 : 2 * c ≠ 0 := mul_ne_zero two_ne_zero l0
  refine ⟨⟨hy, e0⟩, ⟨?_, hC⟩, ?_, ?_⟩
  · simp only [h.1, u1, v1, u2, v2, A0, B0, l0, hs1, c2, e0, mul_eq_zero, or_false, not_false_eq_true, and_self]
  · simp only [h.1, u1, v1, u2, v2, m0, A0, B0, l0, hs1, c2, e0, mul_eq_zero, or_false, not_false_eq_true, and_self]
  · rw [← hC]
    generalize (PowerExtension.complexWithHeads E).pow (1 + -1 * (d + e * v) * (d + e * s * c⁻¹)⁻¹) p = X at u2 ⊢
    generalize (PowerExtension.complexWithHeads E).pow (1 + -1 * (d + e * v) * (d + -1 * e * s * c⁻¹)⁻¹) p = Y at v2 ⊢
    field_simp

end OSR.Rubi
