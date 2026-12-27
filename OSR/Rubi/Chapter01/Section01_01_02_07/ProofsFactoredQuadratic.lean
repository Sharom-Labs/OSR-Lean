module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_07.StatedFactoredQuadratic
public import OSR.Rubi.Chapter01.Section01_01_02_07.StatedRules038To067WithPowersOfLinear
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.FactoredSubstitution
import OSR.Toolkit.LocalSubstitution
import OSR.Toolkit.LocallyConstantBases
import OSR.Toolkit.QuotientByRoot
import OSR.Toolkit.SquareRootCalc
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-!
# Rubi section 1.1.2.7: a quadratic power split into two linear factors
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi01_01_02_07Rule066LinearPowerTimesQuadraticBinomialPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_07Rule066LinearPowerTimesQuadraticBinomialPowerSubstitution.heads rubi01_01_02_07Rule066LinearPowerTimesQuadraticBinomialPowerSubstitution .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_07Rule066LinearPowerTimesQuadraticBinomialPowerSubstitution.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).substitution_holds_with_locally_constant_factor (fun _ => True) (by decide) (fun ρ h => ⟨((InterpretationLaws.realWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩)
    (fun ρ => ((InterpretationLaws.realWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).1) fun env hc t hF => ?_
  have L := InterpretationLaws.realWithHeads E
  have Q := SquareRootLaws.real E
  simp only [rubi01_01_02_07Rule066LinearPowerTimesQuadraticBinomialPowerSubstitution] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "n" = n, env "a" = a, env "b" = b, env "p" = p at hc hF ⊢
  have pn : (PowerExtension.realWithHeads E).pow b (-1) = b⁻¹ := by
    simpa using L.pow.pow_int b (-1)
  obtain ⟨hN, e0, hl, hp, hs⟩ := hc
  have l0 : b ≠ 0 := by
    rintro rfl
    rcases hs.1 with ⟨n, h1, h2⟩ | h
    · rw [FractionalPower.toInt?_neg_one] at h1
      obtain rfl := Option.some.inj h1
      exact h2 (by norm_num) rfl
    · exact L.pow.ne_zero _ _ h rfl
  replace hs := hs.2
  rw [pn] at hs
  have hs1 := hs
  have sq := Q.sq _ hs
  generalize (FieldInterpretation.real.withHeadInterpretation E).root (-1 * a * b⁻¹) 2 = s at sq hF ⊢
  replace sq : b * s ^ 2 = -a := by rw [sq]; field_simp
  have h1 : b * ((c + -1 * d * s) * (c + d * s)) = b * c ^ 2 + a * d ^ 2 := by field_simp; linear_combination (-d ^ 2) * sq
  have A0 : c + -1 * d * s ≠ 0 := fun h => hN (by rw [← h1, h]; ring)
  have B0 : c + d * s ≠ 0 := fun h => hN (by rw [← h1, h]; ring)
  have hQ : ∀ v, a + b * v ^ 2 = (b * c ^ 2 + a * d ^ 2) * (d ^ 2)⁻¹ * ((1 + -1 * (c + d * v) * (c + -1 * d * s)⁻¹) * (1 + -1 * (c + d * v) * (c + d * s)⁻¹)) := fun v =>
    quadratic_eq_mul_one_sub_div_factors A0 B0 e0 h1 (by field_simp; linear_combination (-d ^ 2) * sq)
  have K0 : (b * c ^ 2 + a * d ^ 2) * (d ^ 2)⁻¹ ≠ 0 := mul_ne_zero hN (inv_ne_zero (pow_ne_zero 2 e0))
  have hd : ∀ᶠ v in 𝓝 t, (PowerExtension.realWithHeads E).powDefined (1 + -1 * (c + d * v) * (c + -1 * d * s)⁻¹) p ∧ (PowerExtension.realWithHeads E).powDefined (1 + -1 * (c + d * v) * (c + d * s)⁻¹) p := by
    filter_upwards [hF] with v h
    exact pow_defined_one_sub_div_factors E e0 h1 (hQ v) hl hp h.2
  have hC := eventually_pow_div_mul_pow_eq L (Q := fun v => a + b * v ^ 2) (p := p) K0 (by
    filter_upwards [hF, hd] with v h ⟨u1, v1⟩
    exact ⟨hQ v, hasStrictDerivAt_one_sub_linear_div _ _ _ v, hasStrictDerivAt_one_sub_linear_div _ _ _ v, h.2, u1, v1⟩) d
  refine ⟨(PowerExtension.realWithHeads E).pow (a + b * t ^ 2) p * (d * (PowerExtension.realWithHeads E).pow (1 + -1 * (c + d * t) * (c + -1 * d * s)⁻¹) p * (PowerExtension.realWithHeads E).pow (1 + -1 * (c + d * t) * (c + d * s)⁻¹) p)⁻¹, fun _ => d, ?_⟩
  filter_upwards [hF, hd, hC] with v h ⟨u1, v1⟩ hC
  have u2 := L.alg.ne_zero _ _ u1
  have v2 := L.alg.ne_zero _ _ v1
  have hy : HasStrictDerivAt (fun w => c + d * w) d v := (((hasStrictDerivAt_id v).const_mul d).const_add c).congr_deriv (by simp)
  have m0 := L.alg.ne_zero _ _ h.1
  have c2 : 2 * b ≠ 0 := mul_ne_zero two_ne_zero l0
  refine ⟨⟨hy, e0⟩, ⟨?_, hC⟩, ?_, ?_⟩
  · simp only [h, u1, v1, u2, v2, A0, B0, l0, hs1, c2, e0, mul_eq_zero, or_false, not_false_eq_true, and_self]
  · simp only [h, u1, v1, u2, v2, m0, A0, B0, l0, hs1, c2, e0, mul_eq_zero, or_false, not_false_eq_true, and_self]
  · rw [← hC]
    generalize (PowerExtension.realWithHeads E).pow (1 + -1 * (c + d * v) * (c + -1 * d * s)⁻¹) p = X at u2 ⊢
    generalize (PowerExtension.realWithHeads E).pow (1 + -1 * (c + d * v) * (c + d * s)⁻¹) p = Y at v2 ⊢
    field_simp

theorem rubi01_01_02_07Rule066LinearPowerTimesQuadraticBinomialPowerSubstitutionAbsoluteValueForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_07Rule066LinearPowerTimesQuadraticBinomialPowerSubstitutionAbsoluteValueForm.heads rubi01_01_02_07Rule066LinearPowerTimesQuadraticBinomialPowerSubstitutionAbsoluteValueForm .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_07Rule066LinearPowerTimesQuadraticBinomialPowerSubstitutionAbsoluteValueForm.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).substitution_holds_with_locally_constant_factor (fun _ => True) (by decide) (fun ρ h => ⟨((InterpretationLaws.realWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩)
    (fun ρ => ((InterpretationLaws.realWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).1) fun env hc t hF => ?_
  have L := InterpretationLaws.realWithHeads E
  have Q := SquareRootLaws.real E
  simp only [rubi01_01_02_07Rule066LinearPowerTimesQuadraticBinomialPowerSubstitutionAbsoluteValueForm] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "n" = n, env "a" = a, env "b" = b, env "p" = p at hc hF ⊢
  simp only [withHeadInterpretation_abs, withHeadInterpretation_abs_defined] at hF ⊢
  have pn : (PowerExtension.realWithHeads E).pow b (-1) = b⁻¹ := by
    simpa using L.pow.pow_int b (-1)
  obtain ⟨hN, e0, hs⟩ := hc
  have l0 : b ≠ 0 := by
    rintro rfl
    rcases hs.1 with ⟨n, h1, h2⟩ | h
    · rw [FractionalPower.toInt?_neg_one] at h1
      obtain rfl := Option.some.inj h1
      exact h2 (by norm_num) rfl
    · exact L.pow.ne_zero _ _ h rfl
  replace hs := hs.2
  rw [pn] at hs
  have hs1 := hs
  have sq := Q.sq _ hs
  generalize (FieldInterpretation.real.withHeadInterpretation E).root (-1 * a * b⁻¹) 2 = s at sq hF ⊢
  replace sq : b * s ^ 2 = -a := by rw [sq]; field_simp
  have h1 : b * ((c + -1 * d * s) * (c + d * s)) = b * c ^ 2 + a * d ^ 2 := by field_simp; linear_combination (-d ^ 2) * sq
  have A0 : c + -1 * d * s ≠ 0 := fun h => hN (by rw [← h1, h]; ring)
  have B0 : c + d * s ≠ 0 := fun h => hN (by rw [← h1, h]; ring)
  have hQ : ∀ v, a + b * v ^ 2 = (b * c ^ 2 + a * d ^ 2) * (d ^ 2)⁻¹ * ((1 + -1 * (c + d * v) * (c + -1 * d * s)⁻¹) * (1 + -1 * (c + d * v) * (c + d * s)⁻¹)) := fun v =>
    quadratic_eq_mul_one_sub_div_factors A0 B0 e0 h1 (by field_simp; linear_combination (-d ^ 2) * sq)
  have K0 : (b * c ^ 2 + a * d ^ 2) * (d ^ 2)⁻¹ ≠ 0 := mul_ne_zero hN (inv_ne_zero (pow_ne_zero 2 e0))
  have hC := eventually_pow_div_mul_abs_pow_eq E (Q := fun v => a + b * v ^ 2) (p := p) K0 (by
    filter_upwards [hF] with v h
    exact ⟨hQ v, hasStrictDerivAt_one_sub_linear_div _ _ _ v, hasStrictDerivAt_one_sub_linear_div _ _ _ v, h.2⟩) d
  refine ⟨(PowerExtension.realWithHeads E).pow (a + b * t ^ 2) p * (d * (PowerExtension.realWithHeads E).pow |1 + -1 * (c + d * t) * (c + -1 * d * s)⁻¹| p * (PowerExtension.realWithHeads E).pow |1 + -1 * (c + d * t) * (c + d * s)⁻¹| p)⁻¹, fun _ => d, ?_⟩
  filter_upwards [hF, hC] with v h ⟨u1, v1, hC⟩
  have u2 := L.alg.ne_zero _ _ u1
  have v2 := L.alg.ne_zero _ _ v1
  have hy : HasStrictDerivAt (fun w => c + d * w) d v := (((hasStrictDerivAt_id v).const_mul d).const_add c).congr_deriv (by simp)
  have m0 := L.alg.ne_zero _ _ h.1
  have c2 : 2 * b ≠ 0 := mul_ne_zero two_ne_zero l0
  refine ⟨⟨hy, e0⟩, ⟨?_, hC⟩, ?_, ?_⟩
  · simp only [h, u1, v1, u2, v2, A0, B0, l0, hs1, c2, e0, mul_eq_zero, or_false, not_false_eq_true, and_self]
  · simp only [h, u1, v1, u2, v2, m0, A0, B0, l0, hs1, c2, e0, mul_eq_zero, or_false, not_false_eq_true, and_self]
  · rw [← hC]
    generalize (PowerExtension.realWithHeads E).pow |1 + -1 * (c + d * v) * (c + -1 * d * s)⁻¹| p = X at u2 ⊢
    generalize (PowerExtension.realWithHeads E).pow |1 + -1 * (c + d * v) * (c + d * s)⁻¹| p = Y at v2 ⊢
    field_simp

theorem rubi01_01_02_07Rule066LinearPowerTimesQuadraticBinomialPowerSubstitutionAwayFromBranchCuts_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_01_02_07Rule066LinearPowerTimesQuadraticBinomialPowerSubstitutionAwayFromBranchCuts.heads rubi01_01_02_07Rule066LinearPowerTimesQuadraticBinomialPowerSubstitutionAwayFromBranchCuts .complex := by
  refine holdsOffAllCutsWithHeads_substitution_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_01_02_07Rule066LinearPowerTimesQuadraticBinomialPowerSubstitutionAwayFromBranchCuts.heads]) (fun E => ?_) fun E => ?_
  · have L := InterpretationLaws.complexWithHeads E
    have Q := SquareRootLaws.complex E
    refine branchCutsAreThin_of_varying_bases fun env hc t _ hF e he => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    all_goals simp only [rubi01_01_02_07Rule066LinearPowerTimesQuadraticBinomialPowerSubstitutionAwayFromBranchCuts] at hc hF ⊢
    all_goals read_rule at hc hF ⊢
    all_goals generalize env "c" = c, env "d" = d, env "n" = n, env "a" = a, env "b" = b, env "p" = p at hc hF ⊢
    · have pn : (PowerExtension.complexWithHeads E).pow b (-1) = b⁻¹ := by
        simpa using L.pow.pow_int b (-1)
      obtain ⟨hN, e0, hs⟩ := hc
      have l0 : b ≠ 0 := by
        rintro rfl
        rcases hs.1 with ⟨n, h1, h2⟩ | h
        · rw [FractionalPower.toInt?_neg_one] at h1
          obtain rfl := Option.some.inj h1
          exact h2 (by norm_num) rfl
        · exact L.pow.ne_zero _ _ h rfl
      replace hs := hs.2
      rw [pn] at hs
      have sq := Q.sq _ hs
      generalize (FieldInterpretation.complex.withHeadInterpretation E).root (-1 * a * b⁻¹) 2 = s at sq hF ⊢
      replace sq : b * s ^ 2 = -a := by rw [sq]; field_simp
      have h1 : b * ((c + -1 * d * s) * (c + d * s)) = b * c ^ 2 + a * d ^ 2 := by field_simp; linear_combination (-d ^ 2) * sq
      have A0 : c + -1 * d * s ≠ 0 := fun h => hN (by rw [← h1, h]; ring)
      have B0 : c + d * s ≠ 0 := fun h => hN (by rw [← h1, h]; ring)
      exact ⟨.of_forall fun v => ⟨⟨l0, hs⟩, A0⟩, hasNonzeroDerivativeNear_one_sub_linear_div e0 A0⟩
    · have pn : (PowerExtension.complexWithHeads E).pow b (-1) = b⁻¹ := by
        simpa using L.pow.pow_int b (-1)
      obtain ⟨hN, e0, hs⟩ := hc
      have l0 : b ≠ 0 := by
        rintro rfl
        rcases hs.1 with ⟨n, h1, h2⟩ | h
        · rw [FractionalPower.toInt?_neg_one] at h1
          obtain rfl := Option.some.inj h1
          exact h2 (by norm_num) rfl
        · exact L.pow.ne_zero _ _ h rfl
      replace hs := hs.2
      rw [pn] at hs
      have sq := Q.sq _ hs
      generalize (FieldInterpretation.complex.withHeadInterpretation E).root (-1 * a * b⁻¹) 2 = s at sq hF ⊢
      replace sq : b * s ^ 2 = -a := by rw [sq]; field_simp
      have h1 : b * ((c + -1 * d * s) * (c + d * s)) = b * c ^ 2 + a * d ^ 2 := by field_simp; linear_combination (-d ^ 2) * sq
      have A0 : c + -1 * d * s ≠ 0 := fun h => hN (by rw [← h1, h]; ring)
      have B0 : c + d * s ≠ 0 := fun h => hN (by rw [← h1, h]; ring)
      exact ⟨.of_forall fun v => ⟨⟨l0, hs⟩, B0⟩, hasNonzeroDerivativeNear_one_sub_linear_div e0 B0⟩
  refine (InterpretationLaws.complexWithHeads E).substitution_holds_with_locally_constant_factor _ (by decide) (fun ρ h => termIsDefined_and_mem_slitPlane_of_undefinedOnBranchCutsOf_pair E _ _ _ ρ h) (fun ρ => ?_) fun env hc t hF => ?_
  · rw [evalWithPowers_undefinedOnBranchCutsOf, ((InterpretationLaws.complexWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
  have L := InterpretationLaws.complexWithHeads E
  have Q := SquareRootLaws.complex E
  simp only [rubi01_01_02_07Rule066LinearPowerTimesQuadraticBinomialPowerSubstitutionAwayFromBranchCuts] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "n" = n, env "a" = a, env "b" = b, env "p" = p at hc hF ⊢
  have pn : (PowerExtension.complexWithHeads E).pow b (-1) = b⁻¹ := by
    simpa using L.pow.pow_int b (-1)
  obtain ⟨hN, e0, hs⟩ := hc
  have l0 : b ≠ 0 := by
    rintro rfl
    rcases hs.1 with ⟨n, h1, h2⟩ | h
    · rw [FractionalPower.toInt?_neg_one] at h1
      obtain rfl := Option.some.inj h1
      exact h2 (by norm_num) rfl
    · exact L.pow.ne_zero _ _ h rfl
  replace hs := hs.2
  rw [pn] at hs
  have hs1 := hs
  have sq := Q.sq _ hs
  generalize (FieldInterpretation.complex.withHeadInterpretation E).root (-1 * a * b⁻¹) 2 = s at sq hF ⊢
  replace sq : b * s ^ 2 = -a := by rw [sq]; field_simp
  have h1 : b * ((c + -1 * d * s) * (c + d * s)) = b * c ^ 2 + a * d ^ 2 := by field_simp; linear_combination (-d ^ 2) * sq
  have A0 : c + -1 * d * s ≠ 0 := fun h => hN (by rw [← h1, h]; ring)
  have B0 : c + d * s ≠ 0 := fun h => hN (by rw [← h1, h]; ring)
  have hQ : ∀ v, a + b * v ^ 2 = (b * c ^ 2 + a * d ^ 2) * (d ^ 2)⁻¹ * ((1 + -1 * (c + d * v) * (c + -1 * d * s)⁻¹) * (1 + -1 * (c + d * v) * (c + d * s)⁻¹)) := fun v =>
    quadratic_eq_mul_one_sub_div_factors A0 B0 e0 h1 (by field_simp; linear_combination (-d ^ 2) * sq)
  have K0 : (b * c ^ 2 + a * d ^ 2) * (d ^ 2)⁻¹ ≠ 0 := mul_ne_zero hN (inv_ne_zero (pow_ne_zero 2 e0))
  have hd : ∀ᶠ v in 𝓝 t, (PowerExtension.complexWithHeads E).powDefined (1 + -1 * (c + d * v) * (c + -1 * d * s)⁻¹) p ∧ (PowerExtension.complexWithHeads E).powDefined (1 + -1 * (c + d * v) * (c + d * s)⁻¹) p := by
    filter_upwards [hF] with v h
    exact ⟨.inl h.2.1, .inl h.2.2⟩
  have hC := eventually_pow_div_mul_pow_eq L (Q := fun v => a + b * v ^ 2) (p := p) K0 (by
    filter_upwards [hF, hd] with v h ⟨u1, v1⟩
    exact ⟨hQ v, hasStrictDerivAt_one_sub_linear_div _ _ _ v, hasStrictDerivAt_one_sub_linear_div _ _ _ v, h.1.2, u1, v1⟩) d
  refine ⟨(PowerExtension.complexWithHeads E).pow (a + b * t ^ 2) p * (d * (PowerExtension.complexWithHeads E).pow (1 + -1 * (c + d * t) * (c + -1 * d * s)⁻¹) p * (PowerExtension.complexWithHeads E).pow (1 + -1 * (c + d * t) * (c + d * s)⁻¹) p)⁻¹, fun _ => d, ?_⟩
  filter_upwards [hF, hd, hC] with v h ⟨u1, v1⟩ hC
  have u2 := L.alg.ne_zero _ _ u1
  have v2 := L.alg.ne_zero _ _ v1
  have hy : HasStrictDerivAt (fun w => c + d * w) d v := (((hasStrictDerivAt_id v).const_mul d).const_add c).congr_deriv (by simp)
  have m0 := L.alg.ne_zero _ _ h.1.1
  have c2 : 2 * b ≠ 0 := mul_ne_zero two_ne_zero l0
  refine ⟨⟨hy, e0⟩, ⟨?_, hC⟩, ?_, ?_⟩
  · simp only [h.1, u1, v1, u2, v2, A0, B0, l0, hs1, c2, e0, mul_eq_zero, or_false, not_false_eq_true, and_self]
  · simp only [h.1, u1, v1, u2, v2, m0, A0, B0, l0, hs1, c2, e0, mul_eq_zero, or_false, not_false_eq_true, and_self]
  · rw [← hC]
    generalize (PowerExtension.complexWithHeads E).pow (1 + -1 * (c + d * v) * (c + -1 * d * s)⁻¹) p = X at u2 ⊢
    generalize (PowerExtension.complexWithHeads E).pow (1 + -1 * (c + d * v) * (c + d * s)⁻¹) p = Y at v2 ⊢
    field_simp

end OSR.Rubi
