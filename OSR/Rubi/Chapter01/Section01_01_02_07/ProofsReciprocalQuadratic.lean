module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_07.StatedFactoredQuadratic
public import OSR.Rubi.Chapter01.Section01_01_02_07.StatedRules038To067WithPowersOfLinear
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.LocalSubstitution
import OSR.Toolkit.ReciprocalOfLinear
import OSR.Toolkit.SquareRootCalc
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-!
# Rubi section 1.1.2.7: the substitution of a reciprocal in a quadratic power
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi01_01_02_07Rule057LinearPowerTimesQuadraticBinomialPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_07Rule057LinearPowerTimesQuadraticBinomialPowerSubstitution.heads rubi01_01_02_07Rule057LinearPowerTimesQuadraticBinomialPowerSubstitution .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_07Rule057LinearPowerTimesQuadraticBinomialPowerSubstitution.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).substitution_holds_with_locally_constant_factor (fun _ => True) (by decide) (fun ρ h => ⟨((InterpretationLaws.realWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩)
    (fun ρ => ((InterpretationLaws.realWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).1) fun env hc t hF => ?_
  have L := InterpretationLaws.realWithHeads E
  have Q := SquareRootLaws.real E
  simp only [rubi01_01_02_07Rule057LinearPowerTimesQuadraticBinomialPowerSubstitution] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "n" = n, env "a" = a, env "b" = b, env "p" = p at hc hF ⊢
  simp only [one_mul] at hF ⊢
  have pn : (PowerExtension.realWithHeads E).pow b (-1) = b⁻¹ := by
    simpa using L.pow.pow_int b (-1)
  obtain ⟨⟨M, rfl⟩, e0, hl, hp, h2p, hs⟩ := hc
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
  rw [← h1] at hp
  have hw : ∀ᶠ v in 𝓝 t, (c + d * v) ≠ 0 := hF.mono fun v h => L.pow.ne_zero _ _ h.1
  have hQ : ∀ v, (c + d * v) ≠ 0 → (a + b * v ^ 2) * (c + d * v)⁻¹ ^ 2 = b * (d ^ 2)⁻¹ * ((1 + -1 * (c + -1 * d * s) * (c + d * v)⁻¹) * (1 + -1 * (c + d * s) * (c + d * v)⁻¹)) := fun v h =>
    quadratic_mul_inv_sq_eq_reciprocal_factors e0 h (by field_simp; linear_combination (-d ^ 2) * sq)
  have K0 : b * (d ^ 2)⁻¹ ≠ 0 := mul_ne_zero l0 (inv_ne_zero (pow_ne_zero 2 e0))
  have hD : ∀ v, HasStrictDerivAt (fun v => a + b * v ^ 2) (b * (2 * v)) v := fun v =>
    (((hasStrictDerivAt_pow 2 v).const_mul b).const_add a).congr_deriv (by simp)
  have hd : ∀ᶠ v in 𝓝 t, (PowerExtension.realWithHeads E).powDefined (c + d * v)⁻¹ (2 * p) ∧ (PowerExtension.realWithHeads E).powDefined (1 + -1 * (c + -1 * d * s) * (c + d * v)⁻¹) p ∧ (PowerExtension.realWithHeads E).powDefined (1 + -1 * (c + d * s) * (c + d * v)⁻¹) p := by
    filter_upwards [hF, hw] with v h hw
    exact ⟨by obtain ⟨j, hj⟩ := h2p; rw [hj]; exact L.pow.int_defined _ j (inv_ne_zero hw), reciprocal_factors_defined E (inv_ne_zero hw) e0 (hQ v hw) hl hp h.2⟩
  have hC := reciprocal_power_ratio L (Q := fun v => a + b * v ^ 2) (p := p) K0 (by
    filter_upwards [hF, hw, hd] with v h hw ⟨y1, u1, v1⟩
    exact ⟨hQ v hw, hD v, hasStrictDerivAt_inv_linear _ _ _ hw, hasStrictDerivAt_one_sub_mul_inv_linear _ _ _ _ hw, hasStrictDerivAt_one_sub_mul_inv_linear _ _ _ _ hw, y1, h.2, u1, v1⟩) e0
  refine ⟨-1 * (PowerExtension.realWithHeads E).pow (a + b * t ^ 2) p * (PowerExtension.realWithHeads E).pow (c + d * t)⁻¹ (2 * p) * (d * (PowerExtension.realWithHeads E).pow (1 + -1 * (c + -1 * d * s) * (c + d * t)⁻¹) p * (PowerExtension.realWithHeads E).pow (1 + -1 * (c + d * s) * (c + d * t)⁻¹) p)⁻¹, fun v => -d * (c + d * v)⁻¹ ^ 2, ?_⟩
  filter_upwards [hF, hC, hw, hd] with v h hC hw ⟨y1, u1, v1⟩
  obtain ⟨r1, r3⟩ := reciprocal_powers_inv L (r := M + 2 * p + 2) (m := M) hw y1 (by ring)
  have r2 := L.alg.ne_zero _ _ r1
  have u2 := L.alg.ne_zero _ _ u1
  have v2 := L.alg.ne_zero _ _ v1
  have y2 := L.alg.ne_zero _ _ y1
  have hC' : -1 * (PowerExtension.realWithHeads E).pow (a + b * v ^ 2) p * (PowerExtension.realWithHeads E).pow (c + d * v)⁻¹ (2 * p) * (d * (PowerExtension.realWithHeads E).pow (1 + -1 * (c + -1 * d * s) * (c + d * v)⁻¹) p * (PowerExtension.realWithHeads E).pow (1 + -1 * (c + d * s) * (c + d * v)⁻¹) p)⁻¹ = -1 * (PowerExtension.realWithHeads E).pow (a + b * t ^ 2) p * (PowerExtension.realWithHeads E).pow (c + d * t)⁻¹ (2 * p) * (d * (PowerExtension.realWithHeads E).pow (1 + -1 * (c + -1 * d * s) * (c + d * t)⁻¹) p * (PowerExtension.realWithHeads E).pow (1 + -1 * (c + d * s) * (c + d * t)⁻¹) p)⁻¹ := by linear_combination -hC
  have c2 : 2 * b ≠ 0 := mul_ne_zero two_ne_zero l0
  refine ⟨⟨hw, hasStrictDerivAt_inv_linear _ _ _ hw, mul_ne_zero (neg_ne_zero.2 e0) (pow_ne_zero 2 (inv_ne_zero hw))⟩, ⟨?_, hC'⟩, ?_, ?_⟩
  · simp only [h, hw, u1, v1, y1, u2, v2, y2, r1, r2, l0, hs1, c2, e0, mul_eq_zero, or_false, not_false_eq_true, and_self, or_true]
  · simp only [h, hw, u1, v1, y1, u2, v2, y2, r1, r2, l0, hs1, c2, e0, mul_eq_zero, or_false, not_false_eq_true, and_self, or_true]
  · rw [← hC', ← r3]
    generalize (PowerExtension.realWithHeads E).pow (1 + -1 * (c + -1 * d * s) * (c + d * v)⁻¹) p = X at u2 ⊢
    generalize (PowerExtension.realWithHeads E).pow (1 + -1 * (c + d * s) * (c + d * v)⁻¹) p = Y at v2 ⊢
    generalize (PowerExtension.realWithHeads E).pow (c + d * v)⁻¹ (2 * p) = Z at y2 r2 ⊢
    generalize (c + d * v)⁻¹ = y at r2 ⊢
    field_simp

theorem rubi01_01_02_07Rule057LinearPowerTimesQuadraticBinomialPowerSubstitutionAbsoluteValueForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_07Rule057LinearPowerTimesQuadraticBinomialPowerSubstitutionAbsoluteValueForm.heads rubi01_01_02_07Rule057LinearPowerTimesQuadraticBinomialPowerSubstitutionAbsoluteValueForm .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_07Rule057LinearPowerTimesQuadraticBinomialPowerSubstitutionAbsoluteValueForm.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).substitution_holds_with_locally_constant_factor (fun _ => True) (by decide) (fun ρ h => ⟨((InterpretationLaws.realWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩)
    (fun ρ => ((InterpretationLaws.realWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).1) fun env hc t hF => ?_
  have L := InterpretationLaws.realWithHeads E
  have Q := SquareRootLaws.real E
  simp only [rubi01_01_02_07Rule057LinearPowerTimesQuadraticBinomialPowerSubstitutionAbsoluteValueForm] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "n" = n, env "a" = a, env "b" = b, env "p" = p at hc hF ⊢
  simp only [withHeadInterpretation_abs, withHeadInterpretation_abs_defined] at hF ⊢
  simp only [one_mul] at hF ⊢
  have pn : (PowerExtension.realWithHeads E).pow b (-1) = b⁻¹ := by
    simpa using L.pow.pow_int b (-1)
  obtain ⟨⟨M, rfl⟩, e0, hs⟩ := hc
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
  have hw : ∀ᶠ v in 𝓝 t, (c + d * v) ≠ 0 := hF.mono fun v h => L.pow.ne_zero _ _ h.1
  have hQ : ∀ v, (c + d * v) ≠ 0 → (a + b * v ^ 2) * (c + d * v)⁻¹ ^ 2 = b * (d ^ 2)⁻¹ * ((1 + -1 * (c + -1 * d * s) * (c + d * v)⁻¹) * (1 + -1 * (c + d * s) * (c + d * v)⁻¹)) := fun v h =>
    quadratic_mul_inv_sq_eq_reciprocal_factors e0 h (by field_simp; linear_combination (-d ^ 2) * sq)
  have K0 : b * (d ^ 2)⁻¹ ≠ 0 := mul_ne_zero l0 (inv_ne_zero (pow_ne_zero 2 e0))
  have hD : ∀ v, HasStrictDerivAt (fun v => a + b * v ^ 2) (b * (2 * v)) v := fun v =>
    (((hasStrictDerivAt_pow 2 v).const_mul b).const_add a).congr_deriv (by simp)
  have hC := reciprocal_power_ratio_abs E (Q := fun v => a + b * v ^ 2) (p := p) K0 (by
    filter_upwards [hF, hw] with v h hw
    exact ⟨hQ v hw, hD v, hasStrictDerivAt_inv_linear _ _ _ hw, hasStrictDerivAt_one_sub_mul_inv_linear _ _ _ _ hw, hasStrictDerivAt_one_sub_mul_inv_linear _ _ _ _ hw, inv_ne_zero hw, h.2⟩) e0
  refine ⟨-1 * (PowerExtension.realWithHeads E).pow (a + b * t ^ 2) p * (PowerExtension.realWithHeads E).pow |(c + d * t)⁻¹| (2 * p) * (d * (PowerExtension.realWithHeads E).pow |1 + -1 * (c + -1 * d * s) * (c + d * t)⁻¹| p * (PowerExtension.realWithHeads E).pow |1 + -1 * (c + d * s) * (c + d * t)⁻¹| p)⁻¹, fun v => -d * (c + d * v)⁻¹ ^ 2, ?_⟩
  filter_upwards [hF, hC, hw] with v h ⟨u1, v1, hC⟩ hw
  have y1 : (PowerExtension.realWithHeads E).powDefined |(c + d * v)⁻¹| (2 * p) := .inl (abs_pos.2 (inv_ne_zero hw))
  obtain ⟨r1, r2, r3⟩ := (reciprocal_powers_abs E (p := p) (m := M) hw).1
  have u2 := L.alg.ne_zero _ _ u1
  have v2 := L.alg.ne_zero _ _ v1
  have y2 := L.alg.ne_zero _ _ y1
  have hC' : -1 * (PowerExtension.realWithHeads E).pow (a + b * v ^ 2) p * (PowerExtension.realWithHeads E).pow |(c + d * v)⁻¹| (2 * p) * (d * (PowerExtension.realWithHeads E).pow |1 + -1 * (c + -1 * d * s) * (c + d * v)⁻¹| p * (PowerExtension.realWithHeads E).pow |1 + -1 * (c + d * s) * (c + d * v)⁻¹| p)⁻¹ = -1 * (PowerExtension.realWithHeads E).pow (a + b * t ^ 2) p * (PowerExtension.realWithHeads E).pow |(c + d * t)⁻¹| (2 * p) * (d * (PowerExtension.realWithHeads E).pow |1 + -1 * (c + -1 * d * s) * (c + d * t)⁻¹| p * (PowerExtension.realWithHeads E).pow |1 + -1 * (c + d * s) * (c + d * t)⁻¹| p)⁻¹ := by linear_combination -hC
  have c2 : 2 * b ≠ 0 := mul_ne_zero two_ne_zero l0
  refine ⟨⟨hw, hasStrictDerivAt_inv_linear _ _ _ hw, mul_ne_zero (neg_ne_zero.2 e0) (pow_ne_zero 2 (inv_ne_zero hw))⟩, ⟨?_, hC'⟩, ?_, ?_⟩
  · simp only [h, hw, u1, v1, y1, u2, v2, y2, r1, r2, l0, hs1, c2, e0, mul_eq_zero, or_false, not_false_eq_true, and_self, or_true]
  · simp only [h, hw, u1, v1, y1, u2, v2, y2, r1, r2, l0, hs1, c2, e0, mul_eq_zero, or_false, not_false_eq_true, and_self, or_true]
  · rw [← hC', ← r3]
    generalize (PowerExtension.realWithHeads E).pow |1 + -1 * (c + -1 * d * s) * (c + d * v)⁻¹| p = X at u2 ⊢
    generalize (PowerExtension.realWithHeads E).pow |1 + -1 * (c + d * s) * (c + d * v)⁻¹| p = Y at v2 ⊢
    generalize (PowerExtension.realWithHeads E).pow |(c + d * v)⁻¹| (2 * p) = Z at y2 r2 ⊢
    generalize (c + d * v)⁻¹ = y at r2 ⊢
    field_simp

theorem rubi01_01_02_07Rule057LinearPowerTimesQuadraticBinomialPowerSubstitutionAwayFromBranchCuts_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_01_02_07Rule057LinearPowerTimesQuadraticBinomialPowerSubstitutionAwayFromBranchCuts.heads rubi01_01_02_07Rule057LinearPowerTimesQuadraticBinomialPowerSubstitutionAwayFromBranchCuts .complex := by
  refine holdsOffAllCutsWithHeads_substitution_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_01_02_07Rule057LinearPowerTimesQuadraticBinomialPowerSubstitutionAwayFromBranchCuts.heads]) (fun E => ?_) fun E => ?_
  · have L := InterpretationLaws.complexWithHeads E
    have Q := SquareRootLaws.complex E
    refine branchCutsAreThin_of_varying_or_slitPlane_bases fun env hc t hF e he => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    all_goals simp only [rubi01_01_02_07Rule057LinearPowerTimesQuadraticBinomialPowerSubstitutionAwayFromBranchCuts] at hc hF ⊢
    all_goals read_rule at hc hF ⊢
    all_goals generalize env "c" = c, env "d" = d, env "n" = n, env "a" = a, env "b" = b, env "p" = p at hc hF ⊢
    all_goals try simp only [one_mul]
    · have pn : (PowerExtension.complexWithHeads E).pow b (-1) = b⁻¹ := by
        simpa using L.pow.pow_int b (-1)
      obtain ⟨⟨M, rfl⟩, e0, hs⟩ := hc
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
      have hw : ∀ᶠ v in 𝓝 t, (c + d * v) ≠ 0 := hF.mono fun v h => L.pow.ne_zero _ _ h.1
      exact ⟨hw.mono fun v h => ⟨⟨l0, hs1⟩, h⟩, hasNonzeroDerivativeNear_or_mem_slitPlane_reciprocal_factor e0 hw⟩
    · have pn : (PowerExtension.complexWithHeads E).pow b (-1) = b⁻¹ := by
        simpa using L.pow.pow_int b (-1)
      obtain ⟨⟨M, rfl⟩, e0, hs⟩ := hc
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
      have hw : ∀ᶠ v in 𝓝 t, (c + d * v) ≠ 0 := hF.mono fun v h => L.pow.ne_zero _ _ h.1
      exact ⟨hw.mono fun v h => ⟨⟨l0, hs1⟩, h⟩, hasNonzeroDerivativeNear_or_mem_slitPlane_reciprocal_factor e0 hw⟩
    · have hw : ∀ᶠ v in 𝓝 t, (c + d * v) ≠ 0 := hF.mono fun v h => L.pow.ne_zero _ _ h.1
      exact ⟨hw, .inl (hasNonzeroDerivativeNear_reciprocal_linear hc.2.1 hw)⟩
  refine (InterpretationLaws.complexWithHeads E).substitution_holds_with_locally_constant_factor _ (by decide) (fun ρ h => termIsDefined_and_mem_slitPlane_of_undefinedOnBranchCutsOf_triple E _ _ _ _ ρ h) (fun ρ => ?_) fun env hc t hF => ?_
  · rw [evalWithPowers_undefinedOnBranchCutsOf, ((InterpretationLaws.complexWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
  have L := InterpretationLaws.complexWithHeads E
  have Q := SquareRootLaws.complex E
  simp only [rubi01_01_02_07Rule057LinearPowerTimesQuadraticBinomialPowerSubstitutionAwayFromBranchCuts] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "n" = n, env "a" = a, env "b" = b, env "p" = p at hc hF ⊢
  simp only [one_mul] at hF ⊢
  have pn : (PowerExtension.complexWithHeads E).pow b (-1) = b⁻¹ := by
    simpa using L.pow.pow_int b (-1)
  obtain ⟨⟨M, rfl⟩, e0, hs⟩ := hc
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
  have hw : ∀ᶠ v in 𝓝 t, (c + d * v) ≠ 0 := hF.mono fun v h => L.pow.ne_zero _ _ h.1.1
  have hQ : ∀ v, (c + d * v) ≠ 0 → (a + b * v ^ 2) * (c + d * v)⁻¹ ^ 2 = b * (d ^ 2)⁻¹ * ((1 + -1 * (c + -1 * d * s) * (c + d * v)⁻¹) * (1 + -1 * (c + d * s) * (c + d * v)⁻¹)) := fun v h =>
    quadratic_mul_inv_sq_eq_reciprocal_factors e0 h (by field_simp; linear_combination (-d ^ 2) * sq)
  have K0 : b * (d ^ 2)⁻¹ ≠ 0 := mul_ne_zero l0 (inv_ne_zero (pow_ne_zero 2 e0))
  have hD : ∀ v, HasStrictDerivAt (fun v => a + b * v ^ 2) (b * (2 * v)) v := fun v =>
    (((hasStrictDerivAt_pow 2 v).const_mul b).const_add a).congr_deriv (by simp)
  have hd : ∀ᶠ v in 𝓝 t, (PowerExtension.complexWithHeads E).powDefined (c + d * v)⁻¹ (2 * p) ∧ (PowerExtension.complexWithHeads E).powDefined (1 + -1 * (c + -1 * d * s) * (c + d * v)⁻¹) p ∧ (PowerExtension.complexWithHeads E).powDefined (1 + -1 * (c + d * s) * (c + d * v)⁻¹) p := by
    filter_upwards [hF, hw] with v h hw
    exact ⟨.inl h.2.2.2, ⟨.inl h.2.1, .inl h.2.2.1⟩⟩
  have hC := reciprocal_power_ratio L (Q := fun v => a + b * v ^ 2) (p := p) K0 (by
    filter_upwards [hF, hw, hd] with v h hw ⟨y1, u1, v1⟩
    exact ⟨hQ v hw, hD v, hasStrictDerivAt_inv_linear _ _ _ hw, hasStrictDerivAt_one_sub_mul_inv_linear _ _ _ _ hw, hasStrictDerivAt_one_sub_mul_inv_linear _ _ _ _ hw, y1, h.1.2, u1, v1⟩) e0
  refine ⟨-1 * (PowerExtension.complexWithHeads E).pow (a + b * t ^ 2) p * (PowerExtension.complexWithHeads E).pow (c + d * t)⁻¹ (2 * p) * (d * (PowerExtension.complexWithHeads E).pow (1 + -1 * (c + -1 * d * s) * (c + d * t)⁻¹) p * (PowerExtension.complexWithHeads E).pow (1 + -1 * (c + d * s) * (c + d * t)⁻¹) p)⁻¹, fun v => -d * (c + d * v)⁻¹ ^ 2, ?_⟩
  filter_upwards [hF, hC, hw, hd] with v h hC hw ⟨y1, u1, v1⟩
  obtain ⟨r1, r3⟩ := reciprocal_powers_inv L (r := M + 2 * p + 2) (m := M) hw y1 (by ring)
  have r2 := L.alg.ne_zero _ _ r1
  have u2 := L.alg.ne_zero _ _ u1
  have v2 := L.alg.ne_zero _ _ v1
  have y2 := L.alg.ne_zero _ _ y1
  have hC' : -1 * (PowerExtension.complexWithHeads E).pow (a + b * v ^ 2) p * (PowerExtension.complexWithHeads E).pow (c + d * v)⁻¹ (2 * p) * (d * (PowerExtension.complexWithHeads E).pow (1 + -1 * (c + -1 * d * s) * (c + d * v)⁻¹) p * (PowerExtension.complexWithHeads E).pow (1 + -1 * (c + d * s) * (c + d * v)⁻¹) p)⁻¹ = -1 * (PowerExtension.complexWithHeads E).pow (a + b * t ^ 2) p * (PowerExtension.complexWithHeads E).pow (c + d * t)⁻¹ (2 * p) * (d * (PowerExtension.complexWithHeads E).pow (1 + -1 * (c + -1 * d * s) * (c + d * t)⁻¹) p * (PowerExtension.complexWithHeads E).pow (1 + -1 * (c + d * s) * (c + d * t)⁻¹) p)⁻¹ := by linear_combination -hC
  have c2 : 2 * b ≠ 0 := mul_ne_zero two_ne_zero l0
  refine ⟨⟨hw, hasStrictDerivAt_inv_linear _ _ _ hw, mul_ne_zero (neg_ne_zero.2 e0) (pow_ne_zero 2 (inv_ne_zero hw))⟩, ⟨?_, hC'⟩, ?_, ?_⟩
  · simp only [h.1, hw, u1, v1, y1, u2, v2, y2, r1, r2, l0, hs1, c2, e0, mul_eq_zero, or_false, not_false_eq_true, and_self, or_true]
  · simp only [h.1, hw, u1, v1, y1, u2, v2, y2, r1, r2, l0, hs1, c2, e0, mul_eq_zero, or_false, not_false_eq_true, and_self, or_true]
  · rw [← hC', ← r3]
    generalize (PowerExtension.complexWithHeads E).pow (1 + -1 * (c + -1 * d * s) * (c + d * v)⁻¹) p = X at u2 ⊢
    generalize (PowerExtension.complexWithHeads E).pow (1 + -1 * (c + d * s) * (c + d * v)⁻¹) p = Y at v2 ⊢
    generalize (PowerExtension.complexWithHeads E).pow (c + d * v)⁻¹ (2 * p) = Z at y2 r2 ⊢
    generalize (c + d * v)⁻¹ = y at r2 ⊢
    field_simp

end OSR.Rubi
