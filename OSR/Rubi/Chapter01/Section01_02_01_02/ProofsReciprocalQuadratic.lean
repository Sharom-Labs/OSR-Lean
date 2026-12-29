module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedFactoredQuadratic
public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedRules078To088AndUnreleasedRules129To137AndVersion4_16Rules001To002WithRootsOfQuadratic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.LocalSubstitution
import OSR.Toolkit.ReciprocalOfLinear
import OSR.Toolkit.SquareRootCalc
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-!
# Rubi section 1.2.1.2: the substitution of a reciprocal in a quadratic power
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi01_02_01_02Rule086LinearPowerTimesQuadraticPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Rule086LinearPowerTimesQuadraticPowerSubstitution.heads rubi01_02_01_02Rule086LinearPowerTimesQuadraticPowerSubstitution .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_02Rule086LinearPowerTimesQuadraticPowerSubstitution.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).substitution_holds_with_locally_constant_factor (fun _ => True) (by decide) (fun ρ h => ⟨((InterpretationLaws.realWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩)
    (fun ρ => ((InterpretationLaws.realWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).1) fun env hc t hF => ?_
  have L := InterpretationLaws.realWithHeads E
  have Q := SquareRootLaws.real E
  simp only [rubi01_02_01_02Rule086LinearPowerTimesQuadraticPowerSubstitution] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "p" = p at hc hF ⊢
  simp only [one_mul] at hF ⊢
  have pn : (PowerExtension.realWithHeads E).pow b 2 = b ^ 2 := by
    simpa using L.pow.pow_int b (2)
  obtain ⟨⟨M, rfl⟩, e0, l0, hl, hp, h2p, hs⟩ := hc
  replace hs := hs.2
  rw [pn] at hs
  have hs1 := hs
  have sq := Q.sq _ hs
  generalize (FieldInterpretation.real.withHeadInterpretation E).root (b ^ 2 + -1 * 4 * a * c) 2 = s at sq hF ⊢
  have hA : ∀ v, (d + e * v) ≠ 0 → e * (b + -1 * s + 2 * c * v) * (2 * c * (d + e * v))⁻¹ = 1 + -1 * (d + -1 * e * (b + -1 * s) * (2 * c)⁻¹) * (d + e * v)⁻¹ := fun v h => by field_simp; ring
  have hB : ∀ v, (d + e * v) ≠ 0 → e * (b + s + 2 * c * v) * (2 * c * (d + e * v))⁻¹ = 1 + -1 * (d + -1 * e * (b + s) * (2 * c)⁻¹) * (d + e * v)⁻¹ := fun v h => by field_simp; ring
  have h1 : c * ((d + -1 * e * (b + -1 * s) * (2 * c)⁻¹) * (d + -1 * e * (b + s) * (2 * c)⁻¹)) = c * d ^ 2 + -1 * b * d * e + a * e ^ 2 := by field_simp; linear_combination (-e ^ 2) * sq
  rw [← h1] at hp
  have hw : ∀ᶠ v in 𝓝 t, (d + e * v) ≠ 0 := hF.mono fun v h => L.pow.ne_zero _ _ h.1
  have hQ : ∀ v, (d + e * v) ≠ 0 → (a + b * v + c * v ^ 2) * (d + e * v)⁻¹ ^ 2 = c * (e ^ 2)⁻¹ * ((1 + -1 * (d + -1 * e * (b + -1 * s) * (2 * c)⁻¹) * (d + e * v)⁻¹) * (1 + -1 * (d + -1 * e * (b + s) * (2 * c)⁻¹) * (d + e * v)⁻¹)) := fun v h =>
    quadratic_mul_inv_sq_eq_reciprocal_factors e0 h (by field_simp; linear_combination (-e ^ 2) * sq)
  have K0 : c * (e ^ 2)⁻¹ ≠ 0 := mul_ne_zero l0 (inv_ne_zero (pow_ne_zero 2 e0))
  have hD : ∀ v, HasStrictDerivAt (fun v => a + b * v + c * v ^ 2) (b + c * (2 * v)) v := fun v =>
    ((((hasStrictDerivAt_id v).const_mul b).const_add a).fun_add ((hasStrictDerivAt_pow 2 v).const_mul c)).congr_deriv (by simp)
  have hd : ∀ᶠ v in 𝓝 t, (PowerExtension.realWithHeads E).powDefined (d + e * v)⁻¹ (2 * p) ∧ (PowerExtension.realWithHeads E).powDefined (1 + -1 * (d + -1 * e * (b + -1 * s) * (2 * c)⁻¹) * (d + e * v)⁻¹) p ∧ (PowerExtension.realWithHeads E).powDefined (1 + -1 * (d + -1 * e * (b + s) * (2 * c)⁻¹) * (d + e * v)⁻¹) p := by
    filter_upwards [hF, hw] with v h hw
    exact ⟨by obtain ⟨j, hj⟩ := h2p; rw [hj]; exact L.pow.int_defined _ j (inv_ne_zero hw), reciprocal_factors_defined E (inv_ne_zero hw) e0 (hQ v hw) hl hp h.2⟩
  have hC := reciprocal_power_ratio L (Q := fun v => a + b * v + c * v ^ 2) (p := p) K0 (by
    filter_upwards [hF, hw, hd] with v h hw ⟨y1, u1, v1⟩
    exact ⟨hQ v hw, hD v, hasStrictDerivAt_inv_linear _ _ _ hw, hasStrictDerivAt_one_sub_mul_inv_linear _ _ _ _ hw, hasStrictDerivAt_one_sub_mul_inv_linear _ _ _ _ hw, y1, h.2, u1, v1⟩) e0
  refine ⟨-1 * (PowerExtension.realWithHeads E).pow (d + e * t)⁻¹ (2 * p) * (PowerExtension.realWithHeads E).pow (a + b * t + c * t ^ 2) p * (e * (PowerExtension.realWithHeads E).pow (1 + -1 * (d + -1 * e * (b + -1 * s) * (2 * c)⁻¹) * (d + e * t)⁻¹) p * (PowerExtension.realWithHeads E).pow (1 + -1 * (d + -1 * e * (b + s) * (2 * c)⁻¹) * (d + e * t)⁻¹) p)⁻¹, fun v => -e * (d + e * v)⁻¹ ^ 2, ?_⟩
  filter_upwards [hF, hC, hw, hd] with v h hC hw ⟨y1, u1, v1⟩
  obtain ⟨r1, r3⟩ := reciprocal_powers L (r := -1 * M + -1 * 2 * (p + 1)) (m := M) hw y1 (by ring)
  have u2 := L.alg.ne_zero _ _ u1
  have v2 := L.alg.ne_zero _ _ v1
  have y2 := L.alg.ne_zero _ _ y1
  have hC' : -1 * (PowerExtension.realWithHeads E).pow (d + e * v)⁻¹ (2 * p) * (PowerExtension.realWithHeads E).pow (a + b * v + c * v ^ 2) p * (e * (PowerExtension.realWithHeads E).pow (1 + -1 * (d + -1 * e * (b + -1 * s) * (2 * c)⁻¹) * (d + e * v)⁻¹) p * (PowerExtension.realWithHeads E).pow (1 + -1 * (d + -1 * e * (b + s) * (2 * c)⁻¹) * (d + e * v)⁻¹) p)⁻¹ = -1 * (PowerExtension.realWithHeads E).pow (d + e * t)⁻¹ (2 * p) * (PowerExtension.realWithHeads E).pow (a + b * t + c * t ^ 2) p * (e * (PowerExtension.realWithHeads E).pow (1 + -1 * (d + -1 * e * (b + -1 * s) * (2 * c)⁻¹) * (d + e * t)⁻¹) p * (PowerExtension.realWithHeads E).pow (1 + -1 * (d + -1 * e * (b + s) * (2 * c)⁻¹) * (d + e * t)⁻¹) p)⁻¹ := by linear_combination -hC
  have c2 : 2 * c ≠ 0 := mul_ne_zero two_ne_zero l0
  simp only [hA v hw, hB v hw]
  refine ⟨⟨hw, hasStrictDerivAt_inv_linear _ _ _ hw, mul_ne_zero (neg_ne_zero.2 e0) (pow_ne_zero 2 (inv_ne_zero hw))⟩, ⟨?_, hC'⟩, ?_, ?_⟩
  · simp only [h, hw, u1, v1, y1, u2, v2, y2, r1, l0, hs1, c2, e0, mul_eq_zero, or_false, not_false_eq_true, and_self, or_true]
  · simp only [h, hw, u1, v1, y1, u2, v2, y2, r1, l0, hs1, c2, e0, mul_eq_zero, or_false, not_false_eq_true, and_self, or_true]
  · rw [← hC', ← r3]
    generalize (PowerExtension.realWithHeads E).pow (1 + -1 * (d + -1 * e * (b + -1 * s) * (2 * c)⁻¹) * (d + e * v)⁻¹) p = X at u2 ⊢
    generalize (PowerExtension.realWithHeads E).pow (1 + -1 * (d + -1 * e * (b + s) * (2 * c)⁻¹) * (d + e * v)⁻¹) p = Y at v2 ⊢
    generalize (PowerExtension.realWithHeads E).pow (d + e * v)⁻¹ (2 * p) = Z at y2 ⊢
    generalize (d + e * v)⁻¹ = y
    field_simp

theorem rubi01_02_01_02Rule086LinearPowerTimesQuadraticPowerSubstitutionAbsoluteValueForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Rule086LinearPowerTimesQuadraticPowerSubstitutionAbsoluteValueForm.heads rubi01_02_01_02Rule086LinearPowerTimesQuadraticPowerSubstitutionAbsoluteValueForm .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_02Rule086LinearPowerTimesQuadraticPowerSubstitutionAbsoluteValueForm.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).substitution_holds_with_locally_constant_factor (fun _ => True) (by decide) (fun ρ h => ⟨((InterpretationLaws.realWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩)
    (fun ρ => ((InterpretationLaws.realWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).1) fun env hc t hF => ?_
  have L := InterpretationLaws.realWithHeads E
  have Q := SquareRootLaws.real E
  simp only [rubi01_02_01_02Rule086LinearPowerTimesQuadraticPowerSubstitutionAbsoluteValueForm] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "p" = p at hc hF ⊢
  simp only [withHeadInterpretation_abs, withHeadInterpretation_abs_defined] at hF ⊢
  simp only [one_mul] at hF ⊢
  have pn : (PowerExtension.realWithHeads E).pow b 2 = b ^ 2 := by
    simpa using L.pow.pow_int b (2)
  obtain ⟨⟨M, rfl⟩, e0, l0, hs⟩ := hc
  replace hs := hs.2
  rw [pn] at hs
  have hs1 := hs
  have sq := Q.sq _ hs
  generalize (FieldInterpretation.real.withHeadInterpretation E).root (b ^ 2 + -1 * 4 * a * c) 2 = s at sq hF ⊢
  have hA : ∀ v, (d + e * v) ≠ 0 → e * (b + -1 * s + 2 * c * v) * (2 * c * (d + e * v))⁻¹ = 1 + -1 * (d + -1 * e * (b + -1 * s) * (2 * c)⁻¹) * (d + e * v)⁻¹ := fun v h => by field_simp; ring
  have hB : ∀ v, (d + e * v) ≠ 0 → e * (b + s + 2 * c * v) * (2 * c * (d + e * v))⁻¹ = 1 + -1 * (d + -1 * e * (b + s) * (2 * c)⁻¹) * (d + e * v)⁻¹ := fun v h => by field_simp; ring
  have hw : ∀ᶠ v in 𝓝 t, (d + e * v) ≠ 0 := hF.mono fun v h => L.pow.ne_zero _ _ h.1
  have hQ : ∀ v, (d + e * v) ≠ 0 → (a + b * v + c * v ^ 2) * (d + e * v)⁻¹ ^ 2 = c * (e ^ 2)⁻¹ * ((1 + -1 * (d + -1 * e * (b + -1 * s) * (2 * c)⁻¹) * (d + e * v)⁻¹) * (1 + -1 * (d + -1 * e * (b + s) * (2 * c)⁻¹) * (d + e * v)⁻¹)) := fun v h =>
    quadratic_mul_inv_sq_eq_reciprocal_factors e0 h (by field_simp; linear_combination (-e ^ 2) * sq)
  have K0 : c * (e ^ 2)⁻¹ ≠ 0 := mul_ne_zero l0 (inv_ne_zero (pow_ne_zero 2 e0))
  have hD : ∀ v, HasStrictDerivAt (fun v => a + b * v + c * v ^ 2) (b + c * (2 * v)) v := fun v =>
    ((((hasStrictDerivAt_id v).const_mul b).const_add a).fun_add ((hasStrictDerivAt_pow 2 v).const_mul c)).congr_deriv (by simp)
  have hC := reciprocal_power_ratio_abs E (Q := fun v => a + b * v + c * v ^ 2) (p := p) K0 (by
    filter_upwards [hF, hw] with v h hw
    exact ⟨hQ v hw, hD v, hasStrictDerivAt_inv_linear _ _ _ hw, hasStrictDerivAt_one_sub_mul_inv_linear _ _ _ _ hw, hasStrictDerivAt_one_sub_mul_inv_linear _ _ _ _ hw, inv_ne_zero hw, h.2⟩) e0
  refine ⟨-1 * (PowerExtension.realWithHeads E).pow |(d + e * t)⁻¹| (2 * p) * (PowerExtension.realWithHeads E).pow (a + b * t + c * t ^ 2) p * (e * (PowerExtension.realWithHeads E).pow |1 + -1 * (d + -1 * e * (b + -1 * s) * (2 * c)⁻¹) * (d + e * t)⁻¹| p * (PowerExtension.realWithHeads E).pow |1 + -1 * (d + -1 * e * (b + s) * (2 * c)⁻¹) * (d + e * t)⁻¹| p)⁻¹, fun v => -e * (d + e * v)⁻¹ ^ 2, ?_⟩
  filter_upwards [hF, hC, hw] with v h ⟨u1, v1, hC⟩ hw
  have y1 : (PowerExtension.realWithHeads E).powDefined |(d + e * v)⁻¹| (2 * p) := .inl (abs_pos.2 (inv_ne_zero hw))
  obtain ⟨r1, r3⟩ := (reciprocal_powers_abs E (p := p) (m := M) hw).2
  have r4 : (PowerExtension.realWithHeads E).powDefined |(d + e * v)⁻¹| (-1 * (2 * p)) := .inl (abs_pos.2 (inv_ne_zero hw))
  have u2 := L.alg.ne_zero _ _ u1
  have v2 := L.alg.ne_zero _ _ v1
  have y2 := L.alg.ne_zero _ _ y1
  have hC' : -1 * (PowerExtension.realWithHeads E).pow |(d + e * v)⁻¹| (2 * p) * (PowerExtension.realWithHeads E).pow (a + b * v + c * v ^ 2) p * (e * (PowerExtension.realWithHeads E).pow |1 + -1 * (d + -1 * e * (b + -1 * s) * (2 * c)⁻¹) * (d + e * v)⁻¹| p * (PowerExtension.realWithHeads E).pow |1 + -1 * (d + -1 * e * (b + s) * (2 * c)⁻¹) * (d + e * v)⁻¹| p)⁻¹ = -1 * (PowerExtension.realWithHeads E).pow |(d + e * t)⁻¹| (2 * p) * (PowerExtension.realWithHeads E).pow (a + b * t + c * t ^ 2) p * (e * (PowerExtension.realWithHeads E).pow |1 + -1 * (d + -1 * e * (b + -1 * s) * (2 * c)⁻¹) * (d + e * t)⁻¹| p * (PowerExtension.realWithHeads E).pow |1 + -1 * (d + -1 * e * (b + s) * (2 * c)⁻¹) * (d + e * t)⁻¹| p)⁻¹ := by linear_combination -hC
  have c2 : 2 * c ≠ 0 := mul_ne_zero two_ne_zero l0
  simp only [hA v hw, hB v hw]
  refine ⟨⟨hw, hasStrictDerivAt_inv_linear _ _ _ hw, mul_ne_zero (neg_ne_zero.2 e0) (pow_ne_zero 2 (inv_ne_zero hw))⟩, ⟨?_, hC'⟩, ?_, ?_⟩
  · simp only [h, hw, u1, v1, y1, u2, v2, y2, r1, r4, l0, hs1, c2, e0, mul_eq_zero, or_false, not_false_eq_true, and_self, or_true]
  · simp only [h, hw, u1, v1, y1, u2, v2, y2, r1, r4, l0, hs1, c2, e0, mul_eq_zero, or_false, not_false_eq_true, and_self, or_true]
  · rw [← hC', ← r3]
    generalize (PowerExtension.realWithHeads E).pow |1 + -1 * (d + -1 * e * (b + -1 * s) * (2 * c)⁻¹) * (d + e * v)⁻¹| p = X at u2 ⊢
    generalize (PowerExtension.realWithHeads E).pow |1 + -1 * (d + -1 * e * (b + s) * (2 * c)⁻¹) * (d + e * v)⁻¹| p = Y at v2 ⊢
    generalize (PowerExtension.realWithHeads E).pow |(d + e * v)⁻¹| (2 * p) = Z at y2 ⊢
    generalize (d + e * v)⁻¹ = y
    field_simp

theorem rubi01_02_01_02Rule086LinearPowerTimesQuadraticPowerSubstitutionAwayFromBranchCuts_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_02_01_02Rule086LinearPowerTimesQuadraticPowerSubstitutionAwayFromBranchCuts.heads rubi01_02_01_02Rule086LinearPowerTimesQuadraticPowerSubstitutionAwayFromBranchCuts .complex := by
  refine holdsOffAllCutsWithHeads_substitution_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_01_02Rule086LinearPowerTimesQuadraticPowerSubstitutionAwayFromBranchCuts.heads]) (fun E => ?_) fun E => ?_
  · have L := InterpretationLaws.complexWithHeads E
    have Q := SquareRootLaws.complex E
    refine branchCutsAreThin_of_varying_or_slitPlane_bases fun env hc t hF e he => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    all_goals simp only [rubi01_02_01_02Rule086LinearPowerTimesQuadraticPowerSubstitutionAwayFromBranchCuts] at hc hF ⊢
    all_goals read_rule at hc hF ⊢
    all_goals generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "p" = p at hc hF ⊢
    all_goals try simp only [one_mul]
    · have pn : (PowerExtension.complexWithHeads E).pow b 2 = b ^ 2 := by
        simpa using L.pow.pow_int b (2)
      obtain ⟨⟨M, rfl⟩, e0, l0, hs⟩ := hc
      replace hs := hs.2
      rw [pn] at hs
      have hs1 := hs
      have sq := Q.sq _ hs
      generalize (FieldInterpretation.complex.withHeadInterpretation E).root (b ^ 2 + -1 * 4 * a * c) 2 = s at sq hF ⊢
      have hA : ∀ v, (d + e * v) ≠ 0 → e * (b + -1 * s + 2 * c * v) * (2 * c * (d + e * v))⁻¹ = 1 + -1 * (d + -1 * e * (b + -1 * s) * (2 * c)⁻¹) * (d + e * v)⁻¹ := fun v h => by field_simp; ring
      have hB : ∀ v, (d + e * v) ≠ 0 → e * (b + s + 2 * c * v) * (2 * c * (d + e * v))⁻¹ = 1 + -1 * (d + -1 * e * (b + s) * (2 * c)⁻¹) * (d + e * v)⁻¹ := fun v h => by field_simp; ring
      have hw : ∀ᶠ v in 𝓝 t, (d + e * v) ≠ 0 := hF.mono fun v h => L.pow.ne_zero _ _ h.1
      refine ⟨hw.mono fun v h => ⟨hs1, mul_ne_zero (mul_ne_zero two_ne_zero l0) h⟩, ?_⟩
      have hc := hw.mono fun v h => hA v h
      exact (hasNonzeroDerivativeNear_or_mem_slitPlane_reciprocal_factor (A := d + -1 * e * (b + -1 * s) * (2 * c)⁻¹) e0 hw).imp (fun h => h.of_eventuallyEq hc) fun h => (h.and hc).mono fun v h => h.2 ▸ h.1
    · have pn : (PowerExtension.complexWithHeads E).pow b 2 = b ^ 2 := by
        simpa using L.pow.pow_int b (2)
      obtain ⟨⟨M, rfl⟩, e0, l0, hs⟩ := hc
      replace hs := hs.2
      rw [pn] at hs
      have hs1 := hs
      have sq := Q.sq _ hs
      generalize (FieldInterpretation.complex.withHeadInterpretation E).root (b ^ 2 + -1 * 4 * a * c) 2 = s at sq hF ⊢
      have hA : ∀ v, (d + e * v) ≠ 0 → e * (b + -1 * s + 2 * c * v) * (2 * c * (d + e * v))⁻¹ = 1 + -1 * (d + -1 * e * (b + -1 * s) * (2 * c)⁻¹) * (d + e * v)⁻¹ := fun v h => by field_simp; ring
      have hB : ∀ v, (d + e * v) ≠ 0 → e * (b + s + 2 * c * v) * (2 * c * (d + e * v))⁻¹ = 1 + -1 * (d + -1 * e * (b + s) * (2 * c)⁻¹) * (d + e * v)⁻¹ := fun v h => by field_simp; ring
      have hw : ∀ᶠ v in 𝓝 t, (d + e * v) ≠ 0 := hF.mono fun v h => L.pow.ne_zero _ _ h.1
      refine ⟨hw.mono fun v h => ⟨hs1, mul_ne_zero (mul_ne_zero two_ne_zero l0) h⟩, ?_⟩
      have hc := hw.mono fun v h => hB v h
      exact (hasNonzeroDerivativeNear_or_mem_slitPlane_reciprocal_factor (A := d + -1 * e * (b + s) * (2 * c)⁻¹) e0 hw).imp (fun h => h.of_eventuallyEq hc) fun h => (h.and hc).mono fun v h => h.2 ▸ h.1
    · have hw : ∀ᶠ v in 𝓝 t, (d + e * v) ≠ 0 := hF.mono fun v h => L.pow.ne_zero _ _ h.1
      exact ⟨hw, .inl (hasNonzeroDerivativeNear_reciprocal_linear hc.2.1 hw)⟩
  refine (InterpretationLaws.complexWithHeads E).substitution_holds_with_locally_constant_factor _ (by decide) (fun ρ h => termIsDefined_and_mem_slitPlane_of_undefinedOnBranchCutsOf_triple E _ _ _ _ ρ h) (fun ρ => ?_) fun env hc t hF => ?_
  · rw [evalWithPowers_undefinedOnBranchCutsOf, ((InterpretationLaws.complexWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
  have L := InterpretationLaws.complexWithHeads E
  have Q := SquareRootLaws.complex E
  simp only [rubi01_02_01_02Rule086LinearPowerTimesQuadraticPowerSubstitutionAwayFromBranchCuts] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "p" = p at hc hF ⊢
  simp only [one_mul] at hF ⊢
  have pn : (PowerExtension.complexWithHeads E).pow b 2 = b ^ 2 := by
    simpa using L.pow.pow_int b (2)
  obtain ⟨⟨M, rfl⟩, e0, l0, hs⟩ := hc
  replace hs := hs.2
  rw [pn] at hs
  have hs1 := hs
  have sq := Q.sq _ hs
  generalize (FieldInterpretation.complex.withHeadInterpretation E).root (b ^ 2 + -1 * 4 * a * c) 2 = s at sq hF ⊢
  have hA : ∀ v, (d + e * v) ≠ 0 → e * (b + -1 * s + 2 * c * v) * (2 * c * (d + e * v))⁻¹ = 1 + -1 * (d + -1 * e * (b + -1 * s) * (2 * c)⁻¹) * (d + e * v)⁻¹ := fun v h => by field_simp; ring
  have hB : ∀ v, (d + e * v) ≠ 0 → e * (b + s + 2 * c * v) * (2 * c * (d + e * v))⁻¹ = 1 + -1 * (d + -1 * e * (b + s) * (2 * c)⁻¹) * (d + e * v)⁻¹ := fun v h => by field_simp; ring
  have hw : ∀ᶠ v in 𝓝 t, (d + e * v) ≠ 0 := hF.mono fun v h => L.pow.ne_zero _ _ h.1.1
  have hQ : ∀ v, (d + e * v) ≠ 0 → (a + b * v + c * v ^ 2) * (d + e * v)⁻¹ ^ 2 = c * (e ^ 2)⁻¹ * ((1 + -1 * (d + -1 * e * (b + -1 * s) * (2 * c)⁻¹) * (d + e * v)⁻¹) * (1 + -1 * (d + -1 * e * (b + s) * (2 * c)⁻¹) * (d + e * v)⁻¹)) := fun v h =>
    quadratic_mul_inv_sq_eq_reciprocal_factors e0 h (by field_simp; linear_combination (-e ^ 2) * sq)
  have K0 : c * (e ^ 2)⁻¹ ≠ 0 := mul_ne_zero l0 (inv_ne_zero (pow_ne_zero 2 e0))
  have hD : ∀ v, HasStrictDerivAt (fun v => a + b * v + c * v ^ 2) (b + c * (2 * v)) v := fun v =>
    ((((hasStrictDerivAt_id v).const_mul b).const_add a).fun_add ((hasStrictDerivAt_pow 2 v).const_mul c)).congr_deriv (by simp)
  have hd : ∀ᶠ v in 𝓝 t, (PowerExtension.complexWithHeads E).powDefined (d + e * v)⁻¹ (2 * p) ∧ (PowerExtension.complexWithHeads E).powDefined (1 + -1 * (d + -1 * e * (b + -1 * s) * (2 * c)⁻¹) * (d + e * v)⁻¹) p ∧ (PowerExtension.complexWithHeads E).powDefined (1 + -1 * (d + -1 * e * (b + s) * (2 * c)⁻¹) * (d + e * v)⁻¹) p := by
    filter_upwards [hF, hw] with v h hw
    exact ⟨.inl h.2.2.2, ⟨.inl (hA v hw ▸ h.2.1), .inl (hB v hw ▸ h.2.2.1)⟩⟩
  have hC := reciprocal_power_ratio L (Q := fun v => a + b * v + c * v ^ 2) (p := p) K0 (by
    filter_upwards [hF, hw, hd] with v h hw ⟨y1, u1, v1⟩
    exact ⟨hQ v hw, hD v, hasStrictDerivAt_inv_linear _ _ _ hw, hasStrictDerivAt_one_sub_mul_inv_linear _ _ _ _ hw, hasStrictDerivAt_one_sub_mul_inv_linear _ _ _ _ hw, y1, h.1.2, u1, v1⟩) e0
  refine ⟨-1 * (PowerExtension.complexWithHeads E).pow (d + e * t)⁻¹ (2 * p) * (PowerExtension.complexWithHeads E).pow (a + b * t + c * t ^ 2) p * (e * (PowerExtension.complexWithHeads E).pow (1 + -1 * (d + -1 * e * (b + -1 * s) * (2 * c)⁻¹) * (d + e * t)⁻¹) p * (PowerExtension.complexWithHeads E).pow (1 + -1 * (d + -1 * e * (b + s) * (2 * c)⁻¹) * (d + e * t)⁻¹) p)⁻¹, fun v => -e * (d + e * v)⁻¹ ^ 2, ?_⟩
  filter_upwards [hF, hC, hw, hd] with v h hC hw ⟨y1, u1, v1⟩
  obtain ⟨r1, r3⟩ := reciprocal_powers L (r := -1 * M + -1 * 2 * (p + 1)) (m := M) hw y1 (by ring)
  have u2 := L.alg.ne_zero _ _ u1
  have v2 := L.alg.ne_zero _ _ v1
  have y2 := L.alg.ne_zero _ _ y1
  have hC' : -1 * (PowerExtension.complexWithHeads E).pow (d + e * v)⁻¹ (2 * p) * (PowerExtension.complexWithHeads E).pow (a + b * v + c * v ^ 2) p * (e * (PowerExtension.complexWithHeads E).pow (1 + -1 * (d + -1 * e * (b + -1 * s) * (2 * c)⁻¹) * (d + e * v)⁻¹) p * (PowerExtension.complexWithHeads E).pow (1 + -1 * (d + -1 * e * (b + s) * (2 * c)⁻¹) * (d + e * v)⁻¹) p)⁻¹ = -1 * (PowerExtension.complexWithHeads E).pow (d + e * t)⁻¹ (2 * p) * (PowerExtension.complexWithHeads E).pow (a + b * t + c * t ^ 2) p * (e * (PowerExtension.complexWithHeads E).pow (1 + -1 * (d + -1 * e * (b + -1 * s) * (2 * c)⁻¹) * (d + e * t)⁻¹) p * (PowerExtension.complexWithHeads E).pow (1 + -1 * (d + -1 * e * (b + s) * (2 * c)⁻¹) * (d + e * t)⁻¹) p)⁻¹ := by linear_combination -hC
  have c2 : 2 * c ≠ 0 := mul_ne_zero two_ne_zero l0
  simp only [hA v hw, hB v hw]
  refine ⟨⟨hw, hasStrictDerivAt_inv_linear _ _ _ hw, mul_ne_zero (neg_ne_zero.2 e0) (pow_ne_zero 2 (inv_ne_zero hw))⟩, ⟨?_, hC'⟩, ?_, ?_⟩
  · simp only [h.1, hw, u1, v1, y1, u2, v2, y2, r1, l0, hs1, c2, e0, mul_eq_zero, or_false, not_false_eq_true, and_self, or_true]
  · simp only [h.1, hw, u1, v1, y1, u2, v2, y2, r1, l0, hs1, c2, e0, mul_eq_zero, or_false, not_false_eq_true, and_self, or_true]
  · rw [← hC', ← r3]
    generalize (PowerExtension.complexWithHeads E).pow (1 + -1 * (d + -1 * e * (b + -1 * s) * (2 * c)⁻¹) * (d + e * v)⁻¹) p = X at u2 ⊢
    generalize (PowerExtension.complexWithHeads E).pow (1 + -1 * (d + -1 * e * (b + s) * (2 * c)⁻¹) * (d + e * v)⁻¹) p = Y at v2 ⊢
    generalize (PowerExtension.complexWithHeads E).pow (d + e * v)⁻¹ (2 * p) = Z at y2 ⊢
    generalize (d + e * v)⁻¹ = y
    field_simp

theorem rubi01_02_01_02UnreleasedRule135LinearPowerTimesQuadraticPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02UnreleasedRule135LinearPowerTimesQuadraticPowerSubstitution.heads rubi01_02_01_02UnreleasedRule135LinearPowerTimesQuadraticPowerSubstitution .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_02UnreleasedRule135LinearPowerTimesQuadraticPowerSubstitution.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).substitution_holds_with_locally_constant_factor (fun _ => True) (by decide) (fun ρ h => ⟨((InterpretationLaws.realWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩)
    (fun ρ => ((InterpretationLaws.realWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).1) fun env hc t hF => ?_
  have L := InterpretationLaws.realWithHeads E
  have Q := SquareRootLaws.real E
  simp only [rubi01_02_01_02UnreleasedRule135LinearPowerTimesQuadraticPowerSubstitution] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "p" = p at hc hF ⊢
  simp only [one_mul] at hF ⊢
  have pn : (PowerExtension.realWithHeads E).pow b 2 = b ^ 2 := by
    simpa using L.pow.pow_int b (2)
  obtain ⟨⟨M, rfl⟩, e0, l0, hl, hp, h2p, hs⟩ := hc
  replace hs := hs.2
  rw [pn] at hs
  have hs1 := hs
  have sq := Q.sq _ hs
  generalize (FieldInterpretation.real.withHeadInterpretation E).root (b ^ 2 + -1 * 4 * a * c) 2 = s at sq hF ⊢
  have hA : ∀ v, (d + e * v) ≠ 0 → e * (b + -1 * s + 2 * c * v) * (2 * c * (d + e * v))⁻¹ = 1 + -1 * (d + -1 * e * (b + -1 * s) * (2 * c)⁻¹) * (d + e * v)⁻¹ := fun v h => by field_simp; ring
  have hB : ∀ v, (d + e * v) ≠ 0 → e * (b + s + 2 * c * v) * (2 * c * (d + e * v))⁻¹ = 1 + -1 * (d + -1 * e * (b + s) * (2 * c)⁻¹) * (d + e * v)⁻¹ := fun v h => by field_simp; ring
  have h1 : c * ((d + -1 * e * (b + -1 * s) * (2 * c)⁻¹) * (d + -1 * e * (b + s) * (2 * c)⁻¹)) = c * d ^ 2 + -1 * b * d * e + a * e ^ 2 := by field_simp; linear_combination (-e ^ 2) * sq
  rw [← h1] at hp
  have hw : ∀ᶠ v in 𝓝 t, (d + e * v) ≠ 0 := hF.mono fun v h => L.pow.ne_zero _ _ h.1
  have hQ : ∀ v, (d + e * v) ≠ 0 → (a + b * v + c * v ^ 2) * (d + e * v)⁻¹ ^ 2 = c * (e ^ 2)⁻¹ * ((1 + -1 * (d + -1 * e * (b + -1 * s) * (2 * c)⁻¹) * (d + e * v)⁻¹) * (1 + -1 * (d + -1 * e * (b + s) * (2 * c)⁻¹) * (d + e * v)⁻¹)) := fun v h =>
    quadratic_mul_inv_sq_eq_reciprocal_factors e0 h (by field_simp; linear_combination (-e ^ 2) * sq)
  have K0 : c * (e ^ 2)⁻¹ ≠ 0 := mul_ne_zero l0 (inv_ne_zero (pow_ne_zero 2 e0))
  have hD : ∀ v, HasStrictDerivAt (fun v => a + b * v + c * v ^ 2) (b + c * (2 * v)) v := fun v =>
    ((((hasStrictDerivAt_id v).const_mul b).const_add a).fun_add ((hasStrictDerivAt_pow 2 v).const_mul c)).congr_deriv (by simp)
  have hd : ∀ᶠ v in 𝓝 t, (PowerExtension.realWithHeads E).powDefined (d + e * v)⁻¹ (2 * p) ∧ (PowerExtension.realWithHeads E).powDefined (1 + -1 * (d + -1 * e * (b + -1 * s) * (2 * c)⁻¹) * (d + e * v)⁻¹) p ∧ (PowerExtension.realWithHeads E).powDefined (1 + -1 * (d + -1 * e * (b + s) * (2 * c)⁻¹) * (d + e * v)⁻¹) p := by
    filter_upwards [hF, hw] with v h hw
    exact ⟨by obtain ⟨j, hj⟩ := h2p; rw [hj]; exact L.pow.int_defined _ j (inv_ne_zero hw), reciprocal_factors_defined E (inv_ne_zero hw) e0 (hQ v hw) hl hp h.2⟩
  have hC := reciprocal_power_ratio L (Q := fun v => a + b * v + c * v ^ 2) (p := p) K0 (by
    filter_upwards [hF, hw, hd] with v h hw ⟨y1, u1, v1⟩
    exact ⟨hQ v hw, hD v, hasStrictDerivAt_inv_linear _ _ _ hw, hasStrictDerivAt_one_sub_mul_inv_linear _ _ _ _ hw, hasStrictDerivAt_one_sub_mul_inv_linear _ _ _ _ hw, y1, h.2, u1, v1⟩) e0
  refine ⟨-1 * (PowerExtension.realWithHeads E).pow (d + e * t)⁻¹ (2 * p) * (PowerExtension.realWithHeads E).pow (a + b * t + c * t ^ 2) p * (e * (PowerExtension.realWithHeads E).pow (1 + -1 * (d + -1 * e * (b + -1 * s) * (2 * c)⁻¹) * (d + e * t)⁻¹) p * (PowerExtension.realWithHeads E).pow (1 + -1 * (d + -1 * e * (b + s) * (2 * c)⁻¹) * (d + e * t)⁻¹) p)⁻¹, fun v => -e * (d + e * v)⁻¹ ^ 2, ?_⟩
  filter_upwards [hF, hC, hw, hd] with v h hC hw ⟨y1, u1, v1⟩
  obtain ⟨r1, r3⟩ := reciprocal_powers L (r := -1 * M + -1 * 2 * (p + 1)) (m := M) hw y1 (by ring)
  have u2 := L.alg.ne_zero _ _ u1
  have v2 := L.alg.ne_zero _ _ v1
  have y2 := L.alg.ne_zero _ _ y1
  have hC' : -1 * (PowerExtension.realWithHeads E).pow (d + e * v)⁻¹ (2 * p) * (PowerExtension.realWithHeads E).pow (a + b * v + c * v ^ 2) p * (e * (PowerExtension.realWithHeads E).pow (1 + -1 * (d + -1 * e * (b + -1 * s) * (2 * c)⁻¹) * (d + e * v)⁻¹) p * (PowerExtension.realWithHeads E).pow (1 + -1 * (d + -1 * e * (b + s) * (2 * c)⁻¹) * (d + e * v)⁻¹) p)⁻¹ = -1 * (PowerExtension.realWithHeads E).pow (d + e * t)⁻¹ (2 * p) * (PowerExtension.realWithHeads E).pow (a + b * t + c * t ^ 2) p * (e * (PowerExtension.realWithHeads E).pow (1 + -1 * (d + -1 * e * (b + -1 * s) * (2 * c)⁻¹) * (d + e * t)⁻¹) p * (PowerExtension.realWithHeads E).pow (1 + -1 * (d + -1 * e * (b + s) * (2 * c)⁻¹) * (d + e * t)⁻¹) p)⁻¹ := by linear_combination -hC
  have c2 : 2 * c ≠ 0 := mul_ne_zero two_ne_zero l0
  simp only [hA v hw, hB v hw]
  refine ⟨⟨hw, hasStrictDerivAt_inv_linear _ _ _ hw, mul_ne_zero (neg_ne_zero.2 e0) (pow_ne_zero 2 (inv_ne_zero hw))⟩, ⟨?_, hC'⟩, ?_, ?_⟩
  · simp only [h, hw, u1, v1, y1, u2, v2, y2, r1, l0, hs1, c2, e0, mul_eq_zero, or_false, not_false_eq_true, and_self, or_true]
  · simp only [h, hw, u1, v1, y1, u2, v2, y2, r1, l0, hs1, c2, e0, mul_eq_zero, or_false, not_false_eq_true, and_self, or_true]
  · rw [← hC', ← r3]
    generalize (PowerExtension.realWithHeads E).pow (1 + -1 * (d + -1 * e * (b + -1 * s) * (2 * c)⁻¹) * (d + e * v)⁻¹) p = X at u2 ⊢
    generalize (PowerExtension.realWithHeads E).pow (1 + -1 * (d + -1 * e * (b + s) * (2 * c)⁻¹) * (d + e * v)⁻¹) p = Y at v2 ⊢
    generalize (PowerExtension.realWithHeads E).pow (d + e * v)⁻¹ (2 * p) = Z at y2 ⊢
    generalize (d + e * v)⁻¹ = y
    field_simp

theorem rubi01_02_01_02UnreleasedRule135LinearPowerTimesQuadraticPowerSubstitutionAbsoluteValueForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02UnreleasedRule135LinearPowerTimesQuadraticPowerSubstitutionAbsoluteValueForm.heads rubi01_02_01_02UnreleasedRule135LinearPowerTimesQuadraticPowerSubstitutionAbsoluteValueForm .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_02UnreleasedRule135LinearPowerTimesQuadraticPowerSubstitutionAbsoluteValueForm.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).substitution_holds_with_locally_constant_factor (fun _ => True) (by decide) (fun ρ h => ⟨((InterpretationLaws.realWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩)
    (fun ρ => ((InterpretationLaws.realWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).1) fun env hc t hF => ?_
  have L := InterpretationLaws.realWithHeads E
  have Q := SquareRootLaws.real E
  simp only [rubi01_02_01_02UnreleasedRule135LinearPowerTimesQuadraticPowerSubstitutionAbsoluteValueForm] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "p" = p at hc hF ⊢
  simp only [withHeadInterpretation_abs, withHeadInterpretation_abs_defined] at hF ⊢
  simp only [one_mul] at hF ⊢
  have pn : (PowerExtension.realWithHeads E).pow b 2 = b ^ 2 := by
    simpa using L.pow.pow_int b (2)
  obtain ⟨⟨M, rfl⟩, e0, l0, hs⟩ := hc
  replace hs := hs.2
  rw [pn] at hs
  have hs1 := hs
  have sq := Q.sq _ hs
  generalize (FieldInterpretation.real.withHeadInterpretation E).root (b ^ 2 + -1 * 4 * a * c) 2 = s at sq hF ⊢
  have hA : ∀ v, (d + e * v) ≠ 0 → e * (b + -1 * s + 2 * c * v) * (2 * c * (d + e * v))⁻¹ = 1 + -1 * (d + -1 * e * (b + -1 * s) * (2 * c)⁻¹) * (d + e * v)⁻¹ := fun v h => by field_simp; ring
  have hB : ∀ v, (d + e * v) ≠ 0 → e * (b + s + 2 * c * v) * (2 * c * (d + e * v))⁻¹ = 1 + -1 * (d + -1 * e * (b + s) * (2 * c)⁻¹) * (d + e * v)⁻¹ := fun v h => by field_simp; ring
  have hw : ∀ᶠ v in 𝓝 t, (d + e * v) ≠ 0 := hF.mono fun v h => L.pow.ne_zero _ _ h.1
  have hQ : ∀ v, (d + e * v) ≠ 0 → (a + b * v + c * v ^ 2) * (d + e * v)⁻¹ ^ 2 = c * (e ^ 2)⁻¹ * ((1 + -1 * (d + -1 * e * (b + -1 * s) * (2 * c)⁻¹) * (d + e * v)⁻¹) * (1 + -1 * (d + -1 * e * (b + s) * (2 * c)⁻¹) * (d + e * v)⁻¹)) := fun v h =>
    quadratic_mul_inv_sq_eq_reciprocal_factors e0 h (by field_simp; linear_combination (-e ^ 2) * sq)
  have K0 : c * (e ^ 2)⁻¹ ≠ 0 := mul_ne_zero l0 (inv_ne_zero (pow_ne_zero 2 e0))
  have hD : ∀ v, HasStrictDerivAt (fun v => a + b * v + c * v ^ 2) (b + c * (2 * v)) v := fun v =>
    ((((hasStrictDerivAt_id v).const_mul b).const_add a).fun_add ((hasStrictDerivAt_pow 2 v).const_mul c)).congr_deriv (by simp)
  have hC := reciprocal_power_ratio_abs E (Q := fun v => a + b * v + c * v ^ 2) (p := p) K0 (by
    filter_upwards [hF, hw] with v h hw
    exact ⟨hQ v hw, hD v, hasStrictDerivAt_inv_linear _ _ _ hw, hasStrictDerivAt_one_sub_mul_inv_linear _ _ _ _ hw, hasStrictDerivAt_one_sub_mul_inv_linear _ _ _ _ hw, inv_ne_zero hw, h.2⟩) e0
  refine ⟨-1 * (PowerExtension.realWithHeads E).pow |(d + e * t)⁻¹| (2 * p) * (PowerExtension.realWithHeads E).pow (a + b * t + c * t ^ 2) p * (e * (PowerExtension.realWithHeads E).pow |1 + -1 * (d + -1 * e * (b + -1 * s) * (2 * c)⁻¹) * (d + e * t)⁻¹| p * (PowerExtension.realWithHeads E).pow |1 + -1 * (d + -1 * e * (b + s) * (2 * c)⁻¹) * (d + e * t)⁻¹| p)⁻¹, fun v => -e * (d + e * v)⁻¹ ^ 2, ?_⟩
  filter_upwards [hF, hC, hw] with v h ⟨u1, v1, hC⟩ hw
  have y1 : (PowerExtension.realWithHeads E).powDefined |(d + e * v)⁻¹| (2 * p) := .inl (abs_pos.2 (inv_ne_zero hw))
  obtain ⟨r1, r3⟩ := (reciprocal_powers_abs E (p := p) (m := M) hw).2
  have r4 : (PowerExtension.realWithHeads E).powDefined |(d + e * v)⁻¹| (-1 * (2 * p)) := .inl (abs_pos.2 (inv_ne_zero hw))
  have u2 := L.alg.ne_zero _ _ u1
  have v2 := L.alg.ne_zero _ _ v1
  have y2 := L.alg.ne_zero _ _ y1
  have hC' : -1 * (PowerExtension.realWithHeads E).pow |(d + e * v)⁻¹| (2 * p) * (PowerExtension.realWithHeads E).pow (a + b * v + c * v ^ 2) p * (e * (PowerExtension.realWithHeads E).pow |1 + -1 * (d + -1 * e * (b + -1 * s) * (2 * c)⁻¹) * (d + e * v)⁻¹| p * (PowerExtension.realWithHeads E).pow |1 + -1 * (d + -1 * e * (b + s) * (2 * c)⁻¹) * (d + e * v)⁻¹| p)⁻¹ = -1 * (PowerExtension.realWithHeads E).pow |(d + e * t)⁻¹| (2 * p) * (PowerExtension.realWithHeads E).pow (a + b * t + c * t ^ 2) p * (e * (PowerExtension.realWithHeads E).pow |1 + -1 * (d + -1 * e * (b + -1 * s) * (2 * c)⁻¹) * (d + e * t)⁻¹| p * (PowerExtension.realWithHeads E).pow |1 + -1 * (d + -1 * e * (b + s) * (2 * c)⁻¹) * (d + e * t)⁻¹| p)⁻¹ := by linear_combination -hC
  have c2 : 2 * c ≠ 0 := mul_ne_zero two_ne_zero l0
  simp only [hA v hw, hB v hw]
  refine ⟨⟨hw, hasStrictDerivAt_inv_linear _ _ _ hw, mul_ne_zero (neg_ne_zero.2 e0) (pow_ne_zero 2 (inv_ne_zero hw))⟩, ⟨?_, hC'⟩, ?_, ?_⟩
  · simp only [h, hw, u1, v1, y1, u2, v2, y2, r1, r4, l0, hs1, c2, e0, mul_eq_zero, or_false, not_false_eq_true, and_self, or_true]
  · simp only [h, hw, u1, v1, y1, u2, v2, y2, r1, r4, l0, hs1, c2, e0, mul_eq_zero, or_false, not_false_eq_true, and_self, or_true]
  · rw [← hC', ← r3]
    generalize (PowerExtension.realWithHeads E).pow |1 + -1 * (d + -1 * e * (b + -1 * s) * (2 * c)⁻¹) * (d + e * v)⁻¹| p = X at u2 ⊢
    generalize (PowerExtension.realWithHeads E).pow |1 + -1 * (d + -1 * e * (b + s) * (2 * c)⁻¹) * (d + e * v)⁻¹| p = Y at v2 ⊢
    generalize (PowerExtension.realWithHeads E).pow |(d + e * v)⁻¹| (2 * p) = Z at y2 ⊢
    generalize (d + e * v)⁻¹ = y
    field_simp

theorem rubi01_02_01_02UnreleasedRule135LinearPowerTimesQuadraticPowerSubstitutionAwayFromBranchCuts_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_02_01_02UnreleasedRule135LinearPowerTimesQuadraticPowerSubstitutionAwayFromBranchCuts.heads rubi01_02_01_02UnreleasedRule135LinearPowerTimesQuadraticPowerSubstitutionAwayFromBranchCuts .complex := by
  refine holdsOffAllCutsWithHeads_substitution_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_01_02UnreleasedRule135LinearPowerTimesQuadraticPowerSubstitutionAwayFromBranchCuts.heads]) (fun E => ?_) fun E => ?_
  · have L := InterpretationLaws.complexWithHeads E
    have Q := SquareRootLaws.complex E
    refine branchCutsAreThin_of_varying_or_slitPlane_bases fun env hc t hF e he => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    all_goals simp only [rubi01_02_01_02UnreleasedRule135LinearPowerTimesQuadraticPowerSubstitutionAwayFromBranchCuts] at hc hF ⊢
    all_goals read_rule at hc hF ⊢
    all_goals generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "p" = p at hc hF ⊢
    all_goals try simp only [one_mul]
    · have pn : (PowerExtension.complexWithHeads E).pow b 2 = b ^ 2 := by
        simpa using L.pow.pow_int b (2)
      obtain ⟨⟨M, rfl⟩, e0, l0, hs⟩ := hc
      replace hs := hs.2
      rw [pn] at hs
      have hs1 := hs
      have sq := Q.sq _ hs
      generalize (FieldInterpretation.complex.withHeadInterpretation E).root (b ^ 2 + -1 * 4 * a * c) 2 = s at sq hF ⊢
      have hA : ∀ v, (d + e * v) ≠ 0 → e * (b + -1 * s + 2 * c * v) * (2 * c * (d + e * v))⁻¹ = 1 + -1 * (d + -1 * e * (b + -1 * s) * (2 * c)⁻¹) * (d + e * v)⁻¹ := fun v h => by field_simp; ring
      have hB : ∀ v, (d + e * v) ≠ 0 → e * (b + s + 2 * c * v) * (2 * c * (d + e * v))⁻¹ = 1 + -1 * (d + -1 * e * (b + s) * (2 * c)⁻¹) * (d + e * v)⁻¹ := fun v h => by field_simp; ring
      have hw : ∀ᶠ v in 𝓝 t, (d + e * v) ≠ 0 := hF.mono fun v h => L.pow.ne_zero _ _ h.1
      refine ⟨hw.mono fun v h => ⟨hs1, mul_ne_zero (mul_ne_zero two_ne_zero l0) h⟩, ?_⟩
      have hc := hw.mono fun v h => hA v h
      exact (hasNonzeroDerivativeNear_or_mem_slitPlane_reciprocal_factor (A := d + -1 * e * (b + -1 * s) * (2 * c)⁻¹) e0 hw).imp (fun h => h.of_eventuallyEq hc) fun h => (h.and hc).mono fun v h => h.2 ▸ h.1
    · have pn : (PowerExtension.complexWithHeads E).pow b 2 = b ^ 2 := by
        simpa using L.pow.pow_int b (2)
      obtain ⟨⟨M, rfl⟩, e0, l0, hs⟩ := hc
      replace hs := hs.2
      rw [pn] at hs
      have hs1 := hs
      have sq := Q.sq _ hs
      generalize (FieldInterpretation.complex.withHeadInterpretation E).root (b ^ 2 + -1 * 4 * a * c) 2 = s at sq hF ⊢
      have hA : ∀ v, (d + e * v) ≠ 0 → e * (b + -1 * s + 2 * c * v) * (2 * c * (d + e * v))⁻¹ = 1 + -1 * (d + -1 * e * (b + -1 * s) * (2 * c)⁻¹) * (d + e * v)⁻¹ := fun v h => by field_simp; ring
      have hB : ∀ v, (d + e * v) ≠ 0 → e * (b + s + 2 * c * v) * (2 * c * (d + e * v))⁻¹ = 1 + -1 * (d + -1 * e * (b + s) * (2 * c)⁻¹) * (d + e * v)⁻¹ := fun v h => by field_simp; ring
      have hw : ∀ᶠ v in 𝓝 t, (d + e * v) ≠ 0 := hF.mono fun v h => L.pow.ne_zero _ _ h.1
      refine ⟨hw.mono fun v h => ⟨hs1, mul_ne_zero (mul_ne_zero two_ne_zero l0) h⟩, ?_⟩
      have hc := hw.mono fun v h => hB v h
      exact (hasNonzeroDerivativeNear_or_mem_slitPlane_reciprocal_factor (A := d + -1 * e * (b + s) * (2 * c)⁻¹) e0 hw).imp (fun h => h.of_eventuallyEq hc) fun h => (h.and hc).mono fun v h => h.2 ▸ h.1
    · have hw : ∀ᶠ v in 𝓝 t, (d + e * v) ≠ 0 := hF.mono fun v h => L.pow.ne_zero _ _ h.1
      exact ⟨hw, .inl (hasNonzeroDerivativeNear_reciprocal_linear hc.2.1 hw)⟩
  refine (InterpretationLaws.complexWithHeads E).substitution_holds_with_locally_constant_factor _ (by decide) (fun ρ h => termIsDefined_and_mem_slitPlane_of_undefinedOnBranchCutsOf_triple E _ _ _ _ ρ h) (fun ρ => ?_) fun env hc t hF => ?_
  · rw [evalWithPowers_undefinedOnBranchCutsOf, ((InterpretationLaws.complexWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
  have L := InterpretationLaws.complexWithHeads E
  have Q := SquareRootLaws.complex E
  simp only [rubi01_02_01_02UnreleasedRule135LinearPowerTimesQuadraticPowerSubstitutionAwayFromBranchCuts] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "p" = p at hc hF ⊢
  simp only [one_mul] at hF ⊢
  have pn : (PowerExtension.complexWithHeads E).pow b 2 = b ^ 2 := by
    simpa using L.pow.pow_int b (2)
  obtain ⟨⟨M, rfl⟩, e0, l0, hs⟩ := hc
  replace hs := hs.2
  rw [pn] at hs
  have hs1 := hs
  have sq := Q.sq _ hs
  generalize (FieldInterpretation.complex.withHeadInterpretation E).root (b ^ 2 + -1 * 4 * a * c) 2 = s at sq hF ⊢
  have hA : ∀ v, (d + e * v) ≠ 0 → e * (b + -1 * s + 2 * c * v) * (2 * c * (d + e * v))⁻¹ = 1 + -1 * (d + -1 * e * (b + -1 * s) * (2 * c)⁻¹) * (d + e * v)⁻¹ := fun v h => by field_simp; ring
  have hB : ∀ v, (d + e * v) ≠ 0 → e * (b + s + 2 * c * v) * (2 * c * (d + e * v))⁻¹ = 1 + -1 * (d + -1 * e * (b + s) * (2 * c)⁻¹) * (d + e * v)⁻¹ := fun v h => by field_simp; ring
  have hw : ∀ᶠ v in 𝓝 t, (d + e * v) ≠ 0 := hF.mono fun v h => L.pow.ne_zero _ _ h.1.1
  have hQ : ∀ v, (d + e * v) ≠ 0 → (a + b * v + c * v ^ 2) * (d + e * v)⁻¹ ^ 2 = c * (e ^ 2)⁻¹ * ((1 + -1 * (d + -1 * e * (b + -1 * s) * (2 * c)⁻¹) * (d + e * v)⁻¹) * (1 + -1 * (d + -1 * e * (b + s) * (2 * c)⁻¹) * (d + e * v)⁻¹)) := fun v h =>
    quadratic_mul_inv_sq_eq_reciprocal_factors e0 h (by field_simp; linear_combination (-e ^ 2) * sq)
  have K0 : c * (e ^ 2)⁻¹ ≠ 0 := mul_ne_zero l0 (inv_ne_zero (pow_ne_zero 2 e0))
  have hD : ∀ v, HasStrictDerivAt (fun v => a + b * v + c * v ^ 2) (b + c * (2 * v)) v := fun v =>
    ((((hasStrictDerivAt_id v).const_mul b).const_add a).fun_add ((hasStrictDerivAt_pow 2 v).const_mul c)).congr_deriv (by simp)
  have hd : ∀ᶠ v in 𝓝 t, (PowerExtension.complexWithHeads E).powDefined (d + e * v)⁻¹ (2 * p) ∧ (PowerExtension.complexWithHeads E).powDefined (1 + -1 * (d + -1 * e * (b + -1 * s) * (2 * c)⁻¹) * (d + e * v)⁻¹) p ∧ (PowerExtension.complexWithHeads E).powDefined (1 + -1 * (d + -1 * e * (b + s) * (2 * c)⁻¹) * (d + e * v)⁻¹) p := by
    filter_upwards [hF, hw] with v h hw
    exact ⟨.inl h.2.2.2, ⟨.inl (hA v hw ▸ h.2.1), .inl (hB v hw ▸ h.2.2.1)⟩⟩
  have hC := reciprocal_power_ratio L (Q := fun v => a + b * v + c * v ^ 2) (p := p) K0 (by
    filter_upwards [hF, hw, hd] with v h hw ⟨y1, u1, v1⟩
    exact ⟨hQ v hw, hD v, hasStrictDerivAt_inv_linear _ _ _ hw, hasStrictDerivAt_one_sub_mul_inv_linear _ _ _ _ hw, hasStrictDerivAt_one_sub_mul_inv_linear _ _ _ _ hw, y1, h.1.2, u1, v1⟩) e0
  refine ⟨-1 * (PowerExtension.complexWithHeads E).pow (d + e * t)⁻¹ (2 * p) * (PowerExtension.complexWithHeads E).pow (a + b * t + c * t ^ 2) p * (e * (PowerExtension.complexWithHeads E).pow (1 + -1 * (d + -1 * e * (b + -1 * s) * (2 * c)⁻¹) * (d + e * t)⁻¹) p * (PowerExtension.complexWithHeads E).pow (1 + -1 * (d + -1 * e * (b + s) * (2 * c)⁻¹) * (d + e * t)⁻¹) p)⁻¹, fun v => -e * (d + e * v)⁻¹ ^ 2, ?_⟩
  filter_upwards [hF, hC, hw, hd] with v h hC hw ⟨y1, u1, v1⟩
  obtain ⟨r1, r3⟩ := reciprocal_powers L (r := -1 * M + -1 * 2 * (p + 1)) (m := M) hw y1 (by ring)
  have u2 := L.alg.ne_zero _ _ u1
  have v2 := L.alg.ne_zero _ _ v1
  have y2 := L.alg.ne_zero _ _ y1
  have hC' : -1 * (PowerExtension.complexWithHeads E).pow (d + e * v)⁻¹ (2 * p) * (PowerExtension.complexWithHeads E).pow (a + b * v + c * v ^ 2) p * (e * (PowerExtension.complexWithHeads E).pow (1 + -1 * (d + -1 * e * (b + -1 * s) * (2 * c)⁻¹) * (d + e * v)⁻¹) p * (PowerExtension.complexWithHeads E).pow (1 + -1 * (d + -1 * e * (b + s) * (2 * c)⁻¹) * (d + e * v)⁻¹) p)⁻¹ = -1 * (PowerExtension.complexWithHeads E).pow (d + e * t)⁻¹ (2 * p) * (PowerExtension.complexWithHeads E).pow (a + b * t + c * t ^ 2) p * (e * (PowerExtension.complexWithHeads E).pow (1 + -1 * (d + -1 * e * (b + -1 * s) * (2 * c)⁻¹) * (d + e * t)⁻¹) p * (PowerExtension.complexWithHeads E).pow (1 + -1 * (d + -1 * e * (b + s) * (2 * c)⁻¹) * (d + e * t)⁻¹) p)⁻¹ := by linear_combination -hC
  have c2 : 2 * c ≠ 0 := mul_ne_zero two_ne_zero l0
  simp only [hA v hw, hB v hw]
  refine ⟨⟨hw, hasStrictDerivAt_inv_linear _ _ _ hw, mul_ne_zero (neg_ne_zero.2 e0) (pow_ne_zero 2 (inv_ne_zero hw))⟩, ⟨?_, hC'⟩, ?_, ?_⟩
  · simp only [h.1, hw, u1, v1, y1, u2, v2, y2, r1, l0, hs1, c2, e0, mul_eq_zero, or_false, not_false_eq_true, and_self, or_true]
  · simp only [h.1, hw, u1, v1, y1, u2, v2, y2, r1, l0, hs1, c2, e0, mul_eq_zero, or_false, not_false_eq_true, and_self, or_true]
  · rw [← hC', ← r3]
    generalize (PowerExtension.complexWithHeads E).pow (1 + -1 * (d + -1 * e * (b + -1 * s) * (2 * c)⁻¹) * (d + e * v)⁻¹) p = X at u2 ⊢
    generalize (PowerExtension.complexWithHeads E).pow (1 + -1 * (d + -1 * e * (b + s) * (2 * c)⁻¹) * (d + e * v)⁻¹) p = Y at v2 ⊢
    generalize (PowerExtension.complexWithHeads E).pow (d + e * v)⁻¹ (2 * p) = Z at y2 ⊢
    generalize (d + e * v)⁻¹ = y
    field_simp


/-- At integral orders, the reciprocal substitution needs no factorization of the quadratic. -/
def rubi01_02_01_02Rule086LinearPowerTimesQuadraticPowerSubstitutionAtIntegralQuadraticOrder : CalculusRule :=
  let y := Expr.var "x"
  let u := Expr.app2 .mul (.app2 .add (.int 1) (.app1 .neg (.app2 .mul (.var "d") y)))
    (.pow (.var "e") (.int (-1)))
  { rubi01_02_01_02Rule086LinearPowerTimesQuadraticPowerSubstitution with
    id := "integration.rubi01_02_01_02Rule086LinearPowerTimesQuadraticPowerSubstitutionAtIntegralQuadraticOrder"
    conditions := [.int (.var "m"), .int (.var "p"), .ne (.var "e") (.int 0)]
    result := .app2 .mul (.app1 .neg (.pow (.var "e") (.int (-1)))) (.var "I1")
    integrals := [("I1", .app2 .mul
      (.pow y (.app1 .neg (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2))))
      (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "a") (.pow y (.int 2)))
        (.app2 .mul (.app2 .mul (.var "b") u) y)) (.app2 .mul (.var "c") (.pow u (.int 2)))) (.var "p")))] }

def rubi01_02_01_02Rule086LinearPowerTimesQuadraticPowerSubstitutionAtIntegralQuadraticOrder.heads : List HeadSemantics := []

theorem rubi01_02_01_02Rule086LinearPowerTimesQuadraticPowerSubstitutionAtIntegralQuadraticOrder_holds_complex :
    rubi01_02_01_02Rule086LinearPowerTimesQuadraticPowerSubstitutionAtIntegralQuadraticOrder.HoldsForAllExponentsWithHeads rubi01_02_01_02Rule086LinearPowerTimesQuadraticPowerSubstitutionAtIntegralQuadraticOrder.heads .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by trivial, fun E _ => ?_⟩
  let L := InterpretationLaws.complexWithHeads E
  refine L.substitution_holds_with_locally_constant_factor (fun _ => True) (by decide)
    (fun ρ h => ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩)
    (fun ρ => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1) fun env hc t hF => ?_
  simp only [rubi01_02_01_02Rule086LinearPowerTimesQuadraticPowerSubstitutionAtIntegralQuadraticOrder, rubi01_02_01_02Rule086LinearPowerTimesQuadraticPowerSubstitution] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
    env "m" = m, env "p" = p at hc hF ⊢
  obtain ⟨⟨M, rfl⟩, ⟨N, rfl⟩, e0⟩ := hc
  refine ⟨-e⁻¹, fun v => -e * (d + e * v)⁻¹ ^ 2, ?_⟩
  filter_upwards [hF] with v hv
  obtain ⟨hm, hp⟩ := hv
  let y := (d + e * v)⁻¹
  have h := L.pow.ne_zero _ _ hm
  have y0 : y ≠ 0 := inv_ne_zero h
  have hy : (1 + -(d * y)) * e⁻¹ = v * y := by dsimp [y]; field_simp; ring
  have hQ : a * y ^ 2 + b * ((1 + -(d * y)) * e⁻¹) * y + c * ((1 + -(d * y)) * e⁻¹) ^ 2 =
      (a + b * v + c * v ^ 2) * y ^ 2 := by rw [hy]; ring
  have q0 := mul_ne_zero (L.pow.ne_zero _ _ hp) (pow_ne_zero 2 y0)
  have hi : -((M : ℂ) + 2 * N + 2) = ((-(M + 2 * N + 2) : ℤ) : ℂ) := by push_cast; ring
  simp only [one_mul, ← show y = (d + e * v)⁻¹ from rfl, hi]
  refine ⟨⟨h, hasStrictDerivAt_inv_linear _ _ _ h, mul_ne_zero (neg_ne_zero.2 e0) (pow_ne_zero 2 y0)⟩,
    ⟨e0, trivial⟩, ⟨.inr (L.pow.int_defined _ _ y0), ⟨e0, e0⟩, L.pow.int_defined _ _ (hQ.symm ▸ q0)⟩, ?_⟩
  simp only [L.pow.pow_int, zpow_natCast, hQ, mul_zpow, mul_neg, neg_mul, neg_neg]
  rw [← inv_inv (d + e * v), ← show y = (d + e * v)⁻¹ from rfl, inv_zpow, ← zpow_neg,
    ← zpow_natCast y 2, ← zpow_mul]
  have hy' : y ^ (-(M + 2 * N + 2)) * y ^ (2 * N) * y ^ (2 : ℤ) = y ^ (-M) := by
    rw [← zpow_add₀ y0, ← zpow_add₀ y0]
    congr 1
    ring
  linear_combination -((a + b * v + c * v ^ 2) ^ N) * (e⁻¹ * e) * hy' -
    ((a + b * v + c * v ^ 2) ^ N) * y ^ (-M) * inv_mul_cancel₀ e0


end OSR.Rubi
