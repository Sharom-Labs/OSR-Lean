module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_01.StatedMonomialRoot
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.AbsoluteMonomial
import OSR.Toolkit.LocalSubstitution
import OSR.Toolkit.MonomialTower
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-!
# Rubi section 1.1.3.1: monomials under a power, for both signs of `x`
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi01_01_03_01Rule055BinomialPowerSubstitutionAbsoluteValueForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_01Rule055BinomialPowerSubstitutionAbsoluteValueForm.heads rubi01_01_03_01Rule055BinomialPowerSubstitutionAbsoluteValueForm .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_01Rule055BinomialPowerSubstitutionAbsoluteValueForm.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).substitution_holds_with_locally_constant_factor (fun _ => True) (by decide) (fun ρ h => ⟨((InterpretationLaws.realWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩)
    (fun ρ => ((InterpretationLaws.realWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).1) fun env hc t hF => ?_
  have L := InterpretationLaws.realWithHeads E
  simp only [rubi01_01_03_01Rule055BinomialPowerSubstitutionAbsoluteValueForm] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p, env "q" = q at hc hF ⊢
  simp only [withHeadInterpretation_abs, withHeadInterpretation_abs_defined] at hF ⊢
  have hn := hc
  have t0 : t ≠ 0 := by
    obtain ⟨⟨h1, h2⟩, h3⟩ := hF.self_of_nhds
    exact L.pow.ne_zero _ _ h1
  obtain ⟨s, s0, hs⟩ := exists_ne_zero_eventually_abs_eq_mul (U := fun v => v) continuousAt_id t0
  refine ⟨s⁻¹, fun v => |v| * v⁻¹, ?_⟩
  filter_upwards [hF, hs, eventually_ne_nhds t0] with v ⟨⟨h1, h2⟩, h3⟩ hs v0
  obtain ⟨c0, -, e⟩ := mul_pow_pow_eq_abs_of_not_int hn h1 h2
  change (PowerExtension.realWithHeads E).pow (c * (PowerExtension.realWithHeads E).pow v q) n = (PowerExtension.realWithHeads E).pow |c| n * (PowerExtension.realWithHeads E).pow |v| (n * q) at e
  have a0 := abs_pos.2 v0
  have ab : ∀ p, (PowerExtension.realWithHeads E).powDefined |v| p := fun p => .inl a0
  have ac : ∀ p, (PowerExtension.realWithHeads E).powDefined |c| p := fun p => .inl (abs_pos.2 c0)
  have hs' : v * |v|⁻¹ = s⁻¹ := by rw [hs]; field_simp
  have hd := hasStrictDerivAt_abs_pow (r := 1) v0
  simp only [PowerDerivativeLaws.pow_one InterpretationLaws.real.pow, one_mul] at hd
  have hC := hs'
  have e2 : b * (PowerExtension.realWithHeads E).pow |c| n * (PowerExtension.realWithHeads E).pow |v| (n * q) = b * (PowerExtension.realWithHeads E).pow (c * (PowerExtension.realWithHeads E).pow v q) n := by rw [e]; ring
  refine ⟨⟨?_, hd, ?_⟩, ⟨?_, hC⟩, ?_, ?_⟩
  · trivial
  · simp only [ab, ac, e2, h3, a0.ne', v0, mul_eq_zero, inv_eq_zero, or_false, not_false_eq_true]
  · simp only [ab, ac, e2, h3, a0.ne', v0, not_false_eq_true, and_self, or_true]
  · simp only [ab, ac, e2, h3, a0.ne', v0, not_false_eq_true, and_self, or_true]
  · rw [e2, ← hC]
    generalize (PowerExtension.realWithHeads E).pow (a + _) p = X
    have a1 := a0.ne'
    generalize |v| = w at a1 ⊢
    field_simp

theorem rubi01_01_03_01Version4_16Rule051BinomialPowerSubstitutionAbsoluteValueForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_01Version4_16Rule051BinomialPowerSubstitutionAbsoluteValueForm.heads rubi01_01_03_01Version4_16Rule051BinomialPowerSubstitutionAbsoluteValueForm .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_01Version4_16Rule051BinomialPowerSubstitutionAbsoluteValueForm.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).substitution_holds_with_locally_constant_factor (fun _ => True) (by decide) (fun ρ h => ⟨((InterpretationLaws.realWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩)
    (fun ρ => ((InterpretationLaws.realWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).1) fun env hc t hF => ?_
  have L := InterpretationLaws.realWithHeads E
  simp only [rubi01_01_03_01Version4_16Rule051BinomialPowerSubstitutionAbsoluteValueForm] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p, env "q" = q at hc hF ⊢
  simp only [withHeadInterpretation_abs, withHeadInterpretation_abs_defined] at hF ⊢
  have hn := hc
  have t0 : t ≠ 0 := by
    obtain ⟨⟨h1, h2⟩, h3⟩ := hF.self_of_nhds
    exact L.pow.ne_zero _ _ h1
  obtain ⟨s, s0, hs⟩ := exists_ne_zero_eventually_abs_eq_mul (U := fun v => v) continuousAt_id t0
  refine ⟨s⁻¹, fun v => |v| * v⁻¹, ?_⟩
  filter_upwards [hF, hs, eventually_ne_nhds t0] with v ⟨⟨h1, h2⟩, h3⟩ hs v0
  obtain ⟨c0, -, e⟩ := mul_pow_pow_eq_abs_of_not_int hn h1 h2
  change (PowerExtension.realWithHeads E).pow (c * (PowerExtension.realWithHeads E).pow v q) n = (PowerExtension.realWithHeads E).pow |c| n * (PowerExtension.realWithHeads E).pow |v| (n * q) at e
  have a0 := abs_pos.2 v0
  have ab : ∀ p, (PowerExtension.realWithHeads E).powDefined |v| p := fun p => .inl a0
  have ac : ∀ p, (PowerExtension.realWithHeads E).powDefined |c| p := fun p => .inl (abs_pos.2 c0)
  have hs' : v * |v|⁻¹ = s⁻¹ := by rw [hs]; field_simp
  have hd := hasStrictDerivAt_abs_pow (r := 1) v0
  simp only [PowerDerivativeLaws.pow_one InterpretationLaws.real.pow, one_mul] at hd
  have hC := hs'
  have e2 : b * (PowerExtension.realWithHeads E).pow |c| n * (PowerExtension.realWithHeads E).pow |v| (n * q) = b * (PowerExtension.realWithHeads E).pow (c * (PowerExtension.realWithHeads E).pow v q) n := by rw [e]; ring
  refine ⟨⟨?_, hd, ?_⟩, ⟨?_, hC⟩, ?_, ?_⟩
  · trivial
  · simp only [ab, ac, e2, h3, a0.ne', v0, mul_eq_zero, inv_eq_zero, or_false, not_false_eq_true]
  · simp only [ab, ac, e2, h3, a0.ne', v0, not_false_eq_true, and_self, or_true]
  · simp only [ab, ac, e2, h3, a0.ne', v0, not_false_eq_true, and_self, or_true]
  · rw [e2, ← hC]
    generalize (PowerExtension.realWithHeads E).pow (a + _) p = X
    have a1 := a0.ne'
    generalize |v| = w at a1 ⊢
    field_simp

theorem rubi01_01_03_01Rule054BinomialPowerSubstitutionAbsoluteValueForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_01Rule054BinomialPowerSubstitutionAbsoluteValueForm.heads rubi01_01_03_01Rule054BinomialPowerSubstitutionAbsoluteValueForm .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_01Rule054BinomialPowerSubstitutionAbsoluteValueForm.heads, Heads.denominator], fun E hE => ?_⟩
  refine (InterpretationLaws.realWithHeads E).substitution_holds_with_locally_constant_factor (fun _ => True) (by decide) (fun ρ h => ⟨((InterpretationLaws.realWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩)
    (fun ρ => ((InterpretationLaws.realWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).1) fun env hc t hF => ?_
  have L := InterpretationLaws.realWithHeads E
  simp only [rubi01_01_03_01Rule054BinomialPowerSubstitutionAbsoluteValueForm] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p, env "q" = q at hc hF ⊢
  simp only [withHeadInterpretation_abs, withHeadInterpretation_abs_defined] at hF ⊢
  obtain ⟨⟨q₀, rfl⟩, hn⟩ := hc
  obtain ⟨n1, n2⟩ : (FieldInterpretation.real.withHeadInterpretation E).ext.headDefined ⟨"rubi1", "Denominator"⟩ [(q₀ : ℝ)] ∧
      (FieldInterpretation.real.withHeadInterpretation E).ext.head ⟨"rubi1", "Denominator"⟩ [(q₀ : ℝ)] = q₀.den := by
    obtain ⟨h₁, h₂⟩ := hE Heads.denominator (by simp [rubi01_01_03_01Rule054BinomialPowerSubstitutionAbsoluteValueForm.heads]) _ rfl [(q₀ : ℝ)]
    exact ⟨h₂.2 ⟨q₀, rfl⟩, h₁.trans (by simp [Heads.ratValue?_cast])⟩
  simp only [n1, n2, one_mul] at hF ⊢
  have k0 : (q₀.den : ℝ) ≠ 0 := Nat.cast_ne_zero.2 q₀.den_ne_zero
  generalize (q₀.den : ℝ) = κ at k0 ⊢
  have t0 : t ≠ 0 := by
    obtain ⟨⟨h1, h2⟩, h3⟩ := hF.self_of_nhds
    exact L.pow.ne_zero _ _ h1
  obtain ⟨s, s0, hs⟩ := exists_ne_zero_eventually_abs_eq_mul (U := fun v => v) continuousAt_id t0
  refine ⟨s⁻¹, fun v => κ⁻¹ * (PowerExtension.realWithHeads E).pow |v| κ⁻¹ * v⁻¹, ?_⟩
  filter_upwards [hF, hs, eventually_ne_nhds t0] with v ⟨⟨h1, h2⟩, h3⟩ hs v0
  obtain ⟨c0, -, e⟩ := mul_pow_pow_eq_abs_of_not_int hn h1 h2
  change (PowerExtension.realWithHeads E).pow (c * (PowerExtension.realWithHeads E).pow v q) (q₀ : ℝ) = (PowerExtension.realWithHeads E).pow |c| (q₀ : ℝ) * (PowerExtension.realWithHeads E).pow |v| ((q₀ : ℝ) * q) at e
  have a0 := abs_pos.2 v0
  have ab : ∀ p, (PowerExtension.realWithHeads E).powDefined |v| p := fun p => .inl a0
  have ac : ∀ p, (PowerExtension.realWithHeads E).powDefined |c| p := fun p => .inl (abs_pos.2 c0)
  have hs' : v * |v|⁻¹ = s⁻¹ := by rw [hs]; field_simp
  have Y0 : 0 < (PowerExtension.realWithHeads E).pow |v| κ⁻¹ := Real.rpow_pos_of_pos a0 _
  have yd : ∀ p, (PowerExtension.realWithHeads E).powDefined ((PowerExtension.realWithHeads E).pow |v| κ⁻¹) p := fun p => .inl Y0
  have T : ∀ p, (PowerExtension.realWithHeads E).pow ((PowerExtension.realWithHeads E).pow |v| κ⁻¹) p = (PowerExtension.realWithHeads E).pow |v| (κ⁻¹ * p) := fun p => (PowersOfPowerMultiplyAt.real a0 κ⁻¹ p).2
  have T1 : (PowerExtension.realWithHeads E).pow ((PowerExtension.realWithHeads E).pow |v| κ⁻¹) κ = |v| := by rw [T, inv_mul_cancel₀ k0]; exact L.pow.pow_one _
  have T2 : (PowerExtension.realWithHeads E).pow ((PowerExtension.realWithHeads E).pow |v| κ⁻¹) (κ + -1) = |v| * ((PowerExtension.realWithHeads E).pow |v| κ⁻¹)⁻¹ := by
    rw [L.pow.pow_eq_pow_mul_zpow (p := κ) (q := κ + -1) (-1) Y0.ne' (by push_cast; rfl), T1, zpow_neg_one]
  have hd := hasStrictDerivAt_abs_pow (r := κ⁻¹) v0
  simp only [T1, T2]
  have hC := hs'
  have e2 : b * (PowerExtension.realWithHeads E).pow |c| (q₀ : ℝ) * (PowerExtension.realWithHeads E).pow |v| ((q₀ : ℝ) * q) = b * (PowerExtension.realWithHeads E).pow (c * (PowerExtension.realWithHeads E).pow v q) (q₀ : ℝ) := by rw [e]; ring
  refine ⟨⟨?_, hd, ?_⟩, ⟨?_, hC⟩, ?_, ?_⟩
  · simp only [ab, ac, e2, h3, a0.ne', v0, yd, k0, Y0.ne', not_false_eq_true, and_self, or_true]
  · simp only [ab, ac, e2, h3, a0.ne', v0, yd, k0, Y0.ne', mul_eq_zero, inv_eq_zero, or_false, not_false_eq_true]
  · simp only [ab, ac, e2, h3, a0.ne', v0, yd, k0, Y0.ne', not_false_eq_true, and_self, or_true]
  · simp only [ab, ac, e2, h3, a0.ne', v0, yd, k0, Y0.ne', not_false_eq_true, and_self, or_true]
  · rw [e2, ← hC]
    generalize (PowerExtension.realWithHeads E).pow (a + _) p = X
    generalize (PowerExtension.realWithHeads E).pow |v| κ⁻¹ = Y at Y0 ⊢
    have Y1 := Y0.ne'
    have a1 := a0.ne'
    generalize |v| = w at a1 ⊢
    field_simp

theorem rubi01_01_03_01UnreleasedRule065BinomialPowerSubstitutionAbsoluteValueForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_01UnreleasedRule065BinomialPowerSubstitutionAbsoluteValueForm.heads rubi01_01_03_01UnreleasedRule065BinomialPowerSubstitutionAbsoluteValueForm .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_01UnreleasedRule065BinomialPowerSubstitutionAbsoluteValueForm.heads, Heads.denominator], fun E hE => ?_⟩
  refine (InterpretationLaws.realWithHeads E).substitution_holds_with_locally_constant_factor (fun _ => True) (by decide) (fun ρ h => ⟨((InterpretationLaws.realWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩)
    (fun ρ => ((InterpretationLaws.realWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).1) fun env hc t hF => ?_
  have L := InterpretationLaws.realWithHeads E
  simp only [rubi01_01_03_01UnreleasedRule065BinomialPowerSubstitutionAbsoluteValueForm] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p, env "q" = q at hc hF ⊢
  simp only [withHeadInterpretation_abs, withHeadInterpretation_abs_defined] at hF ⊢
  obtain ⟨⟨q₀, rfl⟩, hn⟩ := hc
  obtain ⟨n1, n2⟩ : (FieldInterpretation.real.withHeadInterpretation E).ext.headDefined ⟨"rubi1", "Denominator"⟩ [(q₀ : ℝ)] ∧
      (FieldInterpretation.real.withHeadInterpretation E).ext.head ⟨"rubi1", "Denominator"⟩ [(q₀ : ℝ)] = q₀.den := by
    obtain ⟨h₁, h₂⟩ := hE Heads.denominator (by simp [rubi01_01_03_01UnreleasedRule065BinomialPowerSubstitutionAbsoluteValueForm.heads]) _ rfl [(q₀ : ℝ)]
    exact ⟨h₂.2 ⟨q₀, rfl⟩, h₁.trans (by simp [Heads.ratValue?_cast])⟩
  simp only [n1, n2, one_mul] at hF ⊢
  have k0 : (q₀.den : ℝ) ≠ 0 := Nat.cast_ne_zero.2 q₀.den_ne_zero
  generalize (q₀.den : ℝ) = κ at k0 ⊢
  have t0 : t ≠ 0 := by
    obtain ⟨⟨h1, h2⟩, h3⟩ := hF.self_of_nhds
    exact L.pow.ne_zero _ _ h1
  obtain ⟨s, s0, hs⟩ := exists_ne_zero_eventually_abs_eq_mul (U := fun v => v) continuousAt_id t0
  refine ⟨s⁻¹, fun v => κ⁻¹ * (PowerExtension.realWithHeads E).pow |v| κ⁻¹ * v⁻¹, ?_⟩
  filter_upwards [hF, hs, eventually_ne_nhds t0] with v ⟨⟨h1, h2⟩, h3⟩ hs v0
  obtain ⟨c0, -, e⟩ := mul_pow_pow_eq_abs_of_not_int hn h1 h2
  change (PowerExtension.realWithHeads E).pow (c * (PowerExtension.realWithHeads E).pow v q) (q₀ : ℝ) = (PowerExtension.realWithHeads E).pow |c| (q₀ : ℝ) * (PowerExtension.realWithHeads E).pow |v| ((q₀ : ℝ) * q) at e
  have a0 := abs_pos.2 v0
  have ab : ∀ p, (PowerExtension.realWithHeads E).powDefined |v| p := fun p => .inl a0
  have ac : ∀ p, (PowerExtension.realWithHeads E).powDefined |c| p := fun p => .inl (abs_pos.2 c0)
  have hs' : v * |v|⁻¹ = s⁻¹ := by rw [hs]; field_simp
  have Y0 : 0 < (PowerExtension.realWithHeads E).pow |v| κ⁻¹ := Real.rpow_pos_of_pos a0 _
  have yd : ∀ p, (PowerExtension.realWithHeads E).powDefined ((PowerExtension.realWithHeads E).pow |v| κ⁻¹) p := fun p => .inl Y0
  have T : ∀ p, (PowerExtension.realWithHeads E).pow ((PowerExtension.realWithHeads E).pow |v| κ⁻¹) p = (PowerExtension.realWithHeads E).pow |v| (κ⁻¹ * p) := fun p => (PowersOfPowerMultiplyAt.real a0 κ⁻¹ p).2
  have T1 : (PowerExtension.realWithHeads E).pow ((PowerExtension.realWithHeads E).pow |v| κ⁻¹) κ = |v| := by rw [T, inv_mul_cancel₀ k0]; exact L.pow.pow_one _
  have T2 : (PowerExtension.realWithHeads E).pow ((PowerExtension.realWithHeads E).pow |v| κ⁻¹) (κ + -1) = |v| * ((PowerExtension.realWithHeads E).pow |v| κ⁻¹)⁻¹ := by
    rw [L.pow.pow_eq_pow_mul_zpow (p := κ) (q := κ + -1) (-1) Y0.ne' (by push_cast; rfl), T1, zpow_neg_one]
  have hd := hasStrictDerivAt_abs_pow (r := κ⁻¹) v0
  simp only [T1, T2]
  have hC := hs'
  have e2 : b * (PowerExtension.realWithHeads E).pow |c| (q₀ : ℝ) * (PowerExtension.realWithHeads E).pow |v| ((q₀ : ℝ) * q) = b * (PowerExtension.realWithHeads E).pow (c * (PowerExtension.realWithHeads E).pow v q) (q₀ : ℝ) := by rw [e]; ring
  refine ⟨⟨?_, hd, ?_⟩, ⟨?_, hC⟩, ?_, ?_⟩
  · simp only [ab, ac, e2, h3, a0.ne', v0, yd, k0, Y0.ne', not_false_eq_true, and_self, or_true]
  · simp only [ab, ac, e2, h3, a0.ne', v0, yd, k0, Y0.ne', mul_eq_zero, inv_eq_zero, or_false, not_false_eq_true]
  · simp only [ab, ac, e2, h3, a0.ne', v0, yd, k0, Y0.ne', not_false_eq_true, and_self, or_true]
  · simp only [ab, ac, e2, h3, a0.ne', v0, yd, k0, Y0.ne', not_false_eq_true, and_self, or_true]
  · rw [e2, ← hC]
    generalize (PowerExtension.realWithHeads E).pow (a + _) p = X
    generalize (PowerExtension.realWithHeads E).pow |v| κ⁻¹ = Y at Y0 ⊢
    have Y1 := Y0.ne'
    have a1 := a0.ne'
    generalize |v| = w at a1 ⊢
    field_simp

end OSR.Rubi
