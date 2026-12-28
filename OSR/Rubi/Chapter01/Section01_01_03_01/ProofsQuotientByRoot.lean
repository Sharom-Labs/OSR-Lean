module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_01.StatedQuotientByRoot
public import OSR.Rubi.Chapter01.Section01_01_03_01.StatedRules001To056AndVersion4_16Rules002To052
public import OSR.Rubi.Chapter01.Section01_01_03_01.StatedRules003To057AndUnreleasedRule066AndVersion4_16Rules007To011
public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.LocallyConstantFactor
public import OSR.Toolkit.PowerIdentities
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.LocalSubstitution
import OSR.Toolkit.LocallyConstantBases
import OSR.Toolkit.QuotientByRoot
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-!
# Rubi section 1.1.3.1: x over a root

Rules with `y = x^(n/k)/D^(1/k)`, by `InterpretationLaws.substitution_holds_with_locally_constant_factor`.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi01_01_03_01Rule033BinomialPowerSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (O : InterpretationLawsNearPoint I P)
    (J : PowerIdentities I P) (T : NonintegerPowerImpliesAllPowers P) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_01_03_01Rule033BinomialPowerSubstitution.conditions rubi01_01_03_01Rule033BinomialPowerSubstitution.body rubi01_01_03_01Rule033BinomialPowerSubstitution.result rubi01_01_03_01Rule033BinomialPowerSubstitution.integrals rubi01_01_03_01Rule033BinomialPowerSubstitution.substs := by
  refine L.substitution_holds_with_locally_constant_factor (fun _ => True) (by decide) (fun ρ h => ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩) (fun ρ => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1)
    fun env hc t hF => ?_
  simp only [rubi01_01_03_01Rule033BinomialPowerSubstitution] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "p" = p, env "n" = n at hc hF ⊢
  obtain ⟨⟨z, rfl⟩, hp, ⟨n0, hs⟩, a0⟩ := hc
  have z0 : z ≠ 0 := by rintro rfl; exact n0 (by simp)
  simp only [L.pow.pow_int, one_mul] at hF hs ⊢
  refine ⟨P.pow a (p + (z : 𝕜)⁻¹), fun v => a * (P.pow (a + b * v ^ z) (z : 𝕜)⁻¹)⁻¹ * (a + b * v ^ z)⁻¹, ?_⟩
  filter_upwards [hF] with v hv
  have h0 : P.powDefined (a + b * v ^ z) p := by simp only [hv]
  have h1 := T (z : 𝕜)⁻¹ h0 hp
  have hv0 : v ≠ 0 ∨ 0 ≤ (z : ℤ) := .inl (L.pow.ne_zero v (z : 𝕜) (by simp only [hv]))
  have h2 := L.over_root (a := a) (b := b) (z := z) z0 hv0 (by exact h1)
  have h3 := L.over_root_integrand O J (z := z) (j := 0) (s := (p + (z : 𝕜)⁻¹)) z0 a0 hv0
    (by exact h0) (by exact h1) (by push_cast; ring) (.inl hs)
  dsimp only at h3
  simp only [zpow_zero, one_mul] at h3
  obtain ⟨D0, R0, -, d1⟩ := h2
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := h3
  have y0 : ∀ k : ℤ, v ≠ 0 → P.powDefined (v * (P.pow (a + b * v ^ z) (z : 𝕜)⁻¹)⁻¹) (k : 𝕜) := fun k v0 =>
    L.pow.int_defined _ k (mul_ne_zero v0 (inv_ne_zero R0))
  simp only [c5]
  refine ⟨⟨?_, d1, mul_ne_zero (mul_ne_zero a0 (inv_ne_zero R0)) (inv_ne_zero D0)⟩, ?_, ?_, c8⟩
  all_goals simp only [hv, h1, R0, c1, c6, c7, n0, y0 z (L.pow.ne_zero v (z : 𝕜) (by simp only [hv])), not_false_eq_true, and_self, or_true]

theorem rubi01_01_03_01Rule033BinomialPowerSubstitution_holds_real : rubi01_01_03_01Rule033BinomialPowerSubstitution.HoldsForAllExponents .real := rubi01_01_03_01Rule033BinomialPowerSubstitution_holds_of_laws InterpretationLaws.real .real .real NonintegerPowerImpliesAllPowers.real

theorem rubi01_01_03_01Rule033BinomialPowerSubstitution_holds_complex : rubi01_01_03_01Rule033BinomialPowerSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_03_01Rule033BinomialPowerSubstitution_holds_of_laws InterpretationLaws.complex .complex .complex NonintegerPowerImpliesAllPowers.complex

theorem rubi01_01_03_01Rule034BinomialPowerSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (O : InterpretationLawsNearPoint I P)
    (J : PowerIdentities I P) (T : NonintegerPowerImpliesAllPowers P) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_01_03_01Rule034BinomialPowerSubstitution.conditions rubi01_01_03_01Rule034BinomialPowerSubstitution.body rubi01_01_03_01Rule034BinomialPowerSubstitution.result rubi01_01_03_01Rule034BinomialPowerSubstitution.integrals rubi01_01_03_01Rule034BinomialPowerSubstitution.substs := by
  refine L.substitution_holds_with_locally_constant_factor (fun _ => True) (by decide) (fun ρ h => ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩) (fun ρ => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1)
    fun env hc t hF => ?_
  simp only [rubi01_01_03_01Rule034BinomialPowerSubstitution] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "p" = p, env "n" = n at hc hF ⊢
  obtain ⟨⟨z, rfl⟩, hp, hs, n0, a0⟩ := hc
  have z0 : z ≠ 0 := by rintro rfl; exact n0 (by simp)
  simp only [L.pow.pow_int, one_mul] at hF hs ⊢
  refine ⟨P.pow a (p + (z : 𝕜)⁻¹), fun v => a * (P.pow (a + b * v ^ z) (z : 𝕜)⁻¹)⁻¹ * (a + b * v ^ z)⁻¹, ?_⟩
  filter_upwards [hF] with v hv
  have h0 : P.powDefined (a + b * v ^ z) p := by simp only [hv]
  have h1 := T (z : 𝕜)⁻¹ h0 hp
  have hv0 : v ≠ 0 ∨ 0 ≤ (z : ℤ) := .inl (L.pow.ne_zero v (z : 𝕜) (by simp only [hv]))
  have h2 := L.over_root (a := a) (b := b) (z := z) z0 hv0 (by exact h1)
  have h3 := L.over_root_integrand O J (z := z) (j := 0) (s := (p + (z : 𝕜)⁻¹)) z0 a0 hv0
    (by exact h0) (by exact h1) (by push_cast; ring) (hs.imp_left (·.2))
  dsimp only at h3
  simp only [zpow_zero, one_mul] at h3
  obtain ⟨D0, R0, -, d1⟩ := h2
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := h3
  have y0 : ∀ k : ℤ, v ≠ 0 → P.powDefined (v * (P.pow (a + b * v ^ z) (z : 𝕜)⁻¹)⁻¹) (k : 𝕜) := fun k v0 =>
    L.pow.int_defined _ k (mul_ne_zero v0 (inv_ne_zero R0))
  simp only [c5]
  refine ⟨⟨?_, d1, mul_ne_zero (mul_ne_zero a0 (inv_ne_zero R0)) (inv_ne_zero D0)⟩, ?_, ?_, c8⟩
  all_goals simp only [hv, h1, R0, D0, c2, c3, c4, c6, c7, n0, y0 z (L.pow.ne_zero v (z : 𝕜) (by simp only [hv])), not_false_eq_true, and_self, or_true]

theorem rubi01_01_03_01Rule034BinomialPowerSubstitution_holds_real : rubi01_01_03_01Rule034BinomialPowerSubstitution.HoldsForAllExponents .real := rubi01_01_03_01Rule034BinomialPowerSubstitution_holds_of_laws InterpretationLaws.real .real .real NonintegerPowerImpliesAllPowers.real

theorem rubi01_01_03_01Rule034BinomialPowerSubstitution_holds_complex : rubi01_01_03_01Rule034BinomialPowerSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_03_01Rule034BinomialPowerSubstitution_holds_of_laws InterpretationLaws.complex .complex .complex NonintegerPowerImpliesAllPowers.complex

theorem rubi01_01_03_01Rule034BinomialPowerSubstitutionAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_01Rule034BinomialPowerSubstitutionAwayFromBranchCuts.heads rubi01_01_03_01Rule034BinomialPowerSubstitutionAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_substitution_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_01_03_01Rule034BinomialPowerSubstitutionAwayFromBranchCuts.heads]) (fun E => ?_) fun E => ?_
  · refine branchCutsAreThin_of_condition_near (.ne (.var "b") (.int 0)) (branchCutsAreThin_of_varying_bases fun env hc t _ hF e he => ?_)
      fun env hc hb v hF e he => ?_
    · obtain rfl := List.mem_singleton.1 he
      refine hasNonzeroDerivativeNear_of_varying_base _ hc (by decide) (hF.mono fun v hv => ?_)
      simp only [rubi01_01_03_01Rule034BinomialPowerSubstitutionAwayFromBranchCuts, rubi01_01_03_01Rule034BinomialPowerSubstitution] at hv ⊢
      read_rule at hv ⊢
      exact ⟨hv.1, ((InterpretationLaws.complexWithHeads E).pow.ne_zero _ _ hv.2)⟩
    · obtain rfl := List.mem_singleton.1 he
      simp only [rubi01_01_03_01Rule034BinomialPowerSubstitutionAwayFromBranchCuts, rubi01_01_03_01Rule034BinomialPowerSubstitution] at hc hb hF ⊢
      read_rule at hc hb hF ⊢
      have D0 := (InterpretationLaws.complexWithHeads E).pow.ne_zero _ _ hF.2
      have b0 : env "b" = 0 := not_not.1 hb
      simp only [b0, zero_mul, add_zero] at D0 ⊢
      rw [mul_inv_cancel₀ D0]
      exact ⟨⟨hF.1, D0⟩, Complex.one_mem_slitPlane⟩
  refine (InterpretationLaws.complexWithHeads E).substitution_holds_with_locally_constant_factor _ (by decide) (fun ρ h => termIsDefined_and_mem_slitPlane_of_undefinedOnBranchCutsOf E _ _ ρ h) (fun ρ => ?_) fun env hc t hF => ?_
  · rw [evalWithPowers_undefinedOnBranchCutsOf, ((InterpretationLaws.complexWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
  have L := InterpretationLaws.complexWithHeads E
  simp only [rubi01_01_03_01Rule034BinomialPowerSubstitutionAwayFromBranchCuts, rubi01_01_03_01Rule034BinomialPowerSubstitution] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "p" = p, env "n" = n at hc hF ⊢
  obtain ⟨⟨z, rfl⟩, hp, n0, a0⟩ := hc
  have z0 : z ≠ 0 := by rintro rfl; exact n0 (by simp)
  simp only [L.pow.pow_int, one_mul] at hF ⊢
  have key : ∀ᶠ v in 𝓝 t, (PowerExtension.complexWithHeads E).powDefined (a + b * v ^ z) p ∧ (PowerExtension.complexWithHeads E).powDefined (a + b * v ^ z) (z : ℂ)⁻¹ ∧
      (v ≠ 0 ∨ 0 ≤ (z : ℤ)) ∧ (PowerExtension.complexWithHeads E).powDefined (a + b * v ^ z) (p + (z : ℂ)⁻¹) := by
    filter_upwards [hF] with v hv
    have h0 : (PowerExtension.complexWithHeads E).powDefined (a + b * v ^ z) p := by simp only [hv]
    have h1 := NonintegerPowerImpliesAllPowers.complexWithHeads E (z : ℂ)⁻¹ h0 hp
    exact ⟨h0, h1, .inl (L.pow.ne_zero v (z : ℂ) (by simp only [hv])), NonintegerPowerImpliesAllPowers.complexWithHeads E (p + (z : ℂ)⁻¹) h0 hp⟩
  obtain ⟨C, hC⟩ := exists_eventually_div_pow_mul_pow_eq_complex E (D := fun v => a + b * v ^ z) (a := a) (s := (p + (z : ℂ)⁻¹)) (((continuousAt_zpow₀ t z (key.self_of_nhds.2.2.1)).const_mul b).const_add a)
    (by filter_upwards [hF, key] with v h1 h2 using ⟨h2.2.2.2, h1.2⟩)
  refine ⟨C, fun v => a * ((PowerExtension.complexWithHeads E).pow (a + b * v ^ z) (z : ℂ)⁻¹)⁻¹ * (a + b * v ^ z)⁻¹, ?_⟩
  filter_upwards [hF, key, hC] with v hv ⟨h0, h1, hv0, hs⟩ ⟨c1, c2, c3⟩
  have h2 := L.over_root (a := a) (b := b) (z := z) z0 hv0 (by exact h1)
  have h3 := L.over_root_factor (z := z) (j := 0) (s := (p + (z : ℂ)⁻¹)) z0 a0 c2 hv0
    (by exact h0) (by exact h1) (by push_cast; ring)
  simp only [zpow_zero, one_mul] at h3
  obtain ⟨D0, R0, -, d1⟩ := h2
  obtain ⟨-, c5, c8⟩ := h3
  have aD : a * (a + b * v ^ z)⁻¹ ≠ 0 := mul_ne_zero a0 (inv_ne_zero D0)
  have y0 : ∀ k : ℤ, v ≠ 0 → (PowerExtension.complexWithHeads E).powDefined (v * ((PowerExtension.complexWithHeads E).pow (a + b * v ^ z) (z : ℂ)⁻¹)⁻¹) (k : ℂ) := fun k v0 =>
    L.pow.int_defined _ k (mul_ne_zero v0 (inv_ne_zero R0))
  have w4 : (PowerExtension.complexWithHeads E).powDefined (a * (a + b * v ^ z)⁻¹) ((p + (z : ℂ)⁻¹) + 1) := L.pow.defined_of_eq_add_int 1 c1 (by push_cast; ring)
  have w5 : (PowerExtension.complexWithHeads E).pow (a * (a + b * v ^ z)⁻¹) ((p + (z : ℂ)⁻¹) + 1) = a * (a + b * v ^ z)⁻¹ * (PowerExtension.complexWithHeads E).pow (a * (a + b * v ^ z)⁻¹) (p + (z : ℂ)⁻¹) := by
    rw [L.pow.pow_eq_pow_mul_zpow (p := (p + (z : ℂ)⁻¹)) 1 aD (by push_cast; ring), zpow_one, mul_comm]
  have w6 := L.alg.ne_zero _ _ w4
  simp only [c5]
  refine ⟨⟨?_, d1, mul_ne_zero (mul_ne_zero a0 (inv_ne_zero R0)) (inv_ne_zero D0)⟩, ?_, ?_, ?_⟩
  on_goal 4 => rw [w5, ← c3]; exact c8
  all_goals simp only [h1, hs, R0, D0, c1, c3, w4, w6, hv, n0, y0 z (L.pow.ne_zero v (z : ℂ) (by simp only [hv])), not_false_eq_true, and_self, or_true]

theorem rubi01_01_03_01Rule034BinomialPowerSubstitutionAbsoluteValueForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_01Rule034BinomialPowerSubstitutionAbsoluteValueForm.heads rubi01_01_03_01Rule034BinomialPowerSubstitutionAbsoluteValueForm .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_01Rule034BinomialPowerSubstitutionAbsoluteValueForm.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).substitution_holds_with_locally_constant_factor (fun _ => True) (by decide) (fun ρ h => ⟨((InterpretationLaws.realWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩)
    (fun ρ => ((InterpretationLaws.realWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).1) fun env hc t hF => ?_
  have L := InterpretationLaws.realWithHeads E
  simp only [rubi01_01_03_01Rule034BinomialPowerSubstitutionAbsoluteValueForm, rubi01_01_03_01Rule034BinomialPowerSubstitution] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "p" = p, env "n" = n at hc hF ⊢
  obtain ⟨⟨z, rfl⟩, hp, n0, a0⟩ := hc
  have z0 : z ≠ 0 := by rintro rfl; exact n0 (by simp)
  simp only [L.pow.pow_int, one_mul, withHeadInterpretation_abs, withHeadInterpretation_abs_defined] at hF ⊢
  have key : ∀ᶠ v in 𝓝 t, (PowerExtension.realWithHeads E).powDefined (a + b * v ^ z) p ∧ (PowerExtension.realWithHeads E).powDefined (a + b * v ^ z) (z : ℝ)⁻¹ ∧
      (v ≠ 0 ∨ 0 ≤ (z : ℤ)) ∧ (PowerExtension.realWithHeads E).powDefined (a + b * v ^ z) (p + (z : ℝ)⁻¹) := by
    filter_upwards [hF] with v hv
    have h0 : (PowerExtension.realWithHeads E).powDefined (a + b * v ^ z) p := by simp only [hv]
    have h1 := NonintegerPowerImpliesAllPowers.realWithHeads E (z : ℝ)⁻¹ h0 hp
    exact ⟨h0, h1, .inl (L.pow.ne_zero v (z : ℝ) (by simp only [hv])), NonintegerPowerImpliesAllPowers.realWithHeads E (p + (z : ℝ)⁻¹) h0 hp⟩
  have hC : ∀ᶠ v in 𝓝 t, (PowerExtension.realWithHeads E).powDefined |a * (a + b * v ^ z)⁻¹| (p + (z : ℝ)⁻¹) ∧ (PowerExtension.realWithHeads E).pow |a * (a + b * v ^ z)⁻¹| (p + (z : ℝ)⁻¹) ≠ 0 ∧
      (PowerExtension.realWithHeads E).pow |a * (a + b * v ^ z)⁻¹| (p + (z : ℝ)⁻¹) * (PowerExtension.realWithHeads E).pow (a + b * v ^ z) (p + (z : ℝ)⁻¹) = |a| ^ (p + (z : ℝ)⁻¹) := by
    filter_upwards [key] with v hv
    exact abs_div_pow_mul_pow_real E a0 (hv.1.resolve_right fun h => hp h.2)
  refine ⟨|a| ^ (p + (z : ℝ)⁻¹), fun v => a * ((PowerExtension.realWithHeads E).pow (a + b * v ^ z) (z : ℝ)⁻¹)⁻¹ * (a + b * v ^ z)⁻¹, ?_⟩
  filter_upwards [hF, key, hC] with v hv ⟨h0, h1, hv0, hs⟩ ⟨c1, c2, c3⟩
  have h2 := L.over_root (a := a) (b := b) (z := z) z0 hv0 (by exact h1)
  have h3 := L.over_root_factor (z := z) (j := 0) (s := (p + (z : ℝ)⁻¹)) z0 a0 c2 hv0
    (by exact h0) (by exact h1) (by push_cast; ring)
  simp only [zpow_zero, one_mul] at h3
  obtain ⟨D0, R0, -, d1⟩ := h2
  obtain ⟨-, c5, c8⟩ := h3
  have aD : a * (a + b * v ^ z)⁻¹ ≠ 0 := mul_ne_zero a0 (inv_ne_zero D0)
  have y0 : ∀ k : ℤ, v ≠ 0 → (PowerExtension.realWithHeads E).powDefined (v * ((PowerExtension.realWithHeads E).pow (a + b * v ^ z) (z : ℝ)⁻¹)⁻¹) (k : ℝ) := fun k v0 =>
    L.pow.int_defined _ k (mul_ne_zero v0 (inv_ne_zero R0))
  simp only [c5]
  refine ⟨⟨?_, d1, mul_ne_zero (mul_ne_zero a0 (inv_ne_zero R0)) (inv_ne_zero D0)⟩, ?_, ?_, ?_⟩
  on_goal 4 => rw [← c3]; exact c8
  all_goals simp only [h1, hs, R0, D0, c1, c3, c2, aD, mul_eq_zero, hv, n0, y0 z (L.pow.ne_zero v (z : ℝ) (by simp only [hv])), not_false_eq_true, and_self, or_true, or_self]

end OSR.Rubi
