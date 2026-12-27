module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_02.StatedQuotientByRoot
public import OSR.Rubi.Chapter01.Section01_01_03_02.StatedRules001To113
public import OSR.Rubi.Chapter01.Section01_01_03_02.StatedRules002To112AndUnreleasedRules107To108
public import OSR.Rubi.Chapter01.Section01_01_03_02.StatedRules010To105AndVersion4_16Rules074To075
public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.LocallyConstantFactor
public import OSR.Toolkit.PowerIdentities
public import OSR.Toolkit.RootSubstitution
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.LocalSubstitution
import OSR.Toolkit.LocallyConstantBases
import OSR.Toolkit.MonomialOverRoot
import OSR.Toolkit.QuotientByRoot
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-!
# Rubi section 1.1.3.2: x over a root

Rules with `y = x^(n/k)/D^(1/k)`, by `InterpretationLaws.substitution_holds_with_locally_constant_factor`.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi01_01_03_02Rule069XPowerTimesBinomialPowerSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (O : InterpretationLawsNearPoint I P)
    (J : PowerIdentities I P) (T : NonintegerPowerImpliesAllPowers P) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_01_03_02Rule069XPowerTimesBinomialPowerSubstitution.conditions rubi01_01_03_02Rule069XPowerTimesBinomialPowerSubstitution.body rubi01_01_03_02Rule069XPowerTimesBinomialPowerSubstitution.result rubi01_01_03_02Rule069XPowerTimesBinomialPowerSubstitution.integrals rubi01_01_03_02Rule069XPowerTimesBinomialPowerSubstitution.substs := by
  refine L.substitution_holds_with_locally_constant_factor (fun _ => True) (by decide) (fun ρ h => ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩) (fun ρ => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1)
    fun env hc t hF => ?_
  simp only [rubi01_01_03_02Rule069XPowerTimesBinomialPowerSubstitution] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "p" = p, env "n" = n, env "m" = m at hc hF ⊢
  obtain ⟨⟨z, rfl⟩, hp, ⟨j, rfl⟩, ⟨n0, hs⟩, a0⟩ := hc
  have z0 : z ≠ 0 := by rintro rfl; exact n0 (by simp)
  simp only [L.pow.pow_int, one_mul] at hF hs ⊢
  refine ⟨P.pow a (p + ((j : 𝕜) + 1) * (z : 𝕜)⁻¹), fun v => a * (P.pow (a + b * v ^ z) (z : 𝕜)⁻¹)⁻¹ * (a + b * v ^ z)⁻¹, ?_⟩
  filter_upwards [hF] with v hv
  have h0 : P.powDefined (a + b * v ^ z) p := by simp only [hv]
  have h1 := T (z : 𝕜)⁻¹ h0 hp
  have hv0 : v ≠ 0 ∨ 0 ≤ (z : ℤ) := .inl (L.pow.ne_zero v (z : 𝕜) (by simp only [hv]))
  have h2 := L.over_root (a := a) (b := b) (z := z) z0 hv0 (by exact h1)
  have h3 := L.over_root_integrand O J (z := z) (j := j) (s := (p + ((j : 𝕜) + 1) * (z : 𝕜)⁻¹)) z0 a0 hv0
    (by exact h0) (by exact h1) (by push_cast; ring) (.inl hs)
  dsimp only at h3
  obtain ⟨D0, R0, -, d1⟩ := h2
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := h3
  have y0 : ∀ k : ℤ, v ≠ 0 → P.powDefined (v * (P.pow (a + b * v ^ z) (z : 𝕜)⁻¹)⁻¹) (k : 𝕜) := fun k v0 =>
    L.pow.int_defined _ k (mul_ne_zero v0 (inv_ne_zero R0))
  have v0 := fun h : P.powDefined v (j : 𝕜) => L.pow.ne_zero _ _ h
  simp only [c5]
  refine ⟨⟨?_, d1, mul_ne_zero (mul_ne_zero a0 (inv_ne_zero R0)) (inv_ne_zero D0)⟩, ?_, ?_, c8⟩
  all_goals simp only [hv, h1, R0, c1, c6, c7, n0, y0 z (L.pow.ne_zero v (z : 𝕜) (by simp only [hv])), y0 j (v0 (by simp only [hv])), not_false_eq_true, and_self, or_true]

theorem rubi01_01_03_02Rule069XPowerTimesBinomialPowerSubstitution_holds_real : rubi01_01_03_02Rule069XPowerTimesBinomialPowerSubstitution.HoldsForAllExponents .real := rubi01_01_03_02Rule069XPowerTimesBinomialPowerSubstitution_holds_of_laws InterpretationLaws.real .real .real NonintegerPowerImpliesAllPowers.real

theorem rubi01_01_03_02Rule069XPowerTimesBinomialPowerSubstitution_holds_complex : rubi01_01_03_02Rule069XPowerTimesBinomialPowerSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_03_02Rule069XPowerTimesBinomialPowerSubstitution_holds_of_laws InterpretationLaws.complex .complex .complex NonintegerPowerImpliesAllPowers.complex

theorem rubi01_01_03_02Rule071XPowerTimesBinomialPowerSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (O : InterpretationLawsNearPoint I P)
    (J : PowerIdentities I P) (T : NonintegerPowerImpliesAllPowers P) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_01_03_02Rule071XPowerTimesBinomialPowerSubstitution.conditions rubi01_01_03_02Rule071XPowerTimesBinomialPowerSubstitution.body rubi01_01_03_02Rule071XPowerTimesBinomialPowerSubstitution.result rubi01_01_03_02Rule071XPowerTimesBinomialPowerSubstitution.integrals rubi01_01_03_02Rule071XPowerTimesBinomialPowerSubstitution.substs := by
  refine L.substitution_holds_with_locally_constant_factor (fun _ => True) (by decide) (fun ρ h => ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩) (fun ρ => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1)
    fun env hc t hF => ?_
  simp only [rubi01_01_03_02Rule071XPowerTimesBinomialPowerSubstitution] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "p" = p, env "n" = n, env "m" = m at hc hF ⊢
  obtain ⟨⟨z, rfl⟩, hp, ⟨j, rfl⟩, hs, n0, a0⟩ := hc
  have z0 : z ≠ 0 := by rintro rfl; exact n0 (by simp)
  simp only [L.pow.pow_int, one_mul] at hF hs ⊢
  refine ⟨P.pow a (p + ((j : 𝕜) + 1) * (z : 𝕜)⁻¹), fun v => a * (P.pow (a + b * v ^ z) (z : 𝕜)⁻¹)⁻¹ * (a + b * v ^ z)⁻¹, ?_⟩
  filter_upwards [hF] with v hv
  have h0 : P.powDefined (a + b * v ^ z) p := by simp only [hv]
  have h1 := T (z : 𝕜)⁻¹ h0 hp
  have hv0 : v ≠ 0 ∨ 0 ≤ (z : ℤ) := .inl (L.pow.ne_zero v (z : 𝕜) (by simp only [hv]))
  have h2 := L.over_root (a := a) (b := b) (z := z) z0 hv0 (by exact h1)
  have h3 := L.over_root_integrand O J (z := z) (j := j) (s := (p + ((j : 𝕜) + 1) * (z : 𝕜)⁻¹)) z0 a0 hv0
    (by exact h0) (by exact h1) (by push_cast; ring) (hs.imp_left (·.2))
  dsimp only at h3
  obtain ⟨D0, R0, -, d1⟩ := h2
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := h3
  have y0 : ∀ k : ℤ, v ≠ 0 → P.powDefined (v * (P.pow (a + b * v ^ z) (z : 𝕜)⁻¹)⁻¹) (k : 𝕜) := fun k v0 =>
    L.pow.int_defined _ k (mul_ne_zero v0 (inv_ne_zero R0))
  have v0 := fun h : P.powDefined v (j : 𝕜) => L.pow.ne_zero _ _ h
  simp only [c5]
  refine ⟨⟨?_, d1, mul_ne_zero (mul_ne_zero a0 (inv_ne_zero R0)) (inv_ne_zero D0)⟩, ?_, ?_, c8⟩
  all_goals simp only [hv, h1, R0, D0, c2, c3, c4, c6, c7, n0, y0 z (L.pow.ne_zero v (z : 𝕜) (by simp only [hv])), y0 j (v0 (by simp only [hv])), not_false_eq_true, and_self, or_true]

theorem rubi01_01_03_02Rule071XPowerTimesBinomialPowerSubstitution_holds_real : rubi01_01_03_02Rule071XPowerTimesBinomialPowerSubstitution.HoldsForAllExponents .real := rubi01_01_03_02Rule071XPowerTimesBinomialPowerSubstitution_holds_of_laws InterpretationLaws.real .real .real NonintegerPowerImpliesAllPowers.real

theorem rubi01_01_03_02Rule071XPowerTimesBinomialPowerSubstitution_holds_complex : rubi01_01_03_02Rule071XPowerTimesBinomialPowerSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_03_02Rule071XPowerTimesBinomialPowerSubstitution_holds_of_laws InterpretationLaws.complex .complex .complex NonintegerPowerImpliesAllPowers.complex

theorem rubi01_01_03_02Rule071XPowerTimesBinomialPowerSubstitutionAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule071XPowerTimesBinomialPowerSubstitutionAwayFromBranchCuts.heads rubi01_01_03_02Rule071XPowerTimesBinomialPowerSubstitutionAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_substitution_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule071XPowerTimesBinomialPowerSubstitutionAwayFromBranchCuts.heads]) (fun E => ?_) fun E => ?_
  · refine branchCutsAreThin_of_condition_near (.ne (.var "b") (.int 0)) (branchCutsAreThin_of_varying_bases fun env hc t _ hF e he => ?_)
      fun env hc hb v hF e he => ?_
    · obtain rfl := List.mem_singleton.1 he
      refine hasNonzeroDerivativeNear_of_varying_base _ hc (by decide) (hF.mono fun v hv => ?_)
      simp only [rubi01_01_03_02Rule071XPowerTimesBinomialPowerSubstitutionAwayFromBranchCuts, rubi01_01_03_02Rule071XPowerTimesBinomialPowerSubstitution] at hv ⊢
      read_rule at hv ⊢
      exact ⟨hv.2.1, ((InterpretationLaws.complexWithHeads E).pow.ne_zero _ _ hv.2.2)⟩
    · obtain rfl := List.mem_singleton.1 he
      simp only [rubi01_01_03_02Rule071XPowerTimesBinomialPowerSubstitutionAwayFromBranchCuts, rubi01_01_03_02Rule071XPowerTimesBinomialPowerSubstitution] at hc hb hF ⊢
      read_rule at hc hb hF ⊢
      have D0 := (InterpretationLaws.complexWithHeads E).pow.ne_zero _ _ hF.2.2
      have b0 : env "b" = 0 := not_not.1 hb
      simp only [b0, zero_mul, add_zero] at D0 ⊢
      rw [mul_inv_cancel₀ D0]
      exact ⟨⟨hF.2.1, D0⟩, Complex.one_mem_slitPlane⟩
  refine (InterpretationLaws.complexWithHeads E).substitution_holds_with_locally_constant_factor _ (by decide) (fun ρ h => termIsDefined_and_mem_slitPlane_of_undefinedOnBranchCutsOf E _ _ ρ h) (fun ρ => ?_) fun env hc t hF => ?_
  · rw [evalWithPowers_undefinedOnBranchCutsOf, ((InterpretationLaws.complexWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
  have L := InterpretationLaws.complexWithHeads E
  simp only [rubi01_01_03_02Rule071XPowerTimesBinomialPowerSubstitutionAwayFromBranchCuts, rubi01_01_03_02Rule071XPowerTimesBinomialPowerSubstitution] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "p" = p, env "n" = n, env "m" = m at hc hF ⊢
  obtain ⟨⟨z, rfl⟩, hp, ⟨j, rfl⟩, n0, a0⟩ := hc
  have z0 : z ≠ 0 := by rintro rfl; exact n0 (by simp)
  simp only [L.pow.pow_int, one_mul] at hF ⊢
  have key : ∀ᶠ v in 𝓝 t, (PowerExtension.complexWithHeads E).powDefined (a + b * v ^ z) p ∧ (PowerExtension.complexWithHeads E).powDefined (a + b * v ^ z) (z : ℂ)⁻¹ ∧
      (v ≠ 0 ∨ 0 ≤ (z : ℤ)) ∧ (PowerExtension.complexWithHeads E).powDefined (a + b * v ^ z) (p + ((j : ℂ) + 1) * (z : ℂ)⁻¹) := by
    filter_upwards [hF] with v hv
    have h0 : (PowerExtension.complexWithHeads E).powDefined (a + b * v ^ z) p := by simp only [hv]
    have h1 := NonintegerPowerImpliesAllPowers.complexWithHeads E (z : ℂ)⁻¹ h0 hp
    exact ⟨h0, h1, .inl (L.pow.ne_zero v (z : ℂ) (by simp only [hv])), NonintegerPowerImpliesAllPowers.complexWithHeads E (p + ((j : ℂ) + 1) * (z : ℂ)⁻¹) h0 hp⟩
  obtain ⟨C, hC⟩ := exists_eventually_div_pow_mul_pow_eq_complex E (D := fun v => a + b * v ^ z) (a := a) (s := (p + ((j : ℂ) + 1) * (z : ℂ)⁻¹)) (((continuousAt_zpow₀ t z (key.self_of_nhds.2.2.1)).const_mul b).const_add a)
    (by filter_upwards [hF, key] with v h1 h2 using ⟨h2.2.2.2, h1.2⟩)
  refine ⟨C, fun v => a * ((PowerExtension.complexWithHeads E).pow (a + b * v ^ z) (z : ℂ)⁻¹)⁻¹ * (a + b * v ^ z)⁻¹, ?_⟩
  filter_upwards [hF, key, hC] with v hv ⟨h0, h1, hv0, hs⟩ ⟨c1, c2, c3⟩
  have h2 := L.over_root (a := a) (b := b) (z := z) z0 hv0 (by exact h1)
  have h3 := L.over_root_factor (z := z) (j := j) (s := (p + ((j : ℂ) + 1) * (z : ℂ)⁻¹)) z0 a0 c2 hv0
    (by exact h0) (by exact h1) (by push_cast; ring)
  obtain ⟨D0, R0, -, d1⟩ := h2
  obtain ⟨-, c5, c8⟩ := h3
  have aD : a * (a + b * v ^ z)⁻¹ ≠ 0 := mul_ne_zero a0 (inv_ne_zero D0)
  have y0 : ∀ k : ℤ, v ≠ 0 → (PowerExtension.complexWithHeads E).powDefined (v * ((PowerExtension.complexWithHeads E).pow (a + b * v ^ z) (z : ℂ)⁻¹)⁻¹) (k : ℂ) := fun k v0 =>
    L.pow.int_defined _ k (mul_ne_zero v0 (inv_ne_zero R0))
  have w4 : (PowerExtension.complexWithHeads E).powDefined (a * (a + b * v ^ z)⁻¹) ((p + ((j : ℂ) + 1) * (z : ℂ)⁻¹) + 1) := L.pow.defined_of_eq_add_int 1 c1 (by push_cast; ring)
  have w5 : (PowerExtension.complexWithHeads E).pow (a * (a + b * v ^ z)⁻¹) ((p + ((j : ℂ) + 1) * (z : ℂ)⁻¹) + 1) = a * (a + b * v ^ z)⁻¹ * (PowerExtension.complexWithHeads E).pow (a * (a + b * v ^ z)⁻¹) (p + ((j : ℂ) + 1) * (z : ℂ)⁻¹) := by
    rw [L.pow.pow_eq_pow_mul_zpow (p := (p + ((j : ℂ) + 1) * (z : ℂ)⁻¹)) 1 aD (by push_cast; ring), zpow_one, mul_comm]
  have w6 := L.alg.ne_zero _ _ w4
  simp only [c5]
  refine ⟨⟨?_, d1, mul_ne_zero (mul_ne_zero a0 (inv_ne_zero R0)) (inv_ne_zero D0)⟩, ?_, ?_, ?_⟩
  on_goal 4 => rw [w5, ← c3]; exact c8
  all_goals simp only [h1, hs, R0, D0, c1, c3, w4, w6, hv, n0, y0 z (L.pow.ne_zero v (z : ℂ) (by simp only [hv])), y0 j (L.pow.ne_zero v (j : ℂ) (by simp only [hv])), not_false_eq_true, and_self, or_true]

theorem rubi01_01_03_02Rule071XPowerTimesBinomialPowerSubstitutionAbsoluteValueForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule071XPowerTimesBinomialPowerSubstitutionAbsoluteValueForm.heads rubi01_01_03_02Rule071XPowerTimesBinomialPowerSubstitutionAbsoluteValueForm .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule071XPowerTimesBinomialPowerSubstitutionAbsoluteValueForm.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).substitution_holds_with_locally_constant_factor (fun _ => True) (by decide) (fun ρ h => ⟨((InterpretationLaws.realWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩)
    (fun ρ => ((InterpretationLaws.realWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).1) fun env hc t hF => ?_
  have L := InterpretationLaws.realWithHeads E
  simp only [rubi01_01_03_02Rule071XPowerTimesBinomialPowerSubstitutionAbsoluteValueForm, rubi01_01_03_02Rule071XPowerTimesBinomialPowerSubstitution] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "p" = p, env "n" = n, env "m" = m at hc hF ⊢
  obtain ⟨⟨z, rfl⟩, hp, ⟨j, rfl⟩, n0, a0⟩ := hc
  have z0 : z ≠ 0 := by rintro rfl; exact n0 (by simp)
  simp only [L.pow.pow_int, one_mul, withHeadInterpretation_abs, withHeadInterpretation_abs_defined] at hF ⊢
  have key : ∀ᶠ v in 𝓝 t, (PowerExtension.realWithHeads E).powDefined (a + b * v ^ z) p ∧ (PowerExtension.realWithHeads E).powDefined (a + b * v ^ z) (z : ℝ)⁻¹ ∧
      (v ≠ 0 ∨ 0 ≤ (z : ℤ)) ∧ (PowerExtension.realWithHeads E).powDefined (a + b * v ^ z) (p + ((j : ℝ) + 1) * (z : ℝ)⁻¹) := by
    filter_upwards [hF] with v hv
    have h0 : (PowerExtension.realWithHeads E).powDefined (a + b * v ^ z) p := by simp only [hv]
    have h1 := NonintegerPowerImpliesAllPowers.realWithHeads E (z : ℝ)⁻¹ h0 hp
    exact ⟨h0, h1, .inl (L.pow.ne_zero v (z : ℝ) (by simp only [hv])), NonintegerPowerImpliesAllPowers.realWithHeads E (p + ((j : ℝ) + 1) * (z : ℝ)⁻¹) h0 hp⟩
  have hC : ∀ᶠ v in 𝓝 t, (PowerExtension.realWithHeads E).powDefined |a * (a + b * v ^ z)⁻¹| (p + ((j : ℝ) + 1) * (z : ℝ)⁻¹) ∧ (PowerExtension.realWithHeads E).pow |a * (a + b * v ^ z)⁻¹| (p + ((j : ℝ) + 1) * (z : ℝ)⁻¹) ≠ 0 ∧
      (PowerExtension.realWithHeads E).pow |a * (a + b * v ^ z)⁻¹| (p + ((j : ℝ) + 1) * (z : ℝ)⁻¹) * (PowerExtension.realWithHeads E).pow (a + b * v ^ z) (p + ((j : ℝ) + 1) * (z : ℝ)⁻¹) = |a| ^ (p + ((j : ℝ) + 1) * (z : ℝ)⁻¹) := by
    filter_upwards [key] with v hv
    exact abs_div_pow_mul_pow_real E a0 (hv.1.resolve_right fun h => hp h.2)
  refine ⟨|a| ^ (p + ((j : ℝ) + 1) * (z : ℝ)⁻¹), fun v => a * ((PowerExtension.realWithHeads E).pow (a + b * v ^ z) (z : ℝ)⁻¹)⁻¹ * (a + b * v ^ z)⁻¹, ?_⟩
  filter_upwards [hF, key, hC] with v hv ⟨h0, h1, hv0, hs⟩ ⟨c1, c2, c3⟩
  have h2 := L.over_root (a := a) (b := b) (z := z) z0 hv0 (by exact h1)
  have h3 := L.over_root_factor (z := z) (j := j) (s := (p + ((j : ℝ) + 1) * (z : ℝ)⁻¹)) z0 a0 c2 hv0
    (by exact h0) (by exact h1) (by push_cast; ring)
  obtain ⟨D0, R0, -, d1⟩ := h2
  obtain ⟨-, c5, c8⟩ := h3
  have aD : a * (a + b * v ^ z)⁻¹ ≠ 0 := mul_ne_zero a0 (inv_ne_zero D0)
  have y0 : ∀ k : ℤ, v ≠ 0 → (PowerExtension.realWithHeads E).powDefined (v * ((PowerExtension.realWithHeads E).pow (a + b * v ^ z) (z : ℝ)⁻¹)⁻¹) (k : ℝ) := fun k v0 =>
    L.pow.int_defined _ k (mul_ne_zero v0 (inv_ne_zero R0))
  simp only [c5]
  refine ⟨⟨?_, d1, mul_ne_zero (mul_ne_zero a0 (inv_ne_zero R0)) (inv_ne_zero D0)⟩, ?_, ?_, ?_⟩
  on_goal 4 => rw [← c3]; exact c8
  all_goals simp only [h1, hs, R0, D0, c1, c3, c2, aD, mul_eq_zero, hv, n0, y0 z (L.pow.ne_zero v (z : ℝ) (by simp only [hv])), y0 j (L.pow.ne_zero v (j : ℝ) (by simp only [hv])), not_false_eq_true, and_self, or_true, or_self]

theorem rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitution.conditions rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitution.body rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitution.result rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitution.integrals rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitution.substs := by
  refine L.substitution_holds_with_locally_constant_factor (fun _ => True) (by decide) (fun ρ h => ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩) (fun ρ => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1)
    fun env hc t hF => ?_
  have den : ∀ (A : String → 𝕜) (q₀ : ℚ), A "p" = q₀ → _ := fun A q₀ hq => DenominatorHeadHasItsMeaning.evalWithPowers_denominator_eq_den (P := P) D (A := A) (m := "p") hq
  simp only [rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitution] at hc hF ⊢
  read_rule at hc hF den ⊢
  generalize env "p" = p, env "m" = m, env "a" = a, env "b" = b, env "n" = n at hc hF den ⊢
  obtain ⟨hk, ⟨q₀, hq⟩, ⟨-, s, hs⟩, n0, a0⟩ := hc
  obtain ⟨d1, d2⟩ := den (fun _ => p) q₀ hq
  obtain ⟨k1, -, k2⟩ := hk.resolve_left (fun h => h ⟨q₀, hq⟩)
  simp only [d2] at k2
  simp only [k1, k2, one_mul, mul_one, true_and] at hF ⊢
  have e1 : (q₀.den : 𝕜) * ((m + 1) * n⁻¹) + -1 = (((q₀.den : ℤ) * s - q₀.num - 1 : ℤ) : 𝕜) := by
    have := Rat.cast_def (K := 𝕜) q₀
    have k0 : (q₀.den : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 q₀.den_ne_zero
    push_cast
    rw [← hs, hq, this]
    field_simp
    ring
  have e2 : (s : 𝕜) + 1 = ((s + 1 : ℤ) : 𝕜) := by push_cast; rfl
  have e3 : ∀ u : 𝕜, P.pow u (q₀.den : 𝕜) = u ^ q₀.den := fun u => by simpa using L.pow.pow_int u q₀.den
  simp only [e1, hs, e2, e3, L.pow.pow_int] at hF ⊢
  refine ⟨(q₀.den : 𝕜) * a ^ s * n⁻¹, fun v => n * (q₀.den : 𝕜)⁻¹ * a * (P.pow v (n * (q₀.den : 𝕜)⁻¹) *
    (P.pow (a + b * P.pow v n) (q₀.den : 𝕜)⁻¹)⁻¹) * v⁻¹ *
    (a + b * P.pow v n)⁻¹, ?_⟩
  filter_upwards [hF] with v hv
  have hm : P.powDefined v m := by simp only [hv]
  have hn : P.powDefined v n := by simp only [hv]
  have h1 : P.powDefined (a + b * P.pow v n) p := by simp only [hv]
  have r := L.rootQuotient (b := b) hq n0 a0 hm hn h1 hs
  have r1 := L.alg.root_defined L.pow (hq ▸ h1)
  have w1 := L.pow_div_den_defined_and_pow_eq n0 hm hn (hq ▸ hs)
  have y0 := r.ne_zero
  have aD : a * (a + b * P.pow v n)⁻¹ ≠ 0 :=
    mul_ne_zero r.a0 (inv_ne_zero r.D0)
  have u1 := r.one_sub
  have yd : ∀ z : ℤ, _ := fun z => L.pow.int_defined _ z y0
  have ad : ∀ z : ℤ, _ := fun z => L.pow.int_defined _ z aD
  have a1' := L.pow.int_defined _ s r.a0
  have k3 := yd q₀.den
  rw [Int.cast_natCast] at k3
  have fin := r.integrand (s := s) (j := (q₀.den : ℤ) * s - q₀.num) (e := q₀.num) (by ring)
  have k0 := r.k0
  refine ⟨⟨?_, r.deriv⟩, ?_, ?_, ?_⟩
  on_goal 4 =>
    rw [w1.2.2, mul_inv_cancel_right₀ r.v0, ← L.pow_eq_root_zpow_of_rational hq h1] at fin
    simp only [u1]
    exact fin
  all_goals simp only [hv, h1, r.R0, k0, r.a0, r.N0, y0, aD, a1', yd, ad, k3, u1, r1, w1.1, zpow_ne_zero, ne_eq, not_false_eq_true, and_self, or_true, true_and, and_true]

theorem rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitution.heads rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitution.heads, Heads.denominator], fun E hE =>
    rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitution_holds_of_laws (InterpretationLaws.realWithHeads E) (hE Heads.denominator (by simp [rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitution.heads]) _ rfl)⟩

theorem rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitution.heads rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitution.heads, Heads.denominator], fun E hE =>
    rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitution_holds_of_laws (InterpretationLaws.complexWithHeads E) (hE Heads.denominator (by simp [rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitution.heads]) _ rfl)⟩

theorem rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitution.conditions rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitution.body rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitution.result rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitution.integrals rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitution.substs := by
  refine L.substitution_holds_with_locally_constant_factor (fun _ => True) (by decide) (fun ρ h => ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩) (fun ρ => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1)
    fun env hc t hF => ?_
  have den : ∀ (A : String → 𝕜) (q₀ : ℚ), A "p" = q₀ → _ := fun A q₀ hq => DenominatorHeadHasItsMeaning.evalWithPowers_denominator_eq_den (P := P) D (A := A) (m := "p") hq
  simp only [rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitution] at hc hF ⊢
  read_rule at hc hF den ⊢
  generalize env "p" = p, env "m" = m, env "a1" = a1, env "b1" = b1, env "a2" = a2, env "b2" = b2, env "n" = n at hc hF den ⊢
  obtain ⟨hk, ⟨q₀, hq⟩, ⟨-, s, hs⟩, hab, n0, a10, a20⟩ := hc
  obtain ⟨d1, d2⟩ := den (fun _ => p) q₀ hq
  obtain ⟨k1, -, k2⟩ := hk.resolve_left (fun h => h ⟨q₀, hq⟩)
  simp only [d2] at k2
  simp only [k1, k2, one_mul, mul_one, true_and] at hF ⊢
  have e1 : (q₀.den : 𝕜) * ((m + 1) * (2 * n)⁻¹) + -1 = (((q₀.den : ℤ) * s - q₀.num - 1 : ℤ) : 𝕜) := by
    have := Rat.cast_def (K := 𝕜) q₀
    have k0 : (q₀.den : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 q₀.den_ne_zero
    push_cast
    rw [← hs, hq, this]
    field_simp
    ring
  have e2 : (s : 𝕜) + 1 = ((s + 1 : ℤ) : 𝕜) := by push_cast; rfl
  have e3 : ∀ u : 𝕜, P.pow u (q₀.den : 𝕜) = u ^ q₀.den := fun u => by simpa using L.pow.pow_int u q₀.den
  simp only [e1, hs, e2, e3, L.pow.pow_int] at hF ⊢
  refine ⟨(q₀.den : 𝕜) * (a1 * a2) ^ s * (2 * n)⁻¹, fun v => (2 * n) * (q₀.den : 𝕜)⁻¹ * (a1 * a2) * (P.pow v ((2 * n) * (q₀.den : 𝕜)⁻¹) *
    (P.pow (a1 + b1 * P.pow v n) (q₀.den : 𝕜)⁻¹ * P.pow (a2 + b2 * P.pow v n) (q₀.den : 𝕜)⁻¹)⁻¹) * v⁻¹ *
    ((a1 + b1 * P.pow v n) * (a2 + b2 * P.pow v n))⁻¹, ?_⟩
  filter_upwards [hF] with v hv
  have hm : P.powDefined v m := by simp only [hv]
  have hn : P.powDefined v n := by simp only [hv]
  have h1 : P.powDefined (a1 + b1 * P.pow v n) p := by simp only [hv]
  have h2 := hv.2.2
  have r := L.rootQuotient_pair (b₁ := b1) (b₂ := b2) hq n0 (mul_ne_zero a10 a20) hab hm hn h1 h2 hs
  have r1 := L.alg.root_defined L.pow (hq ▸ h1)
  have r2 := L.alg.root_defined L.pow (hq ▸ h2)
  have w1 := L.pow_div_den_defined_and_pow_eq (n := 2 * n) (mul_ne_zero two_ne_zero n0) hm (by
    have := (L.alg.mul_int _ _ 2 hn).1
    rwa [mul_comm, Int.cast_ofNat] at this) (hq ▸ hs)
  have y0 := r.ne_zero
  have aD : a1 * a2 * ((a1 + b1 * P.pow v n) * (a2 + b2 * P.pow v n))⁻¹ ≠ 0 :=
    mul_ne_zero r.a0 (inv_ne_zero r.D0)
  have u1 := r.one_sub
  have yd : ∀ z : ℤ, _ := fun z => L.pow.int_defined _ z y0
  have ad : ∀ z : ℤ, _ := fun z => L.pow.int_defined _ z aD
  have a1' := L.pow.int_defined _ s r.a0
  have k3 := yd q₀.den
  rw [Int.cast_natCast] at k3
  have fin := r.integrand (s := s) (j := (q₀.den : ℤ) * s - q₀.num) (e := q₀.num) (by ring)
  rw [← mul_assoc (-1 : 𝕜)] at u1
  have k0 := r.k0
  refine ⟨⟨?_, r.deriv⟩, ?_, ?_, ?_⟩
  on_goal 4 =>
    rw [w1.2.2, mul_inv_cancel_right₀ r.v0, mul_zpow, ← L.pow_eq_root_zpow_of_rational hq h1, ← L.pow_eq_root_zpow_of_rational hq h2, ← mul_assoc] at fin
    simp only [u1]
    exact fin
  all_goals simp only [r2, h2, hv, h1, r.R0, k0, r.a0, r.N0, y0, aD, a1', yd, ad, k3, u1, r1, w1.1, zpow_ne_zero, ne_eq, not_false_eq_true, and_self, or_true, true_and, and_true]

theorem rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitution.heads rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitution.heads, Heads.denominator], fun E hE =>
    rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitution_holds_of_laws (InterpretationLaws.realWithHeads E) (hE Heads.denominator (by simp [rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitution.heads]) _ rfl)⟩

theorem rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitution.heads rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitution.heads, Heads.denominator], fun E hE =>
    rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitution_holds_of_laws (InterpretationLaws.complexWithHeads E) (hE Heads.denominator (by simp [rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitution.heads]) _ rfl)⟩

theorem rubi01_01_03_02Rule070XPowerTimesTwoBinomialPowersSubstitutionCorrected_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (O : InterpretationLawsNearPoint I P) [PowerOfConjugatesLaw I P]
    (J : PowerIdentities I P) (T : NonintegerPowerImpliesAllPowers P) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_01_03_02Rule070XPowerTimesTwoBinomialPowersSubstitutionCorrected.conditions rubi01_01_03_02Rule070XPowerTimesTwoBinomialPowersSubstitutionCorrected.body rubi01_01_03_02Rule070XPowerTimesTwoBinomialPowersSubstitutionCorrected.result rubi01_01_03_02Rule070XPowerTimesTwoBinomialPowersSubstitutionCorrected.integrals rubi01_01_03_02Rule070XPowerTimesTwoBinomialPowersSubstitutionCorrected.substs := by
  refine L.substitution_holds_with_locally_constant_factor (fun _ => True) (by decide) (fun ρ h => ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩) (fun ρ => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1)
    fun env hc t hF => ?_
  simp only [rubi01_01_03_02Rule070XPowerTimesTwoBinomialPowersSubstitutionCorrected, rubi01_01_03_02Rule070XPowerTimesTwoBinomialPowersSubstitution] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a1" = a1, env "b1" = b1, env "a2" = a2, env "b2" = b2, env "p" = p, env "n" = n, env "m" = m at hc hF ⊢
  obtain ⟨hab, ⟨z, hz⟩, hp, ⟨j, rfl⟩, ⟨-, s, hs⟩, n0, a10, a20⟩ := hc
  simp only [hz, L.pow.pow_int, one_mul, true_and, and_true] at hs hF ⊢
  have zc : (z : 𝕜) ≠ 0 := hz ▸ mul_ne_zero two_ne_zero n0
  have a0 := mul_ne_zero a10 a20
  have key : ∀ᶠ v in 𝓝 t, P.powDefined v n ∧ P.powDefined (a1 + b1 * P.pow v n) p ∧ P.powDefined (a2 + b2 * P.pow v n) p ∧
      P.powDefined (a1 + b1 * P.pow v n) (z : 𝕜)⁻¹ ∧ P.powDefined (a2 + b2 * P.pow v n) (z : 𝕜)⁻¹ ∧
      P.powDefined (a1 + b1 * P.pow v n) (p + ((j : 𝕜) + 1) * (z : 𝕜)⁻¹) ∧ P.powDefined (a2 + b2 * P.pow v n) (p + ((j : 𝕜) + 1) * (z : 𝕜)⁻¹) := by
    filter_upwards [hF] with v hv
    have h1 : P.powDefined (a1 + b1 * P.pow v n) p := by simp only [hv]
    have h2 : P.powDefined (a2 + b2 * P.pow v n) p := by simp only [hv]
    exact ⟨by simp only [hv], h1, h2, T _ h1 hp, T _ h2 hp, T _ h1 hp, T _ h2 hp⟩
  have hs1 : (∃ k : ℤ, (p + ((j : 𝕜) + 1) * (z : 𝕜)⁻¹) = k) ∨ I.lt 0 a1 := .inl ⟨s, hs⟩
  have hs2 : (∃ k : ℤ, (p + ((j : 𝕜) + 1) * (z : 𝕜)⁻¹) = k) ∨ I.lt 0 a2 := .inl ⟨s, hs⟩
  have hs3 : (∃ k : ℤ, (p + ((j : 𝕜) + 1) * (z : 𝕜)⁻¹) = k) ∨ I.lt 0 (a1 * a2) := by
    rcases hs1 with h | h
    · exact .inl h
    · exact hs2.imp_right fun h' => O.lt_mul _ _ h h'
  have facts : ∀ᶠ v in 𝓝 t, P.powDefined (a1 * a2) (p + ((j : 𝕜) + 1) * (z : 𝕜)⁻¹) ∧ P.powDefined (a1 * a2 * ((a1 + b1 * P.pow v n) * (a2 + b2 * P.pow v n))⁻¹) (p + ((j : 𝕜) + 1) * (z : 𝕜)⁻¹) ∧ P.pow (a1 * a2 * ((a1 + b1 * P.pow v n) * (a2 + b2 * P.pow v n))⁻¹) (p + ((j : 𝕜) + 1) * (z : 𝕜)⁻¹) ≠ 0 ∧
      P.powDefined (a1 * (a1 + b1 * P.pow v n)⁻¹) (p + ((j : 𝕜) + 1) * (z : 𝕜)⁻¹) ∧ P.powDefined (a2 * (a2 + b2 * P.pow v n)⁻¹) (p + ((j : 𝕜) + 1) * (z : 𝕜)⁻¹) ∧
      P.pow (a1 * (a1 + b1 * P.pow v n)⁻¹) (p + ((j : 𝕜) + 1) * (z : 𝕜)⁻¹) * P.pow (a1 + b1 * P.pow v n) (p + ((j : 𝕜) + 1) * (z : 𝕜)⁻¹) * (P.pow (a2 * (a2 + b2 * P.pow v n)⁻¹) (p + ((j : 𝕜) + 1) * (z : 𝕜)⁻¹) * P.pow (a2 + b2 * P.pow v n) (p + ((j : 𝕜) + 1) * (z : 𝕜)⁻¹)) = P.pow (a1 * a2) (p + ((j : 𝕜) + 1) * (z : 𝕜)⁻¹) ∧
      P.pow (a1 * a2 * ((a1 + b1 * P.pow v n) * (a2 + b2 * P.pow v n))⁻¹) (p + ((j : 𝕜) + 1) * (z : 𝕜)⁻¹) * (P.pow (a1 + b1 * P.pow v n) (p + ((j : 𝕜) + 1) * (z : 𝕜)⁻¹) * P.pow (a2 + b2 * P.pow v n) (p + ((j : 𝕜) + 1) * (z : 𝕜)⁻¹)) = P.pow (a1 * a2) (p + ((j : 𝕜) + 1) * (z : 𝕜)⁻¹) := by
    filter_upwards [key] with v ⟨h0, h1, h2, r1, r2, s1, s2⟩
    obtain ⟨c1, c2⟩ := O.conj (a1 + b1 * P.pow v n) (a2 + b2 * P.pow v n) a1 a2 (p + ((j : 𝕜) + 1) * (z : 𝕜)⁻¹) (hs1.elim .inl fun h => hs2.imp_right fun h' => ⟨h, h'⟩)
      (by linear_combination (P.pow v n) * hab)
    have c3 := c1.2 ⟨s1, s2⟩
    obtain ⟨e1, e2, e3, e4⟩ := L.div_pow_mul_pow_eq O J hs3 a0 c3
    obtain ⟨-, f2, -, f4⟩ := L.div_pow_mul_pow_eq O J hs1 a10 s1
    obtain ⟨-, g2, -, g4⟩ := L.div_pow_mul_pow_eq O J hs2 a20 s2
    exact ⟨e1, e2, e3, f2, g2, by rw [f4, g4, (O.scale a1 a2 _ hs1 e1).2.2], by rw [← c2 c3, e4]⟩
  refine ⟨P.pow (a1 * a2) (p + ((j : 𝕜) + 1) * (z : 𝕜)⁻¹), fun v => a1 * a2 * (P.pow (a1 + b1 * P.pow v n) (z : 𝕜)⁻¹ * P.pow (a2 + b2 * P.pow v n) (z : 𝕜)⁻¹)⁻¹ * ((a1 + b1 * P.pow v n) * (a2 + b2 * P.pow v n))⁻¹, ?_⟩
  filter_upwards [hF, key, facts] with v hv ⟨h0, h1, h2, r1, r2, s1, s2⟩ ⟨x1, w1, w2, g1, g2, g3, g4⟩
  obtain ⟨D0, R0, u1, d1⟩ := L.over_root_pair (z := z) hz n0 hab h0 r1 r2
  obtain ⟨-, -, fin⟩ := L.over_root_pair_factor (v := v) (j := j) (s := (p + ((j : 𝕜) + 1) * (z : 𝕜)⁻¹)) a0 w2 h1 h2 r1 r2 (by push_cast; ring)
  have v0 := L.pow.ne_zero _ _ h0
  have aD : (a1 * a2 * ((a1 + b1 * P.pow v n) * (a2 + b2 * P.pow v n))⁻¹) ≠ 0 := mul_ne_zero a0 (inv_ne_zero D0)
  have y0 : ∀ k : ℤ, P.powDefined (v * (P.pow (a1 + b1 * P.pow v n) (z : 𝕜)⁻¹ * P.pow (a2 + b2 * P.pow v n) (z : 𝕜)⁻¹)⁻¹) (k : 𝕜) := fun k =>
    L.pow.int_defined _ k (mul_ne_zero v0 (inv_ne_zero R0))
  have w4 : P.powDefined (a1 * a2 * ((a1 + b1 * P.pow v n) * (a2 + b2 * P.pow v n))⁻¹) ((p + ((j : 𝕜) + 1) * (z : 𝕜)⁻¹) + 1) := L.pow.defined_of_eq_add_int 1 w1 (by push_cast; ring)
  have w5 : P.pow (a1 * a2 * ((a1 + b1 * P.pow v n) * (a2 + b2 * P.pow v n))⁻¹) ((p + ((j : 𝕜) + 1) * (z : 𝕜)⁻¹) + 1) = (a1 * a2 * ((a1 + b1 * P.pow v n) * (a2 + b2 * P.pow v n))⁻¹) * P.pow (a1 * a2 * ((a1 + b1 * P.pow v n) * (a2 + b2 * P.pow v n))⁻¹) (p + ((j : 𝕜) + 1) * (z : 𝕜)⁻¹) := by
    rw [L.pow.pow_eq_pow_mul_zpow (p := (p + ((j : 𝕜) + 1) * (z : 𝕜)⁻¹)) 1 aD (by push_cast; ring), zpow_one, mul_comm]
  have w6 := L.alg.ne_zero _ _ w4
  simp only [u1]
  refine ⟨⟨?_, d1, mul_ne_zero (mul_ne_zero a0 (inv_ne_zero R0)) (inv_ne_zero D0)⟩, ⟨?_, trivial⟩, ?_, ?_⟩
  on_goal 4 => rw [w5, ← g4]; exact fin
  all_goals simp only [hv, h0, h1, h2, r1, r2, s1, s2, w1, D0, R0, L.pow.ne_zero _ _ h1, L.pow.ne_zero _ _ h2, zc, n0, g1, g2, y0 z, y0 j, w4, w6, x1, not_false_eq_true, and_self, or_self, or_true, true_and, and_true]

theorem rubi01_01_03_02Rule070XPowerTimesTwoBinomialPowersSubstitutionCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule070XPowerTimesTwoBinomialPowersSubstitutionCorrected.heads rubi01_01_03_02Rule070XPowerTimesTwoBinomialPowersSubstitutionCorrected .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule070XPowerTimesTwoBinomialPowersSubstitutionCorrected.heads], fun E _ => rubi01_01_03_02Rule070XPowerTimesTwoBinomialPowersSubstitutionCorrected_holds_of_laws (InterpretationLaws.realWithHeads E) (.realWithHeads E) (.realWithHeads E) (NonintegerPowerImpliesAllPowers.realWithHeads E)⟩

theorem rubi01_01_03_02Rule070XPowerTimesTwoBinomialPowersSubstitutionCorrected_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule070XPowerTimesTwoBinomialPowersSubstitutionCorrected.heads rubi01_01_03_02Rule070XPowerTimesTwoBinomialPowersSubstitutionCorrected .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule070XPowerTimesTwoBinomialPowersSubstitutionCorrected.heads], fun E _ => rubi01_01_03_02Rule070XPowerTimesTwoBinomialPowersSubstitutionCorrected_holds_of_laws (InterpretationLaws.complexWithHeads E) (.complexWithHeads E) (.complexWithHeads E) (NonintegerPowerImpliesAllPowers.complexWithHeads E)⟩

theorem rubi01_01_03_02Rule072XPowerTimesTwoBinomialPowersSubstitutionCorrected_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (O : InterpretationLawsNearPoint I P) [PowerOfConjugatesLaw I P]
    (J : PowerIdentities I P) (T : NonintegerPowerImpliesAllPowers P) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_01_03_02Rule072XPowerTimesTwoBinomialPowersSubstitutionCorrected.conditions rubi01_01_03_02Rule072XPowerTimesTwoBinomialPowersSubstitutionCorrected.body rubi01_01_03_02Rule072XPowerTimesTwoBinomialPowersSubstitutionCorrected.result rubi01_01_03_02Rule072XPowerTimesTwoBinomialPowersSubstitutionCorrected.integrals rubi01_01_03_02Rule072XPowerTimesTwoBinomialPowersSubstitutionCorrected.substs := by
  refine L.substitution_holds_with_locally_constant_factor (fun _ => True) (by decide) (fun ρ h => ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩) (fun ρ => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1)
    fun env hc t hF => ?_
  simp only [rubi01_01_03_02Rule072XPowerTimesTwoBinomialPowersSubstitutionCorrected, rubi01_01_03_02Rule072XPowerTimesTwoBinomialPowersSubstitution] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a1" = a1, env "b1" = b1, env "a2" = a2, env "b2" = b2, env "p" = p, env "n" = n, env "m" = m at hc hF ⊢
  obtain ⟨hab, ⟨z, hz⟩, hp, ⟨j, rfl⟩, hs1, hs2, n0, a10, a20⟩ := hc
  simp only [hz, L.pow.pow_int, one_mul, true_and, and_true] at hs1 hs2 hF ⊢
  have zc : (z : 𝕜) ≠ 0 := hz ▸ mul_ne_zero two_ne_zero n0
  have a0 := mul_ne_zero a10 a20
  have key : ∀ᶠ v in 𝓝 t, P.powDefined v n ∧ P.powDefined (a1 + b1 * P.pow v n) p ∧ P.powDefined (a2 + b2 * P.pow v n) p ∧
      P.powDefined (a1 + b1 * P.pow v n) (z : 𝕜)⁻¹ ∧ P.powDefined (a2 + b2 * P.pow v n) (z : 𝕜)⁻¹ ∧
      P.powDefined (a1 + b1 * P.pow v n) (p + ((j : 𝕜) + 1) * (z : 𝕜)⁻¹) ∧ P.powDefined (a2 + b2 * P.pow v n) (p + ((j : 𝕜) + 1) * (z : 𝕜)⁻¹) := by
    filter_upwards [hF] with v hv
    have h1 : P.powDefined (a1 + b1 * P.pow v n) p := by simp only [hv]
    have h2 : P.powDefined (a2 + b2 * P.pow v n) p := by simp only [hv]
    exact ⟨by simp only [hv], h1, h2, T _ h1 hp, T _ h2 hp, T _ h1 hp, T _ h2 hp⟩
  replace hs1 : (∃ k : ℤ, (p + ((j : 𝕜) + 1) * (z : 𝕜)⁻¹) = k) ∨ I.lt 0 a1 := by simpa only [zc, ne_eq, not_false_eq_true, true_and] using hs1
  replace hs2 : (∃ k : ℤ, (p + ((j : 𝕜) + 1) * (z : 𝕜)⁻¹) = k) ∨ I.lt 0 a2 := by simpa only [zc, ne_eq, not_false_eq_true, true_and] using hs2
  have hs3 : (∃ k : ℤ, (p + ((j : 𝕜) + 1) * (z : 𝕜)⁻¹) = k) ∨ I.lt 0 (a1 * a2) := by
    rcases hs1 with h | h
    · exact .inl h
    · exact hs2.imp_right fun h' => O.lt_mul _ _ h h'
  have facts : ∀ᶠ v in 𝓝 t, P.powDefined (a1 * a2) (p + ((j : 𝕜) + 1) * (z : 𝕜)⁻¹) ∧ P.powDefined (a1 * a2 * ((a1 + b1 * P.pow v n) * (a2 + b2 * P.pow v n))⁻¹) (p + ((j : 𝕜) + 1) * (z : 𝕜)⁻¹) ∧ P.pow (a1 * a2 * ((a1 + b1 * P.pow v n) * (a2 + b2 * P.pow v n))⁻¹) (p + ((j : 𝕜) + 1) * (z : 𝕜)⁻¹) ≠ 0 ∧
      P.powDefined (a1 * (a1 + b1 * P.pow v n)⁻¹) (p + ((j : 𝕜) + 1) * (z : 𝕜)⁻¹) ∧ P.powDefined (a2 * (a2 + b2 * P.pow v n)⁻¹) (p + ((j : 𝕜) + 1) * (z : 𝕜)⁻¹) ∧
      P.pow (a1 * (a1 + b1 * P.pow v n)⁻¹) (p + ((j : 𝕜) + 1) * (z : 𝕜)⁻¹) * P.pow (a1 + b1 * P.pow v n) (p + ((j : 𝕜) + 1) * (z : 𝕜)⁻¹) * (P.pow (a2 * (a2 + b2 * P.pow v n)⁻¹) (p + ((j : 𝕜) + 1) * (z : 𝕜)⁻¹) * P.pow (a2 + b2 * P.pow v n) (p + ((j : 𝕜) + 1) * (z : 𝕜)⁻¹)) = P.pow (a1 * a2) (p + ((j : 𝕜) + 1) * (z : 𝕜)⁻¹) ∧
      P.pow (a1 * a2 * ((a1 + b1 * P.pow v n) * (a2 + b2 * P.pow v n))⁻¹) (p + ((j : 𝕜) + 1) * (z : 𝕜)⁻¹) * (P.pow (a1 + b1 * P.pow v n) (p + ((j : 𝕜) + 1) * (z : 𝕜)⁻¹) * P.pow (a2 + b2 * P.pow v n) (p + ((j : 𝕜) + 1) * (z : 𝕜)⁻¹)) = P.pow (a1 * a2) (p + ((j : 𝕜) + 1) * (z : 𝕜)⁻¹) := by
    filter_upwards [key] with v ⟨h0, h1, h2, r1, r2, s1, s2⟩
    obtain ⟨c1, c2⟩ := O.conj (a1 + b1 * P.pow v n) (a2 + b2 * P.pow v n) a1 a2 (p + ((j : 𝕜) + 1) * (z : 𝕜)⁻¹) (hs1.elim .inl fun h => hs2.imp_right fun h' => ⟨h, h'⟩)
      (by linear_combination (P.pow v n) * hab)
    have c3 := c1.2 ⟨s1, s2⟩
    obtain ⟨e1, e2, e3, e4⟩ := L.div_pow_mul_pow_eq O J hs3 a0 c3
    obtain ⟨-, f2, -, f4⟩ := L.div_pow_mul_pow_eq O J hs1 a10 s1
    obtain ⟨-, g2, -, g4⟩ := L.div_pow_mul_pow_eq O J hs2 a20 s2
    exact ⟨e1, e2, e3, f2, g2, by rw [f4, g4, (O.scale a1 a2 _ hs1 e1).2.2], by rw [← c2 c3, e4]⟩
  refine ⟨P.pow (a1 * a2) (p + ((j : 𝕜) + 1) * (z : 𝕜)⁻¹), fun v => a1 * a2 * (P.pow (a1 + b1 * P.pow v n) (z : 𝕜)⁻¹ * P.pow (a2 + b2 * P.pow v n) (z : 𝕜)⁻¹)⁻¹ * ((a1 + b1 * P.pow v n) * (a2 + b2 * P.pow v n))⁻¹, ?_⟩
  filter_upwards [hF, key, facts] with v hv ⟨h0, h1, h2, r1, r2, s1, s2⟩ ⟨x1, w1, w2, g1, g2, g3, g4⟩
  obtain ⟨D0, R0, u1, d1⟩ := L.over_root_pair (z := z) hz n0 hab h0 r1 r2
  obtain ⟨-, -, fin⟩ := L.over_root_pair_factor (v := v) (j := j) (s := (p + ((j : 𝕜) + 1) * (z : 𝕜)⁻¹)) a0 w2 h1 h2 r1 r2 (by push_cast; ring)
  have v0 := L.pow.ne_zero _ _ h0
  have aD : (a1 * a2 * ((a1 + b1 * P.pow v n) * (a2 + b2 * P.pow v n))⁻¹) ≠ 0 := mul_ne_zero a0 (inv_ne_zero D0)
  have y0 : ∀ k : ℤ, P.powDefined (v * (P.pow (a1 + b1 * P.pow v n) (z : 𝕜)⁻¹ * P.pow (a2 + b2 * P.pow v n) (z : 𝕜)⁻¹)⁻¹) (k : 𝕜) := fun k =>
    L.pow.int_defined _ k (mul_ne_zero v0 (inv_ne_zero R0))
  have w4 : P.powDefined (a1 * a2 * ((a1 + b1 * P.pow v n) * (a2 + b2 * P.pow v n))⁻¹) ((p + ((j : 𝕜) + 1) * (z : 𝕜)⁻¹) + 1) := L.pow.defined_of_eq_add_int 1 w1 (by push_cast; ring)
  have w5 : P.pow (a1 * a2 * ((a1 + b1 * P.pow v n) * (a2 + b2 * P.pow v n))⁻¹) ((p + ((j : 𝕜) + 1) * (z : 𝕜)⁻¹) + 1) = (a1 * a2 * ((a1 + b1 * P.pow v n) * (a2 + b2 * P.pow v n))⁻¹) * P.pow (a1 * a2 * ((a1 + b1 * P.pow v n) * (a2 + b2 * P.pow v n))⁻¹) (p + ((j : 𝕜) + 1) * (z : 𝕜)⁻¹) := by
    rw [L.pow.pow_eq_pow_mul_zpow (p := (p + ((j : 𝕜) + 1) * (z : 𝕜)⁻¹)) 1 aD (by push_cast; ring), zpow_one, mul_comm]
  have w6 := L.alg.ne_zero _ _ w4
  simp only [u1]
  refine ⟨⟨?_, d1, mul_ne_zero (mul_ne_zero a0 (inv_ne_zero R0)) (inv_ne_zero D0)⟩, ⟨?_, by rw [← g3]; ring⟩, ?_, ?_⟩
  on_goal 4 => rw [w5, ← g4]; exact fin
  all_goals simp only [hv, h0, h1, h2, r1, r2, s1, s2, w1, D0, R0, L.pow.ne_zero _ _ h1, L.pow.ne_zero _ _ h2, zc, n0, g1, g2, y0 z, y0 j, w4, w6, x1, not_false_eq_true, and_self, or_self, or_true, true_and, and_true]

theorem rubi01_01_03_02Rule072XPowerTimesTwoBinomialPowersSubstitutionCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule072XPowerTimesTwoBinomialPowersSubstitutionCorrected.heads rubi01_01_03_02Rule072XPowerTimesTwoBinomialPowersSubstitutionCorrected .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule072XPowerTimesTwoBinomialPowersSubstitutionCorrected.heads], fun E _ => rubi01_01_03_02Rule072XPowerTimesTwoBinomialPowersSubstitutionCorrected_holds_of_laws (InterpretationLaws.realWithHeads E) (.realWithHeads E) (.realWithHeads E) (NonintegerPowerImpliesAllPowers.realWithHeads E)⟩

theorem rubi01_01_03_02Rule072XPowerTimesTwoBinomialPowersSubstitutionCorrected_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule072XPowerTimesTwoBinomialPowersSubstitutionCorrected.heads rubi01_01_03_02Rule072XPowerTimesTwoBinomialPowersSubstitutionCorrected .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule072XPowerTimesTwoBinomialPowersSubstitutionCorrected.heads], fun E _ => rubi01_01_03_02Rule072XPowerTimesTwoBinomialPowersSubstitutionCorrected_holds_of_laws (InterpretationLaws.complexWithHeads E) (.complexWithHeads E) (.complexWithHeads E) (NonintegerPowerImpliesAllPowers.complexWithHeads E)⟩

theorem rubi01_01_03_02Rule072XPowerTimesTwoBinomialPowersSubstitutionCorrectedAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule072XPowerTimesTwoBinomialPowersSubstitutionCorrectedAwayFromBranchCuts.heads rubi01_01_03_02Rule072XPowerTimesTwoBinomialPowersSubstitutionCorrectedAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_substitution_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule072XPowerTimesTwoBinomialPowersSubstitutionCorrectedAwayFromBranchCuts.heads]) (fun E => ?_) fun E => ?_
  · refine branchCutsAreThin_of_condition_near (.ne (.var "b1") (.int 0)) (branchCutsAreThin_of_condition_near (.ne (.var "b2") (.int 0))
      (branchCutsAreThin_of_varying_bases fun env hc t _ hF e he => ?_) fun env hc hb v hF e he => ?_) fun env hc hb v hF e he => ?_
    · have L := InterpretationLaws.complexWithHeads E
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> refine hasNonzeroDerivativeNear_of_varying_base _ hc (by decide) (hF.mono fun v hv => ?_) <;>
        simp only [rubi01_01_03_02Rule072XPowerTimesTwoBinomialPowersSubstitutionCorrectedAwayFromBranchCuts, rubi01_01_03_02Rule072XPowerTimesTwoBinomialPowersSubstitution] at hv ⊢ <;> read_rule at hv ⊢
      · exact ⟨hv.1.2.1, L.pow.ne_zero _ _ hv.1.2.2⟩
      · exact ⟨hv.1.2.1, L.pow.ne_zero _ _ hv.2.2⟩
    · simp only [rubi01_01_03_02Rule072XPowerTimesTwoBinomialPowersSubstitutionCorrectedAwayFromBranchCuts, rubi01_01_03_02Rule072XPowerTimesTwoBinomialPowersSubstitution] at hc hb hF
      read_rule at hc hb hF
      obtain ⟨b1, hab, -, -, -, -, a10, a20⟩ := hc
      rw [not_not.1 hb, mul_zero, add_zero] at hab
      exact absurd hab (mul_ne_zero a20 b1)
    · have L := InterpretationLaws.complexWithHeads E
      simp only [rubi01_01_03_02Rule072XPowerTimesTwoBinomialPowersSubstitutionCorrectedAwayFromBranchCuts, rubi01_01_03_02Rule072XPowerTimesTwoBinomialPowersSubstitution] at hc hb hF
      read_rule at hc hb hF
      obtain ⟨hab, -, -, -, -, a10, a20⟩ := hc
      have b1 : env "b1" = 0 := not_not.1 hb
      have b2 : env "b2" = 0 := by
        rw [b1, mul_zero, zero_add] at hab
        exact (mul_eq_zero.1 hab).resolve_left a10
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> read_rule <;>
        simp only [b1, b2, zero_mul, add_zero, mul_inv_cancel₀ a10, mul_inv_cancel₀ a20, a10, a20, hF.1.2.1, not_false_eq_true,
          and_self, Complex.one_mem_slitPlane]
  refine (InterpretationLaws.complexWithHeads E).substitution_holds_with_locally_constant_factor _ (by decide) (fun ρ h => termIsDefined_and_mem_slitPlane_of_undefinedOnBranchCutsOf_pair E _ _ _ ρ h) (fun ρ => ?_) fun env hc t hF => ?_
  · rw [evalWithPowers_undefinedOnBranchCutsOf _ [_, _], ((InterpretationLaws.complexWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
  have L := InterpretationLaws.complexWithHeads E
  simp only [rubi01_01_03_02Rule072XPowerTimesTwoBinomialPowersSubstitutionCorrectedAwayFromBranchCuts, rubi01_01_03_02Rule072XPowerTimesTwoBinomialPowersSubstitution] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a1" = a1, env "b1" = b1, env "a2" = a2, env "b2" = b2, env "p" = p, env "n" = n, env "m" = m at hc hF ⊢
  obtain ⟨hab, ⟨z, hz⟩, hp, ⟨j, rfl⟩, n0, a10, a20⟩ := hc
  simp only [hz, L.pow.pow_int, one_mul, true_and, and_true] at hF ⊢
  have zc : (z : ℂ) ≠ 0 := hz ▸ mul_ne_zero two_ne_zero n0
  have a0 := mul_ne_zero a10 a20
  have key : ∀ᶠ v in 𝓝 t, (PowerExtension.complexWithHeads E).powDefined v n ∧ (PowerExtension.complexWithHeads E).powDefined (a1 + b1 * (PowerExtension.complexWithHeads E).pow v n) p ∧ (PowerExtension.complexWithHeads E).powDefined (a2 + b2 * (PowerExtension.complexWithHeads E).pow v n) p ∧
      (PowerExtension.complexWithHeads E).powDefined (a1 + b1 * (PowerExtension.complexWithHeads E).pow v n) (z : ℂ)⁻¹ ∧ (PowerExtension.complexWithHeads E).powDefined (a2 + b2 * (PowerExtension.complexWithHeads E).pow v n) (z : ℂ)⁻¹ ∧
      (PowerExtension.complexWithHeads E).powDefined (a1 + b1 * (PowerExtension.complexWithHeads E).pow v n) (p + ((j : ℂ) + 1) * (z : ℂ)⁻¹) ∧ (PowerExtension.complexWithHeads E).powDefined (a2 + b2 * (PowerExtension.complexWithHeads E).pow v n) (p + ((j : ℂ) + 1) * (z : ℂ)⁻¹) := by
    filter_upwards [hF] with v hv
    have h1 : (PowerExtension.complexWithHeads E).powDefined (a1 + b1 * (PowerExtension.complexWithHeads E).pow v n) p := by simp only [hv]
    have h2 : (PowerExtension.complexWithHeads E).powDefined (a2 + b2 * (PowerExtension.complexWithHeads E).pow v n) p := by simp only [hv]
    exact ⟨by simp only [hv], h1, h2, NonintegerPowerImpliesAllPowers.complexWithHeads E _ h1 hp, NonintegerPowerImpliesAllPowers.complexWithHeads E _ h2 hp, NonintegerPowerImpliesAllPowers.complexWithHeads E _ h1 hp, NonintegerPowerImpliesAllPowers.complexWithHeads E _ h2 hp⟩
  have hn := key.self_of_nhds.1
  obtain ⟨C₁, hC₁⟩ := exists_eventually_div_pow_mul_pow_eq_complex E (D := fun v => (a1 + b1 * (PowerExtension.complexWithHeads E).pow v n)) (a := a1) (s := (p + ((j : ℂ) + 1) * (z : ℂ)⁻¹)) (((L.pow.hasStrictDerivAt hn).const_mul b1).const_add a1).hasDerivAt.continuousAt
    (by filter_upwards [hF, key] with v h1 h2 using ⟨h2.2.2.2.2.2.1, by simp only [h1]⟩)
  obtain ⟨C₂, hC₂⟩ := exists_eventually_div_pow_mul_pow_eq_complex E (D := fun v => (a2 + b2 * (PowerExtension.complexWithHeads E).pow v n)) (a := a2) (s := (p + ((j : ℂ) + 1) * (z : ℂ)⁻¹)) (((L.pow.hasStrictDerivAt hn).const_mul b2).const_add a2).hasDerivAt.continuousAt
    (by filter_upwards [hF, key] with v h1 h2 using ⟨h2.2.2.2.2.2.2, by simp only [h1]⟩)
  have facts : ∀ᶠ v in 𝓝 t, (PowerExtension.complexWithHeads E).powDefined (a1 * a2 * ((a1 + b1 * (PowerExtension.complexWithHeads E).pow v n) * (a2 + b2 * (PowerExtension.complexWithHeads E).pow v n))⁻¹) (p + ((j : ℂ) + 1) * (z : ℂ)⁻¹) ∧ (PowerExtension.complexWithHeads E).pow (a1 * a2 * ((a1 + b1 * (PowerExtension.complexWithHeads E).pow v n) * (a2 + b2 * (PowerExtension.complexWithHeads E).pow v n))⁻¹) (p + ((j : ℂ) + 1) * (z : ℂ)⁻¹) ≠ 0 ∧
      (PowerExtension.complexWithHeads E).powDefined (a1 * (a1 + b1 * (PowerExtension.complexWithHeads E).pow v n)⁻¹) (p + ((j : ℂ) + 1) * (z : ℂ)⁻¹) ∧ (PowerExtension.complexWithHeads E).powDefined (a2 * (a2 + b2 * (PowerExtension.complexWithHeads E).pow v n)⁻¹) (p + ((j : ℂ) + 1) * (z : ℂ)⁻¹) ∧
      (PowerExtension.complexWithHeads E).pow (a1 * (a1 + b1 * (PowerExtension.complexWithHeads E).pow v n)⁻¹) (p + ((j : ℂ) + 1) * (z : ℂ)⁻¹) * (PowerExtension.complexWithHeads E).pow (a1 + b1 * (PowerExtension.complexWithHeads E).pow v n) (p + ((j : ℂ) + 1) * (z : ℂ)⁻¹) * ((PowerExtension.complexWithHeads E).pow (a2 * (a2 + b2 * (PowerExtension.complexWithHeads E).pow v n)⁻¹) (p + ((j : ℂ) + 1) * (z : ℂ)⁻¹) * (PowerExtension.complexWithHeads E).pow (a2 + b2 * (PowerExtension.complexWithHeads E).pow v n) (p + ((j : ℂ) + 1) * (z : ℂ)⁻¹)) = C₁ * C₂ ∧
      (PowerExtension.complexWithHeads E).pow (a1 * a2 * ((a1 + b1 * (PowerExtension.complexWithHeads E).pow v n) * (a2 + b2 * (PowerExtension.complexWithHeads E).pow v n))⁻¹) (p + ((j : ℂ) + 1) * (z : ℂ)⁻¹) * ((PowerExtension.complexWithHeads E).pow (a1 + b1 * (PowerExtension.complexWithHeads E).pow v n) (p + ((j : ℂ) + 1) * (z : ℂ)⁻¹) * (PowerExtension.complexWithHeads E).pow (a2 + b2 * (PowerExtension.complexWithHeads E).pow v n) (p + ((j : ℂ) + 1) * (z : ℂ)⁻¹)) = C₁ * C₂ := by
    filter_upwards [hF, hC₁, hC₂] with v hv ⟨e1, e2, e3⟩ ⟨f1, f2, f3⟩
    obtain ⟨g1, g2⟩ := conjugate_ratio_complex E (a₁ := a1) (a₂ := a2) (D₁ := (a1 + b1 * (PowerExtension.complexWithHeads E).pow v n)) (D₂ := (a2 + b2 * (PowerExtension.complexWithHeads E).pow v n)) (s := (p + ((j : ℂ) + 1) * (z : ℂ)⁻¹))
      (by linear_combination ((PowerExtension.complexWithHeads E).pow v n) * hab) (by simp only [hv]) (by simp only [hv])
    exact ⟨g1, by rw [g2]; exact mul_ne_zero e2 f2, e1, f1, by rw [e3, f3], by rw [g2, ← e3, ← f3]; ring⟩
  refine ⟨C₁ * C₂, fun v => a1 * a2 * ((PowerExtension.complexWithHeads E).pow (a1 + b1 * (PowerExtension.complexWithHeads E).pow v n) (z : ℂ)⁻¹ * (PowerExtension.complexWithHeads E).pow (a2 + b2 * (PowerExtension.complexWithHeads E).pow v n) (z : ℂ)⁻¹)⁻¹ * ((a1 + b1 * (PowerExtension.complexWithHeads E).pow v n) * (a2 + b2 * (PowerExtension.complexWithHeads E).pow v n))⁻¹, ?_⟩
  filter_upwards [hF, key, facts] with v hv ⟨h0, h1, h2, r1, r2, s1, s2⟩ ⟨w1, w2, g1, g2, g3, g4⟩
  obtain ⟨D0, R0, u1, d1⟩ := L.over_root_pair (z := z) hz n0 hab h0 r1 r2
  obtain ⟨-, -, fin⟩ := L.over_root_pair_factor (v := v) (j := j) (s := (p + ((j : ℂ) + 1) * (z : ℂ)⁻¹)) a0 w2 h1 h2 r1 r2 (by push_cast; ring)
  have v0 := L.pow.ne_zero _ _ h0
  have aD : (a1 * a2 * ((a1 + b1 * (PowerExtension.complexWithHeads E).pow v n) * (a2 + b2 * (PowerExtension.complexWithHeads E).pow v n))⁻¹) ≠ 0 := mul_ne_zero a0 (inv_ne_zero D0)
  have y0 : ∀ k : ℤ, (PowerExtension.complexWithHeads E).powDefined (v * ((PowerExtension.complexWithHeads E).pow (a1 + b1 * (PowerExtension.complexWithHeads E).pow v n) (z : ℂ)⁻¹ * (PowerExtension.complexWithHeads E).pow (a2 + b2 * (PowerExtension.complexWithHeads E).pow v n) (z : ℂ)⁻¹)⁻¹) (k : ℂ) := fun k =>
    L.pow.int_defined _ k (mul_ne_zero v0 (inv_ne_zero R0))
  have w4 : (PowerExtension.complexWithHeads E).powDefined (a1 * a2 * ((a1 + b1 * (PowerExtension.complexWithHeads E).pow v n) * (a2 + b2 * (PowerExtension.complexWithHeads E).pow v n))⁻¹) ((p + ((j : ℂ) + 1) * (z : ℂ)⁻¹) + 1) := L.pow.defined_of_eq_add_int 1 w1 (by push_cast; ring)
  have w5 : (PowerExtension.complexWithHeads E).pow (a1 * a2 * ((a1 + b1 * (PowerExtension.complexWithHeads E).pow v n) * (a2 + b2 * (PowerExtension.complexWithHeads E).pow v n))⁻¹) ((p + ((j : ℂ) + 1) * (z : ℂ)⁻¹) + 1) = (a1 * a2 * ((a1 + b1 * (PowerExtension.complexWithHeads E).pow v n) * (a2 + b2 * (PowerExtension.complexWithHeads E).pow v n))⁻¹) * (PowerExtension.complexWithHeads E).pow (a1 * a2 * ((a1 + b1 * (PowerExtension.complexWithHeads E).pow v n) * (a2 + b2 * (PowerExtension.complexWithHeads E).pow v n))⁻¹) (p + ((j : ℂ) + 1) * (z : ℂ)⁻¹) := by
    rw [L.pow.pow_eq_pow_mul_zpow (p := (p + ((j : ℂ) + 1) * (z : ℂ)⁻¹)) 1 aD (by push_cast; ring), zpow_one, mul_comm]
  have w6 := L.alg.ne_zero _ _ w4
  simp only [u1]
  refine ⟨⟨?_, d1, mul_ne_zero (mul_ne_zero a0 (inv_ne_zero R0)) (inv_ne_zero D0)⟩, ⟨?_, by rw [← g3]; ring⟩, ?_, ?_⟩
  on_goal 4 => rw [w5, ← g4]; exact fin
  all_goals simp only [hv, h0, h1, h2, r1, r2, s1, s2, w1, D0, R0, L.pow.ne_zero _ _ h1, L.pow.ne_zero _ _ h2, zc, n0, g1, g2, y0 z, y0 j, w4, w6, not_false_eq_true, and_self, or_self, or_true, true_and, and_true]

theorem rubi01_01_03_02Rule072XPowerTimesTwoBinomialPowersSubstitutionCorrectedAbsoluteValueForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule072XPowerTimesTwoBinomialPowersSubstitutionCorrectedAbsoluteValueForm.heads rubi01_01_03_02Rule072XPowerTimesTwoBinomialPowersSubstitutionCorrectedAbsoluteValueForm .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule072XPowerTimesTwoBinomialPowersSubstitutionCorrectedAbsoluteValueForm.heads], fun E _ => ?_⟩
  have L := InterpretationLaws.realWithHeads E
  refine L.substitution_holds_with_locally_constant_factor (fun _ => True) (by decide) (fun ρ h => ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩) (fun ρ => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1)
    fun env hc t hF => ?_
  simp only [rubi01_01_03_02Rule072XPowerTimesTwoBinomialPowersSubstitutionCorrectedAbsoluteValueForm, rubi01_01_03_02Rule072XPowerTimesTwoBinomialPowersSubstitution] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a1" = a1, env "b1" = b1, env "a2" = a2, env "b2" = b2, env "p" = p, env "n" = n, env "m" = m at hc hF ⊢
  obtain ⟨hab, ⟨z, hz⟩, hp, ⟨j, rfl⟩, n0, a10, a20⟩ := hc
  simp only [hz, L.pow.pow_int, one_mul, true_and, and_true, withHeadInterpretation_abs, withHeadInterpretation_abs_defined] at hF ⊢
  have zc : (z : ℝ) ≠ 0 := hz ▸ mul_ne_zero two_ne_zero n0
  have a0 := mul_ne_zero a10 a20
  have key : ∀ᶠ v in 𝓝 t, (PowerExtension.realWithHeads E).powDefined v n ∧ (PowerExtension.realWithHeads E).powDefined (a1 + b1 * (PowerExtension.realWithHeads E).pow v n) p ∧ (PowerExtension.realWithHeads E).powDefined (a2 + b2 * (PowerExtension.realWithHeads E).pow v n) p ∧
      (PowerExtension.realWithHeads E).powDefined (a1 + b1 * (PowerExtension.realWithHeads E).pow v n) (z : ℝ)⁻¹ ∧ (PowerExtension.realWithHeads E).powDefined (a2 + b2 * (PowerExtension.realWithHeads E).pow v n) (z : ℝ)⁻¹ ∧
      (PowerExtension.realWithHeads E).powDefined (a1 + b1 * (PowerExtension.realWithHeads E).pow v n) (p + ((j : ℝ) + 1) * (z : ℝ)⁻¹) ∧ (PowerExtension.realWithHeads E).powDefined (a2 + b2 * (PowerExtension.realWithHeads E).pow v n) (p + ((j : ℝ) + 1) * (z : ℝ)⁻¹) := by
    filter_upwards [hF] with v hv
    have h1 : (PowerExtension.realWithHeads E).powDefined (a1 + b1 * (PowerExtension.realWithHeads E).pow v n) p := by simp only [hv]
    have h2 : (PowerExtension.realWithHeads E).powDefined (a2 + b2 * (PowerExtension.realWithHeads E).pow v n) p := by simp only [hv]
    exact ⟨by simp only [hv], h1, h2, NonintegerPowerImpliesAllPowers.realWithHeads E _ h1 hp, NonintegerPowerImpliesAllPowers.realWithHeads E _ h2 hp, NonintegerPowerImpliesAllPowers.realWithHeads E _ h1 hp, NonintegerPowerImpliesAllPowers.realWithHeads E _ h2 hp⟩
  have facts : ∀ᶠ v in 𝓝 t, (PowerExtension.realWithHeads E).powDefined |(a1 * a2 * ((a1 + b1 * (PowerExtension.realWithHeads E).pow v n) * (a2 + b2 * (PowerExtension.realWithHeads E).pow v n))⁻¹)| (p + ((j : ℝ) + 1) * (z : ℝ)⁻¹) ∧ (PowerExtension.realWithHeads E).pow |(a1 * a2 * ((a1 + b1 * (PowerExtension.realWithHeads E).pow v n) * (a2 + b2 * (PowerExtension.realWithHeads E).pow v n))⁻¹)| (p + ((j : ℝ) + 1) * (z : ℝ)⁻¹) ≠ 0 ∧
      (PowerExtension.realWithHeads E).powDefined |a1 * (a1 + b1 * (PowerExtension.realWithHeads E).pow v n)⁻¹| (p + ((j : ℝ) + 1) * (z : ℝ)⁻¹) ∧ (PowerExtension.realWithHeads E).powDefined |a2 * (a2 + b2 * (PowerExtension.realWithHeads E).pow v n)⁻¹| (p + ((j : ℝ) + 1) * (z : ℝ)⁻¹) ∧
      (PowerExtension.realWithHeads E).pow |a1 * (a1 + b1 * (PowerExtension.realWithHeads E).pow v n)⁻¹| (p + ((j : ℝ) + 1) * (z : ℝ)⁻¹) * (PowerExtension.realWithHeads E).pow (a1 + b1 * (PowerExtension.realWithHeads E).pow v n) (p + ((j : ℝ) + 1) * (z : ℝ)⁻¹) * ((PowerExtension.realWithHeads E).pow |a2 * (a2 + b2 * (PowerExtension.realWithHeads E).pow v n)⁻¹| (p + ((j : ℝ) + 1) * (z : ℝ)⁻¹) * (PowerExtension.realWithHeads E).pow (a2 + b2 * (PowerExtension.realWithHeads E).pow v n) (p + ((j : ℝ) + 1) * (z : ℝ)⁻¹)) =
        |a1| ^ (p + ((j : ℝ) + 1) * (z : ℝ)⁻¹) * |a2| ^ (p + ((j : ℝ) + 1) * (z : ℝ)⁻¹) ∧
      (PowerExtension.realWithHeads E).pow |(a1 * a2 * ((a1 + b1 * (PowerExtension.realWithHeads E).pow v n) * (a2 + b2 * (PowerExtension.realWithHeads E).pow v n))⁻¹)| (p + ((j : ℝ) + 1) * (z : ℝ)⁻¹) * ((PowerExtension.realWithHeads E).pow (a1 + b1 * (PowerExtension.realWithHeads E).pow v n) (p + ((j : ℝ) + 1) * (z : ℝ)⁻¹) * (PowerExtension.realWithHeads E).pow (a2 + b2 * (PowerExtension.realWithHeads E).pow v n) (p + ((j : ℝ) + 1) * (z : ℝ)⁻¹)) = |a1| ^ (p + ((j : ℝ) + 1) * (z : ℝ)⁻¹) * |a2| ^ (p + ((j : ℝ) + 1) * (z : ℝ)⁻¹) := by
    filter_upwards [key] with v hv
    obtain ⟨e1, e2, e3⟩ := abs_div_pow_mul_pow_real E (s := (p + ((j : ℝ) + 1) * (z : ℝ)⁻¹)) a10 (hv.2.1.resolve_right fun h => hp h.2)
    obtain ⟨f1, f2, f3⟩ := abs_div_pow_mul_pow_real E (s := (p + ((j : ℝ) + 1) * (z : ℝ)⁻¹)) a20 (hv.2.2.1.resolve_right fun h => hp h.2)
    have hW : (PowerExtension.realWithHeads E).pow |(a1 * a2 * ((a1 + b1 * (PowerExtension.realWithHeads E).pow v n) * (a2 + b2 * (PowerExtension.realWithHeads E).pow v n))⁻¹)| (p + ((j : ℝ) + 1) * (z : ℝ)⁻¹) = (PowerExtension.realWithHeads E).pow |a1 * (a1 + b1 * (PowerExtension.realWithHeads E).pow v n)⁻¹| (p + ((j : ℝ) + 1) * (z : ℝ)⁻¹) * (PowerExtension.realWithHeads E).pow |a2 * (a2 + b2 * (PowerExtension.realWithHeads E).pow v n)⁻¹| (p + ((j : ℝ) + 1) * (z : ℝ)⁻¹) := by
      rw [show (a1 * a2 * ((a1 + b1 * (PowerExtension.realWithHeads E).pow v n) * (a2 + b2 * (PowerExtension.realWithHeads E).pow v n))⁻¹) = a1 * (a1 + b1 * (PowerExtension.realWithHeads E).pow v n)⁻¹ * (a2 * (a2 + b2 * (PowerExtension.realWithHeads E).pow v n)⁻¹) by rw [mul_inv]; ring, abs_mul]
      exact Real.mul_rpow (abs_nonneg _) (abs_nonneg _)
    refine ⟨.inl (abs_pos.2 (mul_ne_zero a0 (inv_ne_zero (mul_ne_zero (L.pow.ne_zero _ _ hv.2.1) (L.pow.ne_zero _ _ hv.2.2.1))))),
      by rw [hW]; exact mul_ne_zero e2 f2, e1, f1, by rw [e3, f3], by rw [hW, ← e3, ← f3]; ring⟩
  refine ⟨|a1| ^ (p + ((j : ℝ) + 1) * (z : ℝ)⁻¹) * |a2| ^ (p + ((j : ℝ) + 1) * (z : ℝ)⁻¹), fun v => a1 * a2 * ((PowerExtension.realWithHeads E).pow (a1 + b1 * (PowerExtension.realWithHeads E).pow v n) (z : ℝ)⁻¹ * (PowerExtension.realWithHeads E).pow (a2 + b2 * (PowerExtension.realWithHeads E).pow v n) (z : ℝ)⁻¹)⁻¹ * ((a1 + b1 * (PowerExtension.realWithHeads E).pow v n) * (a2 + b2 * (PowerExtension.realWithHeads E).pow v n))⁻¹, ?_⟩
  filter_upwards [hF, key, facts] with v hv ⟨h0, h1, h2, r1, r2, s1, s2⟩ ⟨w1, w2, g1, g2, g3, g4⟩
  obtain ⟨D0, R0, u1, d1⟩ := L.over_root_pair (z := z) hz n0 hab h0 r1 r2
  obtain ⟨-, -, fin⟩ := L.over_root_pair_factor (v := v) (j := j) (s := (p + ((j : ℝ) + 1) * (z : ℝ)⁻¹)) a0 w2 h1 h2 r1 r2 (by push_cast; ring)
  have v0 := L.pow.ne_zero _ _ h0
  have aD : (a1 * a2 * ((a1 + b1 * (PowerExtension.realWithHeads E).pow v n) * (a2 + b2 * (PowerExtension.realWithHeads E).pow v n))⁻¹) ≠ 0 := mul_ne_zero a0 (inv_ne_zero D0)
  have y0 : ∀ k : ℤ, (PowerExtension.realWithHeads E).powDefined (v * ((PowerExtension.realWithHeads E).pow (a1 + b1 * (PowerExtension.realWithHeads E).pow v n) (z : ℝ)⁻¹ * (PowerExtension.realWithHeads E).pow (a2 + b2 * (PowerExtension.realWithHeads E).pow v n) (z : ℝ)⁻¹)⁻¹) (k : ℝ) := fun k =>
    L.pow.int_defined _ k (mul_ne_zero v0 (inv_ne_zero R0))
  simp only [u1]
  refine ⟨⟨?_, d1, mul_ne_zero (mul_ne_zero a0 (inv_ne_zero R0)) (inv_ne_zero D0)⟩, ⟨?_, by rw [← g3]; ring⟩, ?_, ?_⟩
  on_goal 4 => rw [← g4]; exact fin
  all_goals simp only [hv, h0, h1, h2, r1, r2, s1, s2, w1, D0, R0, L.pow.ne_zero _ _ h1, L.pow.ne_zero _ _ h2, zc, n0, g1, g2, y0 z, y0 j, w2, aD, mul_eq_zero, not_false_eq_true, and_self, or_self, or_true, true_and, and_true]

end OSR.Rubi
