module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_04_01.StatedRules001To076
public import OSR.Rubi.Chapter01.Section01_04_01.StatedSymbolicExponents
public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.PowerIdentities
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.LocalSubstitution
import OSR.Toolkit.LocallyConstantBases
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-!
# Rubi section 1.4.1: substitutions with symbolic exponents

The factor in front of the new integral need only be constant near each point (`InterpretationLaws.substitution_holds_with_locally_constant_factor`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_04_01Rule068BinomialPowerSubstitution_holds_of_laws (L : InterpretationLaws I P) (O : InterpretationLawsNearPoint I P) (J : PowerIdentities I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_04_01Rule068BinomialPowerSubstitution.conditions rubi01_04_01Rule068BinomialPowerSubstitution.body rubi01_04_01Rule068BinomialPowerSubstitution.result rubi01_04_01Rule068BinomialPowerSubstitution.integrals rubi01_04_01Rule068BinomialPowerSubstitution.substs := by
  refine L.substitution_holds_with_locally_constant_factor (fun _ => True) (by decide) (fun ρ h => ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩) (fun ρ => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1)
    fun env hc t hF => ?_
  simp only [rubi01_04_01Rule068BinomialPowerSubstitution] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p at hc hF ⊢
  have d0 := hc
  refine ⟨-c, fun v => -c * (v ^ 2)⁻¹, ?_⟩
  filter_upwards [hF] with v hv
  have v0 : v ≠ 0 := by simp only [hv, ne_eq, not_false_eq_true]
  have y0 : c * v⁻¹ ≠ 0 := mul_ne_zero d0 (inv_ne_zero v0)
  have w6 : ¬(c * v⁻¹) ^ 2 = 0 := pow_ne_zero 2 y0
  refine ⟨⟨v0, hasStrictDerivAt_scaled_reciprocal c v0, mul_ne_zero (neg_ne_zero.2 d0) (inv_ne_zero (pow_ne_zero 2 v0))⟩, by ring, ?_, ?_⟩
  · simp only [hv, w6, not_false_eq_true, and_self]
  · field_simp

theorem rubi01_04_01Rule068BinomialPowerSubstitution_holds_real : rubi01_04_01Rule068BinomialPowerSubstitution.HoldsForAllExponents .real := rubi01_04_01Rule068BinomialPowerSubstitution_holds_of_laws InterpretationLaws.real .real .real

theorem rubi01_04_01Rule068BinomialPowerSubstitution_holds_complex : rubi01_04_01Rule068BinomialPowerSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_04_01Rule068BinomialPowerSubstitution_holds_of_laws InterpretationLaws.complex .complex .complex

theorem rubi01_04_01Rule071TrinomialPowerSubstitution_holds_of_laws (L : InterpretationLaws I P) (O : InterpretationLawsNearPoint I P) (J : PowerIdentities I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_04_01Rule071TrinomialPowerSubstitution.conditions rubi01_04_01Rule071TrinomialPowerSubstitution.body rubi01_04_01Rule071TrinomialPowerSubstitution.result rubi01_04_01Rule071TrinomialPowerSubstitution.integrals rubi01_04_01Rule071TrinomialPowerSubstitution.substs := by
  refine L.substitution_holds_with_locally_constant_factor (fun _ => True) (by decide) (fun ρ h => ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩) (fun ρ => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1)
    fun env hc t hF => ?_
  simp only [rubi01_04_01Rule071TrinomialPowerSubstitution] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p, env "n2" = n2 at hc hF ⊢
  obtain ⟨rfl, d0⟩ := hc
  refine ⟨-d, fun v => -d * (v ^ 2)⁻¹, ?_⟩
  filter_upwards [hF] with v hv
  have v0 : v ≠ 0 := by simp only [hv, ne_eq, not_false_eq_true]
  have y0 : d * v⁻¹ ≠ 0 := mul_ne_zero d0 (inv_ne_zero v0)
  have w6 : ¬(d * v⁻¹) ^ 2 = 0 := pow_ne_zero 2 y0
  refine ⟨⟨v0, hasStrictDerivAt_scaled_reciprocal d v0, mul_ne_zero (neg_ne_zero.2 d0) (inv_ne_zero (pow_ne_zero 2 v0))⟩, by ring, ?_, ?_⟩
  · simp only [hv, w6, not_false_eq_true, and_self, or_true]
  · field_simp

theorem rubi01_04_01Rule071TrinomialPowerSubstitution_holds_real : rubi01_04_01Rule071TrinomialPowerSubstitution.HoldsForAllExponents .real := rubi01_04_01Rule071TrinomialPowerSubstitution_holds_of_laws InterpretationLaws.real .real .real

theorem rubi01_04_01Rule071TrinomialPowerSubstitution_holds_complex : rubi01_04_01Rule071TrinomialPowerSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_04_01Rule071TrinomialPowerSubstitution_holds_of_laws InterpretationLaws.complex .complex .complex

theorem rubi01_04_01Rule074TrinomialPowerSubstitution_holds_of_laws (L : InterpretationLaws I P) (O : InterpretationLawsNearPoint I P) (J : PowerIdentities I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_04_01Rule074TrinomialPowerSubstitution.conditions rubi01_04_01Rule074TrinomialPowerSubstitution.body rubi01_04_01Rule074TrinomialPowerSubstitution.result rubi01_04_01Rule074TrinomialPowerSubstitution.integrals rubi01_04_01Rule074TrinomialPowerSubstitution.substs := by
  refine L.substitution_holds_with_locally_constant_factor (fun _ => True) (by decide) (fun ρ h => ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩) (fun ρ => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1)
    fun env hc t hF => ?_
  simp only [rubi01_04_01Rule074TrinomialPowerSubstitution] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p, env "n2" = n2 at hc hF ⊢
  obtain ⟨rfl, hn, d0⟩ := hc
  refine ⟨-d, fun v => -d * (v ^ 2)⁻¹, ?_⟩
  filter_upwards [hF] with v hv
  have v0 : v ≠ 0 := by simp only [hv, ne_eq, not_false_eq_true]
  have y0 : d * v⁻¹ ≠ 0 := mul_ne_zero d0 (inv_ne_zero v0)
  have hk : P.powDefined v (-2 * n) := by simp only [hv]
  have hj : P.powDefined v (2 * n) := by
    have := L.pow_neg_defined hk
    rwa [show -(-2 * n) = 2 * n by ring] at this
  obtain ⟨z1, z2, z3⟩ := L.pow_scaled_reciprocal O J d0 hn hj
  have z4 := L.alg.ne_zero _ _ z1
  have z5 : P.pow v (-2 * n) = (P.pow v (2 * n))⁻¹ := by
    rw [show -2 * n = -(2 * n) by ring]; exact L.pow_neg hj
  have z6 : ∀ k : 𝕜, k * (P.pow d (2 * n))⁻¹ * P.pow (d * v⁻¹) (2 * n) = k * P.pow v (-2 * n) := fun k => by
    rw [z3, z5]; field_simp
  simp only [z6]
  have w6 : ¬(d * v⁻¹) ^ 2 = 0 := pow_ne_zero 2 y0
  refine ⟨⟨v0, hasStrictDerivAt_scaled_reciprocal d v0, mul_ne_zero (neg_ne_zero.2 d0) (inv_ne_zero (pow_ne_zero 2 v0))⟩, by ring, ?_, ?_⟩
  · simp only [hv, z1, z2, z4, w6, y0, not_false_eq_true, and_self, or_true]
  · field_simp

theorem rubi01_04_01Rule074TrinomialPowerSubstitution_holds_real : rubi01_04_01Rule074TrinomialPowerSubstitution.HoldsForAllExponents .real := rubi01_04_01Rule074TrinomialPowerSubstitution_holds_of_laws InterpretationLaws.real .real .real

theorem rubi01_04_01Rule074TrinomialPowerSubstitution_holds_complex : rubi01_04_01Rule074TrinomialPowerSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_04_01Rule074TrinomialPowerSubstitution_holds_of_laws InterpretationLaws.complex .complex .complex

theorem rubi01_04_01Rule069XPowerTimesBinomialPowerSubstitution_holds_of_laws (L : InterpretationLaws I P) (O : InterpretationLawsNearPoint I P) (J : PowerIdentities I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_04_01Rule069XPowerTimesBinomialPowerSubstitution.conditions rubi01_04_01Rule069XPowerTimesBinomialPowerSubstitution.body rubi01_04_01Rule069XPowerTimesBinomialPowerSubstitution.result rubi01_04_01Rule069XPowerTimesBinomialPowerSubstitution.integrals rubi01_04_01Rule069XPowerTimesBinomialPowerSubstitution.substs := by
  refine L.substitution_holds_with_locally_constant_factor (fun _ => True) (by decide) (fun ρ h => ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩) (fun ρ => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1)
    fun env hc t hF => ?_
  simp only [rubi01_04_01Rule069XPowerTimesBinomialPowerSubstitution] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p, env "m" = m at hc hF ⊢
  obtain ⟨hm, d0⟩ := hc
  refine ⟨-(P.pow c m * c), fun v => -c * (v ^ 2)⁻¹, ?_⟩
  filter_upwards [hF] with v hv
  have hx : P.powDefined v m := by simp only [hv]
  have v0 := L.pow.ne_zero _ _ hx
  obtain ⟨u1, w1, u2⟩ := L.pow_scaled_reciprocal O J d0 hm hx
  have u3 := L.shift (e := m + 1) 1 1 u1 rfl (by push_cast; ring) rfl
  simp only [zpow_one] at u3
  have u4 := L.alg.ne_zero _ _ u1
  have u5 := L.alg.ne_zero _ _ hx
  have y0 : c * v⁻¹ ≠ 0 := mul_ne_zero d0 (inv_ne_zero v0)
  obtain ⟨w4, w5⟩ := L.pow_add_two w1
  rw [w5, u2, u3.2]
  have w6 : ¬P.pow c m * (P.pow v m)⁻¹ * (c * v⁻¹) ^ 2 = 0 :=
    mul_ne_zero (mul_ne_zero u4 (inv_ne_zero u5)) (pow_ne_zero 2 y0)
  refine ⟨⟨v0, hasStrictDerivAt_scaled_reciprocal c v0, mul_ne_zero (neg_ne_zero.2 d0) (inv_ne_zero (pow_ne_zero 2 v0))⟩, ⟨u3.1, by ring⟩, ?_, ?_⟩
  · simp only [hv, w4, w6, not_false_eq_true, and_self]
  · field_simp

theorem rubi01_04_01Rule069XPowerTimesBinomialPowerSubstitution_holds_real : rubi01_04_01Rule069XPowerTimesBinomialPowerSubstitution.HoldsForAllExponents .real := rubi01_04_01Rule069XPowerTimesBinomialPowerSubstitution_holds_of_laws InterpretationLaws.real .real .real

theorem rubi01_04_01Rule069XPowerTimesBinomialPowerSubstitution_holds_complex : rubi01_04_01Rule069XPowerTimesBinomialPowerSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_04_01Rule069XPowerTimesBinomialPowerSubstitution_holds_of_laws InterpretationLaws.complex .complex .complex

theorem rubi01_04_01Rule072XPowerTimesTrinomialPowerSubstitution_holds_of_laws (L : InterpretationLaws I P) (O : InterpretationLawsNearPoint I P) (J : PowerIdentities I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_04_01Rule072XPowerTimesTrinomialPowerSubstitution.conditions rubi01_04_01Rule072XPowerTimesTrinomialPowerSubstitution.body rubi01_04_01Rule072XPowerTimesTrinomialPowerSubstitution.result rubi01_04_01Rule072XPowerTimesTrinomialPowerSubstitution.integrals rubi01_04_01Rule072XPowerTimesTrinomialPowerSubstitution.substs := by
  refine L.substitution_holds_with_locally_constant_factor (fun _ => True) (by decide) (fun ρ h => ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩) (fun ρ => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1)
    fun env hc t hF => ?_
  simp only [rubi01_04_01Rule072XPowerTimesTrinomialPowerSubstitution] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p, env "m" = m, env "n2" = n2 at hc hF ⊢
  obtain ⟨rfl, hm, d0⟩ := hc
  refine ⟨-(P.pow d m * d), fun v => -d * (v ^ 2)⁻¹, ?_⟩
  filter_upwards [hF] with v hv
  have hx : P.powDefined v m := by simp only [hv]
  have v0 := L.pow.ne_zero _ _ hx
  obtain ⟨u1, w1, u2⟩ := L.pow_scaled_reciprocal O J d0 hm hx
  have u3 := L.shift (e := m + 1) 1 1 u1 rfl (by push_cast; ring) rfl
  simp only [zpow_one] at u3
  have u4 := L.alg.ne_zero _ _ u1
  have u5 := L.alg.ne_zero _ _ hx
  have y0 : d * v⁻¹ ≠ 0 := mul_ne_zero d0 (inv_ne_zero v0)
  obtain ⟨w4, w5⟩ := L.pow_add_two w1
  rw [w5, u2, u3.2]
  have w6 : ¬P.pow d m * (P.pow v m)⁻¹ * (d * v⁻¹) ^ 2 = 0 :=
    mul_ne_zero (mul_ne_zero u4 (inv_ne_zero u5)) (pow_ne_zero 2 y0)
  refine ⟨⟨v0, hasStrictDerivAt_scaled_reciprocal d v0, mul_ne_zero (neg_ne_zero.2 d0) (inv_ne_zero (pow_ne_zero 2 v0))⟩, ⟨u3.1, by ring⟩, ?_, ?_⟩
  · simp only [hv, w4, w6, not_false_eq_true, and_self, or_true]
  · field_simp

theorem rubi01_04_01Rule072XPowerTimesTrinomialPowerSubstitution_holds_real : rubi01_04_01Rule072XPowerTimesTrinomialPowerSubstitution.HoldsForAllExponents .real := rubi01_04_01Rule072XPowerTimesTrinomialPowerSubstitution_holds_of_laws InterpretationLaws.real .real .real

theorem rubi01_04_01Rule072XPowerTimesTrinomialPowerSubstitution_holds_complex : rubi01_04_01Rule072XPowerTimesTrinomialPowerSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_04_01Rule072XPowerTimesTrinomialPowerSubstitution_holds_of_laws InterpretationLaws.complex .complex .complex

theorem rubi01_04_01Rule075XPowerTimesTrinomialPowerSubstitution_holds_of_laws (L : InterpretationLaws I P) (O : InterpretationLawsNearPoint I P) (J : PowerIdentities I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_04_01Rule075XPowerTimesTrinomialPowerSubstitution.conditions rubi01_04_01Rule075XPowerTimesTrinomialPowerSubstitution.body rubi01_04_01Rule075XPowerTimesTrinomialPowerSubstitution.result rubi01_04_01Rule075XPowerTimesTrinomialPowerSubstitution.integrals rubi01_04_01Rule075XPowerTimesTrinomialPowerSubstitution.substs := by
  refine L.substitution_holds_with_locally_constant_factor (fun _ => True) (by decide) (fun ρ h => ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩) (fun ρ => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1)
    fun env hc t hF => ?_
  simp only [rubi01_04_01Rule075XPowerTimesTrinomialPowerSubstitution] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p, env "m" = m, env "n2" = n2 at hc hF ⊢
  obtain ⟨rfl, hm, hn, d0⟩ := hc
  refine ⟨-(P.pow d m * d), fun v => -d * (v ^ 2)⁻¹, ?_⟩
  filter_upwards [hF] with v hv
  have hx : P.powDefined v m := by simp only [hv]
  have v0 := L.pow.ne_zero _ _ hx
  obtain ⟨u1, w1, u2⟩ := L.pow_scaled_reciprocal O J d0 hm hx
  have u3 := L.shift (e := m + 1) 1 1 u1 rfl (by push_cast; ring) rfl
  simp only [zpow_one] at u3
  have u4 := L.alg.ne_zero _ _ u1
  have u5 := L.alg.ne_zero _ _ hx
  have y0 : d * v⁻¹ ≠ 0 := mul_ne_zero d0 (inv_ne_zero v0)
  obtain ⟨w4, w5⟩ := L.pow_add_two w1
  have hk : P.powDefined v (-2 * n) := by simp only [hv]
  have hj : P.powDefined v (2 * n) := by
    have := L.pow_neg_defined hk
    rwa [show -(-2 * n) = 2 * n by ring] at this
  obtain ⟨z1, z2, z3⟩ := L.pow_scaled_reciprocal O J d0 hn hj
  have z4 := L.alg.ne_zero _ _ z1
  have z5 : P.pow v (-2 * n) = (P.pow v (2 * n))⁻¹ := by
    rw [show -2 * n = -(2 * n) by ring]; exact L.pow_neg hj
  have z6 : ∀ k : 𝕜, k * (P.pow d (2 * n))⁻¹ * P.pow (d * v⁻¹) (2 * n) = k * P.pow v (-2 * n) := fun k => by
    rw [z3, z5]; field_simp
  simp only [z6]
  rw [w5, u2, u3.2]
  have w6 : ¬P.pow d m * (P.pow v m)⁻¹ * (d * v⁻¹) ^ 2 = 0 :=
    mul_ne_zero (mul_ne_zero u4 (inv_ne_zero u5)) (pow_ne_zero 2 y0)
  refine ⟨⟨v0, hasStrictDerivAt_scaled_reciprocal d v0, mul_ne_zero (neg_ne_zero.2 d0) (inv_ne_zero (pow_ne_zero 2 v0))⟩, ⟨u3.1, by ring⟩, ?_, ?_⟩
  · simp only [hv, z1, z2, z4, w4, w6, y0, not_false_eq_true, and_self, or_true]
  · field_simp

theorem rubi01_04_01Rule075XPowerTimesTrinomialPowerSubstitution_holds_real : rubi01_04_01Rule075XPowerTimesTrinomialPowerSubstitution.HoldsForAllExponents .real := rubi01_04_01Rule075XPowerTimesTrinomialPowerSubstitution_holds_of_laws InterpretationLaws.real .real .real

theorem rubi01_04_01Rule075XPowerTimesTrinomialPowerSubstitution_holds_complex : rubi01_04_01Rule075XPowerTimesTrinomialPowerSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_04_01Rule075XPowerTimesTrinomialPowerSubstitution_holds_of_laws InterpretationLaws.complex .complex .complex

theorem rubi01_04_01Rule070XPowerTimesBinomialPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_01Rule070XPowerTimesBinomialPowerSubstitution.heads rubi01_04_01Rule070XPowerTimesBinomialPowerSubstitution .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_substitution_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_04_01Rule070XPowerTimesBinomialPowerSubstitution.heads]) (fun E => ?_) fun E => ?_
  · refine branchCutsAreThin_of_varying_bases fun env hc t _ hF e he => ?_
    obtain rfl := List.mem_singleton.1 he
    refine hasNonzeroDerivativeNear_of_varying_base _ hc (by decide) (hF.mono fun v hv => ?_)
    simp only [rubi01_04_01Rule070XPowerTimesBinomialPowerSubstitution] at hv ⊢
    read_rule at hv ⊢
    simp only [hv, not_false_eq_true]
  refine (InterpretationLaws.complexWithHeads E).substitution_holds_with_locally_constant_factor _ (by decide) (fun ρ h => termIsDefined_and_mem_slitPlane_of_undefinedOnBranchCutsOf E _ _ ρ h) (fun ρ => ?_) fun env hc t hF => ?_
  · rw [evalWithPowers_undefinedOnBranchCutsOf, ((InterpretationLaws.complexWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
  simp only [rubi01_04_01Rule070XPowerTimesBinomialPowerSubstitution] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p at hc hF ⊢
  have d0 := hc
  obtain ⟨ω, hω⟩ := exists_eventually_scaled_pow_eq_const_mul_reciprocal_complex E (e := d) (d := c) (m := m) (t := t)
    (hF.mono fun v hv => ⟨by simp only [hv], hv.2⟩)
  refine ⟨-c * ω, fun v => -c * (v ^ 2)⁻¹, ?_⟩
  filter_upwards [hF, hω] with v hv ⟨v0, w1, w2⟩
  have y0 : c * v⁻¹ ≠ 0 := mul_ne_zero d0 (inv_ne_zero v0)
  have w3 := (InterpretationLaws.complexWithHeads E).alg.ne_zero _ _ w1
  obtain ⟨w4, w5⟩ := (InterpretationLaws.complexWithHeads E).pow_add_two w1
  rw [w2, w5]
  generalize (PowerExtension.complexWithHeads E).pow (c * v⁻¹) m = Y at w3 ⊢
  have w6 : ¬Y * (c * v⁻¹) ^ 2 = 0 := mul_ne_zero w3 (pow_ne_zero 2 y0)
  refine ⟨⟨v0, hasStrictDerivAt_scaled_reciprocal c v0, mul_ne_zero (neg_ne_zero.2 d0) (inv_ne_zero (pow_ne_zero 2 v0))⟩, ⟨by simp only [hv, w1, not_false_eq_true, and_self], by field_simp⟩, ?_, ?_⟩
  · simp only [hv, w4, w6, not_false_eq_true, and_self]
  · field_simp

theorem rubi01_04_01Rule070XPowerTimesBinomialPowerSubstitutionCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_01Rule070XPowerTimesBinomialPowerSubstitutionCorrected.heads rubi01_04_01Rule070XPowerTimesBinomialPowerSubstitutionCorrected .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_04_01Rule070XPowerTimesBinomialPowerSubstitutionCorrected.heads], fun E _ => (InterpretationLaws.realWithHeads E).substitution_holds_with_locally_constant_factor (fun _ => True) (by decide)
    (fun ρ h => ⟨((InterpretationLaws.realWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩) (fun ρ => ((InterpretationLaws.realWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).1) fun env hc t hF => ?_⟩
  simp only [rubi01_04_01Rule070XPowerTimesBinomialPowerSubstitutionCorrected, rubi01_04_01Rule070XPowerTimesBinomialPowerSubstitution] at hc hF ⊢
  read_rule at hc hF ⊢
  simp only [withHeadInterpretation_abs, withHeadInterpretation_abs_defined, true_and, and_true] at hF ⊢
  generalize env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p at hc hF ⊢
  have d0 := hc
  obtain ⟨ω, hω⟩ := exists_eventually_scaled_pow_eq_const_mul_reciprocal_real E (e := d) (d := c) (m := m) (t := t) d0 (hF.mono fun v hv => by simp only [hv])
  refine ⟨-c * ω, fun v => -c * (v ^ 2)⁻¹, ?_⟩
  filter_upwards [hF, hω] with v hv ⟨v0, w1, w2⟩
  have y0 : c * v⁻¹ ≠ 0 := mul_ne_zero d0 (inv_ne_zero v0)
  have w3 := (InterpretationLaws.realWithHeads E).alg.ne_zero _ _ w1
  obtain ⟨w4, w5⟩ := (InterpretationLaws.realWithHeads E).pow_add_two w1
  rw [sq_abs] at w5
  rw [w2, w5]
  generalize (PowerExtension.realWithHeads E).pow |c * v⁻¹| m = Y at w3 ⊢
  have w6 : ¬Y * (c * v⁻¹) ^ 2 = 0 := mul_ne_zero w3 (pow_ne_zero 2 y0)
  refine ⟨⟨v0, hasStrictDerivAt_scaled_reciprocal c v0, mul_ne_zero (neg_ne_zero.2 d0) (inv_ne_zero (pow_ne_zero 2 v0))⟩, ⟨by simp only [hv, w1, not_false_eq_true, and_self], by field_simp⟩, ?_, ?_⟩
  · simp only [hv, w4, w6, not_false_eq_true, and_self]
  · field_simp

theorem rubi01_04_01Rule073XPowerTimesTrinomialPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_01Rule073XPowerTimesTrinomialPowerSubstitution.heads rubi01_04_01Rule073XPowerTimesTrinomialPowerSubstitution .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_substitution_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_04_01Rule073XPowerTimesTrinomialPowerSubstitution.heads]) (fun E => ?_) fun E => ?_
  · refine branchCutsAreThin_of_varying_bases fun env hc t _ hF e he => ?_
    obtain rfl := List.mem_singleton.1 he
    refine hasNonzeroDerivativeNear_of_varying_base _ hc (by decide) (hF.mono fun v hv => ?_)
    simp only [rubi01_04_01Rule073XPowerTimesTrinomialPowerSubstitution] at hv ⊢
    read_rule at hv ⊢
    simp only [hv, not_false_eq_true]
  refine (InterpretationLaws.complexWithHeads E).substitution_holds_with_locally_constant_factor _ (by decide) (fun ρ h => termIsDefined_and_mem_slitPlane_of_undefinedOnBranchCutsOf E _ _ ρ h) (fun ρ => ?_) fun env hc t hF => ?_
  · rw [evalWithPowers_undefinedOnBranchCutsOf, ((InterpretationLaws.complexWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
  simp only [rubi01_04_01Rule073XPowerTimesTrinomialPowerSubstitution] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "d" = d, env "n" = n, env "c" = c, env "n2" = n2, env "p" = p at hc hF ⊢
  obtain ⟨rfl, d0⟩ := hc
  obtain ⟨ω, hω⟩ := exists_eventually_scaled_pow_eq_const_mul_reciprocal_complex E (e := e) (d := d) (m := m) (t := t)
    (hF.mono fun v hv => ⟨by simp only [hv], hv.2⟩)
  refine ⟨-d * ω, fun v => -d * (v ^ 2)⁻¹, ?_⟩
  filter_upwards [hF, hω] with v hv ⟨v0, w1, w2⟩
  have y0 : d * v⁻¹ ≠ 0 := mul_ne_zero d0 (inv_ne_zero v0)
  have w3 := (InterpretationLaws.complexWithHeads E).alg.ne_zero _ _ w1
  obtain ⟨w4, w5⟩ := (InterpretationLaws.complexWithHeads E).pow_add_two w1
  rw [w2, w5]
  generalize (PowerExtension.complexWithHeads E).pow (d * v⁻¹) m = Y at w3 ⊢
  have w6 : ¬Y * (d * v⁻¹) ^ 2 = 0 := mul_ne_zero w3 (pow_ne_zero 2 y0)
  refine ⟨⟨v0, hasStrictDerivAt_scaled_reciprocal d v0, mul_ne_zero (neg_ne_zero.2 d0) (inv_ne_zero (pow_ne_zero 2 v0))⟩, ⟨by simp only [hv, w1, not_false_eq_true, and_self], by field_simp⟩, ?_, ?_⟩
  · simp only [hv, w4, w6, not_false_eq_true, and_self, or_true]
  · field_simp

theorem rubi01_04_01Rule073XPowerTimesTrinomialPowerSubstitutionCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_01Rule073XPowerTimesTrinomialPowerSubstitutionCorrected.heads rubi01_04_01Rule073XPowerTimesTrinomialPowerSubstitutionCorrected .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_04_01Rule073XPowerTimesTrinomialPowerSubstitutionCorrected.heads], fun E _ => (InterpretationLaws.realWithHeads E).substitution_holds_with_locally_constant_factor (fun _ => True) (by decide)
    (fun ρ h => ⟨((InterpretationLaws.realWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩) (fun ρ => ((InterpretationLaws.realWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).1) fun env hc t hF => ?_⟩
  simp only [rubi01_04_01Rule073XPowerTimesTrinomialPowerSubstitutionCorrected, rubi01_04_01Rule073XPowerTimesTrinomialPowerSubstitution] at hc hF ⊢
  read_rule at hc hF ⊢
  simp only [withHeadInterpretation_abs, withHeadInterpretation_abs_defined, true_and, and_true] at hF ⊢
  generalize env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "d" = d, env "n" = n, env "c" = c, env "n2" = n2, env "p" = p at hc hF ⊢
  obtain ⟨rfl, d0⟩ := hc
  obtain ⟨ω, hω⟩ := exists_eventually_scaled_pow_eq_const_mul_reciprocal_real E (e := e) (d := d) (m := m) (t := t) d0 (hF.mono fun v hv => by simp only [hv])
  refine ⟨-d * ω, fun v => -d * (v ^ 2)⁻¹, ?_⟩
  filter_upwards [hF, hω] with v hv ⟨v0, w1, w2⟩
  have y0 : d * v⁻¹ ≠ 0 := mul_ne_zero d0 (inv_ne_zero v0)
  have w3 := (InterpretationLaws.realWithHeads E).alg.ne_zero _ _ w1
  obtain ⟨w4, w5⟩ := (InterpretationLaws.realWithHeads E).pow_add_two w1
  rw [sq_abs] at w5
  rw [w2, w5]
  generalize (PowerExtension.realWithHeads E).pow |d * v⁻¹| m = Y at w3 ⊢
  have w6 : ¬Y * (d * v⁻¹) ^ 2 = 0 := mul_ne_zero w3 (pow_ne_zero 2 y0)
  refine ⟨⟨v0, hasStrictDerivAt_scaled_reciprocal d v0, mul_ne_zero (neg_ne_zero.2 d0) (inv_ne_zero (pow_ne_zero 2 v0))⟩, ⟨by simp only [hv, w1, not_false_eq_true, and_self], by field_simp⟩, ?_, ?_⟩
  · simp only [hv, w4, w6, not_false_eq_true, and_self, or_true]
  · field_simp

theorem rubi01_04_01Rule076XPowerTimesTrinomialPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_01Rule076XPowerTimesTrinomialPowerSubstitution.heads rubi01_04_01Rule076XPowerTimesTrinomialPowerSubstitution .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_substitution_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_04_01Rule076XPowerTimesTrinomialPowerSubstitution.heads]) (fun E => ?_) fun E => ?_
  · refine branchCutsAreThin_of_varying_bases fun env hc t _ hF e he => ?_
    obtain rfl := List.mem_singleton.1 he
    refine hasNonzeroDerivativeNear_of_varying_base _ hc (by decide) (hF.mono fun v hv => ?_)
    simp only [rubi01_04_01Rule076XPowerTimesTrinomialPowerSubstitution] at hv ⊢
    read_rule at hv ⊢
    simp only [hv, not_false_eq_true]
  refine (InterpretationLaws.complexWithHeads E).substitution_holds_with_locally_constant_factor _ (by decide) (fun ρ h => termIsDefined_and_mem_slitPlane_of_undefinedOnBranchCutsOf E _ _ ρ h) (fun ρ => ?_) fun env hc t hF => ?_
  · rw [evalWithPowers_undefinedOnBranchCutsOf, ((InterpretationLaws.complexWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
  simp only [rubi01_04_01Rule076XPowerTimesTrinomialPowerSubstitution] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "d" = d, env "n" = n, env "c" = c, env "n2" = n2, env "p" = p at hc hF ⊢
  obtain ⟨rfl, hn, d0⟩ := hc
  obtain ⟨ω, hω⟩ := exists_eventually_scaled_pow_eq_const_mul_reciprocal_complex E (e := e) (d := d) (m := m) (t := t)
    (hF.mono fun v hv => ⟨by simp only [hv], hv.2⟩)
  refine ⟨-d * ω, fun v => -d * (v ^ 2)⁻¹, ?_⟩
  filter_upwards [hF, hω] with v hv ⟨v0, w1, w2⟩
  have y0 : d * v⁻¹ ≠ 0 := mul_ne_zero d0 (inv_ne_zero v0)
  have w3 := (InterpretationLaws.complexWithHeads E).alg.ne_zero _ _ w1
  obtain ⟨w4, w5⟩ := (InterpretationLaws.complexWithHeads E).pow_add_two w1
  have hk : (PowerExtension.complexWithHeads E).powDefined v (-2 * n) := by simp only [hv]
  have hj : (PowerExtension.complexWithHeads E).powDefined v (2 * n) := by
    have := (InterpretationLaws.complexWithHeads E).pow_neg_defined hk
    rwa [show -(-2 * n) = 2 * n by ring] at this
  obtain ⟨z1, z2, z3⟩ := (InterpretationLaws.complexWithHeads E).pow_scaled_reciprocal (.complexWithHeads E) (.complexWithHeads E) d0 hn hj
  have z4 := (InterpretationLaws.complexWithHeads E).alg.ne_zero _ _ z1
  have z5 : (PowerExtension.complexWithHeads E).pow v (-2 * n) = ((PowerExtension.complexWithHeads E).pow v (2 * n))⁻¹ := by
    rw [show -2 * n = -(2 * n) by ring]; exact (InterpretationLaws.complexWithHeads E).pow_neg hj
  have z6 : ∀ k : ℂ, k * ((PowerExtension.complexWithHeads E).pow d (2 * n))⁻¹ * (PowerExtension.complexWithHeads E).pow (d * v⁻¹) (2 * n) = k * (PowerExtension.complexWithHeads E).pow v (-2 * n) := fun k => by
    rw [z3, z5]; field_simp
  simp only [z6]
  rw [w2, w5]
  generalize (PowerExtension.complexWithHeads E).pow (d * v⁻¹) m = Y at w3 ⊢
  have w6 : ¬Y * (d * v⁻¹) ^ 2 = 0 := mul_ne_zero w3 (pow_ne_zero 2 y0)
  refine ⟨⟨v0, hasStrictDerivAt_scaled_reciprocal d v0, mul_ne_zero (neg_ne_zero.2 d0) (inv_ne_zero (pow_ne_zero 2 v0))⟩, ⟨by simp only [hv, w1, not_false_eq_true, and_self], by field_simp⟩, ?_, ?_⟩
  · simp only [hv, z1, z2, z4, w4, w6, y0, not_false_eq_true, and_self, or_true]
  · field_simp

theorem rubi01_04_01Rule076XPowerTimesTrinomialPowerSubstitutionCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_01Rule076XPowerTimesTrinomialPowerSubstitutionCorrected.heads rubi01_04_01Rule076XPowerTimesTrinomialPowerSubstitutionCorrected .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_04_01Rule076XPowerTimesTrinomialPowerSubstitutionCorrected.heads], fun E _ => (InterpretationLaws.realWithHeads E).substitution_holds_with_locally_constant_factor (fun _ => True) (by decide)
    (fun ρ h => ⟨((InterpretationLaws.realWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩) (fun ρ => ((InterpretationLaws.realWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).1) fun env hc t hF => ?_⟩
  simp only [rubi01_04_01Rule076XPowerTimesTrinomialPowerSubstitutionCorrected, rubi01_04_01Rule076XPowerTimesTrinomialPowerSubstitution] at hc hF ⊢
  read_rule at hc hF ⊢
  simp only [withHeadInterpretation_abs, withHeadInterpretation_abs_defined, true_and, and_true] at hF ⊢
  generalize env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "d" = d, env "n" = n, env "c" = c, env "n2" = n2, env "p" = p at hc hF ⊢
  obtain ⟨rfl, hn, d0⟩ := hc
  obtain ⟨ω, hω⟩ := exists_eventually_scaled_pow_eq_const_mul_reciprocal_real E (e := e) (d := d) (m := m) (t := t) d0 (hF.mono fun v hv => by simp only [hv])
  refine ⟨-d * ω, fun v => -d * (v ^ 2)⁻¹, ?_⟩
  filter_upwards [hF, hω] with v hv ⟨v0, w1, w2⟩
  have y0 : d * v⁻¹ ≠ 0 := mul_ne_zero d0 (inv_ne_zero v0)
  have w3 := (InterpretationLaws.realWithHeads E).alg.ne_zero _ _ w1
  obtain ⟨w4, w5⟩ := (InterpretationLaws.realWithHeads E).pow_add_two w1
  rw [sq_abs] at w5
  have hk : (PowerExtension.realWithHeads E).powDefined v (-2 * n) := by simp only [hv]
  have hj : (PowerExtension.realWithHeads E).powDefined v (2 * n) := by
    have := (InterpretationLaws.realWithHeads E).pow_neg_defined hk
    rwa [show -(-2 * n) = 2 * n by ring] at this
  obtain ⟨z1, z2, z3⟩ := (InterpretationLaws.realWithHeads E).pow_scaled_reciprocal (.realWithHeads E) (.realWithHeads E) d0 hn hj
  have z4 := (InterpretationLaws.realWithHeads E).alg.ne_zero _ _ z1
  have z5 : (PowerExtension.realWithHeads E).pow v (-2 * n) = ((PowerExtension.realWithHeads E).pow v (2 * n))⁻¹ := by
    rw [show -2 * n = -(2 * n) by ring]; exact (InterpretationLaws.realWithHeads E).pow_neg hj
  have z6 : ∀ k : ℝ, k * ((PowerExtension.realWithHeads E).pow d (2 * n))⁻¹ * (PowerExtension.realWithHeads E).pow (d * v⁻¹) (2 * n) = k * (PowerExtension.realWithHeads E).pow v (-2 * n) := fun k => by
    rw [z3, z5]; field_simp
  simp only [z6]
  rw [w2, w5]
  generalize (PowerExtension.realWithHeads E).pow |d * v⁻¹| m = Y at w3 ⊢
  have w6 : ¬Y * (d * v⁻¹) ^ 2 = 0 := mul_ne_zero w3 (pow_ne_zero 2 y0)
  refine ⟨⟨v0, hasStrictDerivAt_scaled_reciprocal d v0, mul_ne_zero (neg_ne_zero.2 d0) (inv_ne_zero (pow_ne_zero 2 v0))⟩, ⟨by simp only [hv, w1, not_false_eq_true, and_self], by field_simp⟩, ?_, ?_⟩
  · simp only [hv, z1, z2, z4, w4, w6, y0, not_false_eq_true, and_self, or_true]
  · field_simp

end OSR.Rubi
