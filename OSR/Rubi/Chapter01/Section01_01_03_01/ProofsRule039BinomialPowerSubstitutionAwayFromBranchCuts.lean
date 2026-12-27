module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.HeadSemantics
public import OSR.Rubi.Chapter01.Section01_01_03_01.StatedRules001To056AndVersion4_16Rules002To052
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.BinomialQuotient
import OSR.Toolkit.LocalSubstitution
import OSR.Toolkit.LocallyConstantBases
import OSR.Toolkit.PowerWeight
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Rubi 4.17.3.0 1.1.3.1 #39 off the branch cut of its substituted argument. -/
def rubi01_01_03_01Rule039BinomialPowerSubstitutionAwayFromBranchCuts : CalculusRule :=
  { rubi01_01_03_01Rule039BinomialPowerSubstitution with
    id := "integration.rubi01_01_03_01Rule039BinomialPowerSubstitutionAwayFromBranchCuts"
    offCutComplex := [(.app2 .mul (.pow (.var "x") (.var "n")) (.pow (.app2 .add (.var "a")
      (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.int (-1))))] }

/-- The rule uses no additional semantic heads. -/
noncomputable def rubi01_01_03_01Rule039BinomialPowerSubstitutionAwayFromBranchCuts.heads : List HeadSemantics := []

/-- Instance: `a = b = 1`, `n = 2`, `p = -1/2`, at `x = 1`. -/
theorem rubi01_01_03_01Rule039BinomialPowerSubstitutionAwayFromBranchCuts_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_01Rule039BinomialPowerSubstitutionAwayFromBranchCuts.heads
      rubi01_01_03_01Rule039BinomialPowerSubstitutionAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_substitution_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_01_03_01Rule039BinomialPowerSubstitutionAwayFromBranchCuts.heads]) ?_ ?_
  · intro E
    have L := InterpretationLaws.complexWithHeads E
    refine branchCutsAreThin_of_varying_bases fun env hc t _ hF e he => ?_
    obtain rfl := List.mem_singleton.1 he
    simp only [rubi01_01_03_01Rule039BinomialPowerSubstitutionAwayFromBranchCuts, rubi01_01_03_01Rule039BinomialPowerSubstitution] at hc hF ⊢
    read_rule at hc hF ⊢
    generalize env "a" = a, env "b" = b, env "n" = n, env "p" = p at hc hF ⊢
    obtain ⟨-, ha, -, hn, -⟩ := hc
    refine ⟨hF.mono (fun v hv => ⟨hv.1, hv.1, (L.pow.ne_zero _ _ hv.2)⟩),
      ⟨fun v => n * v ^ n * v⁻¹ * a * ((a + b * v ^ n) ^ 2)⁻¹, ?_⟩⟩
    exact nhdsWithin_le_nhds (hF.mono fun v hv =>
      let ⟨d, d0⟩ := L.hasStrictDerivAt_pow_div_binomial hn ha hv.1 (L.pow.ne_zero _ _ hv.2)
      ⟨d.hasDerivAt, d0⟩)
  · intro E
    have L := InterpretationLaws.complexWithHeads E
    refine L.substitution_holds_with_locally_constant_factor _ (by decide)
      (fun ρ h => termIsDefined_and_mem_slitPlane_of_undefinedOnBranchCutsOf E _ _ ρ h) (fun ρ => ?_)
      fun env hc t hF => ?_
    · rw [evalWithPowers_undefinedOnBranchCutsOf, (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
    simp only [rubi01_01_03_01Rule039BinomialPowerSubstitutionAwayFromBranchCuts, rubi01_01_03_01Rule039BinomialPowerSubstitution] at hc hF ⊢
    read_rule at hc hF ⊢
    generalize env "a" = a, env "b" = b, env "n" = n, env "p" = p at hc hF ⊢
    obtain ⟨⟨-, hp⟩, ha, -, hn, -⟩ := hc
    let U (v : ℂ) := a + b * v ^ n
    let y (v : ℂ) := v ^ n * (U v)⁻¹
    let κ (v : ℂ) := v * (U v) ^ p * (y v) ^ p * n⁻¹
    have hnp : 1 + n * p = 0 := by
      field_simp [hn] at hp
      linear_combination hp
    have hk : ∀ᶠ v in 𝓝 t, κ v = κ t := eventually_const_of_hasDerivAt_zero (hF.mono fun v hv => by
      obtain ⟨⟨dX, dU⟩, dy⟩ := hv
      have v0 : v ≠ 0 := L.pow.ne_zero _ _ dX
      have U0 : U v ≠ 0 := L.pow.ne_zero _ _ dU
      have Y0 : y v ≠ 0 := Complex.slitPlane_ne_zero dy
      have d := hasStrictDerivAt_mul_pow L.pow dX (1 : ℂ)
      change HasStrictDerivAt (fun w : ℂ => 1 * (w ^ n)) (n * (1 * v ^ n) * v⁻¹) v at d
      simp only [one_mul] at d
      have dUp := L.pow.hasDerivAt_comp_div (f := U) (t := v) dU ((d.const_mul b).const_add a).hasDerivAt
      have dYp := L.pow.hasDerivAt_comp_div (f := y) (t := v) (show (PowerExtension.complexWithHeads E).powDefined (y v) p from .inl dy)
        (L.hasStrictDerivAt_pow_div_binomial hn ha dX U0).1.hasDerivAt
      refine ((((hasDerivAt_id' v).mul dUp).mul dYp).mul_const n⁻¹).congr_deriv ?_
      have X0 : v ^ n ≠ 0 := L.alg.ne_zero _ _ dX
      change ((1 * U v ^ p + v * (p * U v ^ p * (b * (n * v ^ n * v⁻¹)) / U v)) * y v ^ p +
        v * U v ^ p * (p * y v ^ p * (n * v ^ n * v⁻¹ * a * (U v ^ 2)⁻¹) / y v)) * n⁻¹ = 0
      have hy : y v = v ^ n * (U v)⁻¹ := rfl
      generalize U v ^ p = A
      generalize y v ^ p = B
      rw [hy]
      dsimp only [U] at U0 ⊢
      generalize v ^ n = X at X0 U0 ⊢
      field_simp
      linear_combination A * B * (a + b * X) * hnp)
    refine ⟨κ t, fun v => n * v ^ n * v⁻¹ * a * (U v ^ 2)⁻¹, ?_⟩
    filter_upwards [hF, hk] with v hv hκ
    obtain ⟨⟨dX, dU⟩, dy⟩ := hv
    have v0 : v ≠ 0 := L.pow.ne_zero _ _ dX
    have U0 : U v ≠ 0 := L.pow.ne_zero _ _ dU
    have X0 : v ^ n ≠ 0 := L.alg.ne_zero _ _ dX
    have Y0 : y v ≠ 0 := Complex.slitPlane_ne_zero dy
    have py0 : y v ^ p ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl Y0)
    have eqY : 1 + -1 * b * y v = a * (U v)⁻¹ := by
      change 1 + -1 * b * (v ^ n * (U v)⁻¹) = a * (U v)⁻¹
      field_simp [U0]
      dsimp only [U]
      ring
    have ep : y v ^ (p + 1) = y v ^ p * y v := by rw [Complex.cpow_add _ _ Y0, Complex.cpow_one]
    refine ⟨⟨⟨dX, dX, U0⟩, (L.hasStrictDerivAt_pow_div_binomial hn ha dX U0).1, (L.hasStrictDerivAt_pow_div_binomial hn ha dX U0).2⟩,
      ⟨⟨⟨⟨dX, dU⟩, ⟨dX, dX, U0⟩, .inl dy⟩, hn⟩, hκ⟩, ?_, ?_⟩
    · change _ ∧ y v ^ (p + 1) * (1 + -1 * b * y v) ≠ 0
      rw [ep, eqY]
      exact ⟨.inl dy, mul_ne_zero (mul_ne_zero py0 Y0) (mul_ne_zero ha (inv_ne_zero U0))⟩
    · simp only [one_mul]
      change U v ^ p = κ t * ((y v ^ (p + 1) * (1 + -1 * b * y v))⁻¹ * _)
      rw [← hκ]
      rw [ep, eqY]
      dsimp [κ, y]
      generalize hX : v ^ n = X at X0 ⊢
      generalize hU : U v = Q at U0 ⊢
      have Z0 : (X * Q⁻¹) ^ p ≠ 0 := by simpa only [← hX, ← hU, y] using py0
      field_simp
      exact (mul_div_cancel_right₀ _ (by simpa only [div_eq_mul_inv] using Z0)).symm

end OSR.Rubi
