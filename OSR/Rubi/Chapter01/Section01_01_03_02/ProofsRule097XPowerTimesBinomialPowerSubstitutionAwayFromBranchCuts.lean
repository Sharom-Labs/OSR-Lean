module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.HeadSemantics
public import OSR.Rubi.Chapter01.Section01_01_03_02.StatedRules001To113
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.BinomialQuotient
import OSR.Toolkit.FactorSlope
import OSR.Toolkit.LocalSubstitution
import OSR.Toolkit.LocallyConstantBases
import OSR.Toolkit.PowerWeight
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Rubi 4.17.3.0 1.1.3.2 #97 off the branch cut of its substituted argument. -/
def rubi01_01_03_02Rule097XPowerTimesBinomialPowerSubstitutionAwayFromBranchCuts : CalculusRule :=
  { rubi01_01_03_02Rule097XPowerTimesBinomialPowerSubstitution with
    id := "integration.rubi01_01_03_02Rule097XPowerTimesBinomialPowerSubstitutionAwayFromBranchCuts"
    offCutComplex := [(.app2 .mul (.pow (.var "x") (.var "n")) (.pow (.app2 .add (.var "a")
      (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.int (-1))))] }

/-- The rule uses no additional semantic heads. -/
noncomputable def rubi01_01_03_02Rule097XPowerTimesBinomialPowerSubstitutionAwayFromBranchCuts.heads : List HeadSemantics := []

/-- Instance: `a = b = 1`, `m = 1`, `n = 3`, `p = 1/3`, at `x = 1`. -/
theorem rubi01_01_03_02Rule097XPowerTimesBinomialPowerSubstitutionAwayFromBranchCuts_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule097XPowerTimesBinomialPowerSubstitutionAwayFromBranchCuts.heads
      rubi01_01_03_02Rule097XPowerTimesBinomialPowerSubstitutionAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_substitution_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule097XPowerTimesBinomialPowerSubstitutionAwayFromBranchCuts.heads]) ?_ ?_
  · intro E
    have L := InterpretationLaws.complexWithHeads E
    refine branchCutsAreThin_of_varying_bases fun env hc t _ hF e he => ?_
    obtain rfl := List.mem_singleton.1 he
    simp only [rubi01_01_03_02Rule097XPowerTimesBinomialPowerSubstitutionAwayFromBranchCuts, rubi01_01_03_02Rule097XPowerTimesBinomialPowerSubstitution] at hc hF ⊢
    read_rule at hc hF ⊢
    generalize env "a" = a, env "b" = b, env "n" = n, env "p" = p, env "m" = m at hc hF ⊢
    obtain ⟨-, -, ha, -, hn, -⟩ := hc
    refine ⟨hF.mono (fun v hv => ⟨hv.2.1, hv.2.1, (L.pow.ne_zero _ _ hv.2.2)⟩),
      ⟨fun v => n * v ^ n * v⁻¹ * a * ((a + b * v ^ n) ^ 2)⁻¹, ?_⟩⟩
    exact nhdsWithin_le_nhds (hF.mono fun v hv =>
      let ⟨d, d0⟩ := L.hasStrictDerivAt_pow_div_binomial hn ha hv.2.1 (L.pow.ne_zero _ _ hv.2.2)
      ⟨d.hasDerivAt, d0⟩)
  · intro E
    have L := InterpretationLaws.complexWithHeads E
    refine L.substitution_holds_with_locally_constant_factor _ (by decide)
      (fun ρ h => termIsDefined_and_mem_slitPlane_of_undefinedOnBranchCutsOf E _ _ ρ h) (fun ρ => ?_)
      fun env hc t hF => ?_
    · rw [evalWithPowers_undefinedOnBranchCutsOf, (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
    simp only [rubi01_01_03_02Rule097XPowerTimesBinomialPowerSubstitutionAwayFromBranchCuts, rubi01_01_03_02Rule097XPowerTimesBinomialPowerSubstitution] at hc hF ⊢
    read_rule at hc hF ⊢
    generalize env "a" = a, env "b" = b, env "n" = n, env "p" = p, env "m" = m at hc hF ⊢
    obtain ⟨hk, -, ha, -, hn, -⟩ := hc
    simp only [Bool.false_and, Bool.and_false, Bool.false_eq_true, false_and, false_or, mul_one] at ⊢
    obtain ⟨k, hk⟩ := hk.2
    let U (v : ℂ) := a + b * v ^ n
    let y (v : ℂ) := v ^ n * (U v)⁻¹
    let r : ℂ := m + n * p
    let κ (v : ℂ) := a ^ (k : ℂ) * v ^ m * U v ^ p * y v ^ p * (n * v ^ r)⁻¹
    have hr : r = n * (k : ℂ) - 1 := by
      dsimp only [r]
      field_simp [hn] at hk
      linear_combination hk
    have dr (v : ℂ) (dX : (PowerExtension.complexWithHeads E).powDefined v n) :
        (PowerExtension.complexWithHeads E).powDefined v r ∧
          v ^ r = (v ^ n) ^ k * v⁻¹ := by
      have h := L.alg.mul_int v n k dX
      have v0 := L.pow.ne_zero _ _ dX
      have he : r = n * (k : ℂ) + ((-1 : ℤ) : ℂ) := by rw [hr]; norm_num; ring
      rw [he]
      refine ⟨L.pow.shift_defined v _ (-1) h.1, ?_⟩
      change (PowerExtension.complexWithHeads E).pow v _ = _
      rw [L.pow.pow_add_int _ _ _ v0, h.2, zpow_neg_one]
      rfl
    have hκ : ∀ᶠ v in 𝓝 t, κ v = κ t := eventually_const_of_hasDerivAt_zero (hF.mono fun v hv => by
      obtain ⟨⟨dM, dX, dU⟩, dy⟩ := hv
      have v0 := L.pow.ne_zero _ _ dX
      have U0 : U v ≠ 0 := L.pow.ne_zero _ _ dU
      have Y0 : y v ≠ 0 := Complex.slitPlane_ne_zero dy
      have d := hasStrictDerivAt_mul_pow L.pow dX (1 : ℂ)
      change HasStrictDerivAt (fun w : ℂ => 1 * w ^ n) (n * (1 * v ^ n) * v⁻¹) v at d
      simp only [one_mul] at d
      have sv := HasLogarithmicDerivativeAt.of_deriv (hasDerivAt_id' v) v0
      have sU := HasLogarithmicDerivativeAt.of_deriv ((d.const_mul b).const_add a).hasDerivAt U0
      have sY := HasLogarithmicDerivativeAt.of_deriv (L.hasStrictDerivAt_pow_div_binomial hn ha dX U0).1.hasDerivAt Y0
      have sC := HasLogarithmicDerivativeAt.const (Complex.cpow_ne_zero_iff.mpr (Or.inl ha) : a ^ (k : ℂ) ≠ 0) v
      have sn := HasLogarithmicDerivativeAt.const hn v
      have hSlope := ((((sC.mul (sv.pow L dM)).mul (sU.pow L dU)).mul
        (sY.pow L (show (PowerExtension.complexWithHeads E).powDefined (y v) p from .inl dy))).mul
        (sn.mul (sv.pow L (dr v dX).1)).inv)
      refine hSlope.hasDerivAt_zero ?_
      have X0 : v ^ n ≠ 0 := L.alg.ne_zero _ _ dX
      change 0 + m * (1 * v⁻¹) + p * (b * (n * v ^ n * v⁻¹) * (U v)⁻¹) +
        p * (n * v ^ n * v⁻¹ * a * (U v ^ 2)⁻¹ * (y v)⁻¹) + -(0 + r * (1 * v⁻¹)) = 0
      dsimp only [y, r, U] at U0 ⊢
      generalize v ^ n = X at X0 U0 ⊢
      field_simp
      ring)
    refine ⟨κ t, fun v => n * v ^ n * v⁻¹ * a * (U v ^ 2)⁻¹, ?_⟩
    filter_upwards [hF, hκ] with v hv hκ
    obtain ⟨⟨dM, dX, dU⟩, dy⟩ := hv
    have v0 := L.pow.ne_zero _ _ dX
    have U0 : U v ≠ 0 := L.pow.ne_zero _ _ dU
    have X0 : v ^ n ≠ 0 := L.alg.ne_zero _ _ dX
    have Y0 : y v ≠ 0 := Complex.slitPlane_ne_zero dy
    have eqY : 1 + -1 * b * y v = a * (U v)⁻¹ := by
      change 1 + -1 * b * (v ^ n * (U v)⁻¹) = a * (U v)⁻¹
      field_simp [U0]
      dsimp only [U]
      ring
    have S0 : 1 + -1 * b * y v ≠ 0 := eqY ▸ mul_ne_zero ha (inv_ne_zero U0)
    have ea := hk ▸ L.pow.int_defined a k ha
    have ek1 : (m + 1) * n⁻¹ + p + 1 = ((k + 1 : ℤ) : ℂ) := by rw [hk]; push_cast; rfl
    have dS := ek1 ▸ L.pow.int_defined (1 + -1 * b * y v) (k + 1) S0
    have hder := L.hasStrictDerivAt_pow_div_binomial hn ha dX U0
    refine ⟨⟨⟨dX, dX, U0⟩, hder.1, hder.2⟩,
      ⟨⟨⟨⟨⟨⟨hn, ea⟩, dM⟩, ⟨dX, dU⟩⟩, ⟨⟨dX, dX, U0⟩, .inl dy⟩⟩,
        (dr v dX).1, mul_ne_zero hn (L.alg.ne_zero _ _ (dr v dX).1)⟩, ?_⟩,
      ⟨⟨hn, .inl dy⟩, ⟨hn, dS⟩, L.alg.ne_zero _ _ dS⟩, ?_⟩
    · rw [← hκ]
      unfold κ
      rw [hk]
      rfl
    · change v ^ m * U v ^ p = κ t * ((y v ^ ((m + 1) * n⁻¹ + -1)) *
        ((1 + -1 * b * y v) ^ ((m + 1) * n⁻¹ + p + 1))⁻¹ * _)
      rw [← hκ, ek1, eqY, Complex.cpow_intCast]
      unfold κ
      rw [Complex.cpow_intCast, (dr v dX).2]
      have ep : y v ^ p * y v ^ ((m + 1) * n⁻¹ + -1) = y v ^ (k - 1 : ℤ) := by
        rw [← Complex.cpow_add _ _ Y0, ← Complex.cpow_intCast]
        congr 1
        push_cast
        linear_combination hk
      rw [show a ^ k * v ^ m * U v ^ p * y v ^ p * (n * ((v ^ n) ^ k * v⁻¹))⁻¹ *
          (y v ^ ((m + 1) * n⁻¹ + -1) * ((a * (U v)⁻¹) ^ (k + 1))⁻¹ * _) =
          a ^ k * v ^ m * U v ^ p * (y v ^ p * y v ^ ((m + 1) * n⁻¹ + -1)) *
          (n * ((v ^ n) ^ k * v⁻¹))⁻¹ * ((a * (U v)⁻¹) ^ (k + 1))⁻¹ *
          (n * v ^ n * v⁻¹ * a * (U v ^ 2)⁻¹) by ring, ep]
      rw [show (y v) ^ (k - 1 : ℤ) = (v ^ n) ^ k * ((U v)⁻¹) ^ k * ((v ^ n)⁻¹ * U v) by
        rw [zpow_sub₀ Y0, zpow_one, show y v = v ^ n * (U v)⁻¹ from rfl, mul_zpow]
        field_simp, zpow_add₀ (mul_ne_zero ha (inv_ne_zero U0)), mul_zpow, zpow_one]
      generalize v ^ n = X at X0 ⊢
      generalize U v = Q at U0 ⊢
      simp only [inv_zpow]
      have Aa := zpow_ne_zero k ha
      have Ax := zpow_ne_zero k X0
      have Aq := zpow_ne_zero k U0
      field_simp

end OSR.Rubi
