module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_01.StatedRules001To056AndVersion4_16Rules002To052
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.BinomialQuotient
import OSR.Toolkit.LocalSubstitution
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- An integral outer order removes the new cut at the substituted argument. -/
def rubi01_01_03_01Rule039BinomialPowerSubstitutionAtIntegralOrder : CalculusRule :=
  { rubi01_01_03_01Rule039BinomialPowerSubstitution with
    id := "integration.rubi01_01_03_01Rule039BinomialPowerSubstitutionAtIntegralOrder"
    conditions := .int (.var "p") :: rubi01_01_03_01Rule039BinomialPowerSubstitution.conditions }

def rubi01_01_03_01Rule039BinomialPowerSubstitutionAtIntegralOrder.heads : List HeadSemantics := []

theorem rubi01_01_03_01Rule039BinomialPowerSubstitutionAtIntegralOrder_holds_complex :
    rubi01_01_03_01Rule039BinomialPowerSubstitutionAtIntegralOrder.HoldsForAllExponentsWithHeads
      rubi01_01_03_01Rule039BinomialPowerSubstitutionAtIntegralOrder.heads .complex :=
  .of_off_all_cuts (by decide) ⟨by trivial, fun E _ => by
    have L := InterpretationLaws.complexWithHeads E
    refine L.substitution_holds_with_locally_constant_factor (fun _ => True) (by decide)
      (fun ρ h => ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩)
      (fun ρ => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1) fun env hc t hF => ?_
    simp only [rubi01_01_03_01Rule039BinomialPowerSubstitutionAtIntegralOrder,
      rubi01_01_03_01Rule039BinomialPowerSubstitution] at hc hF ⊢
    read_rule at hc hF ⊢
    generalize env "a" = a, env "b" = b, env "n" = n, env "p" = p at hc hF ⊢
    obtain ⟨⟨j, hj⟩, ⟨-, hp⟩, ha, -, hn, -⟩ := hc
    let U (v : ℂ) := a + b * v ^ n
    let y (v : ℂ) := v ^ n * (U v)⁻¹
    let κ (v : ℂ) := v * (U v) ^ p * (y v) ^ p * n⁻¹
    have hnp : n * p = -1 := by
      field_simp [hn] at hp
      linear_combination hp
    have constant : ∀ᶠ v in 𝓝 t, κ v = n⁻¹ := hF.mono fun v hv => by
      obtain ⟨dX, dU⟩ := hv
      have v0 := L.pow.ne_zero _ _ dX
      have U0 : U v ≠ 0 := L.pow.ne_zero _ _ dU
      have hY : U v * y v = v ^ n := by dsimp only [y]; rw [mul_left_comm, mul_inv_cancel₀ U0, mul_one]
      have hpow : U v ^ p * y v ^ p = v⁻¹ := by
        rw [hj, Complex.cpow_intCast, Complex.cpow_intCast, ← mul_zpow, hY,
          ← Complex.cpow_mul_int, ← hj, hnp, Complex.cpow_neg_one]
      unfold κ
      rw [mul_assoc v, hpow, mul_inv_cancel₀ v0, one_mul]
    have hk : ∀ᶠ v in 𝓝 t, κ v = κ t := constant.mono fun v hv => hv.trans constant.self_of_nhds.symm
    refine ⟨κ t, fun v => n * v ^ n * v⁻¹ * a * (U v ^ 2)⁻¹, ?_⟩
    filter_upwards [hF, hk] with v hv hκ
    obtain ⟨dX, dU⟩ := hv
    have v0 : v ≠ 0 := L.pow.ne_zero _ _ dX
    have U0 : U v ≠ 0 := L.pow.ne_zero _ _ dU
    have X0 : v ^ n ≠ 0 := L.alg.ne_zero _ _ dX
    have Y0 : y v ≠ 0 := mul_ne_zero X0 (inv_ne_zero U0)
    have dY := hj ▸ L.pow.int_defined (y v) j Y0
    have hY1 : p + 1 = ((j + 1 : ℤ) : ℂ) := by rw [hj]; push_cast; rfl
    have dY1 := hY1 ▸ L.pow.int_defined (y v) (j + 1) Y0
    have py0 : y v ^ p ≠ 0 := L.alg.ne_zero _ _ dY
    have eqY : 1 + -1 * b * y v = a * (U v)⁻¹ := by
      change 1 + -1 * b * (v ^ n * (U v)⁻¹) = a * (U v)⁻¹
      field_simp [U0]
      dsimp only [U]
      ring
    have ep : y v ^ (p + 1) = y v ^ p * y v := by rw [Complex.cpow_add _ _ Y0, Complex.cpow_one]
    have hder := L.hasStrictDerivAt_pow_div_binomial hn ha dX U0
    refine ⟨⟨⟨dX, dX, U0⟩, hder.1, hder.2⟩,
      ⟨⟨⟨⟨dX, dU⟩, ⟨dX, dX, U0⟩, dY⟩, hn⟩, hκ⟩, ?_, ?_⟩
    · change _ ∧ y v ^ (p + 1) * (1 + -1 * b * y v) ≠ 0
      rw [ep, eqY]
      exact ⟨dY1, mul_ne_zero (mul_ne_zero py0 Y0) (mul_ne_zero ha (inv_ne_zero U0))⟩
    · simp only [one_mul]
      change U v ^ p = κ t * ((y v ^ (p + 1) * (1 + -1 * b * y v))⁻¹ * _)
      rw [← hκ, ep, eqY]
      dsimp [κ, y]
      generalize hX : v ^ n = X at X0 ⊢
      generalize hU : U v = Q at U0 ⊢
      have Z0 : (X * Q⁻¹) ^ p ≠ 0 := by simpa only [← hX, ← hU, y] using py0
      field_simp
      exact (mul_div_cancel_right₀ _ (by simpa only [div_eq_mul_inv] using Z0)).symm⟩

end OSR.Rubi
