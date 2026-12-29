module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_02.StatedRules001To113
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.BinomialQuotient
import OSR.Toolkit.LocalSubstitution
import OSR.Toolkit.LocallyConstantBases
import OSR.Toolkit.PowerWeight
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- An integral outer power keeps both powers of the substitution rational across its logarithm cut. -/
def rubi01_01_03_02Rule097XPowerTimesBinomialPowerSubstitutionAtIntegralOrder : CalculusRule :=
  { rubi01_01_03_02Rule097XPowerTimesBinomialPowerSubstitution with
    id := "integration.rubi01_01_03_02Rule097XPowerTimesBinomialPowerSubstitutionAtIntegralOrder"
    conditions := .int (.var "p") :: rubi01_01_03_02Rule097XPowerTimesBinomialPowerSubstitution.conditions }

def rubi01_01_03_02Rule097XPowerTimesBinomialPowerSubstitutionAtIntegralOrder.heads : List HeadSemantics := []

theorem rubi01_01_03_02Rule097XPowerTimesBinomialPowerSubstitutionAtIntegralOrder_holds_complex :
    rubi01_01_03_02Rule097XPowerTimesBinomialPowerSubstitutionAtIntegralOrder.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule097XPowerTimesBinomialPowerSubstitutionAtIntegralOrder.heads .complex :=
  .of_off_all_cuts (by decide) ⟨by trivial, fun E _ => by
    have L := InterpretationLaws.complexWithHeads E
    refine L.substitution_holds_with_locally_constant_factor (fun _ => True) (by decide)
      (fun ρ h => ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩)
      (fun ρ => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1) fun env hc t hF => ?_
    simp only [rubi01_01_03_02Rule097XPowerTimesBinomialPowerSubstitutionAtIntegralOrder, rubi01_01_03_02Rule097XPowerTimesBinomialPowerSubstitution] at hc hF ⊢
    read_rule at hc hF ⊢
    generalize env "a" = a, env "b" = b, env "n" = n, env "p" = p, env "m" = m at hc hF ⊢
    obtain ⟨⟨j, hp⟩, hk, -, ha, -, hn, -⟩ := hc
    simp only [Bool.and_false, Bool.false_eq_true, false_and, false_or, mul_one] at ⊢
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
    have constant : ∀ᶠ v in 𝓝 t, κ v = a ^ (k : ℂ) * n⁻¹ := hF.mono fun v hv => by
      obtain ⟨dM, dX, dU⟩ := hv
      have v0 := L.pow.ne_zero _ _ dX
      have U0 : U v ≠ 0 := L.pow.ne_zero _ _ dU
      have hY : U v * y v = v ^ n := by
        dsimp only [y]
        field_simp
      have hpow : U v ^ p * y v ^ p = v ^ (n * p) := by
        rw [hp, Complex.cpow_intCast, Complex.cpow_intCast, ← mul_zpow, hY, Complex.cpow_mul_int]
      unfold κ
      rw [mul_assoc (a ^ (k : ℂ) * v ^ m), hpow,
        mul_assoc (a ^ (k : ℂ)), ← Complex.cpow_add _ _ v0, show m + n * p = r from rfl]
      have hr0 : v ^ r ≠ 0 := L.alg.ne_zero _ _ (dr v dX).1
      field_simp [hn, hr0]
    have hκ : ∀ᶠ v in 𝓝 t, κ v = κ t := constant.mono fun v hv => hv.trans constant.self_of_nhds.symm
    refine ⟨κ t, fun v => n * v ^ n * v⁻¹ * a * (U v ^ 2)⁻¹, ?_⟩
    filter_upwards [hF, hκ] with v hv hκ
    obtain ⟨dM, dX, dU⟩ := hv
    have v0 := L.pow.ne_zero _ _ dX
    have U0 : U v ≠ 0 := L.pow.ne_zero _ _ dU
    have X0 : v ^ n ≠ 0 := L.alg.ne_zero _ _ dX
    have Y0 : y v ≠ 0 := mul_ne_zero (L.alg.ne_zero _ _ dX) (inv_ne_zero U0)
    have eqY : 1 + -1 * b * y v = a * (U v)⁻¹ := by
      change 1 + -1 * b * (v ^ n * (U v)⁻¹) = a * (U v)⁻¹
      field_simp [U0]
      dsimp only [U]
      ring
    have dY := hp ▸ L.pow.int_defined (y v) j Y0
    have heY : (m + 1) * n⁻¹ + -1 = ((k - j - 1 : ℤ) : ℂ) := by
      push_cast
      linear_combination hk - hp
    have S0 : 1 + -1 * b * y v ≠ 0 := eqY ▸ mul_ne_zero ha (inv_ne_zero U0)
    have ea := hk ▸ L.pow.int_defined a k ha
    have ek1 : (m + 1) * n⁻¹ + p + 1 = ((k + 1 : ℤ) : ℂ) := by rw [hk]; push_cast; rfl
    have dS := ek1 ▸ L.pow.int_defined (1 + -1 * b * y v) (k + 1) S0
    have hder := L.hasStrictDerivAt_pow_div_binomial hn ha dX U0
    refine ⟨⟨⟨dX, dX, U0⟩, hder.1, hder.2⟩,
      ⟨⟨⟨⟨⟨⟨hn, ea⟩, dM⟩, ⟨dX, dU⟩⟩, ⟨⟨dX, dX, U0⟩, dY⟩⟩,
        (dr v dX).1, mul_ne_zero hn (L.alg.ne_zero _ _ (dr v dX).1)⟩, ?_⟩,
      ⟨⟨hn, heY ▸ L.pow.int_defined (y v) (k - j - 1) Y0⟩, ⟨hn, dS⟩, L.alg.ne_zero _ _ dS⟩, ?_⟩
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
⟩

end OSR.Rubi
