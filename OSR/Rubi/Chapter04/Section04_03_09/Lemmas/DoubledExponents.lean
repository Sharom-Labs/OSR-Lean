module

public import OSR.FractionalPower.Semantics
import OSR.Rubi.Chapter04.Section04_03_09.StatedRules001To028
import OSR.Toolkit.Tangent

@[expose] public section
noncomputable section

/-! # Section 4.3.9: `u ^ (2 p)` as the square of `u ^ p`. -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp]
  _root_.OSR.Rubi.rubi04_03_09Rule001PowerOfTrinomialInTanRewriting
  _root_.OSR.Rubi.rubi04_03_09Rule016CotPowerTimesPowerOfTrinomialInCotRewriting
  _root_.OSR.Rubi.rubi04_03_09Rule002PowerOfTrinomialInCotRewriting
  _root_.OSR.Rubi.rubi04_03_09Rule015TanPowerTimesPowerOfTrinomialInTanRewriting
  _root_.OSR.Rubi.rubi04_03_09Rule021CotPowerTimesPowerOfTrinomialInTanRewriting
  _root_.OSR.Rubi.rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewriting
  _root_.OSR.Rubi.rubi04_03_09Rule019TanPowerTimesPowerOfTrinomialInTanSubstitution
  _root_.OSR.Rubi.rubi04_03_09Rule020CotPowerTimesPowerOfTrinomialInCotSubstitution
  _root_.OSR.Toolkit.conditionBCPlusADNonzero
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

theorem Section04_03_09.real_pow_two_mul (u p : ℝ) (h : PowerExtension.real.powDefined u p) :
    PowerExtension.real.pow u (2 * p) = PowerExtension.real.pow u p ^ 2 := by
  change u ^ (2 * p) = (u ^ p) ^ 2
  rcases h with h | ⟨h, k, rfl⟩
  · rw [two_mul, Real.rpow_add h, pow_two]
  · rw [show (2 : ℝ) * k = ((2 * k : ℤ) : ℝ) by push_cast; ring, Real.rpow_intCast,
      Real.rpow_intCast, two_mul, zpow_add₀ h, pow_two]

theorem Section04_03_09.complex_pow_two_mul (u p : ℂ) (h : PowerExtension.complex.powDefined u p) :
    PowerExtension.complex.pow u (2 * p) = PowerExtension.complex.pow u p ^ 2 := by
  change u ^ (2 * p) = (u ^ p) ^ 2
  exact_mod_cast Complex.cpow_nat_mul u 2 p

end

end OSR.Rubi
