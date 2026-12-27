module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_03.StatedRules001To072AndVersion4_16Rule015
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.QuotientByRoot
import OSR.Toolkit.ReciprocalPowers
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-!
# Rubi section 1.1.3.3: x over a root

Rules with `y = x^(n/k)/D^(1/k)`, by `InterpretationLaws.substitution_holds_with_locally_constant_factor`.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi01_01_03_03Rule006BinomialPowerOverBinomialSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_01_03_03Rule006BinomialPowerOverBinomialSubstitution.conditions rubi01_01_03_03Rule006BinomialPowerOverBinomialSubstitution.body rubi01_01_03_03Rule006BinomialPowerOverBinomialSubstitution.result rubi01_01_03_03Rule006BinomialPowerOverBinomialSubstitution.integrals rubi01_01_03_03Rule006BinomialPowerOverBinomialSubstitution.substs := by
  refine L.substitution_holds_of_integrand_values fun env hc => ?_
  simp only [rubi01_01_03_03Rule006BinomialPowerOverBinomialSubstitution] at hc ⊢
  read_rule at hc ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p at hc ⊢
  obtain ⟨hp, ⟨z, rfl⟩, a0⟩ := hc
  have zc : (z : 𝕜) ≠ 0 := fun h => by simp [h] at hp
  have z0 : z ≠ 0 := Int.cast_ne_zero.1 zc
  simp only [L.pow.pow_int, one_mul]
  refine ⟨1, fun v => v * (P.pow (a + b * v ^ z) (z : 𝕜)⁻¹)⁻¹, fun v => rfl, fun t hF => ?_⟩
  obtain ⟨⟨h0, h1⟩, h2⟩ := hF.self_of_nhds
  have v0 := L.pow.ne_zero _ _ h0
  obtain ⟨h3, h4⟩ := L.alg.mul_int _ _ (-1) h1
  have e : p * ((-1 : ℤ) : 𝕜) = (z : 𝕜)⁻¹ := by
    push_cast
    field_simp
    linear_combination -hp
  rw [e] at h3 h4
  obtain ⟨D0, R0, e1, d1⟩ := L.over_root (a := a) (b := b) z0 (.inl v0) h3
  have e2 : c + -1 * (b * c + -1 * a * d) * (t * (P.pow (a + b * t ^ z) (z : 𝕜)⁻¹)⁻¹) ^ z =
      a * (c + d * t ^ z) * (a + b * t ^ z)⁻¹ := by
    rw [e1, eq_mul_inv_iff_mul_eq₀ D0]
    field_simp
    ring
  have y0 := L.pow.int_defined _ z (mul_ne_zero v0 (inv_ne_zero R0))
  have c0 : c + d * t ^ z ≠ 0 := by simp_all only [ne_eq, not_false_eq_true]
  refine ⟨_, ?_, d1, mul_ne_zero (mul_ne_zero a0 (inv_ne_zero R0)) (inv_ne_zero D0), ?_, ?_, fun w => by simp⟩
  · simp only [h0, h3, R0, zc, not_false_eq_true, and_self, or_true]
  · simp only [y0, e2, mul_eq_zero, inv_eq_zero, a0, c0, D0, or_self, not_false_eq_true, and_self]
  · rw [e2, h4, zpow_neg_one, inv_inv]
    field_simp

theorem rubi01_01_03_03Rule006BinomialPowerOverBinomialSubstitution_holds_real : rubi01_01_03_03Rule006BinomialPowerOverBinomialSubstitution.HoldsForAllExponents .real := rubi01_01_03_03Rule006BinomialPowerOverBinomialSubstitution_holds_of_laws InterpretationLaws.real

theorem rubi01_01_03_03Rule006BinomialPowerOverBinomialSubstitution_holds_complex : rubi01_01_03_03Rule006BinomialPowerOverBinomialSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_03_03Rule006BinomialPowerOverBinomialSubstitution_holds_of_laws InterpretationLaws.complex

end OSR.Rubi
