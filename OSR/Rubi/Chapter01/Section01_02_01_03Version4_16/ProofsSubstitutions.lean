module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_03Version4_16.StatedVersion4_16Rules055To082WithPowersOfLinear
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.DerivedSubstitution
import OSR.Toolkit.SubstitutionDomain

/-! # Section 1.2.1.3: substitutions with square roots -/

@[expose] public section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_01_03Version4_16Rule064LinearOverProductOfSqrtLinearAndQuadraticSubstitution_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_02_01_03Version4_16Rule064LinearOverProductOfSqrtLinearAndQuadraticSubstitution.conditions rubi01_02_01_03Version4_16Rule064LinearOverProductOfSqrtLinearAndQuadraticSubstitution.body rubi01_02_01_03Version4_16Rule064LinearOverProductOfSqrtLinearAndQuadraticSubstitution.result rubi01_02_01_03Version4_16Rule064LinearOverProductOfSqrtLinearAndQuadraticSubstitution.integrals
      rubi01_02_01_03Version4_16Rule064LinearOverProductOfSqrtLinearAndQuadraticSubstitution.substs := by
  refine L.substitution_holds_of_symbolic_derivative (derivative% (ruleForSubstitutionVariable rubi01_02_01_03Version4_16Rule064LinearOverProductOfSqrtLinearAndQuadraticSubstitution)) (derivative% (ruleForSubstitutedIntegrand rubi01_02_01_03Version4_16Rule064LinearOverProductOfSqrtLinearAndQuadraticSubstitution)) rfl rfl
    (by decide) fun env hc t hF hN => ?_
  simp only [rubi01_02_01_03Version4_16Rule064LinearOverProductOfSqrtLinearAndQuadraticSubstitution] at hc hF ⊢
  read_derived at hc hF ⊢
  generalize env "f" = f, env "g" = g, env "d" = d, env "e" = e, env "a" = a, env "b" = b, env "c" = c at hc hF ⊢
  have c1 := hc
  split_hypotheses
  have ds1 : I.rootDefined (d + e * t) 2 := by assumption
  have hs1 := L.root_sq _ ds1
  generalize gs1 : I.root (d + e * t) 2 = s1 at *
  have k1 : s1 * (a + b * t + c * t ^ 2) ≠ 0 := by assumption
  have k2 : s1 ≠ 0 := fun h0 => k1 (by
    rw [show s1 * (a + b * t + c * t ^ 2) = (s1) * (a + b * t + c * t ^ 2) by rational, h0, zero_mul])
  have ns1 : d + e * t ≠ 0 := by rw [← hs1]; exact pow_ne_zero 2 k2
  obtain rfl : d = s1 ^ 2 - (e * t) := by rw [hs1]; rational
  have k3 : a + b * t + c * t ^ 2 ≠ 0 := fun h0 => k1 (by
    rw [show s1 * (a + b * t + c * t ^ 2) = (a + b * t + c * t ^ 2) * (s1) by rational, h0, zero_mul])
  obtain ⟨w1, hw1⟩ : ∃ w, w = a + b * t + c * t ^ 2 := ⟨_, rfl⟩
  have k3w : w1 ≠ 0 := hw1 ▸ k3
  have e4 : s1 * (a + b * t + c * t ^ 2) = s1 * w1 := by rational [hw1]
  have e4n : s1 * (a + b * t + c * t ^ 2) ≠ 0 := by rw [e4]; exact (mul_ne_zero k2 k3w)
  have k5 : e ≠ 0 := fun h0 => c1 (by
    rw [show e = (e) * (1) by rational [hw1], h0, zero_mul])
  have e6 : c * (s1 ^ 2 - (e * t)) ^ 2 + -1 * b * (s1 ^ 2 - (e * t)) * e + a * e ^ 2 + -1 * (2 * c * (s1 ^ 2 - (e *
      t)) + -1 * b * e) * s1 ^ 2 + c * s1 ^ 4 = e ^ 2 * w1 := by
    rational [hw1]
  have e6n : c * (s1 ^ 2 - (e * t)) ^ 2 + -1 * b * (s1 ^ 2 - (e * t)) * e + a * e ^ 2 + -1 * (2 * c * (s1 ^ 2 - (e
      * t)) + -1 * b * e) * s1 ^ 2 + c * s1 ^ 4 ≠ 0 := by
    rw [e6]; exact (mul_ne_zero (pow_ne_zero 2 k5) k3w)
  substitution_goals [e4, e6] [← hs1]
  all_goals rational [hw1]

theorem rubi01_02_01_03Version4_16Rule064LinearOverProductOfSqrtLinearAndQuadraticSubstitution_holds_real : rubi01_02_01_03Version4_16Rule064LinearOverProductOfSqrtLinearAndQuadraticSubstitution.HoldsForAllExponents .real := rubi01_02_01_03Version4_16Rule064LinearOverProductOfSqrtLinearAndQuadraticSubstitution_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_03Version4_16Rule064LinearOverProductOfSqrtLinearAndQuadraticSubstitution_holds_complex : rubi01_02_01_03Version4_16Rule064LinearOverProductOfSqrtLinearAndQuadraticSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_01_03Version4_16Rule064LinearOverProductOfSqrtLinearAndQuadraticSubstitution_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_01_03Version4_16Rule065LinearOverProductOfSqrtLinearAndQuadraticBinomialSubstitution_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_02_01_03Version4_16Rule065LinearOverProductOfSqrtLinearAndQuadraticBinomialSubstitution.conditions rubi01_02_01_03Version4_16Rule065LinearOverProductOfSqrtLinearAndQuadraticBinomialSubstitution.body rubi01_02_01_03Version4_16Rule065LinearOverProductOfSqrtLinearAndQuadraticBinomialSubstitution.result rubi01_02_01_03Version4_16Rule065LinearOverProductOfSqrtLinearAndQuadraticBinomialSubstitution.integrals
      rubi01_02_01_03Version4_16Rule065LinearOverProductOfSqrtLinearAndQuadraticBinomialSubstitution.substs := by
  refine L.substitution_holds_of_symbolic_derivative (derivative% (ruleForSubstitutionVariable rubi01_02_01_03Version4_16Rule065LinearOverProductOfSqrtLinearAndQuadraticBinomialSubstitution)) (derivative% (ruleForSubstitutedIntegrand rubi01_02_01_03Version4_16Rule065LinearOverProductOfSqrtLinearAndQuadraticBinomialSubstitution)) rfl rfl
    (by decide) fun env hc t hF hN => ?_
  simp only [rubi01_02_01_03Version4_16Rule065LinearOverProductOfSqrtLinearAndQuadraticBinomialSubstitution] at hc hF ⊢
  read_derived at hc hF ⊢
  generalize env "f" = f, env "g" = g, env "d" = d, env "e" = e, env "a" = a, env "c" = c at hc hF ⊢
  have c1 := hc
  split_hypotheses
  have ds1 : I.rootDefined (d + e * t) 2 := by assumption
  have hs1 := L.root_sq _ ds1
  generalize gs1 : I.root (d + e * t) 2 = s1 at *
  have k1 : s1 * (a + c * t ^ 2) ≠ 0 := by assumption
  have k2 : s1 ≠ 0 := fun h0 => k1 (by
    rw [show s1 * (a + c * t ^ 2) = (s1) * (a + c * t ^ 2) by rational, h0, zero_mul])
  have ns1 : d + e * t ≠ 0 := by rw [← hs1]; exact pow_ne_zero 2 k2
  obtain rfl : d = s1 ^ 2 - (e * t) := by rw [hs1]; rational
  have k3 : a + c * t ^ 2 ≠ 0 := fun h0 => k1 (by
    rw [show s1 * (a + c * t ^ 2) = (a + c * t ^ 2) * (s1) by rational, h0, zero_mul])
  obtain ⟨w1, hw1⟩ : ∃ w, w = a + c * t ^ 2 := ⟨_, rfl⟩
  have k3w : w1 ≠ 0 := hw1 ▸ k3
  have e4 : s1 * (a + c * t ^ 2) = s1 * w1 := by rational [hw1]
  have e4n : s1 * (a + c * t ^ 2) ≠ 0 := by rw [e4]; exact (mul_ne_zero k2 k3w)
  have k5 : e ≠ 0 := fun h0 => c1 (by
    rw [show e = (e) * (1) by rational [hw1], h0, zero_mul])
  have e6 : c * (s1 ^ 2 - (e * t)) ^ 2 + a * e ^ 2 + -1 * 2 * c * (s1 ^ 2 - (e * t)) * s1 ^ 2 + c * s1 ^ 4 = e ^ 2
      * w1 := by
    rational [hw1]
  have e6n : c * (s1 ^ 2 - (e * t)) ^ 2 + a * e ^ 2 + -1 * 2 * c * (s1 ^ 2 - (e * t)) * s1 ^ 2 + c * s1 ^ 4 ≠ 0 :=
      by
    rw [e6]; exact (mul_ne_zero (pow_ne_zero 2 k5) k3w)
  substitution_goals [e4, e6] [← hs1]
  all_goals rational [hw1]

theorem rubi01_02_01_03Version4_16Rule065LinearOverProductOfSqrtLinearAndQuadraticBinomialSubstitution_holds_real : rubi01_02_01_03Version4_16Rule065LinearOverProductOfSqrtLinearAndQuadraticBinomialSubstitution.HoldsForAllExponents .real := rubi01_02_01_03Version4_16Rule065LinearOverProductOfSqrtLinearAndQuadraticBinomialSubstitution_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_03Version4_16Rule065LinearOverProductOfSqrtLinearAndQuadraticBinomialSubstitution_holds_complex : rubi01_02_01_03Version4_16Rule065LinearOverProductOfSqrtLinearAndQuadraticBinomialSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_01_03Version4_16Rule065LinearOverProductOfSqrtLinearAndQuadraticBinomialSubstitution_holds_of_laws InterpretationLaws.complex

end OSR.Rubi
