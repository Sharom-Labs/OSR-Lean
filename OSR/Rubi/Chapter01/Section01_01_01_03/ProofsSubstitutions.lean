module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_01_03.StatedRules001To024WithPowersOfLinear
public import OSR.Rubi.Chapter01.Section01_01_01_03.StatedVersion4_16Rules006To021WithPowersOfLinear
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.DerivedSubstitution
import OSR.Toolkit.SubstitutionDomain

/-! # Section 1.1.1.3: substitutions with square roots -/

@[expose] public section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_01_03Rule022OneOverProductOfTwoSqrtsOfLinearAndLinearSubstitution_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_01_01_03Rule022OneOverProductOfTwoSqrtsOfLinearAndLinearSubstitution.conditions rubi01_01_01_03Rule022OneOverProductOfTwoSqrtsOfLinearAndLinearSubstitution.body rubi01_01_01_03Rule022OneOverProductOfTwoSqrtsOfLinearAndLinearSubstitution.result rubi01_01_01_03Rule022OneOverProductOfTwoSqrtsOfLinearAndLinearSubstitution.integrals
      rubi01_01_01_03Rule022OneOverProductOfTwoSqrtsOfLinearAndLinearSubstitution.substs := by
  refine L.substitution_holds_of_symbolic_derivative (derivative% (ruleForSubstitutionVariable rubi01_01_01_03Rule022OneOverProductOfTwoSqrtsOfLinearAndLinearSubstitution)) (derivative% (ruleForSubstitutedIntegrand rubi01_01_01_03Rule022OneOverProductOfTwoSqrtsOfLinearAndLinearSubstitution)) rfl rfl
    (by decide) fun env hc t hF hN => ?_
  simp only [rubi01_01_01_03Rule022OneOverProductOfTwoSqrtsOfLinearAndLinearSubstitution] at hc hF ⊢
  read_derived at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at hc hF ⊢
  obtain ⟨c1, c2, c3, c4⟩ := hc
  split_hypotheses
  have ds1 : I.rootDefined (a + b * t) 2 := by assumption
  have hs1 := L.root_sq _ ds1
  generalize gs1 : I.root (a + b * t) 2 = s1 at *
  have ds2 : I.rootDefined (c + d * t) 2 := by assumption
  have hs2 := L.root_sq _ ds2
  generalize gs2 : I.root (c + d * t) 2 = s2 at *
  have k1 : s1 * s2 * (e + f * t) ≠ 0 := by assumption
  have k2 : s1 ≠ 0 := fun h0 => k1 (by
    rw [show s1 * s2 * (e + f * t) = (s1) * (s2 * (e + f * t)) by rational, h0, zero_mul])
  have ns1 : a + b * t ≠ 0 := by rw [← hs1]; exact pow_ne_zero 2 k2
  have k3 : s2 ≠ 0 := fun h0 => k1 (by
    rw [show s1 * s2 * (e + f * t) = (s2) * (s1 * (e + f * t)) by rational, h0, zero_mul])
  have ns2 : c + d * t ≠ 0 := by rw [← hs2]; exact pow_ne_zero 2 k3
  have k4 : d ≠ 0 := fun h0 => c3 (by
    rw [show d = (d) * (1) by rational, h0, zero_mul])
  have k5 : f ≠ 0 := fun h0 => c4 (by
    rw [show f = (f) * (1) by rational, h0, zero_mul])
  obtain rfl : a = (b * c * f - 2 * b * d * e) / ((-1) * (d * f)) := (eq_div_iff (mul_ne_zero (by norm_num)
      (mul_ne_zero k4 k5))).2 (by linear_combination c1)
  have k6 : b ≠ 0 := fun h0 => ns1 (by
    rw [show (b * c * f - 2 * b * d * e) / ((-1) * (d * f)) + b * t = (b) * ((-c * f + 2 * d * e + d * f * t) / (d
        * f)) by rational, h0, zero_mul])
  obtain rfl : c = (s1 ^ 2 * (d * f) - (2 * b * d * e + b * d * f * t)) / ((-1) * (b * f)) := by
    rw [eq_div_iff (mul_ne_zero (by norm_num) (mul_ne_zero k6 k5)), hs1]; rational
  obtain rfl : e = (s2 ^ 2 * (b * f) - (2 * b * d * f * t - d * f * s1 ^ 2)) / (2 * (b * d)) := by
    rw [eq_div_iff (mul_ne_zero (by norm_num) (mul_ne_zero k6 k4)), hs2]; rational
  have k7 : b * s2 ^ 2 + d * s1 ^ 2 ≠ 0 := fun h0 => k1 (by
    rw [show s1 * s2 * ((s2 ^ 2 * (b * f) - (2 * b * d * f * t - d * f * s1 ^ 2)) / (2 * (b * d)) + f * t) = (b *
        s2 ^ 2 + d * s1 ^ 2) * ((f * s1 * s2) / (2 * (b * d))) by rational, h0, zero_mul])
  obtain ⟨w1, hw1⟩ : ∃ w, w = b * s2 ^ 2 + d * s1 ^ 2 := ⟨_, rfl⟩
  have k7w : w1 ≠ 0 := hw1 ▸ k7
  have e8 : s1 * s2 * ((s2 ^ 2 * (b * f) - (2 * b * d * f * t - d * f * s1 ^ 2)) / (2 * (b * d)) + f * t) = (f * s1
      * s2 * w1) / (2 * (b * d)) := by
    rational [hw1]
  have e8n : s1 * s2 * ((s2 ^ 2 * (b * f) - (2 * b * d * f * t - d * f * s1 ^ 2)) / (2 * (b * d)) + f * t) ≠ 0 := by
    rw [e8]; exact (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero k5 k2) k3) k7w) (mul_ne_zero (by norm_num)
        (mul_ne_zero k6 k4)))
  have e9 : d * (b * ((s2 ^ 2 * (b * f) - (2 * b * d * f * t - d * f * s1 ^ 2)) / (2 * (b * d))) + -1 * ((b * ((s1
      ^ 2 * (d * f) - (2 * b * d * ((s2 ^ 2 * (b * f) - (2 * b * d * f * t - d * f * s1 ^ 2)) / (2 * (b * d))) + b
      * d * f * t)) / ((-1) * (b * f))) * f - 2 * b * d * ((s2 ^ 2 * (b * f) - (2 * b * d * f * t - d * f * s1 ^
      2)) / (2 * (b * d)))) / ((-1) * (d * f))) * f) ^ 2 + b * f ^ 2 * (s1 * s2) ^ 2 = (f ^ 2 * w1 ^ 2) / (4 * d)
      := by
    rational [hw1]
  have e9n : d * (b * ((s2 ^ 2 * (b * f) - (2 * b * d * f * t - d * f * s1 ^ 2)) / (2 * (b * d))) + -1 * ((b * ((s1
      ^ 2 * (d * f) - (2 * b * d * ((s2 ^ 2 * (b * f) - (2 * b * d * f * t - d * f * s1 ^ 2)) / (2 * (b * d))) + b
      * d * f * t)) / ((-1) * (b * f))) * f - 2 * b * d * ((s2 ^ 2 * (b * f) - (2 * b * d * f * t - d * f * s1 ^
      2)) / (2 * (b * d)))) / ((-1) * (d * f))) * f) ^ 2 + b * f ^ 2 * (s1 * s2) ^ 2 ≠ 0 := by
    rw [e9]; exact (div_ne_zero (mul_ne_zero (pow_ne_zero 2 k5) (pow_ne_zero 2 k7w)) (mul_ne_zero (by norm_num) k4))
  substitution_goals [e8, e9] [← hs1, ← hs2]
  all_goals rational [hw1]

theorem rubi01_01_01_03Rule022OneOverProductOfTwoSqrtsOfLinearAndLinearSubstitution_holds_real : rubi01_01_01_03Rule022OneOverProductOfTwoSqrtsOfLinearAndLinearSubstitution.HoldsForAllExponents .real := rubi01_01_01_03Rule022OneOverProductOfTwoSqrtsOfLinearAndLinearSubstitution_holds_of_laws InterpretationLaws.real

theorem rubi01_01_01_03Rule022OneOverProductOfTwoSqrtsOfLinearAndLinearSubstitution_holds_complex : rubi01_01_01_03Rule022OneOverProductOfTwoSqrtsOfLinearAndLinearSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_01_03Rule022OneOverProductOfTwoSqrtsOfLinearAndLinearSubstitution_holds_of_laws InterpretationLaws.complex

theorem rubi01_01_01_03Version4_16Rule020OneOverProductOfTwoSqrtsOfLinearAndLinearSubstitution_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_01_01_03Version4_16Rule020OneOverProductOfTwoSqrtsOfLinearAndLinearSubstitution.conditions rubi01_01_01_03Version4_16Rule020OneOverProductOfTwoSqrtsOfLinearAndLinearSubstitution.body rubi01_01_01_03Version4_16Rule020OneOverProductOfTwoSqrtsOfLinearAndLinearSubstitution.result rubi01_01_01_03Version4_16Rule020OneOverProductOfTwoSqrtsOfLinearAndLinearSubstitution.integrals
      rubi01_01_01_03Version4_16Rule020OneOverProductOfTwoSqrtsOfLinearAndLinearSubstitution.substs := by
  refine L.substitution_holds_of_symbolic_derivative (derivative% (ruleForSubstitutionVariable rubi01_01_01_03Version4_16Rule020OneOverProductOfTwoSqrtsOfLinearAndLinearSubstitution)) (derivative% (ruleForSubstitutedIntegrand rubi01_01_01_03Version4_16Rule020OneOverProductOfTwoSqrtsOfLinearAndLinearSubstitution)) rfl rfl
    (by decide) fun env hc t hF hN => ?_
  simp only [rubi01_01_01_03Version4_16Rule020OneOverProductOfTwoSqrtsOfLinearAndLinearSubstitution] at hc hF ⊢
  read_derived at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at hc hF ⊢
  obtain ⟨c1, c2, c3, c4⟩ := hc
  split_hypotheses
  have ds1 : I.rootDefined (a + b * t) 2 := by assumption
  have hs1 := L.root_sq _ ds1
  generalize gs1 : I.root (a + b * t) 2 = s1 at *
  have ds2 : I.rootDefined (c + d * t) 2 := by assumption
  have hs2 := L.root_sq _ ds2
  generalize gs2 : I.root (c + d * t) 2 = s2 at *
  have k1 : s1 * s2 * (e + f * t) ≠ 0 := by assumption
  have k2 : s1 ≠ 0 := fun h0 => k1 (by
    rw [show s1 * s2 * (e + f * t) = (s1) * (s2 * (e + f * t)) by rational, h0, zero_mul])
  have ns1 : a + b * t ≠ 0 := by rw [← hs1]; exact pow_ne_zero 2 k2
  have k3 : s2 ≠ 0 := fun h0 => k1 (by
    rw [show s1 * s2 * (e + f * t) = (s2) * (s1 * (e + f * t)) by rational, h0, zero_mul])
  have ns2 : c + d * t ≠ 0 := by rw [← hs2]; exact pow_ne_zero 2 k3
  have k4 : d ≠ 0 := fun h0 => c3 (by
    rw [show d = (d) * (1) by rational, h0, zero_mul])
  have k5 : f ≠ 0 := fun h0 => c4 (by
    rw [show f = (f) * (1) by rational, h0, zero_mul])
  obtain rfl : a = (b * c * f - 2 * b * d * e) / ((-1) * (d * f)) := (eq_div_iff (mul_ne_zero (by norm_num)
      (mul_ne_zero k4 k5))).2 (by linear_combination c1)
  have k6 : b ≠ 0 := fun h0 => ns1 (by
    rw [show (b * c * f - 2 * b * d * e) / ((-1) * (d * f)) + b * t = (b) * ((-c * f + 2 * d * e + d * f * t) / (d
        * f)) by rational, h0, zero_mul])
  obtain rfl : c = (s1 ^ 2 * (d * f) - (2 * b * d * e + b * d * f * t)) / ((-1) * (b * f)) := by
    rw [eq_div_iff (mul_ne_zero (by norm_num) (mul_ne_zero k6 k5)), hs1]; rational
  obtain rfl : e = (s2 ^ 2 * (b * f) - (2 * b * d * f * t - d * f * s1 ^ 2)) / (2 * (b * d)) := by
    rw [eq_div_iff (mul_ne_zero (by norm_num) (mul_ne_zero k6 k4)), hs2]; rational
  have k7 : b * s2 ^ 2 + d * s1 ^ 2 ≠ 0 := fun h0 => k1 (by
    rw [show s1 * s2 * ((s2 ^ 2 * (b * f) - (2 * b * d * f * t - d * f * s1 ^ 2)) / (2 * (b * d)) + f * t) = (b *
        s2 ^ 2 + d * s1 ^ 2) * ((f * s1 * s2) / (2 * (b * d))) by rational, h0, zero_mul])
  obtain ⟨w1, hw1⟩ : ∃ w, w = b * s2 ^ 2 + d * s1 ^ 2 := ⟨_, rfl⟩
  have k7w : w1 ≠ 0 := hw1 ▸ k7
  have e8 : s1 * s2 * ((s2 ^ 2 * (b * f) - (2 * b * d * f * t - d * f * s1 ^ 2)) / (2 * (b * d)) + f * t) = (f * s1
      * s2 * w1) / (2 * (b * d)) := by
    rational [hw1]
  have e8n : s1 * s2 * ((s2 ^ 2 * (b * f) - (2 * b * d * f * t - d * f * s1 ^ 2)) / (2 * (b * d)) + f * t) ≠ 0 := by
    rw [e8]; exact (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero k5 k2) k3) k7w) (mul_ne_zero (by norm_num)
        (mul_ne_zero k6 k4)))
  have e9 : d * (b * ((s2 ^ 2 * (b * f) - (2 * b * d * f * t - d * f * s1 ^ 2)) / (2 * (b * d))) + -1 * ((b * ((s1
      ^ 2 * (d * f) - (2 * b * d * ((s2 ^ 2 * (b * f) - (2 * b * d * f * t - d * f * s1 ^ 2)) / (2 * (b * d))) + b
      * d * f * t)) / ((-1) * (b * f))) * f - 2 * b * d * ((s2 ^ 2 * (b * f) - (2 * b * d * f * t - d * f * s1 ^
      2)) / (2 * (b * d)))) / ((-1) * (d * f))) * f) ^ 2 + b * f ^ 2 * (s1 * s2) ^ 2 = (f ^ 2 * w1 ^ 2) / (4 * d)
      := by
    rational [hw1]
  have e9n : d * (b * ((s2 ^ 2 * (b * f) - (2 * b * d * f * t - d * f * s1 ^ 2)) / (2 * (b * d))) + -1 * ((b * ((s1
      ^ 2 * (d * f) - (2 * b * d * ((s2 ^ 2 * (b * f) - (2 * b * d * f * t - d * f * s1 ^ 2)) / (2 * (b * d))) + b
      * d * f * t)) / ((-1) * (b * f))) * f - 2 * b * d * ((s2 ^ 2 * (b * f) - (2 * b * d * f * t - d * f * s1 ^
      2)) / (2 * (b * d)))) / ((-1) * (d * f))) * f) ^ 2 + b * f ^ 2 * (s1 * s2) ^ 2 ≠ 0 := by
    rw [e9]; exact (div_ne_zero (mul_ne_zero (pow_ne_zero 2 k5) (pow_ne_zero 2 k7w)) (mul_ne_zero (by norm_num) k4))
  substitution_goals [e8, e9] [← hs1, ← hs2]
  all_goals rational [hw1]

theorem rubi01_01_01_03Version4_16Rule020OneOverProductOfTwoSqrtsOfLinearAndLinearSubstitution_holds_real : rubi01_01_01_03Version4_16Rule020OneOverProductOfTwoSqrtsOfLinearAndLinearSubstitution.HoldsForAllExponents .real := rubi01_01_01_03Version4_16Rule020OneOverProductOfTwoSqrtsOfLinearAndLinearSubstitution_holds_of_laws InterpretationLaws.real

theorem rubi01_01_01_03Version4_16Rule020OneOverProductOfTwoSqrtsOfLinearAndLinearSubstitution_holds_complex : rubi01_01_01_03Version4_16Rule020OneOverProductOfTwoSqrtsOfLinearAndLinearSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_01_03Version4_16Rule020OneOverProductOfTwoSqrtsOfLinearAndLinearSubstitution_holds_of_laws InterpretationLaws.complex

end OSR.Rubi
