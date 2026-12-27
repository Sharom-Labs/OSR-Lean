module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_04.StatedRules001To041
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.DerivedSubstitution
import OSR.Toolkit.SubstitutionDomain

/-! # Section 1.2.1.4: substitutions with square roots -/

@[expose] public section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_01_04Rule023OneOverProductOfQuadraticAndSqrtQuadraticSubstitution_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_02_01_04Rule023OneOverProductOfQuadraticAndSqrtQuadraticSubstitution.conditions rubi01_02_01_04Rule023OneOverProductOfQuadraticAndSqrtQuadraticSubstitution.body rubi01_02_01_04Rule023OneOverProductOfQuadraticAndSqrtQuadraticSubstitution.result rubi01_02_01_04Rule023OneOverProductOfQuadraticAndSqrtQuadraticSubstitution.integrals
      rubi01_02_01_04Rule023OneOverProductOfQuadraticAndSqrtQuadraticSubstitution.substs := by
  refine L.substitution_holds_of_symbolic_derivative (derivative% (ruleForSubstitutionVariable rubi01_02_01_04Rule023OneOverProductOfQuadraticAndSqrtQuadraticSubstitution)) (derivative% (ruleForSubstitutedIntegrand rubi01_02_01_04Rule023OneOverProductOfQuadraticAndSqrtQuadraticSubstitution)) rfl rfl
    (by decide) fun env hc t hF hN => ?_
  simp only [rubi01_02_01_04Rule023OneOverProductOfQuadraticAndSqrtQuadraticSubstitution] at hc hF ⊢
  read_derived at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at hc hF ⊢
  obtain ⟨c1, c2, c3⟩ := hc
  split_hypotheses
  have ds1 : I.rootDefined (d + e * t + f * t ^ 2) 2 := by assumption
  have hs1 := L.root_sq _ ds1
  generalize gs1 : I.root (d + e * t + f * t ^ 2) 2 = s1 at *
  have k1 : (a + b * t + c * t ^ 2) * s1 ≠ 0 := by assumption
  have k2 : s1 ≠ 0 := fun h0 => k1 (by
    rw [show (a + b * t + c * t ^ 2) * s1 = (s1) * (a + b * t + c * t ^ 2) by rational, h0, zero_mul])
  have ns1 : d + e * t + f * t ^ 2 ≠ 0 := by rw [← hs1]; exact pow_ne_zero 2 k2
  have k3 : e ≠ 0 := fun h0 => c2 (by
    rw [show e = (e) * (1) by rational, h0, zero_mul])
  obtain rfl : c = (b * f) / (e) := (eq_div_iff k3).2 (by linear_combination c1)
  obtain rfl : d = s1 ^ 2 - (e * t + f * t ^ 2) := by rw [hs1]; rational
  have k4 : a * e + b * e * t + b * f * t ^ 2 ≠ 0 := fun h0 => k1 (by
    rw [show (a + b * t + (b * f) / (e) * t ^ 2) * s1 = (a * e + b * e * t + b * f * t ^ 2) * ((s1) / (e)) by
        rational, h0, zero_mul])
  obtain ⟨w1, hw1⟩ : ∃ w, w = a * e + b * e * t + b * f * t ^ 2 := ⟨_, rfl⟩
  have k4w : w1 ≠ 0 := hw1 ▸ k4
  have e5 : (a + b * t + (b * f) / (e) * t ^ 2) * s1 = (s1 * w1) / (e) := by rational [hw1]
  have e5n : (a + b * t + (b * f) / (e) * t ^ 2) * s1 ≠ 0 := by rw [e5]; exact (div_ne_zero (mul_ne_zero k2 k4w) k3)
  have e6 : s1 ≠ 0 := k2
  have k7 : -e ^ 2 - 4 * e * f * t - 4 * f ^ 2 * t ^ 2 + 4 * f * s1 ^ 2 ≠ 0 := fun h0 => c3 (by
    rw [show e ^ 2 + -1 * 4 * (s1 ^ 2 - (e * t + f * t ^ 2)) * f = (-e ^ 2 - 4 * e * f * t - 4 * f ^ 2 * t ^ 2 + 4
        * f * s1 ^ 2) * (-1) by rational [hw1], h0, zero_mul])
  obtain ⟨w2, hw2⟩ : ∃ w, w = -e ^ 2 - 4 * e * f * t - 4 * f ^ 2 * t ^ 2 + 4 * f * s1 ^ 2 := ⟨_, rfl⟩
  have k7w : w2 ≠ 0 := hw2 ▸ k7
  have e8 : e * (b * e + -1 * 4 * a * f) + -1 * (b * (s1 ^ 2 - (e * t + f * t ^ 2)) + -1 * a * e) * ((e + 2 * f *
      t) * s1⁻¹) ^ 2 = ((-1) * (w1 * w2)) / (s1 ^ 2) := by
    rational [hw1, hw2]
  have e8n : e * (b * e + -1 * 4 * a * f) + -1 * (b * (s1 ^ 2 - (e * t + f * t ^ 2)) + -1 * a * e) * ((e + 2 * f *
      t) * s1⁻¹) ^ 2 ≠ 0 := by
    rw [e8]; exact (div_ne_zero (mul_ne_zero (by norm_num) (mul_ne_zero k4w k7w)) (pow_ne_zero 2 k2))
  substitution_goals [e5, e8] [← hs1]
  all_goals rational [hw1, hw2]

theorem rubi01_02_01_04Rule023OneOverProductOfQuadraticAndSqrtQuadraticSubstitution_holds_real : rubi01_02_01_04Rule023OneOverProductOfQuadraticAndSqrtQuadraticSubstitution.HoldsForAllExponents .real := rubi01_02_01_04Rule023OneOverProductOfQuadraticAndSqrtQuadraticSubstitution_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_04Rule023OneOverProductOfQuadraticAndSqrtQuadraticSubstitution_holds_complex : rubi01_02_01_04Rule023OneOverProductOfQuadraticAndSqrtQuadraticSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_01_04Rule023OneOverProductOfQuadraticAndSqrtQuadraticSubstitution_holds_of_laws InterpretationLaws.complex

end OSR.Rubi
