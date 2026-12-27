module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_01.StatedRules001To025AndVersion4_16Rules002To012
public import OSR.Rubi.Chapter01.Section01_02_01_01.StatedRule008AndUnreleasedRules017To018
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.DerivedSubstitution
import OSR.Toolkit.SubstitutionDomain

/-! # Section 1.2.1.1: substitutions with square roots -/

@[expose] public section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_01_01Rule008OneOverQuadraticSubstitution_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_02_01_01Rule008OneOverQuadraticSubstitution.conditions rubi01_02_01_01Rule008OneOverQuadraticSubstitution.body rubi01_02_01_01Rule008OneOverQuadraticSubstitution.result rubi01_02_01_01Rule008OneOverQuadraticSubstitution.integrals
      rubi01_02_01_01Rule008OneOverQuadraticSubstitution.substs := by
  refine L.substitution_holds_of_symbolic_derivative (derivative% (ruleForSubstitutionVariable rubi01_02_01_01Rule008OneOverQuadraticSubstitution)) (derivative% (ruleForSubstitutedIntegrand rubi01_02_01_01Rule008OneOverQuadraticSubstitution)) rfl rfl
    (by decide) fun env hc t hF hN => ?_
  simp only [rubi01_02_01_01Rule008OneOverQuadraticSubstitution] at hc hF ⊢
  read_derived at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c at hc hF ⊢
  obtain ⟨c1, c2⟩ := hc
  split_hypotheses
  have k1 : a + b * t + c * t ^ 2 ≠ 0 := by assumption
  have k2 : a + b * t + c * t ^ 2 ≠ 0 := fun h0 => k1 (by
    rw [show a + b * t + c * t ^ 2 = (a + b * t + c * t ^ 2) * (1) by rational, h0, zero_mul])
  obtain ⟨w1, hw1⟩ : ∃ w, w = a + b * t + c * t ^ 2 := ⟨_, rfl⟩
  have k2w : w1 ≠ 0 := hw1 ▸ k2
  have e3 : a + b * t + c * t ^ 2 = w1 := by rational [hw1]
  have e3n : a + b * t + c * t ^ 2 ≠ 0 := by rw [e3]; exact k2w
  have k4 : b ≠ 0 := fun h0 => c1 (by
    rw [show b = (b) * (1) by rational [hw1], h0, zero_mul])
  have e5 : b ≠ 0 := k4
  have e6 : b ^ 2 ≠ 0 := (pow_ne_zero 2 k4)
  have k7 : c ≠ 0 := fun h0 => c2 (by
    rw [show c = (c) * (1) by rational [hw1], h0, zero_mul])
  have e8 : 1 + -1 * 4 * (a * c * (b ^ 2)⁻¹) + -1 * (1 + 2 * c * t * b⁻¹) ^ 2 = ((-4) * (c * w1)) / (b ^ 2) := by
    rational [hw1]
  have e8n : 1 + -1 * 4 * (a * c * (b ^ 2)⁻¹) + -1 * (1 + 2 * c * t * b⁻¹) ^ 2 ≠ 0 := by
    rw [e8]; exact (div_ne_zero (mul_ne_zero (by norm_num) (mul_ne_zero k7 k2w)) (pow_ne_zero 2 k4))
  substitution_goals [e3, e8] []
  all_goals rational [hw1]

theorem rubi01_02_01_01Rule008OneOverQuadraticSubstitution_holds_real : rubi01_02_01_01Rule008OneOverQuadraticSubstitution.HoldsForAllExponents .real := rubi01_02_01_01Rule008OneOverQuadraticSubstitution_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_01Rule008OneOverQuadraticSubstitution_holds_complex : rubi01_02_01_01Rule008OneOverQuadraticSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_01_01Rule008OneOverQuadraticSubstitution_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_01_01UnreleasedRule017OneOverQuadraticSubstitution_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_02_01_01UnreleasedRule017OneOverQuadraticSubstitution.conditions rubi01_02_01_01UnreleasedRule017OneOverQuadraticSubstitution.body rubi01_02_01_01UnreleasedRule017OneOverQuadraticSubstitution.result rubi01_02_01_01UnreleasedRule017OneOverQuadraticSubstitution.integrals
      rubi01_02_01_01UnreleasedRule017OneOverQuadraticSubstitution.substs := by
  refine L.substitution_holds_of_symbolic_derivative (derivative% (ruleForSubstitutionVariable rubi01_02_01_01UnreleasedRule017OneOverQuadraticSubstitution)) (derivative% (ruleForSubstitutedIntegrand rubi01_02_01_01UnreleasedRule017OneOverQuadraticSubstitution)) rfl rfl
    (by decide) fun env hc t hF hN => ?_
  simp only [rubi01_02_01_01UnreleasedRule017OneOverQuadraticSubstitution] at hc hF ⊢
  read_derived at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c at hc hF ⊢
  obtain ⟨c1, c2⟩ := hc
  split_hypotheses
  have k1 : a + b * t + c * t ^ 2 ≠ 0 := by assumption
  have k2 : a + b * t + c * t ^ 2 ≠ 0 := fun h0 => k1 (by
    rw [show a + b * t + c * t ^ 2 = (a + b * t + c * t ^ 2) * (1) by rational, h0, zero_mul])
  obtain ⟨w1, hw1⟩ : ∃ w, w = a + b * t + c * t ^ 2 := ⟨_, rfl⟩
  have k2w : w1 ≠ 0 := hw1 ▸ k2
  have e3 : a + b * t + c * t ^ 2 = w1 := by rational [hw1]
  have e3n : a + b * t + c * t ^ 2 ≠ 0 := by rw [e3]; exact k2w
  have k4 : b ≠ 0 := fun h0 => c1 (by
    rw [show b = (b) * (1) by rational [hw1], h0, zero_mul])
  have e5 : b ≠ 0 := k4
  have e6 : b ^ 2 ≠ 0 := (pow_ne_zero 2 k4)
  have k7 : c ≠ 0 := fun h0 => c2 (by
    rw [show c = (c) * (1) by rational [hw1], h0, zero_mul])
  have e8 : 1 + -1 * 4 * (a * c * (b ^ 2)⁻¹) + -1 * (1 + 2 * c * t * b⁻¹) ^ 2 = ((-4) * (c * w1)) / (b ^ 2) := by
    rational [hw1]
  have e8n : 1 + -1 * 4 * (a * c * (b ^ 2)⁻¹) + -1 * (1 + 2 * c * t * b⁻¹) ^ 2 ≠ 0 := by
    rw [e8]; exact (div_ne_zero (mul_ne_zero (by norm_num) (mul_ne_zero k7 k2w)) (pow_ne_zero 2 k4))
  substitution_goals [e3, e8] []
  all_goals rational [hw1]

theorem rubi01_02_01_01UnreleasedRule017OneOverQuadraticSubstitution_holds_real : rubi01_02_01_01UnreleasedRule017OneOverQuadraticSubstitution.HoldsForAllExponents .real := rubi01_02_01_01UnreleasedRule017OneOverQuadraticSubstitution_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_01UnreleasedRule017OneOverQuadraticSubstitution_holds_complex : rubi01_02_01_01UnreleasedRule017OneOverQuadraticSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_01_01UnreleasedRule017OneOverQuadraticSubstitution_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_01_01Rule009OneOverQuadraticSubstitution_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_02_01_01Rule009OneOverQuadraticSubstitution.conditions rubi01_02_01_01Rule009OneOverQuadraticSubstitution.body rubi01_02_01_01Rule009OneOverQuadraticSubstitution.result rubi01_02_01_01Rule009OneOverQuadraticSubstitution.integrals
      rubi01_02_01_01Rule009OneOverQuadraticSubstitution.substs := by
  refine L.substitution_holds_of_symbolic_derivative (derivative% (ruleForSubstitutionVariable rubi01_02_01_01Rule009OneOverQuadraticSubstitution)) (derivative% (ruleForSubstitutedIntegrand rubi01_02_01_01Rule009OneOverQuadraticSubstitution)) rfl rfl
    (by decide) fun env hc t hF hN => ?_
  simp only [rubi01_02_01_01Rule009OneOverQuadraticSubstitution] at hc hF ⊢
  read_derived at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c at hc hF ⊢
  have c1 := hc
  split_hypotheses
  have k1 : a + b * t + c * t ^ 2 ≠ 0 := by assumption
  have k2 : a + b * t + c * t ^ 2 ≠ 0 := fun h0 => k1 (by
    rw [show a + b * t + c * t ^ 2 = (a + b * t + c * t ^ 2) * (1) by rational, h0, zero_mul])
  obtain ⟨w1, hw1⟩ : ∃ w, w = a + b * t + c * t ^ 2 := ⟨_, rfl⟩
  have k2w : w1 ≠ 0 := hw1 ▸ k2
  have e3 : a + b * t + c * t ^ 2 = w1 := by rational [hw1]
  have e3n : a + b * t + c * t ^ 2 ≠ 0 := by rw [e3]; exact k2w
  have k4 : c ≠ 0 := fun h0 => c1 (by
    rw [show c = (c) * (1) by rational [hw1], h0, zero_mul])
  have e5 : b ^ 2 + -1 * 4 * a * c + -1 * (b + 2 * c * t) ^ 2 = (-4) * (c * w1) := by rational [hw1]
  have e5n : b ^ 2 + -1 * 4 * a * c + -1 * (b + 2 * c * t) ^ 2 ≠ 0 := by
    rw [e5]; exact (mul_ne_zero (by norm_num) (mul_ne_zero k4 k2w))
  substitution_goals [e3, e5] []
  all_goals rational [hw1]

theorem rubi01_02_01_01Rule009OneOverQuadraticSubstitution_holds_real : rubi01_02_01_01Rule009OneOverQuadraticSubstitution.HoldsForAllExponents .real := rubi01_02_01_01Rule009OneOverQuadraticSubstitution_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_01Rule009OneOverQuadraticSubstitution_holds_complex : rubi01_02_01_01Rule009OneOverQuadraticSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_01_01Rule009OneOverQuadraticSubstitution_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_01_01Version4_16Rule009OneOverQuadraticSubstitution_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_02_01_01Version4_16Rule009OneOverQuadraticSubstitution.conditions rubi01_02_01_01Version4_16Rule009OneOverQuadraticSubstitution.body rubi01_02_01_01Version4_16Rule009OneOverQuadraticSubstitution.result rubi01_02_01_01Version4_16Rule009OneOverQuadraticSubstitution.integrals
      rubi01_02_01_01Version4_16Rule009OneOverQuadraticSubstitution.substs := by
  refine L.substitution_holds_of_symbolic_derivative (derivative% (ruleForSubstitutionVariable rubi01_02_01_01Version4_16Rule009OneOverQuadraticSubstitution)) (derivative% (ruleForSubstitutedIntegrand rubi01_02_01_01Version4_16Rule009OneOverQuadraticSubstitution)) rfl rfl
    (by decide) fun env hc t hF hN => ?_
  simp only [rubi01_02_01_01Version4_16Rule009OneOverQuadraticSubstitution] at hc hF ⊢
  read_derived at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c at hc hF ⊢
  have c1 := hc
  split_hypotheses
  have k1 : a + b * t + c * t ^ 2 ≠ 0 := by assumption
  have k2 : a + b * t + c * t ^ 2 ≠ 0 := fun h0 => k1 (by
    rw [show a + b * t + c * t ^ 2 = (a + b * t + c * t ^ 2) * (1) by rational, h0, zero_mul])
  obtain ⟨w1, hw1⟩ : ∃ w, w = a + b * t + c * t ^ 2 := ⟨_, rfl⟩
  have k2w : w1 ≠ 0 := hw1 ▸ k2
  have e3 : a + b * t + c * t ^ 2 = w1 := by rational [hw1]
  have e3n : a + b * t + c * t ^ 2 ≠ 0 := by rw [e3]; exact k2w
  have k4 : c ≠ 0 := fun h0 => c1 (by
    rw [show c = (c) * (1) by rational [hw1], h0, zero_mul])
  have e5 : b ^ 2 + -1 * 4 * a * c + -1 * (b + 2 * c * t) ^ 2 = (-4) * (c * w1) := by rational [hw1]
  have e5n : b ^ 2 + -1 * 4 * a * c + -1 * (b + 2 * c * t) ^ 2 ≠ 0 := by
    rw [e5]; exact (mul_ne_zero (by norm_num) (mul_ne_zero k4 k2w))
  substitution_goals [e3, e5] []
  all_goals rational [hw1]

theorem rubi01_02_01_01Version4_16Rule009OneOverQuadraticSubstitution_holds_real : rubi01_02_01_01Version4_16Rule009OneOverQuadraticSubstitution.HoldsForAllExponents .real := rubi01_02_01_01Version4_16Rule009OneOverQuadraticSubstitution_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_01Version4_16Rule009OneOverQuadraticSubstitution_holds_complex : rubi01_02_01_01Version4_16Rule009OneOverQuadraticSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_01_01Version4_16Rule009OneOverQuadraticSubstitution_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_01_01Rule019OneOverSqrtQuadraticSubstitution_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_02_01_01Rule019OneOverSqrtQuadraticSubstitution.conditions rubi01_02_01_01Rule019OneOverSqrtQuadraticSubstitution.body rubi01_02_01_01Rule019OneOverSqrtQuadraticSubstitution.result rubi01_02_01_01Rule019OneOverSqrtQuadraticSubstitution.integrals
      rubi01_02_01_01Rule019OneOverSqrtQuadraticSubstitution.substs := by
  refine L.substitution_holds_of_symbolic_derivative (derivative% (ruleForSubstitutionVariable rubi01_02_01_01Rule019OneOverSqrtQuadraticSubstitution)) (derivative% (ruleForSubstitutedIntegrand rubi01_02_01_01Rule019OneOverSqrtQuadraticSubstitution)) rfl rfl
    (by decide) fun env hc t hF hN => ?_
  simp only [rubi01_02_01_01Rule019OneOverSqrtQuadraticSubstitution] at hc hF ⊢
  read_derived at hc hF ⊢
  generalize env "b" = b, env "c" = c at hc hF ⊢
  have c1 := hc
  split_hypotheses
  have ds1 : I.rootDefined (b * t + c * t ^ 2) 2 := by assumption
  have hs1 := L.root_sq _ ds1
  generalize gs1 : I.root (b * t + c * t ^ 2) 2 = s1 at *
  have k1 : s1 ≠ 0 := by assumption
  have k2 : s1 ≠ 0 := fun h0 => k1 (by
    rw [show s1 = (s1) * (1) by rational, h0, zero_mul])
  have ns1 : b * t + c * t ^ 2 ≠ 0 := by rw [← hs1]; exact pow_ne_zero 2 k2
  have k3 : t ≠ 0 := fun h0 => ns1 (by
    rw [show b * t + c * t ^ 2 = (t) * (b + c * t) by rational, h0, zero_mul])
  obtain rfl : b = (s1 ^ 2 * (1) - (c * t ^ 2)) / (t) := by
    rw [eq_div_iff k3, hs1]; rational
  have e4 : s1 ≠ 0 := k2
  have k5 : -c * t ^ 2 + s1 ^ 2 ≠ 0 := fun h0 => c1 (by
    rw [show (s1 ^ 2 * (1) - (c * t ^ 2)) / (t) = (-c * t ^ 2 + s1 ^ 2) * ((1) / (t)) by rational, h0, zero_mul])
  obtain ⟨w1, hw1⟩ : ∃ w, w = -c * t ^ 2 + s1 ^ 2 := ⟨_, rfl⟩
  have k5w : w1 ≠ 0 := hw1 ▸ k5
  have e6 : 1 + -1 * c * (t * s1⁻¹) ^ 2 = (w1) / (s1 ^ 2) := by rational [hw1]
  have e6n : 1 + -1 * c * (t * s1⁻¹) ^ 2 ≠ 0 := by rw [e6]; exact (div_ne_zero k5w (pow_ne_zero 2 k2))
  substitution_goals [e6] [← hs1]
  all_goals rational [hw1]

theorem rubi01_02_01_01Rule019OneOverSqrtQuadraticSubstitution_holds_real : rubi01_02_01_01Rule019OneOverSqrtQuadraticSubstitution.HoldsForAllExponents .real := rubi01_02_01_01Rule019OneOverSqrtQuadraticSubstitution_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_01Rule019OneOverSqrtQuadraticSubstitution_holds_complex : rubi01_02_01_01Rule019OneOverSqrtQuadraticSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_01_01Rule019OneOverSqrtQuadraticSubstitution_holds_of_laws InterpretationLaws.complex

end OSR.Rubi
