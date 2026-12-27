module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_01_02.StatedRules001To051AndUnreleasedRules038To039AndVersion4_16Rules002To023
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.DerivedSubstitution
import OSR.Toolkit.SubstitutionDomain

/-! # Section 1.1.1.2: substitutions with square roots -/

@[expose] public section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_01_02Rule011OneOverTwoSqrtsOfLinearSubstitution_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_01_01_02Rule011OneOverTwoSqrtsOfLinearSubstitution.conditions rubi01_01_01_02Rule011OneOverTwoSqrtsOfLinearSubstitution.body rubi01_01_01_02Rule011OneOverTwoSqrtsOfLinearSubstitution.result rubi01_01_01_02Rule011OneOverTwoSqrtsOfLinearSubstitution.integrals
      rubi01_01_01_02Rule011OneOverTwoSqrtsOfLinearSubstitution.substs := by
  refine L.substitution_holds_of_symbolic_derivative (derivative% (ruleForSubstitutionVariable rubi01_01_01_02Rule011OneOverTwoSqrtsOfLinearSubstitution)) (derivative% (ruleForSubstitutedIntegrand rubi01_01_01_02Rule011OneOverTwoSqrtsOfLinearSubstitution)) rfl rfl
    (by decide) fun env hc t hF hN => ?_
  simp only [rubi01_01_01_02Rule011OneOverTwoSqrtsOfLinearSubstitution] at hc hF ⊢
  read_derived at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at hc hF ⊢
  have c1 := hc
  split_hypotheses
  have ds1 : I.rootDefined (a + b * t) 2 := by assumption
  have hs1 := L.root_sq _ ds1
  generalize gs1 : I.root (a + b * t) 2 = s1 at *
  have ds2 : I.rootDefined (c + d * t) 2 := by assumption
  have hs2 := L.root_sq _ ds2
  generalize gs2 : I.root (c + d * t) 2 = s2 at *
  have k1 : s1 * s2 ≠ 0 := by assumption
  have k2 : s1 ≠ 0 := fun h0 => k1 (by
    rw [show s1 * s2 = (s1) * (s2) by rational, h0, zero_mul])
  have ns1 : a + b * t ≠ 0 := by rw [← hs1]; exact pow_ne_zero 2 k2
  have k3 : s2 ≠ 0 := fun h0 => k1 (by
    rw [show s1 * s2 = (s2) * (s1) by rational, h0, zero_mul])
  have ns2 : c + d * t ≠ 0 := by rw [← hs2]; exact pow_ne_zero 2 k3
  obtain rfl : a = s1 ^ 2 - (b * t) := by rw [hs1]; rational
  obtain rfl : c = s2 ^ 2 - (d * t) := by rw [hs2]; rational
  have e4 : s1 * s2 ≠ 0 := (mul_ne_zero k2 k3)
  have e5 : s2 ≠ 0 := k3
  have k6 : -b * s2 ^ 2 + d * s1 ^ 2 ≠ 0 := fun h0 => c1 (by
    rw [show b * (s2 ^ 2 - (d * t)) + -1 * ((s1 ^ 2 - (b * t)) * d) = (-b * s2 ^ 2 + d * s1 ^ 2) * (-1) by
        rational, h0, zero_mul])
  obtain ⟨w1, hw1⟩ : ∃ w, w = -b * s2 ^ 2 + d * s1 ^ 2 := ⟨_, rfl⟩
  have k6w : w1 ≠ 0 := hw1 ▸ k6
  have e7 : b + -1 * d * (s1 * s2⁻¹) ^ 2 = ((-1) * w1) / (s2 ^ 2) := by rational [hw1]
  have e7n : b + -1 * d * (s1 * s2⁻¹) ^ 2 ≠ 0 := by
    rw [e7]; exact (div_ne_zero (mul_ne_zero (by norm_num) k6w) (pow_ne_zero 2 k3))
  substitution_goals [e7] [← hs1, ← hs2]
  all_goals rational [hw1]

theorem rubi01_01_01_02Rule011OneOverTwoSqrtsOfLinearSubstitution_holds_real : rubi01_01_01_02Rule011OneOverTwoSqrtsOfLinearSubstitution.HoldsForAllExponents .real := rubi01_01_01_02Rule011OneOverTwoSqrtsOfLinearSubstitution_holds_of_laws InterpretationLaws.real

theorem rubi01_01_01_02Rule011OneOverTwoSqrtsOfLinearSubstitution_holds_complex : rubi01_01_01_02Rule011OneOverTwoSqrtsOfLinearSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_01_02Rule011OneOverTwoSqrtsOfLinearSubstitution_holds_of_laws InterpretationLaws.complex

theorem rubi01_01_01_02Rule032OneOverTwoSqrtsOfLinearSubstitution_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_01_01_02Rule032OneOverTwoSqrtsOfLinearSubstitution.conditions rubi01_01_01_02Rule032OneOverTwoSqrtsOfLinearSubstitution.body rubi01_01_01_02Rule032OneOverTwoSqrtsOfLinearSubstitution.result rubi01_01_01_02Rule032OneOverTwoSqrtsOfLinearSubstitution.integrals
      rubi01_01_01_02Rule032OneOverTwoSqrtsOfLinearSubstitution.substs := by
  refine L.substitution_holds_of_symbolic_derivative (derivative% (ruleForSubstitutionVariable rubi01_01_01_02Rule032OneOverTwoSqrtsOfLinearSubstitution)) (derivative% (ruleForSubstitutedIntegrand rubi01_01_01_02Rule032OneOverTwoSqrtsOfLinearSubstitution)) rfl rfl
    (by decide) fun env hc t hF hN => ?_
  simp only [rubi01_01_01_02Rule032OneOverTwoSqrtsOfLinearSubstitution] at hc hF ⊢
  read_derived at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at hc hF ⊢
  have c1 := hc
  split_hypotheses
  have ds1 : I.rootDefined (a + b * t) 2 := by assumption
  have hs1 := L.root_sq _ ds1
  generalize gs1 : I.root (a + b * t) 2 = s1 at *
  have ds2 : I.rootDefined (c + d * t) 2 := by assumption
  have hs2 := L.root_sq _ ds2
  generalize gs2 : I.root (c + d * t) 2 = s2 at *
  have k1 : s1 * s2 ≠ 0 := by assumption
  have k2 : s1 ≠ 0 := fun h0 => k1 (by
    rw [show s1 * s2 = (s1) * (s2) by rational, h0, zero_mul])
  have ns1 : a + b * t ≠ 0 := by rw [← hs1]; exact pow_ne_zero 2 k2
  have k3 : s2 ≠ 0 := fun h0 => k1 (by
    rw [show s1 * s2 = (s2) * (s1) by rational, h0, zero_mul])
  have ns2 : c + d * t ≠ 0 := by rw [← hs2]; exact pow_ne_zero 2 k3
  obtain rfl : a = s1 ^ 2 - (b * t) := by rw [hs1]; rational
  obtain rfl : c = s2 ^ 2 - (d * t) := by rw [hs2]; rational
  have e4 : s1 * s2 ≠ 0 := (mul_ne_zero k2 k3)
  have k5 : b ≠ 0 := fun h0 => c1 (by
    rw [show b = (b) * (1) by rational, h0, zero_mul])
  have e6 : b ≠ 0 := k5
  have r7 : s2 ^ 2 - (d * t) + -1 * (s1 ^ 2 - (b * t)) * d * b⁻¹ + d * s1 ^ 2 * b⁻¹ = s2 ^ 2 - (d * t) + d * t := by
    rational
  have e8 : s2 ≠ 0 := k3
  simp only [r7, gs2]
  substitution_goals [] [← hs1, ← hs2]
  all_goals rational

theorem rubi01_01_01_02Rule032OneOverTwoSqrtsOfLinearSubstitution_holds_real : rubi01_01_01_02Rule032OneOverTwoSqrtsOfLinearSubstitution.HoldsForAllExponents .real := rubi01_01_01_02Rule032OneOverTwoSqrtsOfLinearSubstitution_holds_of_laws InterpretationLaws.real

theorem rubi01_01_01_02Rule032OneOverTwoSqrtsOfLinearSubstitution_holds_complex : rubi01_01_01_02Rule032OneOverTwoSqrtsOfLinearSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_01_02Rule032OneOverTwoSqrtsOfLinearSubstitution_holds_of_laws InterpretationLaws.complex

theorem rubi01_01_01_02Rule033OneOverProductOfSqrtXAndSqrtLinearSubstitution_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_01_01_02Rule033OneOverProductOfSqrtXAndSqrtLinearSubstitution.conditions rubi01_01_01_02Rule033OneOverProductOfSqrtXAndSqrtLinearSubstitution.body rubi01_01_01_02Rule033OneOverProductOfSqrtXAndSqrtLinearSubstitution.result rubi01_01_01_02Rule033OneOverProductOfSqrtXAndSqrtLinearSubstitution.integrals
      rubi01_01_01_02Rule033OneOverProductOfSqrtXAndSqrtLinearSubstitution.substs := by
  refine L.substitution_holds_of_symbolic_derivative (derivative% (ruleForSubstitutionVariable rubi01_01_01_02Rule033OneOverProductOfSqrtXAndSqrtLinearSubstitution)) (derivative% (ruleForSubstitutedIntegrand rubi01_01_01_02Rule033OneOverProductOfSqrtXAndSqrtLinearSubstitution)) rfl rfl
    (by decide) fun env hc t hF hN => ?_
  simp only [rubi01_01_01_02Rule033OneOverProductOfSqrtXAndSqrtLinearSubstitution] at hc hF ⊢
  read_derived at hc hF ⊢
  generalize env "b" = b, env "c" = c, env "d" = d at hc hF ⊢
  have c1 := hc
  split_hypotheses
  have ds1 : I.rootDefined (b * t) 2 := by assumption
  have hs1 := L.root_sq _ ds1
  generalize gs1 : I.root (b * t) 2 = s1 at *
  have ds2 : I.rootDefined (c + d * t) 2 := by assumption
  have hs2 := L.root_sq _ ds2
  generalize gs2 : I.root (c + d * t) 2 = s2 at *
  have k1 : s1 * s2 ≠ 0 := by assumption
  have k2 : s1 ≠ 0 := fun h0 => k1 (by
    rw [show s1 * s2 = (s1) * (s2) by rational, h0, zero_mul])
  have ns1 : b * t ≠ 0 := by rw [← hs1]; exact pow_ne_zero 2 k2
  have k3 : s2 ≠ 0 := fun h0 => k1 (by
    rw [show s1 * s2 = (s2) * (s1) by rational, h0, zero_mul])
  have ns2 : c + d * t ≠ 0 := by rw [← hs2]; exact pow_ne_zero 2 k3
  have k4 : t ≠ 0 := fun h0 => ns1 (by
    rw [show b * t = (t) * (b) by rational, h0, zero_mul])
  obtain rfl : b = (s1 ^ 2 * (1)) / (t) := by
    rw [eq_div_iff k4, hs1]; rational
  obtain rfl : c = s2 ^ 2 - (d * t) := by rw [hs2]; rational
  have e5 : s1 * s2 ≠ 0 := (mul_ne_zero k2 k3)
  have e6 : s2 ≠ 0 := k3
  have k7 : -d * t + s2 ^ 2 ≠ 0 := fun h0 => c1 (by
    rw [show s2 ^ 2 - (d * t) = (-d * t + s2 ^ 2) * (1) by rational, h0, zero_mul])
  obtain ⟨w1, hw1⟩ : ∃ w, w = -d * t + s2 ^ 2 := ⟨_, rfl⟩
  have k7w : w1 ≠ 0 := hw1 ▸ k7
  have e8 : (s1 ^ 2 * (1)) / (t) + -1 * d * (s1 * s2⁻¹) ^ 2 = (s1 ^ 2 * w1) / (t * s2 ^ 2) := by rational [hw1]
  have e8n : (s1 ^ 2 * (1)) / (t) + -1 * d * (s1 * s2⁻¹) ^ 2 ≠ 0 := by
    rw [e8]; exact (div_ne_zero (mul_ne_zero (pow_ne_zero 2 k2) k7w) (mul_ne_zero k4 (pow_ne_zero 2 k3)))
  substitution_goals [e8] [← hs1, ← hs2]
  all_goals rational [hw1]

theorem rubi01_01_01_02Rule033OneOverProductOfSqrtXAndSqrtLinearSubstitution_holds_real : rubi01_01_01_02Rule033OneOverProductOfSqrtXAndSqrtLinearSubstitution.HoldsForAllExponents .real := rubi01_01_01_02Rule033OneOverProductOfSqrtXAndSqrtLinearSubstitution_holds_of_laws InterpretationLaws.real

theorem rubi01_01_01_02Rule033OneOverProductOfSqrtXAndSqrtLinearSubstitution_holds_complex : rubi01_01_01_02Rule033OneOverProductOfSqrtXAndSqrtLinearSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_01_02Rule033OneOverProductOfSqrtXAndSqrtLinearSubstitution_holds_of_laws InterpretationLaws.complex

end OSR.Rubi
