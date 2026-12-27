module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_01_04.StatedRules017To036WithPowersOfLinear
public import OSR.Rubi.Chapter01.Section01_01_01_04.StatedVersion4_16Rules025To042WithPowersOfLinear
public import OSR.Toolkit.LinearCombination
import OSR.Rubi.Chapter01.Section01_01_01_04.ProofsVersion4_16Rules028To042 -- shake: keep (proof discovery)
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.DerivedSubstitution
import OSR.Toolkit.SubstitutionDomain

/-! # Section 1.1.1.4: substitutions with square roots -/

@[expose] public section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_01_04Rule028OneOverProductOfLinearAndThreeSqrtsOfLinearSubstitution_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_01_01_04Rule028OneOverProductOfLinearAndThreeSqrtsOfLinearSubstitution.conditions rubi01_01_01_04Rule028OneOverProductOfLinearAndThreeSqrtsOfLinearSubstitution.body rubi01_01_01_04Rule028OneOverProductOfLinearAndThreeSqrtsOfLinearSubstitution.result rubi01_01_01_04Rule028OneOverProductOfLinearAndThreeSqrtsOfLinearSubstitution.integrals
      rubi01_01_01_04Rule028OneOverProductOfLinearAndThreeSqrtsOfLinearSubstitution.substs := by
  refine L.substitution_holds_of_symbolic_derivative (derivative% (ruleForSubstitutionVariable rubi01_01_01_04Rule028OneOverProductOfLinearAndThreeSqrtsOfLinearSubstitution)) (derivative% (ruleForSubstitutedIntegrand rubi01_01_01_04Rule028OneOverProductOfLinearAndThreeSqrtsOfLinearSubstitution)) rfl rfl
    (by decide) fun env hc t hF hN => ?_
  simp only [rubi01_01_01_04Rule028OneOverProductOfLinearAndThreeSqrtsOfLinearSubstitution] at hc hF ⊢
  read_derived at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g,
      env "h" = h at hc hF ⊢
  have c1 := hc
  split_hypotheses
  have ds1 : I.rootDefined (c + d * t) 2 := by assumption
  have hs1 := L.root_sq _ ds1
  generalize gs1 : I.root (c + d * t) 2 = s1 at *
  have ds2 : I.rootDefined (e + f * t) 2 := by assumption
  have hs2 := L.root_sq _ ds2
  generalize gs2 : I.root (e + f * t) 2 = s2 at *
  have ds3 : I.rootDefined (g + h * t) 2 := by assumption
  have hs3 := L.root_sq _ ds3
  generalize gs3 : I.root (g + h * t) 2 = s3 at *
  have k1 : (a + b * t) * s1 * s2 * s3 ≠ 0 := by assumption
  have k2 : s1 ≠ 0 := fun h0 => k1 (by
    rw [show (a + b * t) * s1 * s2 * s3 = (s1) * (s2 * s3 * (a + b * t)) by rational, h0, zero_mul])
  have ns1 : c + d * t ≠ 0 := by rw [← hs1]; exact pow_ne_zero 2 k2
  have k3 : s2 ≠ 0 := fun h0 => k1 (by
    rw [show (a + b * t) * s1 * s2 * s3 = (s2) * (s1 * s3 * (a + b * t)) by rational, h0, zero_mul])
  have ns2 : e + f * t ≠ 0 := by rw [← hs2]; exact pow_ne_zero 2 k3
  have k4 : s3 ≠ 0 := fun h0 => k1 (by
    rw [show (a + b * t) * s1 * s2 * s3 = (s3) * (s1 * s2 * (a + b * t)) by rational, h0, zero_mul])
  have ns3 : g + h * t ≠ 0 := by rw [← hs3]; exact pow_ne_zero 2 k4
  obtain rfl : c = s1 ^ 2 - (d * t) := by rw [hs1]; rational
  obtain rfl : e = s2 ^ 2 - (f * t) := by rw [hs2]; rational
  obtain rfl : g = s3 ^ 2 - (h * t) := by rw [hs3]; rational
  have k5 : a + b * t ≠ 0 := fun h0 => k1 (by
    rw [show (a + b * t) * s1 * s2 * s3 = (a + b * t) * (s1 * s2 * s3) by rational, h0, zero_mul])
  obtain ⟨w1, hw1⟩ : ∃ w, w = a + b * t := ⟨_, rfl⟩
  have k5w : w1 ≠ 0 := hw1 ▸ k5
  have e6 : (a + b * t) * s1 * s2 * s3 = s1 * s2 * s3 * w1 := by rational [hw1]
  have e6n : (a + b * t) * s1 * s2 * s3 ≠ 0 := by
    rw [e6]; exact (mul_ne_zero (mul_ne_zero (mul_ne_zero k2 k3) k4) k5w)
  have k7 : d ≠ 0 := fun h0 => c1 (by
    rw [show d = (d) * (1) by rational [hw1], h0, zero_mul])
  have e8 : d ≠ 0 := k7
  have r9 : (d * (s2 ^ 2 - (f * t)) + -1 * (s1 ^ 2 - (d * t)) * f) * d⁻¹ + f * s1 ^ 2 * d⁻¹ = s2 ^ 2 - (f * t) + f
      * t := by
    rational [hw1]
  have r10 : (d * (s3 ^ 2 - (h * t)) + -1 * (s1 ^ 2 - (d * t)) * h) * d⁻¹ + h * s1 ^ 2 * d⁻¹ = s3 ^ 2 - (h * t) + h
      * t := by
    rational [hw1]
  have e11 : (b * (s1 ^ 2 - (d * t)) + -1 * a * d + -1 * b * s1 ^ 2) * s2 * s3 = (-1) * (d * s2 * s3 * w1) := by
    rational [hw1]
  have e11n : (b * (s1 ^ 2 - (d * t)) + -1 * a * d + -1 * b * s1 ^ 2) * s2 * s3 ≠ 0 := by
    rw [e11]; exact (mul_ne_zero (by norm_num) (mul_ne_zero (mul_ne_zero (mul_ne_zero k7 k3) k4) k5w))
  simp only [r9, gs2, r10, gs3]
  substitution_goals [e6, e11] [← hs1, ← hs2, ← hs3]
  all_goals rational [hw1]

theorem rubi01_01_01_04Rule028OneOverProductOfLinearAndThreeSqrtsOfLinearSubstitution_holds_real : rubi01_01_01_04Rule028OneOverProductOfLinearAndThreeSqrtsOfLinearSubstitution.HoldsForAllExponents .real := rubi01_01_01_04Rule028OneOverProductOfLinearAndThreeSqrtsOfLinearSubstitution_holds_of_laws InterpretationLaws.real

theorem rubi01_01_01_04Rule028OneOverProductOfLinearAndThreeSqrtsOfLinearSubstitution_holds_complex : rubi01_01_01_04Rule028OneOverProductOfLinearAndThreeSqrtsOfLinearSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_01_04Rule028OneOverProductOfLinearAndThreeSqrtsOfLinearSubstitution_holds_of_laws InterpretationLaws.complex

theorem rubi01_01_01_04Rule029OneOverProductOfLinearAndThreeSqrtsOfLinearSubstitution_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_01_01_04Rule029OneOverProductOfLinearAndThreeSqrtsOfLinearSubstitution.conditions rubi01_01_01_04Rule029OneOverProductOfLinearAndThreeSqrtsOfLinearSubstitution.body rubi01_01_01_04Rule029OneOverProductOfLinearAndThreeSqrtsOfLinearSubstitution.result rubi01_01_01_04Rule029OneOverProductOfLinearAndThreeSqrtsOfLinearSubstitution.integrals
      rubi01_01_01_04Rule029OneOverProductOfLinearAndThreeSqrtsOfLinearSubstitution.substs := by
  refine L.substitution_holds_of_symbolic_derivative (derivative% (ruleForSubstitutionVariable rubi01_01_01_04Rule029OneOverProductOfLinearAndThreeSqrtsOfLinearSubstitution)) (derivative% (ruleForSubstitutedIntegrand rubi01_01_01_04Rule029OneOverProductOfLinearAndThreeSqrtsOfLinearSubstitution)) rfl rfl
    (by decide) fun env hc t hF hN => ?_
  simp only [rubi01_01_01_04Rule029OneOverProductOfLinearAndThreeSqrtsOfLinearSubstitution] at hc hF ⊢
  read_derived at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g,
      env "h" = h at hc hF ⊢
  have c1 := hc
  split_hypotheses
  have ds1 : I.rootDefined (c + d * t) 2 := by assumption
  have hs1 := L.root_sq _ ds1
  generalize gs1 : I.root (c + d * t) 2 = s1 at *
  have ds2 : I.rootDefined (e + f * t) 2 := by assumption
  have hs2 := L.root_sq _ ds2
  generalize gs2 : I.root (e + f * t) 2 = s2 at *
  have ds3 : I.rootDefined (g + h * t) 2 := by assumption
  have hs3 := L.root_sq _ ds3
  generalize gs3 : I.root (g + h * t) 2 = s3 at *
  have k1 : (a + b * t) * s1 * s2 * s3 ≠ 0 := by assumption
  have k2 : s1 ≠ 0 := fun h0 => k1 (by
    rw [show (a + b * t) * s1 * s2 * s3 = (s1) * (s2 * s3 * (a + b * t)) by rational, h0, zero_mul])
  have ns1 : c + d * t ≠ 0 := by rw [← hs1]; exact pow_ne_zero 2 k2
  have k3 : s2 ≠ 0 := fun h0 => k1 (by
    rw [show (a + b * t) * s1 * s2 * s3 = (s2) * (s1 * s3 * (a + b * t)) by rational, h0, zero_mul])
  have ns2 : e + f * t ≠ 0 := by rw [← hs2]; exact pow_ne_zero 2 k3
  have k4 : s3 ≠ 0 := fun h0 => k1 (by
    rw [show (a + b * t) * s1 * s2 * s3 = (s3) * (s1 * s2 * (a + b * t)) by rational, h0, zero_mul])
  have ns3 : g + h * t ≠ 0 := by rw [← hs3]; exact pow_ne_zero 2 k4
  obtain rfl : c = s1 ^ 2 - (d * t) := by rw [hs1]; rational
  obtain rfl : e = s2 ^ 2 - (f * t) := by rw [hs2]; rational
  obtain rfl : g = s3 ^ 2 - (h * t) := by rw [hs3]; rational
  have k5 : a + b * t ≠ 0 := fun h0 => k1 (by
    rw [show (a + b * t) * s1 * s2 * s3 = (a + b * t) * (s1 * s2 * s3) by rational, h0, zero_mul])
  obtain ⟨w1, hw1⟩ : ∃ w, w = a + b * t := ⟨_, rfl⟩
  have k5w : w1 ≠ 0 := hw1 ▸ k5
  have e6 : (a + b * t) * s1 * s2 * s3 = s1 * s2 * s3 * w1 := by rational [hw1]
  have e6n : (a + b * t) * s1 * s2 * s3 ≠ 0 := by
    rw [e6]; exact (mul_ne_zero (mul_ne_zero (mul_ne_zero k2 k3) k4) k5w)
  have k7 : d ≠ 0 := fun h0 => c1 (by
    rw [show d = (d) * (1) by rational [hw1], h0, zero_mul])
  have e8 : d ≠ 0 := k7
  have r9 : (d * (s2 ^ 2 - (f * t)) + -1 * (s1 ^ 2 - (d * t)) * f) * d⁻¹ + f * s1 ^ 2 * d⁻¹ = s2 ^ 2 - (f * t) + f
      * t := by
    rational [hw1]
  have r10 : (d * (s3 ^ 2 - (h * t)) + -1 * (s1 ^ 2 - (d * t)) * h) * d⁻¹ + h * s1 ^ 2 * d⁻¹ = s3 ^ 2 - (h * t) + h
      * t := by
    rational [hw1]
  have e11 : (b * (s1 ^ 2 - (d * t)) + -1 * a * d + -1 * b * s1 ^ 2) * s2 * s3 = (-1) * (d * s2 * s3 * w1) := by
    rational [hw1]
  have e11n : (b * (s1 ^ 2 - (d * t)) + -1 * a * d + -1 * b * s1 ^ 2) * s2 * s3 ≠ 0 := by
    rw [e11]; exact (mul_ne_zero (by norm_num) (mul_ne_zero (mul_ne_zero (mul_ne_zero k7 k3) k4) k5w))
  simp only [r9, gs2, r10, gs3]
  substitution_goals [e6, e11] [← hs1, ← hs2, ← hs3]
  all_goals rational [hw1]

theorem rubi01_01_01_04Rule029OneOverProductOfLinearAndThreeSqrtsOfLinearSubstitution_holds_real : rubi01_01_01_04Rule029OneOverProductOfLinearAndThreeSqrtsOfLinearSubstitution.HoldsForAllExponents .real := rubi01_01_01_04Rule029OneOverProductOfLinearAndThreeSqrtsOfLinearSubstitution_holds_of_laws InterpretationLaws.real

theorem rubi01_01_01_04Rule029OneOverProductOfLinearAndThreeSqrtsOfLinearSubstitution_holds_complex : rubi01_01_01_04Rule029OneOverProductOfLinearAndThreeSqrtsOfLinearSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_01_04Rule029OneOverProductOfLinearAndThreeSqrtsOfLinearSubstitution_holds_of_laws InterpretationLaws.complex

theorem rubi01_01_01_04Version4_16Rule029OneOverProductOfLinearAndThreeSqrtsOfLinearSubstitution_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_01_01_04Version4_16Rule029OneOverProductOfLinearAndThreeSqrtsOfLinearSubstitution.conditions rubi01_01_01_04Version4_16Rule029OneOverProductOfLinearAndThreeSqrtsOfLinearSubstitution.body rubi01_01_01_04Version4_16Rule029OneOverProductOfLinearAndThreeSqrtsOfLinearSubstitution.result rubi01_01_01_04Version4_16Rule029OneOverProductOfLinearAndThreeSqrtsOfLinearSubstitution.integrals
      rubi01_01_01_04Version4_16Rule029OneOverProductOfLinearAndThreeSqrtsOfLinearSubstitution.substs := by
  refine L.substitution_holds_of_symbolic_derivative (derivative% (ruleForSubstitutionVariable rubi01_01_01_04Version4_16Rule029OneOverProductOfLinearAndThreeSqrtsOfLinearSubstitution)) (derivative% (ruleForSubstitutedIntegrand rubi01_01_01_04Version4_16Rule029OneOverProductOfLinearAndThreeSqrtsOfLinearSubstitution)) rfl rfl
    (by decide) fun env hc t hF hN => ?_
  simp only [rubi01_01_01_04Version4_16Rule029OneOverProductOfLinearAndThreeSqrtsOfLinearSubstitution] at hc hF ⊢
  read_derived at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g,
      env "h" = h at hc hF ⊢
  have c1 := hc
  split_hypotheses
  have ds1 : I.rootDefined (c + d * t) 2 := by assumption
  have hs1 := L.root_sq _ ds1
  generalize gs1 : I.root (c + d * t) 2 = s1 at *
  have ds2 : I.rootDefined (e + f * t) 2 := by assumption
  have hs2 := L.root_sq _ ds2
  generalize gs2 : I.root (e + f * t) 2 = s2 at *
  have ds3 : I.rootDefined (g + h * t) 2 := by assumption
  have hs3 := L.root_sq _ ds3
  generalize gs3 : I.root (g + h * t) 2 = s3 at *
  have k1 : (a + b * t) * s1 * s2 * s3 ≠ 0 := by assumption
  have k2 : s1 ≠ 0 := fun h0 => k1 (by
    rw [show (a + b * t) * s1 * s2 * s3 = (s1) * (s2 * s3 * (a + b * t)) by rational, h0, zero_mul])
  have ns1 : c + d * t ≠ 0 := by rw [← hs1]; exact pow_ne_zero 2 k2
  have k3 : s2 ≠ 0 := fun h0 => k1 (by
    rw [show (a + b * t) * s1 * s2 * s3 = (s2) * (s1 * s3 * (a + b * t)) by rational, h0, zero_mul])
  have ns2 : e + f * t ≠ 0 := by rw [← hs2]; exact pow_ne_zero 2 k3
  have k4 : s3 ≠ 0 := fun h0 => k1 (by
    rw [show (a + b * t) * s1 * s2 * s3 = (s3) * (s1 * s2 * (a + b * t)) by rational, h0, zero_mul])
  have ns3 : g + h * t ≠ 0 := by rw [← hs3]; exact pow_ne_zero 2 k4
  obtain rfl : c = s1 ^ 2 - (d * t) := by rw [hs1]; rational
  obtain rfl : e = s2 ^ 2 - (f * t) := by rw [hs2]; rational
  obtain rfl : g = s3 ^ 2 - (h * t) := by rw [hs3]; rational
  have k5 : a + b * t ≠ 0 := fun h0 => k1 (by
    rw [show (a + b * t) * s1 * s2 * s3 = (a + b * t) * (s1 * s2 * s3) by rational, h0, zero_mul])
  obtain ⟨w1, hw1⟩ : ∃ w, w = a + b * t := ⟨_, rfl⟩
  have k5w : w1 ≠ 0 := hw1 ▸ k5
  have e6 : (a + b * t) * s1 * s2 * s3 = s1 * s2 * s3 * w1 := by rational [hw1]
  have e6n : (a + b * t) * s1 * s2 * s3 ≠ 0 := by
    rw [e6]; exact (mul_ne_zero (mul_ne_zero (mul_ne_zero k2 k3) k4) k5w)
  have k7 : d ≠ 0 := fun h0 => c1 (by
    rw [show d = (d) * (1) by rational [hw1], h0, zero_mul])
  have e8 : d ≠ 0 := k7
  have r9 : (d * (s2 ^ 2 - (f * t)) + -1 * (s1 ^ 2 - (d * t)) * f) * d⁻¹ + f * s1 ^ 2 * d⁻¹ = s2 ^ 2 - (f * t) + f
      * t := by
    rational [hw1]
  have r10 : (d * (s3 ^ 2 - (h * t)) + -1 * (s1 ^ 2 - (d * t)) * h) * d⁻¹ + h * s1 ^ 2 * d⁻¹ = s3 ^ 2 - (h * t) + h
      * t := by
    rational [hw1]
  have e11 : (b * (s1 ^ 2 - (d * t)) + -1 * a * d + -1 * b * s1 ^ 2) * s2 * s3 = (-1) * (d * s2 * s3 * w1) := by
    rational [hw1]
  have e11n : (b * (s1 ^ 2 - (d * t)) + -1 * a * d + -1 * b * s1 ^ 2) * s2 * s3 ≠ 0 := by
    rw [e11]; exact (mul_ne_zero (by norm_num) (mul_ne_zero (mul_ne_zero (mul_ne_zero k7 k3) k4) k5w))
  simp only [r9, gs2, r10, gs3]
  substitution_goals [e6, e11] [← hs1, ← hs2, ← hs3]
  all_goals rational [hw1]

theorem rubi01_01_01_04Version4_16Rule029OneOverProductOfLinearAndThreeSqrtsOfLinearSubstitution_holds_real : rubi01_01_01_04Version4_16Rule029OneOverProductOfLinearAndThreeSqrtsOfLinearSubstitution.HoldsForAllExponents .real := rubi01_01_01_04Version4_16Rule029OneOverProductOfLinearAndThreeSqrtsOfLinearSubstitution_holds_of_laws InterpretationLaws.real

theorem rubi01_01_01_04Version4_16Rule029OneOverProductOfLinearAndThreeSqrtsOfLinearSubstitution_holds_complex : rubi01_01_01_04Version4_16Rule029OneOverProductOfLinearAndThreeSqrtsOfLinearSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_01_04Version4_16Rule029OneOverProductOfLinearAndThreeSqrtsOfLinearSubstitution_holds_of_laws InterpretationLaws.complex

/-- Source rule 28 has the statement of release rule 28. -/
theorem rubi01_01_01_04Version4_16Rule028OneOverProductOfLinearAndThreeSqrtsOfLinearSubstitution_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_01_01_04Version4_16Rule028OneOverProductOfLinearAndThreeSqrtsOfLinearSubstitution.conditions rubi01_01_01_04Version4_16Rule028OneOverProductOfLinearAndThreeSqrtsOfLinearSubstitution.body rubi01_01_01_04Version4_16Rule028OneOverProductOfLinearAndThreeSqrtsOfLinearSubstitution.result rubi01_01_01_04Version4_16Rule028OneOverProductOfLinearAndThreeSqrtsOfLinearSubstitution.integrals
      rubi01_01_01_04Version4_16Rule028OneOverProductOfLinearAndThreeSqrtsOfLinearSubstitution.substs := by
  refine L.substitution_holds_of_symbolic_derivative (derivative% (ruleForSubstitutionVariable rubi01_01_01_04Version4_16Rule028OneOverProductOfLinearAndThreeSqrtsOfLinearSubstitution)) (derivative% (ruleForSubstitutedIntegrand rubi01_01_01_04Version4_16Rule028OneOverProductOfLinearAndThreeSqrtsOfLinearSubstitution)) rfl rfl
    (by decide) fun env hc t hF hN => ?_
  simp only [rubi01_01_01_04Version4_16Rule028OneOverProductOfLinearAndThreeSqrtsOfLinearSubstitution, Toolkit.productExpression, Toolkit.sumExpression, powerExpression, rootExpression, integerExpression, variableExpression] at hc hF ⊢
  read_derived at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g,
      env "h" = h at hc hF ⊢
  have c1 := hc
  split_hypotheses
  have ds1 : I.rootDefined (c + d * t) 2 := by assumption
  have hs1 := L.root_sq _ ds1
  generalize gs1 : I.root (c + d * t) 2 = s1 at *
  have ds2 : I.rootDefined (e + f * t) 2 := by assumption
  have hs2 := L.root_sq _ ds2
  generalize gs2 : I.root (e + f * t) 2 = s2 at *
  have ds3 : I.rootDefined (g + h * t) 2 := by assumption
  have hs3 := L.root_sq _ ds3
  generalize gs3 : I.root (g + h * t) 2 = s3 at *
  have k1 : (a + b * t) * s1 * s2 * s3 ≠ 0 := by assumption
  have k2 : s1 ≠ 0 := fun h0 => k1 (by
    rw [show (a + b * t) * s1 * s2 * s3 = (s1) * (s2 * s3 * (a + b * t)) by rational, h0, zero_mul])
  have ns1 : c + d * t ≠ 0 := by rw [← hs1]; exact pow_ne_zero 2 k2
  have k3 : s2 ≠ 0 := fun h0 => k1 (by
    rw [show (a + b * t) * s1 * s2 * s3 = (s2) * (s1 * s3 * (a + b * t)) by rational, h0, zero_mul])
  have ns2 : e + f * t ≠ 0 := by rw [← hs2]; exact pow_ne_zero 2 k3
  have k4 : s3 ≠ 0 := fun h0 => k1 (by
    rw [show (a + b * t) * s1 * s2 * s3 = (s3) * (s1 * s2 * (a + b * t)) by rational, h0, zero_mul])
  have ns3 : g + h * t ≠ 0 := by rw [← hs3]; exact pow_ne_zero 2 k4
  obtain rfl : c = s1 ^ 2 - (d * t) := by rw [hs1]; rational
  obtain rfl : e = s2 ^ 2 - (f * t) := by rw [hs2]; rational
  obtain rfl : g = s3 ^ 2 - (h * t) := by rw [hs3]; rational
  have k5 : a + b * t ≠ 0 := fun h0 => k1 (by
    rw [show (a + b * t) * s1 * s2 * s3 = (a + b * t) * (s1 * s2 * s3) by rational, h0, zero_mul])
  obtain ⟨w1, hw1⟩ : ∃ w, w = a + b * t := ⟨_, rfl⟩
  have k5w : w1 ≠ 0 := hw1 ▸ k5
  have e6 : (a + b * t) * s1 * s2 * s3 = s1 * s2 * s3 * w1 := by rational [hw1]
  have e6n : (a + b * t) * s1 * s2 * s3 ≠ 0 := by
    rw [e6]; exact (mul_ne_zero (mul_ne_zero (mul_ne_zero k2 k3) k4) k5w)
  have k7 : d ≠ 0 := fun h0 => c1 (by
    rw [show d = (d) * (1) by rational [hw1], h0, zero_mul])
  have e8 : d ≠ 0 := k7
  have r9 : (d * (s2 ^ 2 - (f * t)) + -1 * (s1 ^ 2 - (d * t)) * f) * d⁻¹ + f * s1 ^ 2 * d⁻¹ = s2 ^ 2 - (f * t) + f
      * t := by
    rational [hw1]
  have r10 : (d * (s3 ^ 2 - (h * t)) + -1 * (s1 ^ 2 - (d * t)) * h) * d⁻¹ + h * s1 ^ 2 * d⁻¹ = s3 ^ 2 - (h * t) + h
      * t := by
    rational [hw1]
  have e11 : (b * (s1 ^ 2 - (d * t)) + -1 * a * d + -1 * b * s1 ^ 2) * s2 * s3 = (-1) * (d * s2 * s3 * w1) := by
    rational [hw1]
  have e11n : (b * (s1 ^ 2 - (d * t)) + -1 * a * d + -1 * b * s1 ^ 2) * s2 * s3 ≠ 0 := by
    rw [e11]; exact (mul_ne_zero (by norm_num) (mul_ne_zero (mul_ne_zero (mul_ne_zero k7 k3) k4) k5w))
  simp only [r9, gs2, r10, gs3]
  substitution_goals [e6, e11] [← hs1, ← hs2, ← hs3]
  all_goals rational [hw1]

theorem rubi01_01_01_04Version4_16Rule028OneOverProductOfLinearAndThreeSqrtsOfLinearSubstitution_holds_real : rubi01_01_01_04Version4_16Rule028OneOverProductOfLinearAndThreeSqrtsOfLinearSubstitution.HoldsForAllExponents .real := rubi01_01_01_04Version4_16Rule028OneOverProductOfLinearAndThreeSqrtsOfLinearSubstitution_holds_of_laws InterpretationLaws.real

theorem rubi01_01_01_04Version4_16Rule028OneOverProductOfLinearAndThreeSqrtsOfLinearSubstitution_holds_complex : rubi01_01_01_04Version4_16Rule028OneOverProductOfLinearAndThreeSqrtsOfLinearSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_01_04Version4_16Rule028OneOverProductOfLinearAndThreeSqrtsOfLinearSubstitution_holds_of_laws InterpretationLaws.complex

end OSR.Rubi
