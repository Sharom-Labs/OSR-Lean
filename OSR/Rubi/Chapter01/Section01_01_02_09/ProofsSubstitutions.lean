module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_09.StatedRules001To027WithPowersOfLinearAndQuadraticBinomial
public import OSR.Rubi.Chapter01.Section01_01_02_09.StatedRules066To090WithPowersOfLinearAndQuadraticBinomial
public import OSR.Rubi.Chapter01.Section01_01_02_09.StatedRules091To116WithPowersOfLinear
public import OSR.Toolkit.LinearCombinationNear
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.DerivedSubstitution
import OSR.Toolkit.SubstitutionDomain

/-! # Section 1.1.2.9: substitutions with square roots -/

@[expose] public section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_02_09Rule016LinearOverProductOfSqrtLinearAndQuadraticBinomialSubstitution_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_01_02_09Rule016LinearOverProductOfSqrtLinearAndQuadraticBinomialSubstitution.conditions rubi01_01_02_09Rule016LinearOverProductOfSqrtLinearAndQuadraticBinomialSubstitution.body rubi01_01_02_09Rule016LinearOverProductOfSqrtLinearAndQuadraticBinomialSubstitution.result rubi01_01_02_09Rule016LinearOverProductOfSqrtLinearAndQuadraticBinomialSubstitution.integrals
      rubi01_01_02_09Rule016LinearOverProductOfSqrtLinearAndQuadraticBinomialSubstitution.substs := by
  refine L.substitution_holds_of_symbolic_derivative (derivative% (ruleForSubstitutionVariable rubi01_01_02_09Rule016LinearOverProductOfSqrtLinearAndQuadraticBinomialSubstitution)) (derivative% (ruleForSubstitutedIntegrand rubi01_01_02_09Rule016LinearOverProductOfSqrtLinearAndQuadraticBinomialSubstitution)) rfl rfl
    (by decide) fun env hc t hF hN => ?_
  simp only [rubi01_01_02_09Rule016LinearOverProductOfSqrtLinearAndQuadraticBinomialSubstitution] at hc hF ⊢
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

theorem rubi01_01_02_09Rule016LinearOverProductOfSqrtLinearAndQuadraticBinomialSubstitution_holds_real : rubi01_01_02_09Rule016LinearOverProductOfSqrtLinearAndQuadraticBinomialSubstitution.HoldsForAllExponents .real := rubi01_01_02_09Rule016LinearOverProductOfSqrtLinearAndQuadraticBinomialSubstitution_holds_of_laws InterpretationLaws.real

theorem rubi01_01_02_09Rule016LinearOverProductOfSqrtLinearAndQuadraticBinomialSubstitution_holds_complex : rubi01_01_02_09Rule016LinearOverProductOfSqrtLinearAndQuadraticBinomialSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_02_09Rule016LinearOverProductOfSqrtLinearAndQuadraticBinomialSubstitution_holds_of_laws InterpretationLaws.complex

theorem rubi01_01_02_09Rule099OneOverProductOfSqrtLinearAndLinearAndSqrtQuadraticBinomialSubstitution_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_01_02_09Rule099OneOverProductOfSqrtLinearAndLinearAndSqrtQuadraticBinomialSubstitution.conditions rubi01_01_02_09Rule099OneOverProductOfSqrtLinearAndLinearAndSqrtQuadraticBinomialSubstitution.body rubi01_01_02_09Rule099OneOverProductOfSqrtLinearAndLinearAndSqrtQuadraticBinomialSubstitution.result rubi01_01_02_09Rule099OneOverProductOfSqrtLinearAndLinearAndSqrtQuadraticBinomialSubstitution.integrals
      rubi01_01_02_09Rule099OneOverProductOfSqrtLinearAndLinearAndSqrtQuadraticBinomialSubstitution.substs := by
  refine L.substitution_holds_of_symbolic_derivative (derivative% (ruleForSubstitutionVariable rubi01_01_02_09Rule099OneOverProductOfSqrtLinearAndLinearAndSqrtQuadraticBinomialSubstitution)) (derivative% (ruleForSubstitutedIntegrand rubi01_01_02_09Rule099OneOverProductOfSqrtLinearAndLinearAndSqrtQuadraticBinomialSubstitution)) rfl rfl
    (by decide) fun env hc t hF hN => ?_
  simp only [rubi01_01_02_09Rule099OneOverProductOfSqrtLinearAndLinearAndSqrtQuadraticBinomialSubstitution] at hc hF ⊢
  read_derived at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "a" = a, env "b" = b at hc hF ⊢
  have c1 := hc
  split_hypotheses
  have ds1 : I.rootDefined (c + d * t) 2 := by assumption
  have hs1 := L.root_sq _ ds1
  generalize gs1 : I.root (c + d * t) 2 = s1 at *
  have ds2 : I.rootDefined (a + b * t ^ 2) 2 := by assumption
  have hs2 := L.root_sq _ ds2
  generalize gs2 : I.root (a + b * t ^ 2) 2 = s2 at *
  have k1 : s1 * (e + f * t) * s2 ≠ 0 := by assumption
  have k2 : s1 ≠ 0 := fun h0 => k1 (by
    rw [show s1 * (e + f * t) * s2 = (s1) * (s2 * (e + f * t)) by rational, h0, zero_mul])
  have ns1 : c + d * t ≠ 0 := by rw [← hs1]; exact pow_ne_zero 2 k2
  have k3 : s2 ≠ 0 := fun h0 => k1 (by
    rw [show s1 * (e + f * t) * s2 = (s2) * (s1 * (e + f * t)) by rational, h0, zero_mul])
  have ns2 : a + b * t ^ 2 ≠ 0 := by rw [← hs2]; exact pow_ne_zero 2 k3
  obtain rfl : c = s1 ^ 2 - (d * t) := by rw [hs1]; rational
  obtain rfl : a = s2 ^ 2 - (b * t ^ 2) := by rw [hs2]; rational
  have k4 : e + f * t ≠ 0 := fun h0 => k1 (by
    rw [show s1 * (e + f * t) * s2 = (e + f * t) * (s1 * s2) by rational, h0, zero_mul])
  obtain ⟨w1, hw1⟩ : ∃ w, w = e + f * t := ⟨_, rfl⟩
  have k4w : w1 ≠ 0 := hw1 ▸ k4
  have e5 : s1 * (e + f * t) * s2 = s1 * s2 * w1 := by rational [hw1]
  have e5n : s1 * (e + f * t) * s2 ≠ 0 := by rw [e5]; exact (mul_ne_zero (mul_ne_zero k2 k3) k4w)
  have k6 : d ≠ 0 := fun h0 => c1 (by
    rw [show d = (d) * (1) by rational [hw1], h0, zero_mul])
  have e7 : d ^ 2 ≠ 0 := (pow_ne_zero 2 k6)
  have r8 : (b * (s1 ^ 2 - (d * t)) ^ 2 + (s2 ^ 2 - (b * t ^ 2)) * d ^ 2) * (d ^ 2)⁻¹ + -1 * 2 * b * (s1 ^ 2 - (d *
      t)) * s1 ^ 2 * (d ^ 2)⁻¹ + b * s1 ^ 4 * (d ^ 2)⁻¹ = s2 ^ 2 - (b * t ^ 2) + b * t ^ 2 := by
    rational [hw1]
  have e9 : (d * e + -1 * (s1 ^ 2 - (d * t)) * f + f * s1 ^ 2) * s2 = d * s2 * w1 := by rational [hw1]
  have e9n : (d * e + -1 * (s1 ^ 2 - (d * t)) * f + f * s1 ^ 2) * s2 ≠ 0 := by
    rw [e9]; exact (mul_ne_zero (mul_ne_zero k6 k3) k4w)
  simp only [r8, gs2]
  substitution_goals [e5, e9] [← hs1, ← hs2]
  all_goals rational [hw1]

theorem rubi01_01_02_09Rule099OneOverProductOfSqrtLinearAndLinearAndSqrtQuadraticBinomialSubstitution_holds_real : rubi01_01_02_09Rule099OneOverProductOfSqrtLinearAndLinearAndSqrtQuadraticBinomialSubstitution.HoldsForAllExponents .real := rubi01_01_02_09Rule099OneOverProductOfSqrtLinearAndLinearAndSqrtQuadraticBinomialSubstitution_holds_of_laws InterpretationLaws.real

theorem rubi01_01_02_09Rule099OneOverProductOfSqrtLinearAndLinearAndSqrtQuadraticBinomialSubstitution_holds_complex : rubi01_01_02_09Rule099OneOverProductOfSqrtLinearAndLinearAndSqrtQuadraticBinomialSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_02_09Rule099OneOverProductOfSqrtLinearAndLinearAndSqrtQuadraticBinomialSubstitution_holds_of_laws InterpretationLaws.complex

theorem rubi01_01_02_09Rule071SqrtLinearOverProductOfLinearAndSqrtQuadraticBinomialSubstitution_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : InterpretationLawsNearPoint I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_01_02_09Rule071SqrtLinearOverProductOfLinearAndSqrtQuadraticBinomialSubstitution.conditions rubi01_01_02_09Rule071SqrtLinearOverProductOfLinearAndSqrtQuadraticBinomialSubstitution.body rubi01_01_02_09Rule071SqrtLinearOverProductOfLinearAndSqrtQuadraticBinomialSubstitution.result rubi01_01_02_09Rule071SqrtLinearOverProductOfLinearAndSqrtQuadraticBinomialSubstitution.integrals
      rubi01_01_02_09Rule071SqrtLinearOverProductOfLinearAndSqrtQuadraticBinomialSubstitution.substs := by
  refine L.substitution_holds_of_symbolic_derivative (derivative% (ruleForSubstitutionVariable rubi01_01_02_09Rule071SqrtLinearOverProductOfLinearAndSqrtQuadraticBinomialSubstitution)) (derivative% (ruleForSubstitutedIntegrand rubi01_01_02_09Rule071SqrtLinearOverProductOfLinearAndSqrtQuadraticBinomialSubstitution)) rfl rfl
    (by decide) fun env hc t hF hN => ?_
  simp only [rubi01_01_02_09Rule071SqrtLinearOverProductOfLinearAndSqrtQuadraticBinomialSubstitution] at hc hF ⊢
  read_derived at hc hF ⊢
  have ns1 : env "d" + env "e" * t ≠ 0 := O.linear_base_ne_zero_of_eventually_defined (f := fun v => env "d" + env "e" * v)
    (a := env "d") (b := env "e") (hN.mono fun v hv => by
      simp only [rubi01_01_02_09Rule071SqrtLinearOverProductOfLinearAndSqrtQuadraticBinomialSubstitution] at hv
      read_derived at hv
      tauto) (fun v => by ring) (by tauto)
  generalize env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "a" = a, env "c" = c at hc hF ns1 ⊢
  obtain ⟨c1, c2⟩ := hc
  split_hypotheses
  have ds1 : I.rootDefined (d + e * t) 2 := by assumption
  have hs1 := L.root_sq _ ds1
  generalize gs1 : I.root (d + e * t) 2 = s1 at *
  have ds2 : I.rootDefined (a + c * t ^ 2) 2 := by assumption
  have hs2 := L.root_sq _ ds2
  generalize gs2 : I.root (a + c * t ^ 2) 2 = s2 at *
  have k1 : (f + g * t) * s2 ≠ 0 := by assumption
  have k2 : s1 ≠ 0 := fun h0 => ns1 (by rw [← hs1, h0]; ring)
  have k3 : s2 ≠ 0 := fun h0 => k1 (by
    rw [show (f + g * t) * s2 = (s2) * (f + g * t) by rational, h0, zero_mul])
  have ns2 : a + c * t ^ 2 ≠ 0 := by rw [← hs2]; exact pow_ne_zero 2 k3
  have k4 : e ≠ 0 := fun h0 => c2 (by
    rw [show e = (e) * (1) by rational, h0, zero_mul])
  obtain rfl : a = (-c * d ^ 2) / (e ^ 2) := (eq_div_iff (pow_ne_zero 2 k4)).2 (by linear_combination c1)
  obtain rfl : d = s1 ^ 2 - (e * t) := by rw [hs1]; rational
  have k5 : -2 * e * t + s1 ^ 2 ≠ 0 := fun h0 => ns2 (by
    rw [show (-c * (s1 ^ 2 - (e * t)) ^ 2) / (e ^ 2) + c * t ^ 2 = (-2 * e * t + s1 ^ 2) * ((-c * s1 ^ 2) / (e ^
        2)) by rational, h0, zero_mul])
  obtain ⟨w1, hw1⟩ : ∃ w, w = -2 * e * t + s1 ^ 2 := ⟨_, rfl⟩
  have k5w : w1 ≠ 0 := hw1 ▸ k5
  obtain rfl : c = (s2 ^ 2 * (e ^ 2)) / ((-1) * (s1 ^ 2 * w1)) := by
    rw [eq_div_iff (mul_ne_zero (by norm_num) (mul_ne_zero (pow_ne_zero 2 k2) k5w)), hs2]; rational [hw1]
  have k6 : f + g * t ≠ 0 := fun h0 => k1 (by
    rw [show (f + g * t) * s2 = (f + g * t) * (s2) by rational [hw1], h0, zero_mul])
  obtain ⟨w2, hw2⟩ : ∃ w, w = f + g * t := ⟨_, rfl⟩
  have k6w : w2 ≠ 0 := hw2 ▸ k6
  have e7 : (f + g * t) * s2 = s2 * w2 := by rational [hw1, hw2]
  have e7n : (f + g * t) * s2 ≠ 0 := by rw [e7]; exact (mul_ne_zero k3 k6w)
  have e8 : s1 ≠ 0 := k2
  have e9 : ((s2 ^ 2 * (e ^ 2)) / ((-1) * (s1 ^ 2 * w1))) * (e * f + (s1 ^ 2 - (e * t)) * g) + e ^ 2 * g * (s2 *
      s1⁻¹) ^ 2 = ((-1) * (s2 ^ 2 * e ^ 3 * w2)) / (s1 ^ 2 * w1) := by
    rational [hw1, hw2]
  have e9n : ((s2 ^ 2 * (e ^ 2)) / ((-1) * (s1 ^ 2 * w1))) * (e * f + (s1 ^ 2 - (e * t)) * g) + e ^ 2 * g * (s2 *
      s1⁻¹) ^ 2 ≠ 0 := by
    rw [e9]; exact (div_ne_zero (mul_ne_zero (by norm_num) (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 k3)
        (pow_ne_zero 3 k4)) k6w)) (mul_ne_zero (pow_ne_zero 2 k2) k5w))
  substitution_goals [e7, e9] [← hs1, ← hs2]
  all_goals rational [hw1, hw2]

theorem rubi01_01_02_09Rule071SqrtLinearOverProductOfLinearAndSqrtQuadraticBinomialSubstitution_holds_real : rubi01_01_02_09Rule071SqrtLinearOverProductOfLinearAndSqrtQuadraticBinomialSubstitution.HoldsForAllExponents .real := rubi01_01_02_09Rule071SqrtLinearOverProductOfLinearAndSqrtQuadraticBinomialSubstitution_holds_of_laws InterpretationLaws.real .real

theorem rubi01_01_02_09Rule071SqrtLinearOverProductOfLinearAndSqrtQuadraticBinomialSubstitution_holds_complex : rubi01_01_02_09Rule071SqrtLinearOverProductOfLinearAndSqrtQuadraticBinomialSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_02_09Rule071SqrtLinearOverProductOfLinearAndSqrtQuadraticBinomialSubstitution_holds_of_laws InterpretationLaws.complex .complex

end OSR.Rubi
