module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_05.StatedRules028To041WithPowersOfQuadratic
public import OSR.Rubi.Chapter01.Section01_02_01_05.StatedRules042To058WithPowersOfLinear
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.DerivedSubstitution
import OSR.Toolkit.SubstitutionDomain

/-! # Section 1.2.1.5: substitutions with square roots -/

@[expose] public section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_01_05Rule037LinearOverProductOfQuadraticAndSqrtQuadraticSubstitution_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_02_01_05Rule037LinearOverProductOfQuadraticAndSqrtQuadraticSubstitution.conditions rubi01_02_01_05Rule037LinearOverProductOfQuadraticAndSqrtQuadraticSubstitution.body rubi01_02_01_05Rule037LinearOverProductOfQuadraticAndSqrtQuadraticSubstitution.result rubi01_02_01_05Rule037LinearOverProductOfQuadraticAndSqrtQuadraticSubstitution.integrals
      rubi01_02_01_05Rule037LinearOverProductOfQuadraticAndSqrtQuadraticSubstitution.substs := by
  refine L.substitution_holds_of_symbolic_derivative (derivative% (ruleForSubstitutionVariable rubi01_02_01_05Rule037LinearOverProductOfQuadraticAndSqrtQuadraticSubstitution)) (derivative% (ruleForSubstitutedIntegrand rubi01_02_01_05Rule037LinearOverProductOfQuadraticAndSqrtQuadraticSubstitution)) rfl rfl
    (by decide) fun env hc t hF hN => ?_
  simp only [rubi01_02_01_05Rule037LinearOverProductOfQuadraticAndSqrtQuadraticSubstitution] at hc hF ⊢
  read_derived at hc hF ⊢
  generalize env "g" = g, env "h" = h, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
      env "f" = f at hc hF ⊢
  obtain ⟨c1, c2, c3⟩ := hc
  split_hypotheses
  have ds1 : I.rootDefined (d + e * t + f * t ^ 2) 2 := by assumption
  have hs1 := L.root_sq _ ds1
  generalize gs1 : I.root (d + e * t + f * t ^ 2) 2 = s1 at *
  have k1 : (a + b * t + c * t ^ 2) * s1 ≠ 0 := by assumption
  have k2 : s1 ≠ 0 := fun h0 => k1 (by
    rw [show (a + b * t + c * t ^ 2) * s1 = (s1) * (a + b * t + c * t ^ 2) by rational, h0, zero_mul])
  have ns1 : d + e * t + f * t ^ 2 ≠ 0 := by rw [← hs1]; exact pow_ne_zero 2 k2
  have k3 : e ≠ 0 := fun h0 => c3 (by
    rw [show e = (e) * (1) by rational, h0, zero_mul])
  obtain rfl : c = (b * f) / (e) := (eq_div_iff k3).2 (by linear_combination c1)
  obtain rfl : h = (2 * f * g) / (e) := (eq_div_iff k3).2 (by linear_combination c2)
  obtain rfl : d = s1 ^ 2 - (e * t + f * t ^ 2) := by rw [hs1]; rational
  have k4 : a * e + b * e * t + b * f * t ^ 2 ≠ 0 := fun h0 => k1 (by
    rw [show (a + b * t + (b * f) / (e) * t ^ 2) * s1 = (a * e + b * e * t + b * f * t ^ 2) * ((s1) / (e)) by
        rational, h0, zero_mul])
  obtain ⟨w1, hw1⟩ : ∃ w, w = a * e + b * e * t + b * f * t ^ 2 := ⟨_, rfl⟩
  have k4w : w1 ≠ 0 := hw1 ▸ k4
  have e5 : (a + b * t + (b * f) / (e) * t ^ 2) * s1 = (s1 * w1) / (e) := by rational [hw1]
  have e5n : (a + b * t + (b * f) / (e) * t ^ 2) * s1 ≠ 0 := by rw [e5]; exact (div_ne_zero (mul_ne_zero k2 k4w) k3)
  have e6 : b * (s1 ^ 2 - (e * t + f * t ^ 2)) + -1 * a * e + -1 * b * s1 ^ 2 = (-1) * w1 := by rational [hw1]
  have e6n : b * (s1 ^ 2 - (e * t + f * t ^ 2)) + -1 * a * e + -1 * b * s1 ^ 2 ≠ 0 := by
    rw [e6]; exact (mul_ne_zero (by norm_num) k4w)
  substitution_goals [e5, e6] [← hs1]
  all_goals rational [hw1]

theorem rubi01_02_01_05Rule037LinearOverProductOfQuadraticAndSqrtQuadraticSubstitution_holds_real : rubi01_02_01_05Rule037LinearOverProductOfQuadraticAndSqrtQuadraticSubstitution.HoldsForAllExponents .real := rubi01_02_01_05Rule037LinearOverProductOfQuadraticAndSqrtQuadraticSubstitution_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_05Rule037LinearOverProductOfQuadraticAndSqrtQuadraticSubstitution_holds_complex : rubi01_02_01_05Rule037LinearOverProductOfQuadraticAndSqrtQuadraticSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_01_05Rule037LinearOverProductOfQuadraticAndSqrtQuadraticSubstitution_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_01_05Rule040LinearOverProductOfQuadraticAndSqrtQuadraticSubstitution_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_02_01_05Rule040LinearOverProductOfQuadraticAndSqrtQuadraticSubstitution.conditions rubi01_02_01_05Rule040LinearOverProductOfQuadraticAndSqrtQuadraticSubstitution.body rubi01_02_01_05Rule040LinearOverProductOfQuadraticAndSqrtQuadraticSubstitution.result rubi01_02_01_05Rule040LinearOverProductOfQuadraticAndSqrtQuadraticSubstitution.integrals
      rubi01_02_01_05Rule040LinearOverProductOfQuadraticAndSqrtQuadraticSubstitution.substs := by
  refine L.substitution_holds_of_symbolic_derivative (derivative% (ruleForSubstitutionVariable rubi01_02_01_05Rule040LinearOverProductOfQuadraticAndSqrtQuadraticSubstitution)) (derivative% (ruleForSubstitutedIntegrand rubi01_02_01_05Rule040LinearOverProductOfQuadraticAndSqrtQuadraticSubstitution)) rfl rfl
    (by decide) fun env hc t hF hN => ?_
  simp only [rubi01_02_01_05Rule040LinearOverProductOfQuadraticAndSqrtQuadraticSubstitution] at hc hF ⊢
  read_derived at hc hF ⊢
  generalize env "g" = g, env "h" = h, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
      env "f" = f at hc hF ⊢
  obtain ⟨c1, c2, c3⟩ := hc
  split_hypotheses
  have ds1 : I.rootDefined (d + e * t + f * t ^ 2) 2 := by assumption
  have hs1 := L.root_sq _ ds1
  generalize gs1 : I.root (d + e * t + f * t ^ 2) 2 = s1 at *
  have k1 : (a + b * t + c * t ^ 2) * s1 ≠ 0 := by assumption
  have k2 : s1 ≠ 0 := fun h0 => k1 (by
    rw [show (a + b * t + c * t ^ 2) * s1 = (s1) * (a + b * t + c * t ^ 2) by rational, h0, zero_mul])
  have ns1 : d + e * t + f * t ^ 2 ≠ 0 := by rw [← hs1]; exact pow_ne_zero 2 k2
  have k3 : d ≠ 0 := fun h0 => c3 (by
    rw [show d = (d) * (1) by rational, h0, zero_mul])
  obtain rfl : b = (a * e) / (d) := (eq_div_iff k3).2 (by linear_combination c1)
  obtain rfl : h = (e * g) / (2 * d) := (eq_div_iff (mul_ne_zero (by norm_num) k3)).2 (by linear_combination c2)
  have k4 : a * d + a * e * t + c * d * t ^ 2 ≠ 0 := fun h0 => k1 (by
    rw [show (a + (a * e) / (d) * t + c * t ^ 2) * s1 = (a * d + a * e * t + c * d * t ^ 2) * ((s1) / (d)) by
        rational, h0, zero_mul])
  obtain ⟨w1, hw1⟩ : ∃ w, w = a * d + a * e * t + c * d * t ^ 2 := ⟨_, rfl⟩
  have k4w : w1 ≠ 0 := hw1 ▸ k4
  have e5 : (a + (a * e) / (d) * t + c * t ^ 2) * s1 = (s1 * w1) / (d) := by rational [hw1]
  have e5n : (a + (a * e) / (d) * t + c * t ^ 2) * s1 ≠ 0 := by rw [e5]; exact (div_ne_zero (mul_ne_zero k2 k4w) k3)
  have e6 : s1 ≠ 0 := k2
  have e7 : a + (c * d + -1 * a * f) * (t * s1⁻¹) ^ 2 = (w1) / (s1 ^ 2) := sub_eq_zero.1 (Eq.trans
    (show a + (c * d + -1 * a * f) * (t * s1⁻¹) ^ 2 - ((w1) / (s1 ^ 2)) = ((a) / (s1 ^ 2)) * (s1 ^ 2 - (d + e * t +
        f * t ^ 2)) by rational [hw1]) (by rw [hs1, sub_self, mul_zero]))
  have e7n : a + (c * d + -1 * a * f) * (t * s1⁻¹) ^ 2 ≠ 0 := by rw [e7]; exact (div_ne_zero k4w (pow_ne_zero 2 k2))
  substitution_goals [e5, e7] [← hs1]
  all_goals refine sub_eq_zero.1 (Eq.trans (b := ((-g) / (s1 * w1)) * (s1 ^ 2 - (d + e * t + f * t ^ 2))) ?_
    (by rw [hs1, sub_self, mul_zero]))
  all_goals rational [hw1]

theorem rubi01_02_01_05Rule040LinearOverProductOfQuadraticAndSqrtQuadraticSubstitution_holds_real : rubi01_02_01_05Rule040LinearOverProductOfQuadraticAndSqrtQuadraticSubstitution.HoldsForAllExponents .real := rubi01_02_01_05Rule040LinearOverProductOfQuadraticAndSqrtQuadraticSubstitution_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_05Rule040LinearOverProductOfQuadraticAndSqrtQuadraticSubstitution_holds_complex : rubi01_02_01_05Rule040LinearOverProductOfQuadraticAndSqrtQuadraticSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_01_05Rule040LinearOverProductOfQuadraticAndSqrtQuadraticSubstitution_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_01_05Rule043LinearOverProductOfQuadraticBinomialAndSqrtQuadraticSubstitution_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_02_01_05Rule043LinearOverProductOfQuadraticBinomialAndSqrtQuadraticSubstitution.conditions rubi01_02_01_05Rule043LinearOverProductOfQuadraticBinomialAndSqrtQuadraticSubstitution.body rubi01_02_01_05Rule043LinearOverProductOfQuadraticBinomialAndSqrtQuadraticSubstitution.result rubi01_02_01_05Rule043LinearOverProductOfQuadraticBinomialAndSqrtQuadraticSubstitution.integrals
      rubi01_02_01_05Rule043LinearOverProductOfQuadraticBinomialAndSqrtQuadraticSubstitution.substs := by
  refine L.substitution_holds_of_symbolic_derivative (derivative% (ruleForSubstitutionVariable rubi01_02_01_05Rule043LinearOverProductOfQuadraticBinomialAndSqrtQuadraticSubstitution)) (derivative% (ruleForSubstitutedIntegrand rubi01_02_01_05Rule043LinearOverProductOfQuadraticBinomialAndSqrtQuadraticSubstitution)) rfl rfl
    (by decide) fun env hc t hF hN => ?_
  simp only [rubi01_02_01_05Rule043LinearOverProductOfQuadraticBinomialAndSqrtQuadraticSubstitution] at hc hF ⊢
  read_derived at hc hF ⊢
  generalize env "g" = g, env "h" = h, env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f at hc hF ⊢
  obtain ⟨c1, c2, c3, c4, c5⟩ := hc
  split_hypotheses
  have ds1 : I.rootDefined (d + e * t + f * t ^ 2) 2 := by assumption
  have hs1 := L.root_sq _ ds1
  generalize gs1 : I.root (d + e * t + f * t ^ 2) 2 = s1 at *
  have k1 : (a + c * t ^ 2) * s1 ≠ 0 := by assumption
  have k2 : s1 ≠ 0 := fun h0 => k1 (by
    rw [show (a + c * t ^ 2) * s1 = (s1) * (a + c * t ^ 2) by rational, h0, zero_mul])
  have ns1 : d + e * t + f * t ^ 2 ≠ 0 := by rw [← hs1]; exact pow_ne_zero 2 k2
  have k3 : a ≠ 0 := fun h0 => c2 (by
    rw [show a = (a) * (1) by rational, h0, zero_mul])
  have k4 : g ≠ 0 := fun h0 => c3 (by
    rw [show g = (g) * (1) by rational, h0, zero_mul])
  have k5 : h ≠ 0 := fun h0 => c4 (by
    rw [show h = (h) * (1) by rational, h0, zero_mul])
  obtain rfl : f = (-a * e * h ^ 2 - 2 * c * d * g * h + c * e * g ^ 2) / ((-2) * (a * g * h)) := (eq_div_iff
      (mul_ne_zero (by norm_num) (mul_ne_zero (mul_ne_zero k3 k4) k5))).2 (by linear_combination c1)
  have k6 : a + c * t ^ 2 ≠ 0 := fun h0 => k1 (by
    rw [show (a + c * t ^ 2) * s1 = (a + c * t ^ 2) * (s1) by rational, h0, zero_mul])
  obtain ⟨w1, hw1⟩ : ∃ w, w = a + c * t ^ 2 := ⟨_, rfl⟩
  have k6w : w1 ≠ 0 := hw1 ▸ k6
  have e7 : (a + c * t ^ 2) * s1 = s1 * w1 := by rational [hw1]
  have e7n : (a + c * t ^ 2) * s1 ≠ 0 := by rw [e7]; exact (mul_ne_zero k2 k6w)
  have e8 : s1 ≠ 0 := k2
  have k9 : a * e * h + 2 * c * d * g ≠ 0 := fun h0 => c5 (by
    rw [show a * e * h + 2 * c * d * g = (a * e * h + 2 * c * d * g) * (1) by rational [hw1], h0, zero_mul])
  obtain ⟨w2, hw2⟩ : ∃ w, w = a * e * h + 2 * c * d * g := ⟨_, rfl⟩
  have k9w : w2 ≠ 0 := hw2 ▸ k9
  have e10 : 2 * a ^ 2 * g * h * c + a * e * ((a * h + -1 * g * c * t) * s1⁻¹) ^ 2 = (w2 * a * h * w1) / (s1 ^ 2)
      := sub_eq_zero.1 (Eq.trans
    (show 2 * a ^ 2 * g * h * c + a * e * ((a * h + -1 * g * c * t) * s1⁻¹) ^ 2 - ((w2 * a * h * w1) / (s1 ^ 2)) =
        ((2 * a ^ 2 * c * g * h) / (s1 ^ 2)) * (s1 ^ 2 - (d + e * t + ((-a * e * h ^ 2 - 2 * c * d * g * h + c * e
        * g ^ 2) / ((-2) * (a * g * h))) * t ^ 2)) by rational [hw1, hw2]) (by rw [hs1, sub_self, mul_zero]))
  have e10n : 2 * a ^ 2 * g * h * c + a * e * ((a * h + -1 * g * c * t) * s1⁻¹) ^ 2 ≠ 0 := by
    rw [e10]; exact (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero k9w k3) k5) k6w) (pow_ne_zero 2 k2))
  substitution_goals [e7, e10] [← hs1]
  all_goals refine sub_eq_zero.1 (Eq.trans (b := ((-2 * c * g ^ 2) / (w2 * s1 * w1)) * (s1 ^ 2 - (d + e * t + ((-a
      * e * h ^ 2 - 2 * c * d * g * h + c * e * g ^ 2) / ((-2) * (a * g * h))) * t ^ 2))) ?_
    (by rw [hs1, sub_self, mul_zero]))
  all_goals rational [hw1, hw2]

theorem rubi01_02_01_05Rule043LinearOverProductOfQuadraticBinomialAndSqrtQuadraticSubstitution_holds_real : rubi01_02_01_05Rule043LinearOverProductOfQuadraticBinomialAndSqrtQuadraticSubstitution.HoldsForAllExponents .real := rubi01_02_01_05Rule043LinearOverProductOfQuadraticBinomialAndSqrtQuadraticSubstitution_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_05Rule043LinearOverProductOfQuadraticBinomialAndSqrtQuadraticSubstitution_holds_complex : rubi01_02_01_05Rule043LinearOverProductOfQuadraticBinomialAndSqrtQuadraticSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_01_05Rule043LinearOverProductOfQuadraticBinomialAndSqrtQuadraticSubstitution_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_01_05Rule042LinearOverProductOfQuadraticAndSqrtQuadraticSubstitution_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_02_01_05Rule042LinearOverProductOfQuadraticAndSqrtQuadraticSubstitution.conditions rubi01_02_01_05Rule042LinearOverProductOfQuadraticAndSqrtQuadraticSubstitution.body rubi01_02_01_05Rule042LinearOverProductOfQuadraticAndSqrtQuadraticSubstitution.result rubi01_02_01_05Rule042LinearOverProductOfQuadraticAndSqrtQuadraticSubstitution.integrals
      rubi01_02_01_05Rule042LinearOverProductOfQuadraticAndSqrtQuadraticSubstitution.substs := by
  refine L.substitution_holds_of_symbolic_derivative (derivative% (ruleForSubstitutionVariable rubi01_02_01_05Rule042LinearOverProductOfQuadraticAndSqrtQuadraticSubstitution)) (derivative% (ruleForSubstitutedIntegrand rubi01_02_01_05Rule042LinearOverProductOfQuadraticAndSqrtQuadraticSubstitution)) rfl rfl
    (by decide) fun env hc t hF hN => ?_
  simp only [rubi01_02_01_05Rule042LinearOverProductOfQuadraticAndSqrtQuadraticSubstitution] at hc hF ⊢
  read_derived at hc hF ⊢
  generalize env "g" = g, env "h" = h, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
      env "f" = f at hc hF ⊢
  obtain ⟨c1, c2, c3, c4⟩ := hc
  split_hypotheses
  have ds1 : I.rootDefined (d + e * t + f * t ^ 2) 2 := by assumption
  have hs1 := L.root_sq _ ds1
  generalize gs1 : I.root (d + e * t + f * t ^ 2) 2 = s1 at *
  have k1 : (a + b * t + c * t ^ 2) * s1 ≠ 0 := by assumption
  have k2 : s1 ≠ 0 := fun h0 => k1 (by
    rw [show (a + b * t + c * t ^ 2) * s1 = (s1) * (a + b * t + c * t ^ 2) by rational, h0, zero_mul])
  have ns1 : d + e * t + f * t ^ 2 ≠ 0 := by rw [← hs1]; exact pow_ne_zero 2 k2
  have k3 : g ≠ 0 := fun h0 => c2 (by
    rw [show g = (g) * (1) by rational, h0, zero_mul])
  have k4 : 2 * a * h - b * g ≠ 0 := fun h0 => c3 (by
    rw [show b * g + -1 * 2 * a * h = (2 * a * h - b * g) * (-1) by rational, h0, zero_mul])
  obtain ⟨w1, hw1⟩ : ∃ w, w = 2 * a * h - b * g := ⟨_, rfl⟩
  have k4w : w1 ≠ 0 := hw1 ▸ k4
  obtain rfl : f = (a * e * h ^ 2 - b * d * h ^ 2 + 2 * c * d * g * h - c * e * g ^ 2) / (g * w1) := (eq_div_iff
      (mul_ne_zero k3 k4w)).2 (by first | linear_combination c1 | (simp only [hw1]; linear_combination c1))
  have k5 : a + b * t + c * t ^ 2 ≠ 0 := fun h0 => k1 (by
    rw [show (a + b * t + c * t ^ 2) * s1 = (a + b * t + c * t ^ 2) * (s1) by rational [hw1], h0, zero_mul])
  obtain ⟨w2, hw2⟩ : ∃ w, w = a + b * t + c * t ^ 2 := ⟨_, rfl⟩
  have k5w : w2 ≠ 0 := hw2 ▸ k5
  have e6 : (a + b * t + c * t ^ 2) * s1 = s1 * w2 := by rational [hw1, hw2]
  have e6n : (a + b * t + c * t ^ 2) * s1 ≠ 0 := by rw [e6]; exact (mul_ne_zero k2 k5w)
  have e7 : s1 ≠ 0 := k2
  have k8 : 2 * a * e * h - 2 * b * d * h - b * e * g + 4 * c * d * g ≠ 0 := fun h0 => c4 (by
    rw [show 2 * a * e * h + -1 * 2 * b * d * h + -1 * b * e * g + 4 * c * d * g = (2 * a * e * h - 2 * b * d * h -
        b * e * g + 4 * c * d * g) * (1) by rational [hw1, hw2], h0, zero_mul])
  obtain ⟨w3, hw3⟩ : ∃ w, w = 2 * a * e * h - 2 * b * d * h - b * e * g + 4 * c * d * g := ⟨_, rfl⟩
  have k8w : w3 ≠ 0 := hw3 ▸ k8
  have e9 : g * (g * b + -1 * 2 * a * h) * (b ^ 2 + -1 * 4 * a * c) + -1 * (b * d + -1 * a * e) * ((g * b + -1 * 2
      * a * h + -1 * (b * h + -1 * 2 * g * c) * t) * s1⁻¹) ^ 2 = (w1 * w3 * w2) / (s1 ^ 2) := sub_eq_zero.1
      (Eq.trans
    (show g * (g * b + -1 * 2 * a * h) * (b ^ 2 + -1 * 4 * a * c) + -1 * (b * d + -1 * a * e) * ((g * b + -1 * 2 *
        a * h + -1 * (b * h + -1 * 2 * g * c) * t) * s1⁻¹) ^ 2 - ((w1 * w3 * w2) / (s1 ^ 2)) = ((g * (4 * a * c - b
        ^ 2) * (2 * a * h - b * g)) / (s1 ^ 2)) * (s1 ^ 2 - (d + e * t + ((a * e * h ^ 2 - b * d * h ^ 2 + 2 * c *
        d * g * h - c * e * g ^ 2) / (g * w1)) * t ^ 2)) by rational [hw1, hw2, hw3]) (by rw [hs1, sub_self,
        mul_zero]))
  have e9n : g * (g * b + -1 * 2 * a * h) * (b ^ 2 + -1 * 4 * a * c) + -1 * (b * d + -1 * a * e) * ((g * b + -1 * 2
      * a * h + -1 * (b * h + -1 * 2 * g * c) * t) * s1⁻¹) ^ 2 ≠ 0 := by
    rw [e9]; exact (div_ne_zero (mul_ne_zero (mul_ne_zero k4w k8w) k5w) (pow_ne_zero 2 k2))
  substitution_goals [e6, e9] [← hs1]
  all_goals refine sub_eq_zero.1 (Eq.trans (b := ((2 * g * (b * h - 2 * c * g)) / (w3 * s1 * w2)) * (s1 ^ 2 - (d +
      e * t + ((a * e * h ^ 2 - b * d * h ^ 2 + 2 * c * d * g * h - c * e * g ^ 2) / (g * w1)) * t ^ 2))) ?_
    (by rw [hs1, sub_self, mul_zero]))
  all_goals rational [hw1, hw2, hw3]

theorem rubi01_02_01_05Rule042LinearOverProductOfQuadraticAndSqrtQuadraticSubstitution_holds_real : rubi01_02_01_05Rule042LinearOverProductOfQuadraticAndSqrtQuadraticSubstitution.HoldsForAllExponents .real := rubi01_02_01_05Rule042LinearOverProductOfQuadraticAndSqrtQuadraticSubstitution_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_05Rule042LinearOverProductOfQuadraticAndSqrtQuadraticSubstitution_holds_complex : rubi01_02_01_05Rule042LinearOverProductOfQuadraticAndSqrtQuadraticSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_01_05Rule042LinearOverProductOfQuadraticAndSqrtQuadraticSubstitution_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_01_05Rule044LinearOverProductOfQuadraticAndSqrtQuadraticBinomialSubstitution_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_02_01_05Rule044LinearOverProductOfQuadraticAndSqrtQuadraticBinomialSubstitution.conditions rubi01_02_01_05Rule044LinearOverProductOfQuadraticAndSqrtQuadraticBinomialSubstitution.body rubi01_02_01_05Rule044LinearOverProductOfQuadraticAndSqrtQuadraticBinomialSubstitution.result rubi01_02_01_05Rule044LinearOverProductOfQuadraticAndSqrtQuadraticBinomialSubstitution.integrals
      rubi01_02_01_05Rule044LinearOverProductOfQuadraticAndSqrtQuadraticBinomialSubstitution.substs := by
  refine L.substitution_holds_of_symbolic_derivative (derivative% (ruleForSubstitutionVariable rubi01_02_01_05Rule044LinearOverProductOfQuadraticAndSqrtQuadraticBinomialSubstitution)) (derivative% (ruleForSubstitutedIntegrand rubi01_02_01_05Rule044LinearOverProductOfQuadraticAndSqrtQuadraticBinomialSubstitution)) rfl rfl
    (by decide) fun env hc t hF hN => ?_
  simp only [rubi01_02_01_05Rule044LinearOverProductOfQuadraticAndSqrtQuadraticBinomialSubstitution] at hc hF ⊢
  read_derived at hc hF ⊢
  generalize env "g" = g, env "h" = h, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "f" = f at hc hF ⊢
  obtain ⟨c1, c2, c3, c4⟩ := hc
  split_hypotheses
  have ds1 : I.rootDefined (d + f * t ^ 2) 2 := by assumption
  have hs1 := L.root_sq _ ds1
  generalize gs1 : I.root (d + f * t ^ 2) 2 = s1 at *
  have k1 : (a + b * t + c * t ^ 2) * s1 ≠ 0 := by assumption
  have k2 : s1 ≠ 0 := fun h0 => k1 (by
    rw [show (a + b * t + c * t ^ 2) * s1 = (s1) * (a + b * t + c * t ^ 2) by rational, h0, zero_mul])
  have ns1 : d + f * t ^ 2 ≠ 0 := by rw [← hs1]; exact pow_ne_zero 2 k2
  have k3 : g ≠ 0 := fun h0 => c2 (by
    rw [show g = (g) * (1) by rational, h0, zero_mul])
  have k4 : 2 * a * h - b * g ≠ 0 := fun h0 => c3 (by
    rw [show b * g + -1 * 2 * a * h = (2 * a * h - b * g) * (-1) by rational, h0, zero_mul])
  obtain ⟨w1, hw1⟩ : ∃ w, w = 2 * a * h - b * g := ⟨_, rfl⟩
  have k4w : w1 ≠ 0 := hw1 ▸ k4
  obtain rfl : f = (-b * d * h ^ 2 + 2 * c * d * g * h) / (g * w1) := (eq_div_iff (mul_ne_zero k3 k4w)).2 (by first
      | linear_combination c1 | (simp only [hw1]; linear_combination c1))
  have k5 : a + b * t + c * t ^ 2 ≠ 0 := fun h0 => k1 (by
    rw [show (a + b * t + c * t ^ 2) * s1 = (a + b * t + c * t ^ 2) * (s1) by rational [hw1], h0, zero_mul])
  obtain ⟨w2, hw2⟩ : ∃ w, w = a + b * t + c * t ^ 2 := ⟨_, rfl⟩
  have k5w : w2 ≠ 0 := hw2 ▸ k5
  have e6 : (a + b * t + c * t ^ 2) * s1 = s1 * w2 := by rational [hw1, hw2]
  have e6n : (a + b * t + c * t ^ 2) * s1 ≠ 0 := by rw [e6]; exact (mul_ne_zero k2 k5w)
  have e7 : s1 ≠ 0 := k2
  have k8 : b * h - 2 * c * g ≠ 0 := fun h0 => c4 (by
    rw [show b * h + -1 * 2 * c * g = (b * h - 2 * c * g) * (1) by rational [hw1, hw2], h0, zero_mul])
  obtain ⟨w3, hw3⟩ : ∃ w, w = b * h - 2 * c * g := ⟨_, rfl⟩
  have k8w : w3 ≠ 0 := hw3 ▸ k8
  have k9 : d ≠ 0 := fun h0 => ns1 (by
    rw [show d + ((-b * d * h ^ 2 + 2 * c * d * g * h) / (g * w1)) * t ^ 2 = (d) * ((2 * a * g * h - b * g ^ 2 - b
        * h ^ 2 * t ^ 2 + 2 * c * g * h * t ^ 2) / (g * w1)) by rational [hw1, hw2, hw3], h0, zero_mul])
  have e10 : g * (g * b + -1 * 2 * a * h) * (b ^ 2 + -1 * 4 * a * c) + -1 * b * d * ((g * b + -1 * 2 * a * h + -1 *
      (b * h + -1 * 2 * g * c) * t) * s1⁻¹) ^ 2 = ((-2) * (w3 * w1 * d * w2)) / (s1 ^ 2) := sub_eq_zero.1 (Eq.trans
    (show g * (g * b + -1 * 2 * a * h) * (b ^ 2 + -1 * 4 * a * c) + -1 * b * d * ((g * b + -1 * 2 * a * h + -1 * (b
        * h + -1 * 2 * g * c) * t) * s1⁻¹) ^ 2 - (((-2) * (w3 * w1 * d * w2)) / (s1 ^ 2)) = ((g * (4 * a * c - b ^
        2) * (2 * a * h - b * g)) / (s1 ^ 2)) * (s1 ^ 2 - (d + ((-b * d * h ^ 2 + 2 * c * d * g * h) / (g * w1)) *
        t ^ 2)) by rational [hw1, hw2, hw3]) (by rw [hs1, sub_self, mul_zero]))
  have e10n : g * (g * b + -1 * 2 * a * h) * (b ^ 2 + -1 * 4 * a * c) + -1 * b * d * ((g * b + -1 * 2 * a * h + -1
      * (b * h + -1 * 2 * g * c) * t) * s1⁻¹) ^ 2 ≠ 0 := by
    rw [e10]; exact (div_ne_zero (mul_ne_zero (by norm_num) (mul_ne_zero (mul_ne_zero (mul_ne_zero k8w k4w) k9)
        k5w)) (pow_ne_zero 2 k2))
  substitution_goals [e6, e10] [← hs1]
  all_goals refine sub_eq_zero.1 (Eq.trans (b := ((-g) / (d * s1 * w2)) * (s1 ^ 2 - (d + ((-b * d * h ^ 2 + 2 * c *
      d * g * h) / (g * w1)) * t ^ 2))) ?_
    (by rw [hs1, sub_self, mul_zero]))
  all_goals rational [hw1, hw2, hw3]

theorem rubi01_02_01_05Rule044LinearOverProductOfQuadraticAndSqrtQuadraticBinomialSubstitution_holds_real : rubi01_02_01_05Rule044LinearOverProductOfQuadraticAndSqrtQuadraticBinomialSubstitution.HoldsForAllExponents .real := rubi01_02_01_05Rule044LinearOverProductOfQuadraticAndSqrtQuadraticBinomialSubstitution_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_05Rule044LinearOverProductOfQuadraticAndSqrtQuadraticBinomialSubstitution_holds_complex : rubi01_02_01_05Rule044LinearOverProductOfQuadraticAndSqrtQuadraticBinomialSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_01_05Rule044LinearOverProductOfQuadraticAndSqrtQuadraticBinomialSubstitution_holds_of_laws InterpretationLaws.complex

end OSR.Rubi
