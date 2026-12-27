module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_03.StatedRules001To072AndVersion4_16Rule015
public import OSR.Toolkit.LinearCombinationNear
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.DerivedSubstitution
import OSR.Toolkit.SubstitutionDomain

/-! # Section 1.1.3.3: substitutions with square roots -/

@[expose] public section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_03_03Rule036SqrtQuarticBinomialOverQuarticBinomialSubstitution_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : InterpretationLawsNearPoint I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_01_03_03Rule036SqrtQuarticBinomialOverQuarticBinomialSubstitution.conditions rubi01_01_03_03Rule036SqrtQuarticBinomialOverQuarticBinomialSubstitution.body rubi01_01_03_03Rule036SqrtQuarticBinomialOverQuarticBinomialSubstitution.result rubi01_01_03_03Rule036SqrtQuarticBinomialOverQuarticBinomialSubstitution.integrals
      rubi01_01_03_03Rule036SqrtQuarticBinomialOverQuarticBinomialSubstitution.substs := by
  refine L.substitution_holds_of_symbolic_derivative (derivative% (ruleForSubstitutionVariable rubi01_01_03_03Rule036SqrtQuarticBinomialOverQuarticBinomialSubstitution)) (derivative% (ruleForSubstitutedIntegrand rubi01_01_03_03Rule036SqrtQuarticBinomialOverQuarticBinomialSubstitution)) rfl rfl
    (by decide) fun env hc t hF hN => ?_
  simp only [rubi01_01_03_03Rule036SqrtQuarticBinomialOverQuarticBinomialSubstitution] at hc hF ⊢
  read_derived at hc hF ⊢
  have ns1 : env "a" + env "b" * t ^ 4 ≠ 0 := O.radicand_add_mul_pow_succ_ne_zero (f := fun v => env "a" + env "b" * v ^ 4)
    (a := env "a") (b := env "b") 3 (hN.mono fun v hv => by
      simp only [rubi01_01_03_03Rule036SqrtQuarticBinomialOverQuarticBinomialSubstitution] at hv
      read_derived at hv
      tauto) (fun v => by ring) (by tauto)
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at hc hF ns1 ⊢
  obtain ⟨c1, c2, c3⟩ := hc
  split_hypotheses
  have ds1 : I.rootDefined (a + b * t ^ 4) 2 := by assumption
  have hs1 := L.root_sq _ ds1
  generalize gs1 : I.root (a + b * t ^ 4) 2 = s1 at *
  have k1 : c + d * t ^ 4 ≠ 0 := by assumption
  have k2 : s1 ≠ 0 := fun h0 => ns1 (by rw [← hs1, h0]; ring)
  have k3 : c ≠ 0 := fun h0 => c3 (by
    rw [show c = (c) * (1) by rational, h0, zero_mul])
  obtain rfl : b = (-a * d) / (c) := (eq_div_iff k3).2 (by linear_combination c1)
  have k4 : -c + d * t ^ 4 ≠ 0 := fun h0 => ns1 (by
    rw [show a + ((-a * d) / (c)) * t ^ 4 = (-c + d * t ^ 4) * ((-a) / (c)) by rational, h0, zero_mul])
  obtain ⟨w1, hw1⟩ : ∃ w, w = -c + d * t ^ 4 := ⟨_, rfl⟩
  have k4w : w1 ≠ 0 := hw1 ▸ k4
  obtain rfl : a = (s1 ^ 2 * (c)) / ((-1) * w1) := by
    rw [eq_div_iff (mul_ne_zero (by norm_num) k4w), hs1]; rational [hw1]
  have k5 : c + d * t ^ 4 ≠ 0 := fun h0 => k1 (by
    rw [show c + d * t ^ 4 = (c + d * t ^ 4) * (1) by rational [hw1], h0, zero_mul])
  obtain ⟨w2, hw2⟩ : ∃ w, w = c + d * t ^ 4 := ⟨_, rfl⟩
  have k5w : w2 ≠ 0 := hw2 ▸ k5
  have e6 : c + d * t ^ 4 = w2 := by rational [hw1, hw2]
  have e6n : c + d * t ^ 4 ≠ 0 := by rw [e6]; exact k5w
  have e7 : s1 ≠ 0 := k2
  have e8 : c ≠ 0 := k3
  have e9 : 1 + -1 * 4 * ((s1 ^ 2 * (c)) / ((-1) * w1)) * ((-((s1 ^ 2 * (c)) / ((-1) * w1)) * d) / (c)) * (t *
      s1⁻¹) ^ 4 = (w2 ^ 2) / (w1 ^ 2) := by
    rational [hw1, hw2]
  have e9n : 1 + -1 * 4 * ((s1 ^ 2 * (c)) / ((-1) * w1)) * ((-((s1 ^ 2 * (c)) / ((-1) * w1)) * d) / (c)) * (t *
      s1⁻¹) ^ 4 ≠ 0 := by
    rw [e9]; exact (div_ne_zero (pow_ne_zero 2 k5w) (pow_ne_zero 2 k4w))
  substitution_goals [e6, e9] [← hs1]
  all_goals rational [hw1, hw2]

theorem rubi01_01_03_03Rule036SqrtQuarticBinomialOverQuarticBinomialSubstitution_holds_real : rubi01_01_03_03Rule036SqrtQuarticBinomialOverQuarticBinomialSubstitution.HoldsForAllExponents .real := rubi01_01_03_03Rule036SqrtQuarticBinomialOverQuarticBinomialSubstitution_holds_of_laws InterpretationLaws.real .real

theorem rubi01_01_03_03Rule036SqrtQuarticBinomialOverQuarticBinomialSubstitution_holds_complex : rubi01_01_03_03Rule036SqrtQuarticBinomialOverQuarticBinomialSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_03_03Rule036SqrtQuarticBinomialOverQuarticBinomialSubstitution_holds_of_laws InterpretationLaws.complex .complex

end OSR.Rubi
