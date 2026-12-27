module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_07.StatedRules017To037WithPowersOfLinearAndQuadraticBinomial
public import OSR.Rubi.Chapter01.Section01_01_02_07.StatedRules038To067WithPowersOfLinear
public import OSR.Toolkit.LinearCombinationNear
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.DerivedSubstitution
import OSR.Toolkit.SubstitutionDomain

/-! # Section 1.1.2.7: substitutions with square roots -/

@[expose] public section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_02_07Rule033SqrtLinearOverQuadraticBinomialSubstitution_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : InterpretationLawsNearPoint I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_01_02_07Rule033SqrtLinearOverQuadraticBinomialSubstitution.conditions rubi01_01_02_07Rule033SqrtLinearOverQuadraticBinomialSubstitution.body rubi01_01_02_07Rule033SqrtLinearOverQuadraticBinomialSubstitution.result rubi01_01_02_07Rule033SqrtLinearOverQuadraticBinomialSubstitution.integrals
      rubi01_01_02_07Rule033SqrtLinearOverQuadraticBinomialSubstitution.substs := by
  refine L.substitution_holds_of_symbolic_derivative (derivative% (ruleForSubstitutionVariable rubi01_01_02_07Rule033SqrtLinearOverQuadraticBinomialSubstitution)) (derivative% (ruleForSubstitutedIntegrand rubi01_01_02_07Rule033SqrtLinearOverQuadraticBinomialSubstitution)) rfl rfl
    (by decide) fun env hc t hF hN => ?_
  simp only [rubi01_01_02_07Rule033SqrtLinearOverQuadraticBinomialSubstitution] at hc hF ⊢
  read_derived at hc hF ⊢
  have ns1 : env "c" + env "d" * t ≠ 0 := O.linear_base_ne_zero_of_eventually_defined (f := fun v => env "c" + env "d" * v)
    (a := env "c") (b := env "d") (hN.mono fun v hv => by
      simp only [rubi01_01_02_07Rule033SqrtLinearOverQuadraticBinomialSubstitution] at hv
      read_derived at hv
      tauto) (fun v => by ring) (by tauto)
  generalize env "c" = c, env "d" = d, env "a" = a, env "b" = b at hc hF ns1 ⊢
  have c1 := hc
  split_hypotheses
  have ds1 : I.rootDefined (c + d * t) 2 := by assumption
  have hs1 := L.root_sq _ ds1
  generalize gs1 : I.root (c + d * t) 2 = s1 at *
  have k1 : a + b * t ^ 2 ≠ 0 := by assumption
  have k2 : s1 ≠ 0 := fun h0 => ns1 (by rw [← hs1, h0]; ring)
  obtain rfl : c = s1 ^ 2 - (d * t) := by rw [hs1]; rational
  have k3 : a + b * t ^ 2 ≠ 0 := fun h0 => k1 (by
    rw [show a + b * t ^ 2 = (a + b * t ^ 2) * (1) by rational, h0, zero_mul])
  obtain ⟨w1, hw1⟩ : ∃ w, w = a + b * t ^ 2 := ⟨_, rfl⟩
  have k3w : w1 ≠ 0 := hw1 ▸ k3
  have e4 : a + b * t ^ 2 = w1 := by rational [hw1]
  have e4n : a + b * t ^ 2 ≠ 0 := by rw [e4]; exact k3w
  have k5 : d ≠ 0 := fun h0 => c1 (by
    rw [show d = (d) * (1) by rational [hw1], h0, zero_mul])
  have e6 : b * (s1 ^ 2 - (d * t)) ^ 2 + a * d ^ 2 + -1 * 2 * b * (s1 ^ 2 - (d * t)) * s1 ^ 2 + b * s1 ^ 4 = d ^ 2
      * w1 := by
    rational [hw1]
  have e6n : b * (s1 ^ 2 - (d * t)) ^ 2 + a * d ^ 2 + -1 * 2 * b * (s1 ^ 2 - (d * t)) * s1 ^ 2 + b * s1 ^ 4 ≠ 0 :=
      by
    rw [e6]; exact (mul_ne_zero (pow_ne_zero 2 k5) k3w)
  substitution_goals [e4, e6] [← hs1]
  all_goals rational [hw1]

theorem rubi01_01_02_07Rule033SqrtLinearOverQuadraticBinomialSubstitution_holds_real : rubi01_01_02_07Rule033SqrtLinearOverQuadraticBinomialSubstitution.HoldsForAllExponents .real := rubi01_01_02_07Rule033SqrtLinearOverQuadraticBinomialSubstitution_holds_of_laws InterpretationLaws.real .real

theorem rubi01_01_02_07Rule033SqrtLinearOverQuadraticBinomialSubstitution_holds_complex : rubi01_01_02_07Rule033SqrtLinearOverQuadraticBinomialSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_02_07Rule033SqrtLinearOverQuadraticBinomialSubstitution_holds_of_laws InterpretationLaws.complex .complex

theorem rubi01_01_02_07Rule034OneOverProductOfSqrtLinearAndQuadraticBinomialSubstitution_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_01_02_07Rule034OneOverProductOfSqrtLinearAndQuadraticBinomialSubstitution.conditions rubi01_01_02_07Rule034OneOverProductOfSqrtLinearAndQuadraticBinomialSubstitution.body rubi01_01_02_07Rule034OneOverProductOfSqrtLinearAndQuadraticBinomialSubstitution.result rubi01_01_02_07Rule034OneOverProductOfSqrtLinearAndQuadraticBinomialSubstitution.integrals
      rubi01_01_02_07Rule034OneOverProductOfSqrtLinearAndQuadraticBinomialSubstitution.substs := by
  refine L.substitution_holds_of_symbolic_derivative (derivative% (ruleForSubstitutionVariable rubi01_01_02_07Rule034OneOverProductOfSqrtLinearAndQuadraticBinomialSubstitution)) (derivative% (ruleForSubstitutedIntegrand rubi01_01_02_07Rule034OneOverProductOfSqrtLinearAndQuadraticBinomialSubstitution)) rfl rfl
    (by decide) fun env hc t hF hN => ?_
  simp only [rubi01_01_02_07Rule034OneOverProductOfSqrtLinearAndQuadraticBinomialSubstitution] at hc hF ⊢
  read_derived at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "a" = a, env "b" = b at hc hF ⊢
  have c1 := hc
  split_hypotheses
  have ds1 : I.rootDefined (c + d * t) 2 := by assumption
  have hs1 := L.root_sq _ ds1
  generalize gs1 : I.root (c + d * t) 2 = s1 at *
  have k1 : s1 * (a + b * t ^ 2) ≠ 0 := by assumption
  have k2 : s1 ≠ 0 := fun h0 => k1 (by
    rw [show s1 * (a + b * t ^ 2) = (s1) * (a + b * t ^ 2) by rational, h0, zero_mul])
  have ns1 : c + d * t ≠ 0 := by rw [← hs1]; exact pow_ne_zero 2 k2
  obtain rfl : c = s1 ^ 2 - (d * t) := by rw [hs1]; rational
  have k3 : a + b * t ^ 2 ≠ 0 := fun h0 => k1 (by
    rw [show s1 * (a + b * t ^ 2) = (a + b * t ^ 2) * (s1) by rational, h0, zero_mul])
  obtain ⟨w1, hw1⟩ : ∃ w, w = a + b * t ^ 2 := ⟨_, rfl⟩
  have k3w : w1 ≠ 0 := hw1 ▸ k3
  have e4 : s1 * (a + b * t ^ 2) = s1 * w1 := by rational [hw1]
  have e4n : s1 * (a + b * t ^ 2) ≠ 0 := by rw [e4]; exact (mul_ne_zero k2 k3w)
  have k5 : d ≠ 0 := fun h0 => c1 (by
    rw [show d = (d) * (1) by rational [hw1], h0, zero_mul])
  have e6 : b * (s1 ^ 2 - (d * t)) ^ 2 + a * d ^ 2 + -1 * 2 * b * (s1 ^ 2 - (d * t)) * s1 ^ 2 + b * s1 ^ 4 = d ^ 2
      * w1 := by
    rational [hw1]
  have e6n : b * (s1 ^ 2 - (d * t)) ^ 2 + a * d ^ 2 + -1 * 2 * b * (s1 ^ 2 - (d * t)) * s1 ^ 2 + b * s1 ^ 4 ≠ 0 :=
      by
    rw [e6]; exact (mul_ne_zero (pow_ne_zero 2 k5) k3w)
  substitution_goals [e4, e6] [← hs1]
  all_goals rational [hw1]

theorem rubi01_01_02_07Rule034OneOverProductOfSqrtLinearAndQuadraticBinomialSubstitution_holds_real : rubi01_01_02_07Rule034OneOverProductOfSqrtLinearAndQuadraticBinomialSubstitution.HoldsForAllExponents .real := rubi01_01_02_07Rule034OneOverProductOfSqrtLinearAndQuadraticBinomialSubstitution_holds_of_laws InterpretationLaws.real

theorem rubi01_01_02_07Rule034OneOverProductOfSqrtLinearAndQuadraticBinomialSubstitution_holds_complex : rubi01_01_02_07Rule034OneOverProductOfSqrtLinearAndQuadraticBinomialSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_02_07Rule034OneOverProductOfSqrtLinearAndQuadraticBinomialSubstitution_holds_of_laws InterpretationLaws.complex

theorem rubi01_01_02_07Rule058SqrtLinearOverSqrtQuadraticBinomialSubstitution_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : InterpretationLawsNearPoint I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_01_02_07Rule058SqrtLinearOverSqrtQuadraticBinomialSubstitution.conditions rubi01_01_02_07Rule058SqrtLinearOverSqrtQuadraticBinomialSubstitution.body rubi01_01_02_07Rule058SqrtLinearOverSqrtQuadraticBinomialSubstitution.result rubi01_01_02_07Rule058SqrtLinearOverSqrtQuadraticBinomialSubstitution.integrals
      rubi01_01_02_07Rule058SqrtLinearOverSqrtQuadraticBinomialSubstitution.substs := by
  refine L.substitution_holds_of_symbolic_derivative (derivative% (ruleForSubstitutionVariable rubi01_01_02_07Rule058SqrtLinearOverSqrtQuadraticBinomialSubstitution)) (derivative% (ruleForSubstitutedIntegrand rubi01_01_02_07Rule058SqrtLinearOverSqrtQuadraticBinomialSubstitution)) rfl rfl
    (by decide) fun env hc t hF hN => ?_
  simp only [rubi01_01_02_07Rule058SqrtLinearOverSqrtQuadraticBinomialSubstitution] at hc hF ⊢
  read_derived at hc hF ⊢
  have ns1 : env "c" + env "d" * t ≠ 0 := O.linear_base_ne_zero_of_eventually_defined (f := fun v => env "c" + env "d" * v)
    (a := env "c") (b := env "d") (hN.mono fun v hv => by
      simp only [rubi01_01_02_07Rule058SqrtLinearOverSqrtQuadraticBinomialSubstitution] at hv
      read_derived at hv
      tauto) (fun v => by ring) (by tauto)
  generalize env "c" = c, env "d" = d, env "a" = a, env "b" = b at hc hF ns1 ⊢
  have c1 := hc
  split_hypotheses
  have ds1 : I.rootDefined (c + d * t) 2 := by assumption
  have hs1 := L.root_sq _ ds1
  generalize gs1 : I.root (c + d * t) 2 = s1 at *
  have ds2 : I.rootDefined (a + b * t ^ 2) 2 := by assumption
  have hs2 := L.root_sq _ ds2
  generalize gs2 : I.root (a + b * t ^ 2) 2 = s2 at *
  have k1 : s2 ≠ 0 := by assumption
  have k2 : s1 ≠ 0 := fun h0 => ns1 (by rw [← hs1, h0]; ring)
  have k3 : s2 ≠ 0 := fun h0 => k1 (by
    rw [show s2 = (s2) * (1) by rational, h0, zero_mul])
  have ns2 : a + b * t ^ 2 ≠ 0 := by rw [← hs2]; exact pow_ne_zero 2 k3
  obtain rfl : c = s1 ^ 2 - (d * t) := by rw [hs1]; rational
  obtain rfl : a = s2 ^ 2 - (b * t ^ 2) := by rw [hs2]; rational
  have e4 : s2 ≠ 0 := k3
  have k5 : d ≠ 0 := fun h0 => c1 (by
    rw [show d = (d) * (1) by rational, h0, zero_mul])
  have e6 : d ≠ 0 := k5
  have e7 : d ^ 2 ≠ 0 := (pow_ne_zero 2 k5)
  have r8 : (b * (s1 ^ 2 - (d * t)) ^ 2 + (s2 ^ 2 - (b * t ^ 2)) * d ^ 2) * (d ^ 2)⁻¹ + -1 * 2 * b * (s1 ^ 2 - (d *
      t)) * s1 ^ 2 * (d ^ 2)⁻¹ + b * s1 ^ 4 * (d ^ 2)⁻¹ = s2 ^ 2 - (b * t ^ 2) + b * t ^ 2 := by
    rational
  simp only [r8, gs2]
  substitution_goals [] [← hs1, ← hs2]
  all_goals rational

theorem rubi01_01_02_07Rule058SqrtLinearOverSqrtQuadraticBinomialSubstitution_holds_real : rubi01_01_02_07Rule058SqrtLinearOverSqrtQuadraticBinomialSubstitution.HoldsForAllExponents .real := rubi01_01_02_07Rule058SqrtLinearOverSqrtQuadraticBinomialSubstitution_holds_of_laws InterpretationLaws.real .real

theorem rubi01_01_02_07Rule058SqrtLinearOverSqrtQuadraticBinomialSubstitution_holds_complex : rubi01_01_02_07Rule058SqrtLinearOverSqrtQuadraticBinomialSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_02_07Rule058SqrtLinearOverSqrtQuadraticBinomialSubstitution_holds_of_laws InterpretationLaws.complex .complex

theorem rubi01_01_02_07Rule061OneOverProductOfSqrtLinearAndSqrtQuadraticBinomialSubstitution_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_01_02_07Rule061OneOverProductOfSqrtLinearAndSqrtQuadraticBinomialSubstitution.conditions rubi01_01_02_07Rule061OneOverProductOfSqrtLinearAndSqrtQuadraticBinomialSubstitution.body rubi01_01_02_07Rule061OneOverProductOfSqrtLinearAndSqrtQuadraticBinomialSubstitution.result rubi01_01_02_07Rule061OneOverProductOfSqrtLinearAndSqrtQuadraticBinomialSubstitution.integrals
      rubi01_01_02_07Rule061OneOverProductOfSqrtLinearAndSqrtQuadraticBinomialSubstitution.substs := by
  refine L.substitution_holds_of_symbolic_derivative (derivative% (ruleForSubstitutionVariable rubi01_01_02_07Rule061OneOverProductOfSqrtLinearAndSqrtQuadraticBinomialSubstitution)) (derivative% (ruleForSubstitutedIntegrand rubi01_01_02_07Rule061OneOverProductOfSqrtLinearAndSqrtQuadraticBinomialSubstitution)) rfl rfl
    (by decide) fun env hc t hF hN => ?_
  simp only [rubi01_01_02_07Rule061OneOverProductOfSqrtLinearAndSqrtQuadraticBinomialSubstitution] at hc hF ⊢
  read_derived at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "a" = a, env "b" = b at hc hF ⊢
  have c1 := hc
  split_hypotheses
  have ds1 : I.rootDefined (c + d * t) 2 := by assumption
  have hs1 := L.root_sq _ ds1
  generalize gs1 : I.root (c + d * t) 2 = s1 at *
  have ds2 : I.rootDefined (a + b * t ^ 2) 2 := by assumption
  have hs2 := L.root_sq _ ds2
  generalize gs2 : I.root (a + b * t ^ 2) 2 = s2 at *
  have k1 : s1 * s2 ≠ 0 := by assumption
  have k2 : s1 ≠ 0 := fun h0 => k1 (by
    rw [show s1 * s2 = (s1) * (s2) by rational, h0, zero_mul])
  have ns1 : c + d * t ≠ 0 := by rw [← hs1]; exact pow_ne_zero 2 k2
  have k3 : s2 ≠ 0 := fun h0 => k1 (by
    rw [show s1 * s2 = (s2) * (s1) by rational, h0, zero_mul])
  have ns2 : a + b * t ^ 2 ≠ 0 := by rw [← hs2]; exact pow_ne_zero 2 k3
  obtain rfl : c = s1 ^ 2 - (d * t) := by rw [hs1]; rational
  obtain rfl : a = s2 ^ 2 - (b * t ^ 2) := by rw [hs2]; rational
  have e4 : s1 * s2 ≠ 0 := (mul_ne_zero k2 k3)
  have k5 : d ≠ 0 := fun h0 => c1 (by
    rw [show d = (d) * (1) by rational, h0, zero_mul])
  have e6 : d ≠ 0 := k5
  have e7 : d ^ 2 ≠ 0 := (pow_ne_zero 2 k5)
  have r8 : (b * (s1 ^ 2 - (d * t)) ^ 2 + (s2 ^ 2 - (b * t ^ 2)) * d ^ 2) * (d ^ 2)⁻¹ + -1 * 2 * b * (s1 ^ 2 - (d *
      t)) * s1 ^ 2 * (d ^ 2)⁻¹ + b * s1 ^ 4 * (d ^ 2)⁻¹ = s2 ^ 2 - (b * t ^ 2) + b * t ^ 2 := by
    rational
  have e9 : s2 ≠ 0 := k3
  simp only [r8, gs2]
  substitution_goals [] [← hs1, ← hs2]
  all_goals rational

theorem rubi01_01_02_07Rule061OneOverProductOfSqrtLinearAndSqrtQuadraticBinomialSubstitution_holds_real : rubi01_01_02_07Rule061OneOverProductOfSqrtLinearAndSqrtQuadraticBinomialSubstitution.HoldsForAllExponents .real := rubi01_01_02_07Rule061OneOverProductOfSqrtLinearAndSqrtQuadraticBinomialSubstitution_holds_of_laws InterpretationLaws.real

theorem rubi01_01_02_07Rule061OneOverProductOfSqrtLinearAndSqrtQuadraticBinomialSubstitution_holds_complex : rubi01_01_02_07Rule061OneOverProductOfSqrtLinearAndSqrtQuadraticBinomialSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_02_07Rule061OneOverProductOfSqrtLinearAndSqrtQuadraticBinomialSubstitution_holds_of_laws InterpretationLaws.complex

theorem rubi01_01_02_07Rule038OneOverProductOfLinearAndSqrtQuadraticBinomialSubstitutionCopyFrom01_02_01_02_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_01_02_07Rule038OneOverProductOfLinearAndSqrtQuadraticBinomialSubstitutionCopyFrom01_02_01_02.conditions rubi01_01_02_07Rule038OneOverProductOfLinearAndSqrtQuadraticBinomialSubstitutionCopyFrom01_02_01_02.body rubi01_01_02_07Rule038OneOverProductOfLinearAndSqrtQuadraticBinomialSubstitutionCopyFrom01_02_01_02.result rubi01_01_02_07Rule038OneOverProductOfLinearAndSqrtQuadraticBinomialSubstitutionCopyFrom01_02_01_02.integrals
      rubi01_01_02_07Rule038OneOverProductOfLinearAndSqrtQuadraticBinomialSubstitutionCopyFrom01_02_01_02.substs := by
  refine L.substitution_holds_of_symbolic_derivative (derivative% (ruleForSubstitutionVariable rubi01_01_02_07Rule038OneOverProductOfLinearAndSqrtQuadraticBinomialSubstitutionCopyFrom01_02_01_02)) (derivative% (ruleForSubstitutedIntegrand rubi01_01_02_07Rule038OneOverProductOfLinearAndSqrtQuadraticBinomialSubstitutionCopyFrom01_02_01_02)) rfl rfl
    (by decide) fun env hc t hF hN => ?_
  simp only [rubi01_01_02_07Rule038OneOverProductOfLinearAndSqrtQuadraticBinomialSubstitutionCopyFrom01_02_01_02] at hc hF ⊢
  read_derived at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "a" = a, env "c" = c at hc hF ⊢
  obtain ⟨c1, c2⟩ := hc
  split_hypotheses
  have ds1 : I.rootDefined (a + c * t ^ 2) 2 := by assumption
  have hs1 := L.root_sq _ ds1
  generalize gs1 : I.root (a + c * t ^ 2) 2 = s1 at *
  have k1 : (d + e * t) * s1 ≠ 0 := by assumption
  have k2 : s1 ≠ 0 := fun h0 => k1 (by
    rw [show (d + e * t) * s1 = (s1) * (d + e * t) by rational, h0, zero_mul])
  have ns1 : a + c * t ^ 2 ≠ 0 := by rw [← hs1]; exact pow_ne_zero 2 k2
  obtain rfl : a = s1 ^ 2 - (c * t ^ 2) := by rw [hs1]; rational
  have k3 : d + e * t ≠ 0 := fun h0 => k1 (by
    rw [show (d + e * t) * s1 = (d + e * t) * (s1) by rational, h0, zero_mul])
  obtain ⟨w1, hw1⟩ : ∃ w, w = d + e * t := ⟨_, rfl⟩
  have k3w : w1 ≠ 0 := hw1 ▸ k3
  have e4 : (d + e * t) * s1 = s1 * w1 := by rational [hw1]
  have e4n : (d + e * t) * s1 ≠ 0 := by rw [e4]; exact (mul_ne_zero k2 k3w)
  have e5 : s1 ≠ 0 := k2
  have k6 : c ≠ 0 := fun h0 => c2 (by
    rw [show c = (c) * (1) by rational [hw1], h0, zero_mul])
  have k7 : -c * t ^ 2 + s1 ^ 2 ≠ 0 := fun h0 => c1 (by
    rw [show s1 ^ 2 - (c * t ^ 2) = (-c * t ^ 2 + s1 ^ 2) * (1) by rational [hw1], h0, zero_mul])
  obtain ⟨w2, hw2⟩ : ∃ w, w = -c * t ^ 2 + s1 ^ 2 := ⟨_, rfl⟩
  have k7w : w2 ≠ 0 := hw2 ▸ k7
  have e8 : c * d ^ 2 + (s1 ^ 2 - (c * t ^ 2)) * e ^ 2 + -1 * (((s1 ^ 2 - (c * t ^ 2)) * e + -1 * c * d * t) *
      s1⁻¹) ^ 2 = (w1 ^ 2 * c * w2) / (s1 ^ 2) := by
    rational [hw1, hw2]
  have e8n : c * d ^ 2 + (s1 ^ 2 - (c * t ^ 2)) * e ^ 2 + -1 * (((s1 ^ 2 - (c * t ^ 2)) * e + -1 * c * d * t) *
      s1⁻¹) ^ 2 ≠ 0 := by
    rw [e8]; exact (div_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 k3w) k6) k7w) (pow_ne_zero 2 k2))
  substitution_goals [e4, e8] [← hs1]
  all_goals rational [hw1, hw2]

theorem rubi01_01_02_07Rule038OneOverProductOfLinearAndSqrtQuadraticBinomialSubstitutionCopyFrom01_02_01_02_holds_real : rubi01_01_02_07Rule038OneOverProductOfLinearAndSqrtQuadraticBinomialSubstitutionCopyFrom01_02_01_02.HoldsForAllExponents .real := rubi01_01_02_07Rule038OneOverProductOfLinearAndSqrtQuadraticBinomialSubstitutionCopyFrom01_02_01_02_holds_of_laws InterpretationLaws.real

theorem rubi01_01_02_07Rule038OneOverProductOfLinearAndSqrtQuadraticBinomialSubstitutionCopyFrom01_02_01_02_holds_complex : rubi01_01_02_07Rule038OneOverProductOfLinearAndSqrtQuadraticBinomialSubstitutionCopyFrom01_02_01_02.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_02_07Rule038OneOverProductOfLinearAndSqrtQuadraticBinomialSubstitutionCopyFrom01_02_01_02_holds_of_laws InterpretationLaws.complex

theorem rubi01_01_02_07Rule021OneOverProductOfSqrtLinearAndSqrtQuadraticBinomialSubstitution_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_01_02_07Rule021OneOverProductOfSqrtLinearAndSqrtQuadraticBinomialSubstitution.conditions rubi01_01_02_07Rule021OneOverProductOfSqrtLinearAndSqrtQuadraticBinomialSubstitution.body rubi01_01_02_07Rule021OneOverProductOfSqrtLinearAndSqrtQuadraticBinomialSubstitution.result rubi01_01_02_07Rule021OneOverProductOfSqrtLinearAndSqrtQuadraticBinomialSubstitution.integrals
      rubi01_01_02_07Rule021OneOverProductOfSqrtLinearAndSqrtQuadraticBinomialSubstitution.substs := by
  refine L.substitution_holds_of_symbolic_derivative (derivative% (ruleForSubstitutionVariable rubi01_01_02_07Rule021OneOverProductOfSqrtLinearAndSqrtQuadraticBinomialSubstitution)) (derivative% (ruleForSubstitutedIntegrand rubi01_01_02_07Rule021OneOverProductOfSqrtLinearAndSqrtQuadraticBinomialSubstitution)) rfl rfl
    (by decide) fun env hc t hF hN => ?_
  simp only [rubi01_01_02_07Rule021OneOverProductOfSqrtLinearAndSqrtQuadraticBinomialSubstitution] at hc hF ⊢
  read_derived at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "a" = a, env "c" = c at hc hF ⊢
  obtain ⟨c1, c2⟩ := hc
  split_hypotheses
  have ds1 : I.rootDefined (d + e * t) 2 := by assumption
  have hs1 := L.root_sq _ ds1
  generalize gs1 : I.root (d + e * t) 2 = s1 at *
  have ds2 : I.rootDefined (a + c * t ^ 2) 2 := by assumption
  have hs2 := L.root_sq _ ds2
  generalize gs2 : I.root (a + c * t ^ 2) 2 = s2 at *
  have k1 : s1 * s2 ≠ 0 := by assumption
  have k2 : s1 ≠ 0 := fun h0 => k1 (by
    rw [show s1 * s2 = (s1) * (s2) by rational, h0, zero_mul])
  have ns1 : d + e * t ≠ 0 := by rw [← hs1]; exact pow_ne_zero 2 k2
  have k3 : s2 ≠ 0 := fun h0 => k1 (by
    rw [show s1 * s2 = (s2) * (s1) by rational, h0, zero_mul])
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
  have e6 : s1 * s2 ≠ 0 := (mul_ne_zero k2 k3)
  have e7 : s1 ≠ 0 := k2
  have e8 : 2 * ((s2 ^ 2 * (e ^ 2)) / ((-1) * (s1 ^ 2 * w1))) * (s1 ^ 2 - (e * t)) + e ^ 2 * (s2 * s1⁻¹) ^ 2 =
      ((-1) * (e ^ 2 * s2 ^ 2)) / (w1) := by
    rational [hw1]
  have e8n : 2 * ((s2 ^ 2 * (e ^ 2)) / ((-1) * (s1 ^ 2 * w1))) * (s1 ^ 2 - (e * t)) + e ^ 2 * (s2 * s1⁻¹) ^ 2 ≠ 0
      := by
    rw [e8]; exact (div_ne_zero (mul_ne_zero (by norm_num) (mul_ne_zero (pow_ne_zero 2 k4) (pow_ne_zero 2 k3))) k5w)
  substitution_goals [e8] [← hs1, ← hs2]
  all_goals rational [hw1]

theorem rubi01_01_02_07Rule021OneOverProductOfSqrtLinearAndSqrtQuadraticBinomialSubstitution_holds_real : rubi01_01_02_07Rule021OneOverProductOfSqrtLinearAndSqrtQuadraticBinomialSubstitution.HoldsForAllExponents .real := rubi01_01_02_07Rule021OneOverProductOfSqrtLinearAndSqrtQuadraticBinomialSubstitution_holds_of_laws InterpretationLaws.real

theorem rubi01_01_02_07Rule021OneOverProductOfSqrtLinearAndSqrtQuadraticBinomialSubstitution_holds_complex : rubi01_01_02_07Rule021OneOverProductOfSqrtLinearAndSqrtQuadraticBinomialSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_02_07Rule021OneOverProductOfSqrtLinearAndSqrtQuadraticBinomialSubstitution_holds_of_laws InterpretationLaws.complex

end OSR.Rubi
