module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedRules001To022WithPowersOfLinearAndQuadratic
public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedRules023To040WithPowersOfQuadratic
public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedRules044To076WithPowersOfLinearAndQuadratic
public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedVersion4_16Rules027To058WithPowersOfLinear
public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedVersion4_16Rules059To083WithPowersOfLinear
public import OSR.Toolkit.LinearCombinationNear
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.DerivedSubstitution
import OSR.Toolkit.SubstitutionDomain

/-! # Section 1.2.1.2: substitutions with square roots -/

@[expose] public section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_01_02Rule054SqrtLinearOverQuadraticSubstitution_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : InterpretationLawsNearPoint I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_02_01_02Rule054SqrtLinearOverQuadraticSubstitution.conditions rubi01_02_01_02Rule054SqrtLinearOverQuadraticSubstitution.body rubi01_02_01_02Rule054SqrtLinearOverQuadraticSubstitution.result rubi01_02_01_02Rule054SqrtLinearOverQuadraticSubstitution.integrals
      rubi01_02_01_02Rule054SqrtLinearOverQuadraticSubstitution.substs := by
  refine L.substitution_holds_of_symbolic_derivative (derivative% (ruleForSubstitutionVariable rubi01_02_01_02Rule054SqrtLinearOverQuadraticSubstitution)) (derivative% (ruleForSubstitutedIntegrand rubi01_02_01_02Rule054SqrtLinearOverQuadraticSubstitution)) rfl rfl
    (by decide) fun env hc t hF hN => ?_
  simp only [rubi01_02_01_02Rule054SqrtLinearOverQuadraticSubstitution] at hc hF ⊢
  read_derived at hc hF ⊢
  have ns1 : env "d" + env "e" * t ≠ 0 := O.linear_base_ne_zero_of_eventually_defined (f := fun v => env "d" + env "e" * v)
    (a := env "d") (b := env "e") (hN.mono fun v hv => by
      simp only [rubi01_02_01_02Rule054SqrtLinearOverQuadraticSubstitution] at hv
      read_derived at hv
      tauto) (fun v => by ring) (by tauto)
  generalize env "d" = d, env "e" = e, env "a" = a, env "b" = b, env "c" = c at hc hF ns1 ⊢
  have c1 := hc
  split_hypotheses
  have ds1 : I.rootDefined (d + e * t) 2 := by assumption
  have hs1 := L.root_sq _ ds1
  generalize gs1 : I.root (d + e * t) 2 = s1 at *
  have k1 : a + b * t + c * t ^ 2 ≠ 0 := by assumption
  have k2 : s1 ≠ 0 := fun h0 => ns1 (by rw [← hs1, h0]; ring)
  obtain rfl : d = s1 ^ 2 - (e * t) := by rw [hs1]; rational
  have k3 : a + b * t + c * t ^ 2 ≠ 0 := fun h0 => k1 (by
    rw [show a + b * t + c * t ^ 2 = (a + b * t + c * t ^ 2) * (1) by rational, h0, zero_mul])
  obtain ⟨w1, hw1⟩ : ∃ w, w = a + b * t + c * t ^ 2 := ⟨_, rfl⟩
  have k3w : w1 ≠ 0 := hw1 ▸ k3
  have e4 : a + b * t + c * t ^ 2 = w1 := by rational [hw1]
  have e4n : a + b * t + c * t ^ 2 ≠ 0 := by rw [e4]; exact k3w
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

theorem rubi01_02_01_02Rule054SqrtLinearOverQuadraticSubstitution_holds_real : rubi01_02_01_02Rule054SqrtLinearOverQuadraticSubstitution.HoldsForAllExponents .real := rubi01_02_01_02Rule054SqrtLinearOverQuadraticSubstitution_holds_of_laws InterpretationLaws.real .real

theorem rubi01_02_01_02Rule054SqrtLinearOverQuadraticSubstitution_holds_complex : rubi01_02_01_02Rule054SqrtLinearOverQuadraticSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_01_02Rule054SqrtLinearOverQuadraticSubstitution_holds_of_laws InterpretationLaws.complex .complex

theorem rubi01_02_01_02Rule057OneOverProductOfSqrtLinearAndQuadraticSubstitution_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_02_01_02Rule057OneOverProductOfSqrtLinearAndQuadraticSubstitution.conditions rubi01_02_01_02Rule057OneOverProductOfSqrtLinearAndQuadraticSubstitution.body rubi01_02_01_02Rule057OneOverProductOfSqrtLinearAndQuadraticSubstitution.result rubi01_02_01_02Rule057OneOverProductOfSqrtLinearAndQuadraticSubstitution.integrals
      rubi01_02_01_02Rule057OneOverProductOfSqrtLinearAndQuadraticSubstitution.substs := by
  refine L.substitution_holds_of_symbolic_derivative (derivative% (ruleForSubstitutionVariable rubi01_02_01_02Rule057OneOverProductOfSqrtLinearAndQuadraticSubstitution)) (derivative% (ruleForSubstitutedIntegrand rubi01_02_01_02Rule057OneOverProductOfSqrtLinearAndQuadraticSubstitution)) rfl rfl
    (by decide) fun env hc t hF hN => ?_
  simp only [rubi01_02_01_02Rule057OneOverProductOfSqrtLinearAndQuadraticSubstitution] at hc hF ⊢
  read_derived at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "a" = a, env "b" = b, env "c" = c at hc hF ⊢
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

theorem rubi01_02_01_02Rule057OneOverProductOfSqrtLinearAndQuadraticSubstitution_holds_real : rubi01_02_01_02Rule057OneOverProductOfSqrtLinearAndQuadraticSubstitution.HoldsForAllExponents .real := rubi01_02_01_02Rule057OneOverProductOfSqrtLinearAndQuadraticSubstitution_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_02Rule057OneOverProductOfSqrtLinearAndQuadraticSubstitution_holds_complex : rubi01_02_01_02Rule057OneOverProductOfSqrtLinearAndQuadraticSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_01_02Rule057OneOverProductOfSqrtLinearAndQuadraticSubstitution_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_01_02Version4_16Rule072SqrtLinearOverQuadraticSubstitution_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : InterpretationLawsNearPoint I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_02_01_02Version4_16Rule072SqrtLinearOverQuadraticSubstitution.conditions rubi01_02_01_02Version4_16Rule072SqrtLinearOverQuadraticSubstitution.body rubi01_02_01_02Version4_16Rule072SqrtLinearOverQuadraticSubstitution.result rubi01_02_01_02Version4_16Rule072SqrtLinearOverQuadraticSubstitution.integrals
      rubi01_02_01_02Version4_16Rule072SqrtLinearOverQuadraticSubstitution.substs := by
  refine L.substitution_holds_of_symbolic_derivative (derivative% (ruleForSubstitutionVariable rubi01_02_01_02Version4_16Rule072SqrtLinearOverQuadraticSubstitution)) (derivative% (ruleForSubstitutedIntegrand rubi01_02_01_02Version4_16Rule072SqrtLinearOverQuadraticSubstitution)) rfl rfl
    (by decide) fun env hc t hF hN => ?_
  simp only [rubi01_02_01_02Version4_16Rule072SqrtLinearOverQuadraticSubstitution] at hc hF ⊢
  read_derived at hc hF ⊢
  have ns1 : env "d" + env "e" * t ≠ 0 := O.linear_base_ne_zero_of_eventually_defined (f := fun v => env "d" + env "e" * v)
    (a := env "d") (b := env "e") (hN.mono fun v hv => by
      simp only [rubi01_02_01_02Version4_16Rule072SqrtLinearOverQuadraticSubstitution] at hv
      read_derived at hv
      tauto) (fun v => by ring) (by tauto)
  generalize env "d" = d, env "e" = e, env "a" = a, env "b" = b, env "c" = c at hc hF ns1 ⊢
  have c1 := hc
  split_hypotheses
  have ds1 : I.rootDefined (d + e * t) 2 := by assumption
  have hs1 := L.root_sq _ ds1
  generalize gs1 : I.root (d + e * t) 2 = s1 at *
  have k1 : a + b * t + c * t ^ 2 ≠ 0 := by assumption
  have k2 : s1 ≠ 0 := fun h0 => ns1 (by rw [← hs1, h0]; ring)
  obtain rfl : d = s1 ^ 2 - (e * t) := by rw [hs1]; rational
  have k3 : a + b * t + c * t ^ 2 ≠ 0 := fun h0 => k1 (by
    rw [show a + b * t + c * t ^ 2 = (a + b * t + c * t ^ 2) * (1) by rational, h0, zero_mul])
  obtain ⟨w1, hw1⟩ : ∃ w, w = a + b * t + c * t ^ 2 := ⟨_, rfl⟩
  have k3w : w1 ≠ 0 := hw1 ▸ k3
  have e4 : a + b * t + c * t ^ 2 = w1 := by rational [hw1]
  have e4n : a + b * t + c * t ^ 2 ≠ 0 := by rw [e4]; exact k3w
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

theorem rubi01_02_01_02Version4_16Rule072SqrtLinearOverQuadraticSubstitution_holds_real : rubi01_02_01_02Version4_16Rule072SqrtLinearOverQuadraticSubstitution.HoldsForAllExponents .real := rubi01_02_01_02Version4_16Rule072SqrtLinearOverQuadraticSubstitution_holds_of_laws InterpretationLaws.real .real

theorem rubi01_02_01_02Version4_16Rule072SqrtLinearOverQuadraticSubstitution_holds_complex : rubi01_02_01_02Version4_16Rule072SqrtLinearOverQuadraticSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_01_02Version4_16Rule072SqrtLinearOverQuadraticSubstitution_holds_of_laws InterpretationLaws.complex .complex

theorem rubi01_02_01_02Version4_16Rule073SqrtLinearOverQuadraticBinomialSubstitution_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : InterpretationLawsNearPoint I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_02_01_02Version4_16Rule073SqrtLinearOverQuadraticBinomialSubstitution.conditions rubi01_02_01_02Version4_16Rule073SqrtLinearOverQuadraticBinomialSubstitution.body rubi01_02_01_02Version4_16Rule073SqrtLinearOverQuadraticBinomialSubstitution.result rubi01_02_01_02Version4_16Rule073SqrtLinearOverQuadraticBinomialSubstitution.integrals
      rubi01_02_01_02Version4_16Rule073SqrtLinearOverQuadraticBinomialSubstitution.substs := by
  refine L.substitution_holds_of_symbolic_derivative (derivative% (ruleForSubstitutionVariable rubi01_02_01_02Version4_16Rule073SqrtLinearOverQuadraticBinomialSubstitution)) (derivative% (ruleForSubstitutedIntegrand rubi01_02_01_02Version4_16Rule073SqrtLinearOverQuadraticBinomialSubstitution)) rfl rfl
    (by decide) fun env hc t hF hN => ?_
  simp only [rubi01_02_01_02Version4_16Rule073SqrtLinearOverQuadraticBinomialSubstitution] at hc hF ⊢
  read_derived at hc hF ⊢
  have ns1 : env "d" + env "e" * t ≠ 0 := O.linear_base_ne_zero_of_eventually_defined (f := fun v => env "d" + env "e" * v)
    (a := env "d") (b := env "e") (hN.mono fun v hv => by
      simp only [rubi01_02_01_02Version4_16Rule073SqrtLinearOverQuadraticBinomialSubstitution] at hv
      read_derived at hv
      tauto) (fun v => by ring) (by tauto)
  generalize env "d" = d, env "e" = e, env "a" = a, env "c" = c at hc hF ns1 ⊢
  have c1 := hc
  split_hypotheses
  have ds1 : I.rootDefined (d + e * t) 2 := by assumption
  have hs1 := L.root_sq _ ds1
  generalize gs1 : I.root (d + e * t) 2 = s1 at *
  have k1 : a + c * t ^ 2 ≠ 0 := by assumption
  have k2 : s1 ≠ 0 := fun h0 => ns1 (by rw [← hs1, h0]; ring)
  obtain rfl : d = s1 ^ 2 - (e * t) := by rw [hs1]; rational
  have k3 : a + c * t ^ 2 ≠ 0 := fun h0 => k1 (by
    rw [show a + c * t ^ 2 = (a + c * t ^ 2) * (1) by rational, h0, zero_mul])
  obtain ⟨w1, hw1⟩ : ∃ w, w = a + c * t ^ 2 := ⟨_, rfl⟩
  have k3w : w1 ≠ 0 := hw1 ▸ k3
  have e4 : a + c * t ^ 2 = w1 := by rational [hw1]
  have e4n : a + c * t ^ 2 ≠ 0 := by rw [e4]; exact k3w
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

theorem rubi01_02_01_02Version4_16Rule073SqrtLinearOverQuadraticBinomialSubstitution_holds_real : rubi01_02_01_02Version4_16Rule073SqrtLinearOverQuadraticBinomialSubstitution.HoldsForAllExponents .real := rubi01_02_01_02Version4_16Rule073SqrtLinearOverQuadraticBinomialSubstitution_holds_of_laws InterpretationLaws.real .real

theorem rubi01_02_01_02Version4_16Rule073SqrtLinearOverQuadraticBinomialSubstitution_holds_complex : rubi01_02_01_02Version4_16Rule073SqrtLinearOverQuadraticBinomialSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_01_02Version4_16Rule073SqrtLinearOverQuadraticBinomialSubstitution_holds_of_laws InterpretationLaws.complex .complex

theorem rubi01_02_01_02Version4_16Rule080OneOverProductOfSqrtLinearAndQuadraticSubstitution_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_02_01_02Version4_16Rule080OneOverProductOfSqrtLinearAndQuadraticSubstitution.conditions rubi01_02_01_02Version4_16Rule080OneOverProductOfSqrtLinearAndQuadraticSubstitution.body rubi01_02_01_02Version4_16Rule080OneOverProductOfSqrtLinearAndQuadraticSubstitution.result rubi01_02_01_02Version4_16Rule080OneOverProductOfSqrtLinearAndQuadraticSubstitution.integrals
      rubi01_02_01_02Version4_16Rule080OneOverProductOfSqrtLinearAndQuadraticSubstitution.substs := by
  refine L.substitution_holds_of_symbolic_derivative (derivative% (ruleForSubstitutionVariable rubi01_02_01_02Version4_16Rule080OneOverProductOfSqrtLinearAndQuadraticSubstitution)) (derivative% (ruleForSubstitutedIntegrand rubi01_02_01_02Version4_16Rule080OneOverProductOfSqrtLinearAndQuadraticSubstitution)) rfl rfl
    (by decide) fun env hc t hF hN => ?_
  simp only [rubi01_02_01_02Version4_16Rule080OneOverProductOfSqrtLinearAndQuadraticSubstitution] at hc hF ⊢
  read_derived at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "a" = a, env "b" = b, env "c" = c at hc hF ⊢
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

theorem rubi01_02_01_02Version4_16Rule080OneOverProductOfSqrtLinearAndQuadraticSubstitution_holds_real : rubi01_02_01_02Version4_16Rule080OneOverProductOfSqrtLinearAndQuadraticSubstitution.HoldsForAllExponents .real := rubi01_02_01_02Version4_16Rule080OneOverProductOfSqrtLinearAndQuadraticSubstitution_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_02Version4_16Rule080OneOverProductOfSqrtLinearAndQuadraticSubstitution_holds_complex : rubi01_02_01_02Version4_16Rule080OneOverProductOfSqrtLinearAndQuadraticSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_01_02Version4_16Rule080OneOverProductOfSqrtLinearAndQuadraticSubstitution_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_01_02Version4_16Rule081OneOverProductOfSqrtLinearAndQuadraticBinomialSubstitution_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_02_01_02Version4_16Rule081OneOverProductOfSqrtLinearAndQuadraticBinomialSubstitution.conditions rubi01_02_01_02Version4_16Rule081OneOverProductOfSqrtLinearAndQuadraticBinomialSubstitution.body rubi01_02_01_02Version4_16Rule081OneOverProductOfSqrtLinearAndQuadraticBinomialSubstitution.result rubi01_02_01_02Version4_16Rule081OneOverProductOfSqrtLinearAndQuadraticBinomialSubstitution.integrals
      rubi01_02_01_02Version4_16Rule081OneOverProductOfSqrtLinearAndQuadraticBinomialSubstitution.substs := by
  refine L.substitution_holds_of_symbolic_derivative (derivative% (ruleForSubstitutionVariable rubi01_02_01_02Version4_16Rule081OneOverProductOfSqrtLinearAndQuadraticBinomialSubstitution)) (derivative% (ruleForSubstitutedIntegrand rubi01_02_01_02Version4_16Rule081OneOverProductOfSqrtLinearAndQuadraticBinomialSubstitution)) rfl rfl
    (by decide) fun env hc t hF hN => ?_
  simp only [rubi01_02_01_02Version4_16Rule081OneOverProductOfSqrtLinearAndQuadraticBinomialSubstitution] at hc hF ⊢
  read_derived at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "a" = a, env "c" = c at hc hF ⊢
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

theorem rubi01_02_01_02Version4_16Rule081OneOverProductOfSqrtLinearAndQuadraticBinomialSubstitution_holds_real : rubi01_02_01_02Version4_16Rule081OneOverProductOfSqrtLinearAndQuadraticBinomialSubstitution.HoldsForAllExponents .real := rubi01_02_01_02Version4_16Rule081OneOverProductOfSqrtLinearAndQuadraticBinomialSubstitution_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_02Version4_16Rule081OneOverProductOfSqrtLinearAndQuadraticBinomialSubstitution_holds_complex : rubi01_02_01_02Version4_16Rule081OneOverProductOfSqrtLinearAndQuadraticBinomialSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_01_02Version4_16Rule081OneOverProductOfSqrtLinearAndQuadraticBinomialSubstitution_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_01_02Rule062OneOverProductOfLinearAndSqrtQuadraticSubstitution_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_02_01_02Rule062OneOverProductOfLinearAndSqrtQuadraticSubstitution.conditions rubi01_02_01_02Rule062OneOverProductOfLinearAndSqrtQuadraticSubstitution.body rubi01_02_01_02Rule062OneOverProductOfLinearAndSqrtQuadraticSubstitution.result rubi01_02_01_02Rule062OneOverProductOfLinearAndSqrtQuadraticSubstitution.integrals
      rubi01_02_01_02Rule062OneOverProductOfLinearAndSqrtQuadraticSubstitution.substs := by
  refine L.substitution_holds_of_symbolic_derivative (derivative% (ruleForSubstitutionVariable rubi01_02_01_02Rule062OneOverProductOfLinearAndSqrtQuadraticSubstitution)) (derivative% (ruleForSubstitutedIntegrand rubi01_02_01_02Rule062OneOverProductOfLinearAndSqrtQuadraticSubstitution)) rfl rfl
    (by decide) fun env hc t hF hN => ?_
  simp only [rubi01_02_01_02Rule062OneOverProductOfLinearAndSqrtQuadraticSubstitution] at hc hF ⊢
  read_derived at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "a" = a, env "b" = b, env "c" = c at hc hF ⊢
  have c1 := hc
  split_hypotheses
  have ds1 : I.rootDefined (a + b * t + c * t ^ 2) 2 := by assumption
  have hs1 := L.root_sq _ ds1
  generalize gs1 : I.root (a + b * t + c * t ^ 2) 2 = s1 at *
  have k1 : (d + e * t) * s1 ≠ 0 := by assumption
  have k2 : s1 ≠ 0 := fun h0 => k1 (by
    rw [show (d + e * t) * s1 = (s1) * (d + e * t) by rational, h0, zero_mul])
  have ns1 : a + b * t + c * t ^ 2 ≠ 0 := by rw [← hs1]; exact pow_ne_zero 2 k2
  obtain rfl : a = s1 ^ 2 - (b * t + c * t ^ 2) := by rw [hs1]; rational
  have k3 : d + e * t ≠ 0 := fun h0 => k1 (by
    rw [show (d + e * t) * s1 = (d + e * t) * (s1) by rational, h0, zero_mul])
  obtain ⟨w1, hw1⟩ : ∃ w, w = d + e * t := ⟨_, rfl⟩
  have k3w : w1 ≠ 0 := hw1 ▸ k3
  have e4 : (d + e * t) * s1 = s1 * w1 := by rational [hw1]
  have e4n : (d + e * t) * s1 ≠ 0 := by rw [e4]; exact (mul_ne_zero k2 k3w)
  have e5 : s1 ≠ 0 := k2
  have k6 : -b ^ 2 - 4 * b * c * t - 4 * c ^ 2 * t ^ 2 + 4 * c * s1 ^ 2 ≠ 0 := fun h0 => c1 (by
    rw [show b ^ 2 + -1 * (4 * (s1 ^ 2 - (b * t + c * t ^ 2)) * c) = (-b ^ 2 - 4 * b * c * t - 4 * c ^ 2 * t ^ 2 +
        4 * c * s1 ^ 2) * (-1) by rational [hw1], h0, zero_mul])
  obtain ⟨w2, hw2⟩ : ∃ w, w = -b ^ 2 - 4 * b * c * t - 4 * c ^ 2 * t ^ 2 + 4 * c * s1 ^ 2 := ⟨_, rfl⟩
  have k6w : w2 ≠ 0 := hw2 ▸ k6
  have e7 : 4 * c * d ^ 2 + -1 * 4 * b * d * e + 4 * (s1 ^ 2 - (b * t + c * t ^ 2)) * e ^ 2 + -1 * ((2 * (s1 ^ 2 -
      (b * t + c * t ^ 2)) * e + -1 * b * d + -1 * (2 * c * d + -1 * b * e) * t) * s1⁻¹) ^ 2 = (w1 ^ 2 * w2) / (s1
      ^ 2) := by
    rational [hw1, hw2]
  have e7n : 4 * c * d ^ 2 + -1 * 4 * b * d * e + 4 * (s1 ^ 2 - (b * t + c * t ^ 2)) * e ^ 2 + -1 * ((2 * (s1 ^ 2 -
      (b * t + c * t ^ 2)) * e + -1 * b * d + -1 * (2 * c * d + -1 * b * e) * t) * s1⁻¹) ^ 2 ≠ 0 := by
    rw [e7]; exact (div_ne_zero (mul_ne_zero (pow_ne_zero 2 k3w) k6w) (pow_ne_zero 2 k2))
  substitution_goals [e4, e7] [← hs1]
  all_goals rational [hw1, hw2]

theorem rubi01_02_01_02Rule062OneOverProductOfLinearAndSqrtQuadraticSubstitution_holds_real : rubi01_02_01_02Rule062OneOverProductOfLinearAndSqrtQuadraticSubstitution.HoldsForAllExponents .real := rubi01_02_01_02Rule062OneOverProductOfLinearAndSqrtQuadraticSubstitution_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_02Rule062OneOverProductOfLinearAndSqrtQuadraticSubstitution_holds_complex : rubi01_02_01_02Rule062OneOverProductOfLinearAndSqrtQuadraticSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_01_02Rule062OneOverProductOfLinearAndSqrtQuadraticSubstitution_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_01_02Rule040OneOverProductOfSqrtLinearAndSqrtQuadraticSubstitution_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_02_01_02Rule040OneOverProductOfSqrtLinearAndSqrtQuadraticSubstitution.conditions rubi01_02_01_02Rule040OneOverProductOfSqrtLinearAndSqrtQuadraticSubstitution.body rubi01_02_01_02Rule040OneOverProductOfSqrtLinearAndSqrtQuadraticSubstitution.result rubi01_02_01_02Rule040OneOverProductOfSqrtLinearAndSqrtQuadraticSubstitution.integrals
      rubi01_02_01_02Rule040OneOverProductOfSqrtLinearAndSqrtQuadraticSubstitution.substs := by
  refine L.substitution_holds_of_symbolic_derivative (derivative% (ruleForSubstitutionVariable rubi01_02_01_02Rule040OneOverProductOfSqrtLinearAndSqrtQuadraticSubstitution)) (derivative% (ruleForSubstitutedIntegrand rubi01_02_01_02Rule040OneOverProductOfSqrtLinearAndSqrtQuadraticSubstitution)) rfl rfl
    (by decide) fun env hc t hF hN => ?_
  simp only [rubi01_02_01_02Rule040OneOverProductOfSqrtLinearAndSqrtQuadraticSubstitution] at hc hF ⊢
  read_derived at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "a" = a, env "b" = b, env "c" = c at hc hF ⊢
  obtain ⟨c1, c2, c3⟩ := hc
  split_hypotheses
  have ds1 : I.rootDefined (d + e * t) 2 := by assumption
  have hs1 := L.root_sq _ ds1
  generalize gs1 : I.root (d + e * t) 2 = s1 at *
  have ds2 : I.rootDefined (a + b * t + c * t ^ 2) 2 := by assumption
  have hs2 := L.root_sq _ ds2
  generalize gs2 : I.root (a + b * t + c * t ^ 2) 2 = s2 at *
  have k1 : s1 * s2 ≠ 0 := by assumption
  have k2 : s1 ≠ 0 := fun h0 => k1 (by
    rw [show s1 * s2 = (s1) * (s2) by rational, h0, zero_mul])
  have ns1 : d + e * t ≠ 0 := by rw [← hs1]; exact pow_ne_zero 2 k2
  have k3 : s2 ≠ 0 := fun h0 => k1 (by
    rw [show s1 * s2 = (s2) * (s1) by rational, h0, zero_mul])
  have ns2 : a + b * t + c * t ^ 2 ≠ 0 := by rw [← hs2]; exact pow_ne_zero 2 k3
  have k4 : e ≠ 0 := fun h0 => c2 (by
    rw [show e = (e) * (1) by rational, h0, zero_mul])
  obtain rfl : a = (b * d * e - c * d ^ 2) / (e ^ 2) := (eq_div_iff (pow_ne_zero 2 k4)).2 (by linear_combination c1)
  obtain rfl : d = s1 ^ 2 - (e * t) := by rw [hs1]; rational
  obtain rfl : b = (s2 ^ 2 * (e ^ 2) - (2 * c * e * s1 ^ 2 * t - c * s1 ^ 4)) / (e * s1 ^ 2) := by
    rw [eq_div_iff (mul_ne_zero k4 (pow_ne_zero 2 k2)), hs2]; rational
  have e5 : s1 * s2 ≠ 0 := (mul_ne_zero k2 k3)
  have e6 : s1 ≠ 0 := k2
  have k7 : c ≠ 0 := fun h0 => c3 (by
    rw [show c = (c) * (1) by rational, h0, zero_mul])
  have e8 : 2 * c * (s1 ^ 2 - (e * t)) + -1 * ((s2 ^ 2 * (e ^ 2) - (2 * c * e * s1 ^ 2 * t - c * s1 ^ 4)) / (e * s1
      ^ 2)) * e + e ^ 2 * (s2 * s1⁻¹) ^ 2 = c * s1 ^ 2 := by
    rational
  have e8n : 2 * c * (s1 ^ 2 - (e * t)) + -1 * ((s2 ^ 2 * (e ^ 2) - (2 * c * e * s1 ^ 2 * t - c * s1 ^ 4)) / (e *
      s1 ^ 2)) * e + e ^ 2 * (s2 * s1⁻¹) ^ 2 ≠ 0 := by
    rw [e8]; exact (mul_ne_zero k7 (pow_ne_zero 2 k2))
  substitution_goals [e8] [← hs1, ← hs2]
  all_goals rational

theorem rubi01_02_01_02Rule040OneOverProductOfSqrtLinearAndSqrtQuadraticSubstitution_holds_real : rubi01_02_01_02Rule040OneOverProductOfSqrtLinearAndSqrtQuadraticSubstitution.HoldsForAllExponents .real := rubi01_02_01_02Rule040OneOverProductOfSqrtLinearAndSqrtQuadraticSubstitution_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_02Rule040OneOverProductOfSqrtLinearAndSqrtQuadraticSubstitution_holds_complex : rubi01_02_01_02Rule040OneOverProductOfSqrtLinearAndSqrtQuadraticSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_01_02Rule040OneOverProductOfSqrtLinearAndSqrtQuadraticSubstitution_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_01_02Version4_16Rule033OneOverProductOfSqrtLinearAndSqrtQuadraticSubstitution_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_02_01_02Version4_16Rule033OneOverProductOfSqrtLinearAndSqrtQuadraticSubstitution.conditions rubi01_02_01_02Version4_16Rule033OneOverProductOfSqrtLinearAndSqrtQuadraticSubstitution.body rubi01_02_01_02Version4_16Rule033OneOverProductOfSqrtLinearAndSqrtQuadraticSubstitution.result rubi01_02_01_02Version4_16Rule033OneOverProductOfSqrtLinearAndSqrtQuadraticSubstitution.integrals
      rubi01_02_01_02Version4_16Rule033OneOverProductOfSqrtLinearAndSqrtQuadraticSubstitution.substs := by
  refine L.substitution_holds_of_symbolic_derivative (derivative% (ruleForSubstitutionVariable rubi01_02_01_02Version4_16Rule033OneOverProductOfSqrtLinearAndSqrtQuadraticSubstitution)) (derivative% (ruleForSubstitutedIntegrand rubi01_02_01_02Version4_16Rule033OneOverProductOfSqrtLinearAndSqrtQuadraticSubstitution)) rfl rfl
    (by decide) fun env hc t hF hN => ?_
  simp only [rubi01_02_01_02Version4_16Rule033OneOverProductOfSqrtLinearAndSqrtQuadraticSubstitution] at hc hF ⊢
  read_derived at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "a" = a, env "b" = b, env "c" = c at hc hF ⊢
  obtain ⟨c1, c2, c3⟩ := hc
  split_hypotheses
  have ds1 : I.rootDefined (d + e * t) 2 := by assumption
  have hs1 := L.root_sq _ ds1
  generalize gs1 : I.root (d + e * t) 2 = s1 at *
  have ds2 : I.rootDefined (a + b * t + c * t ^ 2) 2 := by assumption
  have hs2 := L.root_sq _ ds2
  generalize gs2 : I.root (a + b * t + c * t ^ 2) 2 = s2 at *
  have k1 : s1 * s2 ≠ 0 := by assumption
  have k2 : s1 ≠ 0 := fun h0 => k1 (by
    rw [show s1 * s2 = (s1) * (s2) by rational, h0, zero_mul])
  have ns1 : d + e * t ≠ 0 := by rw [← hs1]; exact pow_ne_zero 2 k2
  have k3 : s2 ≠ 0 := fun h0 => k1 (by
    rw [show s1 * s2 = (s2) * (s1) by rational, h0, zero_mul])
  have ns2 : a + b * t + c * t ^ 2 ≠ 0 := by rw [← hs2]; exact pow_ne_zero 2 k3
  have k4 : e ≠ 0 := fun h0 => c2 (by
    rw [show e = (e) * (1) by rational, h0, zero_mul])
  obtain rfl : a = (b * d * e - c * d ^ 2) / (e ^ 2) := (eq_div_iff (pow_ne_zero 2 k4)).2 (by linear_combination c1)
  obtain rfl : d = s1 ^ 2 - (e * t) := by rw [hs1]; rational
  obtain rfl : b = (s2 ^ 2 * (e ^ 2) - (2 * c * e * s1 ^ 2 * t - c * s1 ^ 4)) / (e * s1 ^ 2) := by
    rw [eq_div_iff (mul_ne_zero k4 (pow_ne_zero 2 k2)), hs2]; rational
  have e5 : s1 * s2 ≠ 0 := (mul_ne_zero k2 k3)
  have e6 : s1 ≠ 0 := k2
  have k7 : c ≠ 0 := fun h0 => c3 (by
    rw [show c = (c) * (1) by rational, h0, zero_mul])
  have e8 : 2 * c * (s1 ^ 2 - (e * t)) + -1 * ((s2 ^ 2 * (e ^ 2) - (2 * c * e * s1 ^ 2 * t - c * s1 ^ 4)) / (e * s1
      ^ 2)) * e + e ^ 2 * (s2 * s1⁻¹) ^ 2 = c * s1 ^ 2 := by
    rational
  have e8n : 2 * c * (s1 ^ 2 - (e * t)) + -1 * ((s2 ^ 2 * (e ^ 2) - (2 * c * e * s1 ^ 2 * t - c * s1 ^ 4)) / (e *
      s1 ^ 2)) * e + e ^ 2 * (s2 * s1⁻¹) ^ 2 ≠ 0 := by
    rw [e8]; exact (mul_ne_zero k7 (pow_ne_zero 2 k2))
  substitution_goals [e8] [← hs1, ← hs2]
  all_goals rational

theorem rubi01_02_01_02Version4_16Rule033OneOverProductOfSqrtLinearAndSqrtQuadraticSubstitution_holds_real : rubi01_02_01_02Version4_16Rule033OneOverProductOfSqrtLinearAndSqrtQuadraticSubstitution.HoldsForAllExponents .real := rubi01_02_01_02Version4_16Rule033OneOverProductOfSqrtLinearAndSqrtQuadraticSubstitution_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_02Version4_16Rule033OneOverProductOfSqrtLinearAndSqrtQuadraticSubstitution_holds_complex : rubi01_02_01_02Version4_16Rule033OneOverProductOfSqrtLinearAndSqrtQuadraticSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_01_02Version4_16Rule033OneOverProductOfSqrtLinearAndSqrtQuadraticSubstitution_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_01_02Rule016OneOverProductOfLinearAndSqrtQuadraticSubstitution_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_02_01_02Rule016OneOverProductOfLinearAndSqrtQuadraticSubstitution.conditions rubi01_02_01_02Rule016OneOverProductOfLinearAndSqrtQuadraticSubstitution.body rubi01_02_01_02Rule016OneOverProductOfLinearAndSqrtQuadraticSubstitution.result rubi01_02_01_02Rule016OneOverProductOfLinearAndSqrtQuadraticSubstitution.integrals
      rubi01_02_01_02Rule016OneOverProductOfLinearAndSqrtQuadraticSubstitution.substs := by
  refine L.substitution_holds_of_symbolic_derivative (derivative% (ruleForSubstitutionVariable rubi01_02_01_02Rule016OneOverProductOfLinearAndSqrtQuadraticSubstitution)) (derivative% (ruleForSubstitutedIntegrand rubi01_02_01_02Rule016OneOverProductOfLinearAndSqrtQuadraticSubstitution)) rfl rfl
    (by decide) fun env hc t hF hN => ?_
  simp only [rubi01_02_01_02Rule016OneOverProductOfLinearAndSqrtQuadraticSubstitution] at hc hF ⊢
  read_derived at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "a" = a, env "b" = b, env "c" = c at hc hF ⊢
  obtain ⟨c1, c2, c3⟩ := hc
  split_hypotheses
  have ds1 : I.rootDefined (a + b * t + c * t ^ 2) 2 := by assumption
  have hs1 := L.root_sq _ ds1
  generalize gs1 : I.root (a + b * t + c * t ^ 2) 2 = s1 at *
  have k1 : (d + e * t) * s1 ≠ 0 := by assumption
  have k2 : s1 ≠ 0 := fun h0 => k1 (by
    rw [show (d + e * t) * s1 = (s1) * (d + e * t) by rational, h0, zero_mul])
  have ns1 : a + b * t + c * t ^ 2 ≠ 0 := by rw [← hs1]; exact pow_ne_zero 2 k2
  have k3 : e ≠ 0 := fun h0 => c2 (by
    rw [show e = (e) * (1) by rational, h0, zero_mul])
  obtain rfl : b = (-2 * c * d) / ((-1) * e) := (eq_div_iff (mul_ne_zero (by norm_num) k3)).2 (by
      linear_combination c1)
  obtain rfl : a = s1 ^ 2 - ((2 * c * d * t + c * e * t ^ 2) / e) := by rw [hs1]; rational
  have k4 : d + e * t ≠ 0 := fun h0 => k1 (by
    rw [show (d + e * t) * s1 = (d + e * t) * (s1) by rational, h0, zero_mul])
  obtain ⟨w1, hw1⟩ : ∃ w, w = d + e * t := ⟨_, rfl⟩
  have k4w : w1 ≠ 0 := hw1 ▸ k4
  have e5 : (d + e * t) * s1 = s1 * w1 := by rational [hw1]
  have e5n : (d + e * t) * s1 ≠ 0 := by rw [e5]; exact (mul_ne_zero k2 k4w)
  have k6 : c ≠ 0 := fun h0 => c3 (by
    rw [show c = (c) * (1) by rational [hw1], h0, zero_mul])
  have e7 : ((-2 * c * d) / ((-1) * e)) ^ 2 * e + -1 * 4 * (s1 ^ 2 - ((2 * c * d * t + c * e * t ^ 2) / e)) * c * e
      + 4 * c * e * s1 ^ 2 = (4 * (c ^ 2 * w1 ^ 2)) / (e) := by
    rational [hw1]
  have e7n : ((-2 * c * d) / ((-1) * e)) ^ 2 * e + -1 * 4 * (s1 ^ 2 - ((2 * c * d * t + c * e * t ^ 2) / e)) * c *
      e + 4 * c * e * s1 ^ 2 ≠ 0 := by
    rw [e7]; exact (div_ne_zero (mul_ne_zero (by norm_num) (mul_ne_zero (pow_ne_zero 2 k6) (pow_ne_zero 2 k4w))) k3)
  substitution_goals [e5, e7] [← hs1]
  all_goals rational [hw1]

theorem rubi01_02_01_02Rule016OneOverProductOfLinearAndSqrtQuadraticSubstitution_holds_real : rubi01_02_01_02Rule016OneOverProductOfLinearAndSqrtQuadraticSubstitution.HoldsForAllExponents .real := rubi01_02_01_02Rule016OneOverProductOfLinearAndSqrtQuadraticSubstitution_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_02Rule016OneOverProductOfLinearAndSqrtQuadraticSubstitution_holds_complex : rubi01_02_01_02Rule016OneOverProductOfLinearAndSqrtQuadraticSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_01_02Rule016OneOverProductOfLinearAndSqrtQuadraticSubstitution_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_01_02Version4_16Rule061OneOverProductOfLinearAndSqrtQuadraticSubstitution_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_02_01_02Version4_16Rule061OneOverProductOfLinearAndSqrtQuadraticSubstitution.conditions rubi01_02_01_02Version4_16Rule061OneOverProductOfLinearAndSqrtQuadraticSubstitution.body rubi01_02_01_02Version4_16Rule061OneOverProductOfLinearAndSqrtQuadraticSubstitution.result rubi01_02_01_02Version4_16Rule061OneOverProductOfLinearAndSqrtQuadraticSubstitution.integrals
      rubi01_02_01_02Version4_16Rule061OneOverProductOfLinearAndSqrtQuadraticSubstitution.substs := by
  refine L.substitution_holds_of_symbolic_derivative (derivative% (ruleForSubstitutionVariable rubi01_02_01_02Version4_16Rule061OneOverProductOfLinearAndSqrtQuadraticSubstitution)) (derivative% (ruleForSubstitutedIntegrand rubi01_02_01_02Version4_16Rule061OneOverProductOfLinearAndSqrtQuadraticSubstitution)) rfl rfl
    (by decide) fun env hc t hF hN => ?_
  simp only [rubi01_02_01_02Version4_16Rule061OneOverProductOfLinearAndSqrtQuadraticSubstitution] at hc hF ⊢
  read_derived at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "a" = a, env "b" = b, env "c" = c at hc hF ⊢
  obtain ⟨c1, c2, c3⟩ := hc
  split_hypotheses
  have ds1 : I.rootDefined (a + b * t + c * t ^ 2) 2 := by assumption
  have hs1 := L.root_sq _ ds1
  generalize gs1 : I.root (a + b * t + c * t ^ 2) 2 = s1 at *
  have k1 : (d + e * t) * s1 ≠ 0 := by assumption
  have k2 : s1 ≠ 0 := fun h0 => k1 (by
    rw [show (d + e * t) * s1 = (s1) * (d + e * t) by rational, h0, zero_mul])
  have ns1 : a + b * t + c * t ^ 2 ≠ 0 := by rw [← hs1]; exact pow_ne_zero 2 k2
  have k3 : e ≠ 0 := fun h0 => c2 (by
    rw [show e = (e) * (1) by rational, h0, zero_mul])
  obtain rfl : b = (-2 * c * d) / ((-1) * e) := (eq_div_iff (mul_ne_zero (by norm_num) k3)).2 (by
      linear_combination c1)
  obtain rfl : a = s1 ^ 2 - ((2 * c * d * t + c * e * t ^ 2) / e) := by rw [hs1]; rational
  have k4 : d + e * t ≠ 0 := fun h0 => k1 (by
    rw [show (d + e * t) * s1 = (d + e * t) * (s1) by rational, h0, zero_mul])
  obtain ⟨w1, hw1⟩ : ∃ w, w = d + e * t := ⟨_, rfl⟩
  have k4w : w1 ≠ 0 := hw1 ▸ k4
  have e5 : (d + e * t) * s1 = s1 * w1 := by rational [hw1]
  have e5n : (d + e * t) * s1 ≠ 0 := by rw [e5]; exact (mul_ne_zero k2 k4w)
  have k6 : c ≠ 0 := fun h0 => c3 (by
    rw [show c = (c) * (1) by rational [hw1], h0, zero_mul])
  have e7 : ((-2 * c * d) / ((-1) * e)) ^ 2 * e + -1 * 4 * (s1 ^ 2 - ((2 * c * d * t + c * e * t ^ 2) / e)) * c * e
      + 4 * c * e * s1 ^ 2 = (4 * (c ^ 2 * w1 ^ 2)) / (e) := by
    rational [hw1]
  have e7n : ((-2 * c * d) / ((-1) * e)) ^ 2 * e + -1 * 4 * (s1 ^ 2 - ((2 * c * d * t + c * e * t ^ 2) / e)) * c *
      e + 4 * c * e * s1 ^ 2 ≠ 0 := by
    rw [e7]; exact (div_ne_zero (mul_ne_zero (by norm_num) (mul_ne_zero (pow_ne_zero 2 k6) (pow_ne_zero 2 k4w))) k3)
  substitution_goals [e5, e7] [← hs1]
  all_goals rational [hw1]

theorem rubi01_02_01_02Version4_16Rule061OneOverProductOfLinearAndSqrtQuadraticSubstitution_holds_real : rubi01_02_01_02Version4_16Rule061OneOverProductOfLinearAndSqrtQuadraticSubstitution.HoldsForAllExponents .real := rubi01_02_01_02Version4_16Rule061OneOverProductOfLinearAndSqrtQuadraticSubstitution_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_02Version4_16Rule061OneOverProductOfLinearAndSqrtQuadraticSubstitution_holds_complex : rubi01_02_01_02Version4_16Rule061OneOverProductOfLinearAndSqrtQuadraticSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_01_02Version4_16Rule061OneOverProductOfLinearAndSqrtQuadraticSubstitution_holds_of_laws InterpretationLaws.complex

end OSR.Rubi
