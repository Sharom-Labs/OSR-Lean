module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_01.StatedRules002To033
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.DerivedSubstitution
import OSR.Toolkit.SubstitutionDomain

/-! # Section 1.1.2.1: substitutions with square roots -/

@[expose] public section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_02_01Rule018OneOverSqrtQuadraticBinomialSubstitutionCopyFrom01_01_03_01_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_01_02_01Rule018OneOverSqrtQuadraticBinomialSubstitutionCopyFrom01_01_03_01.conditions rubi01_01_02_01Rule018OneOverSqrtQuadraticBinomialSubstitutionCopyFrom01_01_03_01.body rubi01_01_02_01Rule018OneOverSqrtQuadraticBinomialSubstitutionCopyFrom01_01_03_01.result rubi01_01_02_01Rule018OneOverSqrtQuadraticBinomialSubstitutionCopyFrom01_01_03_01.integrals
      rubi01_01_02_01Rule018OneOverSqrtQuadraticBinomialSubstitutionCopyFrom01_01_03_01.substs := by
  refine L.substitution_holds_of_symbolicDerivative_without_factor (derivative% (ruleForSubstitutionVariable rubi01_01_02_01Rule018OneOverSqrtQuadraticBinomialSubstitutionCopyFrom01_01_03_01)) (derivative% (ruleForSubstitutedIntegrand rubi01_01_02_01Rule018OneOverSqrtQuadraticBinomialSubstitutionCopyFrom01_01_03_01)) rfl rfl
    (by decide) fun env hc t hF hN => ?_
  simp only [rubi01_01_02_01Rule018OneOverSqrtQuadraticBinomialSubstitutionCopyFrom01_01_03_01] at hc hF ⊢
  read_derived at hc hF ⊢
  generalize env "a" = a, env "b" = b at hc hF ⊢
  have c1 := hc
  split_hypotheses
  have ds1 : I.rootDefined (a + b * t ^ 2) 2 := by assumption
  have hs1 := L.root_sq _ ds1
  generalize gs1 : I.root (a + b * t ^ 2) 2 = s1 at *
  have k1 : s1 ≠ 0 := by assumption
  have k2 : s1 ≠ 0 := fun h0 => k1 (by
    rw [show s1 = (s1) * (1) by rational, h0, zero_mul])
  have ns1 : a + b * t ^ 2 ≠ 0 := by rw [← hs1]; exact pow_ne_zero 2 k2
  obtain rfl : a = s1 ^ 2 - (b * t ^ 2) := by rw [hs1]; rational
  have e3 : s1 ≠ 0 := k2
  have k4 : -b * t ^ 2 + s1 ^ 2 ≠ 0 := fun h0 => c1 (by
    rw [show s1 ^ 2 - (b * t ^ 2) = (-b * t ^ 2 + s1 ^ 2) * (1) by rational, h0, zero_mul])
  obtain ⟨w1, hw1⟩ : ∃ w, w = -b * t ^ 2 + s1 ^ 2 := ⟨_, rfl⟩
  have k4w : w1 ≠ 0 := hw1 ▸ k4
  have e5 : 1 + -1 * b * (t * s1⁻¹) ^ 2 = (w1) / (s1 ^ 2) := by rational [hw1]
  have e5n : 1 + -1 * b * (t * s1⁻¹) ^ 2 ≠ 0 := by rw [e5]; exact (div_ne_zero k4w (pow_ne_zero 2 k2))
  substitution_goals [e5] [← hs1]
  all_goals rational [hw1]

theorem rubi01_01_02_01Rule018OneOverSqrtQuadraticBinomialSubstitutionCopyFrom01_01_03_01_holds_real : rubi01_01_02_01Rule018OneOverSqrtQuadraticBinomialSubstitutionCopyFrom01_01_03_01.HoldsForAllExponents .real := rubi01_01_02_01Rule018OneOverSqrtQuadraticBinomialSubstitutionCopyFrom01_01_03_01_holds_of_laws InterpretationLaws.real

theorem rubi01_01_02_01Rule018OneOverSqrtQuadraticBinomialSubstitutionCopyFrom01_01_03_01_holds_off_all_cuts : rubi01_01_02_01Rule018OneOverSqrtQuadraticBinomialSubstitutionCopyFrom01_01_03_01.HoldsOffAllCuts .complex := rubi01_01_02_01Rule018OneOverSqrtQuadraticBinomialSubstitutionCopyFrom01_01_03_01_holds_of_laws InterpretationLaws.complex

theorem rubi01_01_02_01Rule018OneOverSqrtQuadraticBinomialSubstitutionCopyFrom01_01_03_01_holds_complex : rubi01_01_02_01Rule018OneOverSqrtQuadraticBinomialSubstitutionCopyFrom01_01_03_01.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi01_01_02_01Rule018OneOverSqrtQuadraticBinomialSubstitutionCopyFrom01_01_03_01_holds_off_all_cuts

end OSR.Rubi
