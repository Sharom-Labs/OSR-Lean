module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_01_03.StatedRules025To056WithPowersOfLinear
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.DerivedSubstitution
import OSR.Toolkit.FractionalRoots
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-! # Section 1.1.1.3: substitutions with cube and fourth roots -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
open OSR.Toolkit OSR.Rubi.Stated.Common
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_01_03Version4_16Rule032OneOverProductOfLinearAndSqrtLinearAndFourthRootOfLinearSubstitution_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_01_01_03Version4_16Rule032OneOverProductOfLinearAndSqrtLinearAndFourthRootOfLinearSubstitution.conditions rubi01_01_01_03Version4_16Rule032OneOverProductOfLinearAndSqrtLinearAndFourthRootOfLinearSubstitution.body rubi01_01_01_03Version4_16Rule032OneOverProductOfLinearAndSqrtLinearAndFourthRootOfLinearSubstitution.result rubi01_01_01_03Version4_16Rule032OneOverProductOfLinearAndSqrtLinearAndFourthRootOfLinearSubstitution.integrals
      rubi01_01_01_03Version4_16Rule032OneOverProductOfLinearAndSqrtLinearAndFourthRootOfLinearSubstitution.substs := by
  refine L.substitution_holds_of_symbolic_derivative (derivative% (ruleForSubstitutionVariable rubi01_01_01_03Version4_16Rule032OneOverProductOfLinearAndSqrtLinearAndFourthRootOfLinearSubstitution)) (derivative% (ruleForSubstitutedIntegrand rubi01_01_01_03Version4_16Rule032OneOverProductOfLinearAndSqrtLinearAndFourthRootOfLinearSubstitution)) rfl rfl
    (by decide) fun env hc t hF hN => ?_
  simp only [rubi01_01_01_03Version4_16Rule032OneOverProductOfLinearAndSqrtLinearAndFourthRootOfLinearSubstitution] at hc hF ⊢
  read_derived at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at hc hF ⊢
  obtain ⟨⟨r1, h1⟩, h0⟩ := hF
  obtain ⟨h2, h3, s0, u0, h4⟩ := L.pow_eq_unit_fraction_pow_zpow (q := 1 * 4⁻¹) 4 1 1 0 (InterpretationLaws.of_int_or_of_not_dvd 1 4 (by decide) (by norm_num) h1)
    (by norm_num) (by norm_num) (by norm_num)
  have h5 := L.root_sq _ r1
  rw [L.pow_pred h2]
  simp only [h3] at h0 ⊢
  generalize P.pow (e + f * t) (1 * 4⁻¹) = s at *
  obtain ⟨⟨a0, r0⟩, -⟩ := (mul_ne_zero_iff.1 h0).imp_left mul_ne_zero_iff.1
  have e1 : c + -1 * d * e * f⁻¹ + d * (e + f * t) * f⁻¹ = c + d * t := by field_simp; ring
  have e2 : b * e + -1 * a * f + -1 * b * (e + f * t) = -f * (a + b * t) := by ring
  have e3 : c + d * t ≠ 0 := by rw [← h5]; exact pow_ne_zero 2 r0
  rw [e1, e2]
  refine ⟨.inr h2, ⟨⟨⟨⟨hc, hc⟩, r1⟩, mul_ne_zero (mul_ne_zero (neg_ne_zero.2 hc) a0) r0⟩, e3⟩, ?_⟩
  rw [← h3]
  field_simp


theorem rubi01_01_01_03Rule035OneOverProductOfLinearAndSqrtLinearAndFourthRootOfLinearSubstitution_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_01_01_03Rule035OneOverProductOfLinearAndSqrtLinearAndFourthRootOfLinearSubstitution.conditions rubi01_01_01_03Rule035OneOverProductOfLinearAndSqrtLinearAndFourthRootOfLinearSubstitution.body rubi01_01_01_03Rule035OneOverProductOfLinearAndSqrtLinearAndFourthRootOfLinearSubstitution.result rubi01_01_01_03Rule035OneOverProductOfLinearAndSqrtLinearAndFourthRootOfLinearSubstitution.integrals
      rubi01_01_01_03Rule035OneOverProductOfLinearAndSqrtLinearAndFourthRootOfLinearSubstitution.substs := by
  refine L.substitution_holds_of_symbolic_derivative (derivative% (ruleForSubstitutionVariable rubi01_01_01_03Rule035OneOverProductOfLinearAndSqrtLinearAndFourthRootOfLinearSubstitution)) (derivative% (ruleForSubstitutedIntegrand rubi01_01_01_03Rule035OneOverProductOfLinearAndSqrtLinearAndFourthRootOfLinearSubstitution)) rfl rfl
    (by decide) fun env hc t hF hN => ?_
  simp only [rubi01_01_01_03Rule035OneOverProductOfLinearAndSqrtLinearAndFourthRootOfLinearSubstitution] at hc hF ⊢
  read_derived at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at hc hF ⊢
  obtain ⟨⟨r1, h1⟩, h0⟩ := hF
  obtain ⟨h2, h3, s0, u0, h4⟩ := L.pow_eq_unit_fraction_pow_zpow (q := 1 * 4⁻¹) 4 1 1 0 (InterpretationLaws.of_int_or_of_not_dvd 1 4 (by decide) (by norm_num) h1)
    (by norm_num) (by norm_num) (by norm_num)
  have h5 := L.root_sq _ r1
  rw [L.pow_pred h2]
  simp only [h3] at h0 ⊢
  generalize P.pow (e + f * t) (1 * 4⁻¹) = s at *
  obtain ⟨⟨a0, r0⟩, -⟩ := (mul_ne_zero_iff.1 h0).imp_left mul_ne_zero_iff.1
  have e1 : c + -1 * d * e * f⁻¹ + d * (e + f * t) * f⁻¹ = c + d * t := by field_simp; ring
  have e2 : b * e + -1 * a * f + -1 * b * (e + f * t) = -f * (a + b * t) := by ring
  have e3 : c + d * t ≠ 0 := by rw [← h5]; exact pow_ne_zero 2 r0
  rw [e1, e2]
  refine ⟨.inr h2, ⟨⟨⟨⟨hc, hc⟩, r1⟩, mul_ne_zero (mul_ne_zero (neg_ne_zero.2 hc) a0) r0⟩, e3⟩, ?_⟩
  rw [← h3]
  field_simp


theorem rubi01_01_01_03Version4_16Rule034OneOverProductOfLinearAndSqrtLinearAndLinearToThreeFourthsSubstitution_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_01_01_03Version4_16Rule034OneOverProductOfLinearAndSqrtLinearAndLinearToThreeFourthsSubstitution.conditions rubi01_01_01_03Version4_16Rule034OneOverProductOfLinearAndSqrtLinearAndLinearToThreeFourthsSubstitution.body rubi01_01_01_03Version4_16Rule034OneOverProductOfLinearAndSqrtLinearAndLinearToThreeFourthsSubstitution.result rubi01_01_01_03Version4_16Rule034OneOverProductOfLinearAndSqrtLinearAndLinearToThreeFourthsSubstitution.integrals
      rubi01_01_01_03Version4_16Rule034OneOverProductOfLinearAndSqrtLinearAndLinearToThreeFourthsSubstitution.substs := by
  refine L.substitution_holds_of_symbolic_derivative (derivative% (ruleForSubstitutionVariable rubi01_01_01_03Version4_16Rule034OneOverProductOfLinearAndSqrtLinearAndLinearToThreeFourthsSubstitution)) (derivative% (ruleForSubstitutedIntegrand rubi01_01_01_03Version4_16Rule034OneOverProductOfLinearAndSqrtLinearAndLinearToThreeFourthsSubstitution)) rfl rfl
    (by decide) fun env hc t hF hN => ?_
  simp only [rubi01_01_01_03Version4_16Rule034OneOverProductOfLinearAndSqrtLinearAndLinearToThreeFourthsSubstitution] at hc hF ⊢
  read_derived at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at hc hF ⊢
  obtain ⟨⟨r1, h1⟩, h0⟩ := hF
  obtain ⟨h2, h3, s0, u0, h4⟩ := L.pow_eq_unit_fraction_pow_zpow (q := 1 * 4⁻¹) 4 3 3 (-2) (InterpretationLaws.of_int_or_of_not_dvd 3 4 (by decide) (by norm_num) h1)
    (by norm_num) (by norm_num) (by norm_num)
  have h5 := L.root_sq _ r1
  rw [L.pow_pred h2]
  simp only [h4, h3] at h0 ⊢
  generalize P.pow (e + f * t) (1 * 4⁻¹) = s at *
  obtain ⟨⟨a0, r0⟩, -⟩ := (mul_ne_zero_iff.1 h0).imp_left mul_ne_zero_iff.1
  have e1 : c + -1 * d * e * f⁻¹ + d * (e + f * t) * f⁻¹ = c + d * t := by field_simp; ring
  have e2 : b * e + -1 * a * f + -1 * b * (e + f * t) = -f * (a + b * t) := by ring
  have e3 : c + d * t ≠ 0 := by rw [← h5]; exact pow_ne_zero 2 r0
  rw [e1, e2]
  refine ⟨.inr h2, ⟨⟨⟨⟨hc, hc⟩, r1⟩, mul_ne_zero (mul_ne_zero (neg_ne_zero.2 hc) a0) r0⟩, e3⟩, ?_⟩
  rw [← h3]
  field_simp


theorem rubi01_01_01_03Rule037OneOverProductOfLinearAndSqrtLinearAndLinearToThreeFourthsSubstitution_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_01_01_03Rule037OneOverProductOfLinearAndSqrtLinearAndLinearToThreeFourthsSubstitution.conditions rubi01_01_01_03Rule037OneOverProductOfLinearAndSqrtLinearAndLinearToThreeFourthsSubstitution.body rubi01_01_01_03Rule037OneOverProductOfLinearAndSqrtLinearAndLinearToThreeFourthsSubstitution.result rubi01_01_01_03Rule037OneOverProductOfLinearAndSqrtLinearAndLinearToThreeFourthsSubstitution.integrals
      rubi01_01_01_03Rule037OneOverProductOfLinearAndSqrtLinearAndLinearToThreeFourthsSubstitution.substs := by
  refine L.substitution_holds_of_symbolic_derivative (derivative% (ruleForSubstitutionVariable rubi01_01_01_03Rule037OneOverProductOfLinearAndSqrtLinearAndLinearToThreeFourthsSubstitution)) (derivative% (ruleForSubstitutedIntegrand rubi01_01_01_03Rule037OneOverProductOfLinearAndSqrtLinearAndLinearToThreeFourthsSubstitution)) rfl rfl
    (by decide) fun env hc t hF hN => ?_
  simp only [rubi01_01_01_03Rule037OneOverProductOfLinearAndSqrtLinearAndLinearToThreeFourthsSubstitution] at hc hF ⊢
  read_derived at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at hc hF ⊢
  obtain ⟨⟨r1, h1⟩, h0⟩ := hF
  obtain ⟨h2, h3, s0, u0, h4⟩ := L.pow_eq_unit_fraction_pow_zpow (q := 1 * 4⁻¹) 4 3 3 (-2) (InterpretationLaws.of_int_or_of_not_dvd 3 4 (by decide) (by norm_num) h1)
    (by norm_num) (by norm_num) (by norm_num)
  have h5 := L.root_sq _ r1
  rw [L.pow_pred h2]
  simp only [h4, h3] at h0 ⊢
  generalize P.pow (e + f * t) (1 * 4⁻¹) = s at *
  obtain ⟨⟨a0, r0⟩, -⟩ := (mul_ne_zero_iff.1 h0).imp_left mul_ne_zero_iff.1
  have e1 : c + -1 * d * e * f⁻¹ + d * (e + f * t) * f⁻¹ = c + d * t := by field_simp; ring
  have e2 : b * e + -1 * a * f + -1 * b * (e + f * t) = -f * (a + b * t) := by ring
  have e3 : c + d * t ≠ 0 := by rw [← h5]; exact pow_ne_zero 2 r0
  rw [e1, e2]
  refine ⟨.inr h2, ⟨⟨⟨⟨hc, hc⟩, r1⟩, mul_ne_zero (mul_ne_zero (neg_ne_zero.2 hc) a0) r0⟩, e3⟩, ?_⟩
  rw [← h3]
  field_simp

theorem rubi01_01_01_03Version4_16Rule032OneOverProductOfLinearAndSqrtLinearAndFourthRootOfLinearSubstitution_holds_real : rubi01_01_01_03Version4_16Rule032OneOverProductOfLinearAndSqrtLinearAndFourthRootOfLinearSubstitution.HoldsForAllExponents .real := rubi01_01_01_03Version4_16Rule032OneOverProductOfLinearAndSqrtLinearAndFourthRootOfLinearSubstitution_holds_of_laws InterpretationLaws.real

theorem rubi01_01_01_03Version4_16Rule032OneOverProductOfLinearAndSqrtLinearAndFourthRootOfLinearSubstitution_holds_complex : rubi01_01_01_03Version4_16Rule032OneOverProductOfLinearAndSqrtLinearAndFourthRootOfLinearSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_01_03Version4_16Rule032OneOverProductOfLinearAndSqrtLinearAndFourthRootOfLinearSubstitution_holds_of_laws InterpretationLaws.complex

theorem rubi01_01_01_03Rule035OneOverProductOfLinearAndSqrtLinearAndFourthRootOfLinearSubstitution_holds_real : rubi01_01_01_03Rule035OneOverProductOfLinearAndSqrtLinearAndFourthRootOfLinearSubstitution.HoldsForAllExponents .real := rubi01_01_01_03Rule035OneOverProductOfLinearAndSqrtLinearAndFourthRootOfLinearSubstitution_holds_of_laws InterpretationLaws.real

theorem rubi01_01_01_03Rule035OneOverProductOfLinearAndSqrtLinearAndFourthRootOfLinearSubstitution_holds_complex : rubi01_01_01_03Rule035OneOverProductOfLinearAndSqrtLinearAndFourthRootOfLinearSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_01_03Rule035OneOverProductOfLinearAndSqrtLinearAndFourthRootOfLinearSubstitution_holds_of_laws InterpretationLaws.complex

theorem rubi01_01_01_03Version4_16Rule034OneOverProductOfLinearAndSqrtLinearAndLinearToThreeFourthsSubstitution_holds_real : rubi01_01_01_03Version4_16Rule034OneOverProductOfLinearAndSqrtLinearAndLinearToThreeFourthsSubstitution.HoldsForAllExponents .real := rubi01_01_01_03Version4_16Rule034OneOverProductOfLinearAndSqrtLinearAndLinearToThreeFourthsSubstitution_holds_of_laws InterpretationLaws.real

theorem rubi01_01_01_03Version4_16Rule034OneOverProductOfLinearAndSqrtLinearAndLinearToThreeFourthsSubstitution_holds_complex : rubi01_01_01_03Version4_16Rule034OneOverProductOfLinearAndSqrtLinearAndLinearToThreeFourthsSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_01_03Version4_16Rule034OneOverProductOfLinearAndSqrtLinearAndLinearToThreeFourthsSubstitution_holds_of_laws InterpretationLaws.complex

theorem rubi01_01_01_03Rule037OneOverProductOfLinearAndSqrtLinearAndLinearToThreeFourthsSubstitution_holds_real : rubi01_01_01_03Rule037OneOverProductOfLinearAndSqrtLinearAndLinearToThreeFourthsSubstitution.HoldsForAllExponents .real := rubi01_01_01_03Rule037OneOverProductOfLinearAndSqrtLinearAndLinearToThreeFourthsSubstitution_holds_of_laws InterpretationLaws.real

theorem rubi01_01_01_03Rule037OneOverProductOfLinearAndSqrtLinearAndLinearToThreeFourthsSubstitution_holds_complex : rubi01_01_01_03Rule037OneOverProductOfLinearAndSqrtLinearAndLinearToThreeFourthsSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_01_03Rule037OneOverProductOfLinearAndSqrtLinearAndLinearToThreeFourthsSubstitution_holds_of_laws InterpretationLaws.complex

end OSR.Rubi
