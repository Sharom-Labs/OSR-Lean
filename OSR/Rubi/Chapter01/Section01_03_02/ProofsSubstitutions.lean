module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_03_02.StatedRules010To018
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.DerivedSubstitution
import OSR.Toolkit.SubstitutionDomain

/-! # Section 1.3.2: substitutions with square roots -/

@[expose] public section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_03_02Rule016LinearOverSqrtQuarticSubstitution_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_03_02Rule016LinearOverSqrtQuarticSubstitution.conditions rubi01_03_02Rule016LinearOverSqrtQuarticSubstitution.body rubi01_03_02Rule016LinearOverSqrtQuarticSubstitution.result rubi01_03_02Rule016LinearOverSqrtQuarticSubstitution.integrals
      rubi01_03_02Rule016LinearOverSqrtQuarticSubstitution.substs := by
  refine L.substitution_holds_of_symbolic_derivative (derivative% (ruleForSubstitutionVariable rubi01_03_02Rule016LinearOverSqrtQuarticSubstitution)) (derivative% (ruleForSubstitutedIntegrand rubi01_03_02Rule016LinearOverSqrtQuarticSubstitution)) rfl rfl
    (by decide) fun env hc t hF hN => ?_
  simp only [rubi01_03_02Rule016LinearOverSqrtQuarticSubstitution] at hc hF ⊢
  read_derived at hc hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at hc hF ⊢
  obtain ⟨c1, c2⟩ := hc
  split_hypotheses
  have ds1 : I.rootDefined (a + b * t + c * t ^ 2 + d * t ^ 3 + e * t ^ 4) 2 := by assumption
  have hs1 := L.root_sq _ ds1
  generalize gs1 : I.root (a + b * t + c * t ^ 2 + d * t ^ 3 + e * t ^ 4) 2 = s1 at *
  have k1 : s1 ≠ 0 := by assumption
  have k2 : s1 ≠ 0 := fun h0 => k1 (by
    rw [show s1 = (s1) * (1) by rational, h0, zero_mul])
  have ns1 : a + b * t + c * t ^ 2 + d * t ^ 3 + e * t ^ 4 ≠ 0 := by rw [← hs1]; exact pow_ne_zero 2 k2
  have k3 : e ≠ 0 := fun h0 => c2 (by
    rw [show e = (e) * (1) by rational, h0, zero_mul])
  obtain rfl : A = (-B * d) / ((-4) * e) := (eq_div_iff (mul_ne_zero (by norm_num) k3)).2 (by linear_combination c1)
  obtain rfl : a = s1 ^ 2 - (b * t + c * t ^ 2 + d * t ^ 3 + e * t ^ 4) := by rw [hs1]; rational
  have e4 : s1 ≠ 0 := k2
  have e5 : 4 * e ≠ 0 := (mul_ne_zero (by norm_num) k3)
  have e6 : 256 * e ^ 3 ≠ 0 := (mul_ne_zero (by norm_num) (pow_ne_zero 3 k3))
  have e7 : 8 * e ^ 2 ≠ 0 := (mul_ne_zero (by norm_num) (pow_ne_zero 2 k3))
  have e8 : 8 * e ≠ 0 := (mul_ne_zero (by norm_num) k3)
  have r9 : (-3 * d ^ 4 + 16 * c * d ^ 2 * e + -1 * 64 * b * d * e ^ 2 + 256 * (s1 ^ 2 - (b * t + c * t ^ 2 + d * t
      ^ 3 + e * t ^ 4)) * e ^ 3) * (256 * e ^ 3)⁻¹ + (d ^ 3 + -1 * 4 * c * d * e + 8 * b * e ^ 2) * (d * (4 * e)⁻¹
      + t) * (8 * e ^ 2)⁻¹ + -1 * (3 * d ^ 2 + -1 * 8 * c * e) * (d * (4 * e)⁻¹ + t) ^ 2 * (8 * e)⁻¹ + e * (d * (4
      * e)⁻¹ + t) ^ 4 = s1 ^ 2 - (b * t + c * t ^ 2 + d * t ^ 3 + e * t ^ 4) + b * t + c * t ^ 2 + d * t ^ 3 + e *
      t ^ 4 := by
    rational
  simp only [r9, gs1]
  substitution_goals [] [← hs1]
  all_goals rational

theorem rubi01_03_02Rule016LinearOverSqrtQuarticSubstitution_holds_real : rubi01_03_02Rule016LinearOverSqrtQuarticSubstitution.HoldsForAllExponents .real := rubi01_03_02Rule016LinearOverSqrtQuarticSubstitution_holds_of_laws InterpretationLaws.real

theorem rubi01_03_02Rule016LinearOverSqrtQuarticSubstitution_holds_complex : rubi01_03_02Rule016LinearOverSqrtQuarticSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_03_02Rule016LinearOverSqrtQuarticSubstitution_holds_of_laws InterpretationLaws.complex

end OSR.Rubi
