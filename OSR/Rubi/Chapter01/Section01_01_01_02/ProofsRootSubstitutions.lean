module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_01_02.StatedRules001To051AndUnreleasedRules038To039AndVersion4_16Rules002To023
public import OSR.Toolkit.LinearCombinationNear
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.DerivedSubstitution
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-! # Section 1.1.1.2: substitutions with cube and fourth roots -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
open OSR.Toolkit OSR.Rubi.Stated.Common
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_01_02Rule010OneOverTwoSqrtsOfLinearSubstitution_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : InterpretationLawsNearPoint I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_01_01_02Rule010OneOverTwoSqrtsOfLinearSubstitution.conditions rubi01_01_01_02Rule010OneOverTwoSqrtsOfLinearSubstitution.body rubi01_01_01_02Rule010OneOverTwoSqrtsOfLinearSubstitution.result rubi01_01_01_02Rule010OneOverTwoSqrtsOfLinearSubstitution.integrals
      rubi01_01_01_02Rule010OneOverTwoSqrtsOfLinearSubstitution.substs := by
  refine L.substitution_holds_of_symbolic_derivative (derivative% (ruleForSubstitutionVariable rubi01_01_01_02Rule010OneOverTwoSqrtsOfLinearSubstitution)) (derivative% (ruleForSubstitutedIntegrand rubi01_01_01_02Rule010OneOverTwoSqrtsOfLinearSubstitution)) rfl rfl
    (by decide) fun env hc t hF hN => ?_
  simp only [rubi01_01_01_02Rule010OneOverTwoSqrtsOfLinearSubstitution] at hc hF ⊢
  read_derived at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at hc hF ⊢
  obtain ⟨h1, h2, h3⟩ := hc
  obtain ⟨⟨r1, r2⟩, h0⟩ := hF
  obtain ⟨u0, w0⟩ := mul_ne_zero_iff.1 h0
  have c0 := (L.root_of_pos c h2).2
  have cr := (L.root_of_pos c h2).1
  have a0 : a ≠ 0 := fun h => by subst h; exact mul_ne_zero h3 c0 (by linear_combination h1)
  have e : 2 + -1 * (a + b * t) * a⁻¹ = c⁻¹ * (c + d * t) := by
    field_simp; linear_combination -t * h1
  have h4 := L.root_sq _ r1
  have h5 := L.root_sq _ r2
  have h6 : c * (c⁻¹ * (c + d * t)) = c + d * t := by field_simp
  obtain ⟨r3, h7⟩ := O.root_mul_eq_root_mul_root c (c⁻¹ * (c + d * t)) h2 (by rw [h6]; exact r2)
  rw [h6] at h7
  have w1 : I.root (c⁻¹ * (c + d * t)) 2 ≠ 0 := fun h => w0 (by rw [h7, h, mul_zero])
  have w2 : c⁻¹ * (c + d * t) ≠ 0 := by rw [← L.root_sq _ r3]; exact pow_ne_zero 2 w1
  have u2 : a + b * t ≠ 0 := by rw [← h4]; exact pow_ne_zero 2 u0
  have c2 : I.root c 2 ≠ 0 := fun h => w0 (by rw [h7, h, zero_mul])
  rw [h4, e, h7]
  refine ⟨⟨r1, u2⟩, ⟨⟨⟨a0, r3⟩, w1⟩, w2⟩, ⟨cr, mul_ne_zero h3 c2⟩, ?_⟩
  generalize I.root (a + b * t) 2 = r at *
  generalize I.root (c⁻¹ * (c + d * t)) 2 = w at *
  rw [← h4]
  field_simp

theorem rubi01_01_01_02Rule010OneOverTwoSqrtsOfLinearSubstitution_holds_real : rubi01_01_01_02Rule010OneOverTwoSqrtsOfLinearSubstitution.HoldsForAllExponents .real := rubi01_01_01_02Rule010OneOverTwoSqrtsOfLinearSubstitution_holds_of_laws InterpretationLaws.real .real

theorem rubi01_01_01_02Rule010OneOverTwoSqrtsOfLinearSubstitution_holds_complex : rubi01_01_01_02Rule010OneOverTwoSqrtsOfLinearSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_01_02Rule010OneOverTwoSqrtsOfLinearSubstitution_holds_of_laws InterpretationLaws.complex .complex

end OSR.Rubi
