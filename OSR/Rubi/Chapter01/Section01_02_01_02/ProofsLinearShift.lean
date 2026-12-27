module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedRules078To088AndUnreleasedRules129To137AndVersion4_16Rules001To002WithRootsOfQuadratic
public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.SquareRootCalc
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocalSubstitution
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-!
# Rubi section 1.2.1.2: linear substitution that removes a term

Rules with `y = α + β x`.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi01_02_01_02Rule081QuadraticPowerOverLinearSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (Q : SquareRootLaws I)
    (O : InterpretationLawsNearPoint I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_02_01_02Rule081QuadraticPowerOverLinearSubstitution.conditions rubi01_02_01_02Rule081QuadraticPowerOverLinearSubstitution.body rubi01_02_01_02Rule081QuadraticPowerOverLinearSubstitution.result rubi01_02_01_02Rule081QuadraticPowerOverLinearSubstitution.integrals rubi01_02_01_02Rule081QuadraticPowerOverLinearSubstitution.substs := by
  refine L.substitution_holds_with_locally_constant_factor (fun _ => True) (by decide) (fun ρ h => ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩) (fun ρ => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1)
    fun env hc t hF => ?_
  simp only [rubi01_02_01_02Rule081QuadraticPowerOverLinearSubstitution] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p, env "d" = d, env "e" = e at hc hF ⊢
  obtain ⟨hp, c0, D0⟩ := hc
  have K0 : -4 * c * (b ^ 2 + -1 * 4 * a * c)⁻¹ ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) c0) (inv_ne_zero D0)
  have hK : (∃ k : ℤ, p = k) ∨ I.lt 0 (-4 * c * (b ^ 2 + -1 * 4 * a * c)⁻¹) := hp.imp id fun h => by
    have := O.lt_mul _ _ (O.lt_nat 4 (by norm_num)) (O.lt_inv _ h.2)
    have e : -4 * c * (b ^ 2 + -1 * 4 * a * c)⁻¹ = ((4 : ℕ) : 𝕜) * (4 * a + -1 * b ^ 2 * c⁻¹)⁻¹ := by
      have : 4 * a + -1 * b ^ 2 * c⁻¹ ≠ 0 := fun h => D0 (by field_simp at h; linear_combination -h)
      have h2 : 4 * a + -1 * b ^ 2 * c⁻¹ = -(b ^ 2 + -1 * 4 * a * c) * c⁻¹ := by field_simp; ring
      rw [h2]; push_cast; field_simp
    rwa [e]
  have hd : ∀ v, HasStrictDerivAt (fun w => b + 2 * c * w) (2 * c) v := fun v =>
    (((hasStrictDerivAt_id v).const_mul (2 * c)).const_add b).congr_deriv (by simp)
  have c2 : 2 * c ≠ 0 := mul_ne_zero two_ne_zero c0
  refine ⟨1 * (P.pow (-4 * c * (b ^ 2 + -1 * 4 * a * c)⁻¹) p)⁻¹, fun _ => 2 * c, ?_⟩
  filter_upwards [hF] with v h
  obtain ⟨h1, h0⟩ := h
  have e1 : 1 + -1 * (b + 2 * c * v) ^ 2 * (b ^ 2 + -1 * 4 * a * c)⁻¹ =
      -4 * c * (b ^ 2 + -1 * 4 * a * c)⁻¹ * (a + b * v + c * v ^ 2) := by
    linear_combination -(mul_inv_cancel₀ D0)
  have h2 := O.scale_mul _ _ _ hK K0 h1
  obtain ⟨k1, -, k3⟩ := O.scale _ _ _ hK h2
  rw [e1, k3]
  have k4 := L.alg.ne_zero _ _ k1
  have e2 : 2 * c * d + -1 * b * e + e * (b + 2 * c * v) = 2 * c * (d + e * v) := by ring
  rw [e2]
  refine ⟨⟨hd v, c2⟩, ⟨⟨⟨D0, k1⟩, k4⟩, rfl⟩, ⟨⟨D0, h2⟩, mul_ne_zero c2 h0⟩, ?_⟩
  generalize P.pow (-4 * c * (b ^ 2 + -1 * 4 * a * c)⁻¹) p = K at k4 ⊢
  field_simp

theorem rubi01_02_01_02Rule081QuadraticPowerOverLinearSubstitution_holds_real : rubi01_02_01_02Rule081QuadraticPowerOverLinearSubstitution.HoldsForAllExponents .real := rubi01_02_01_02Rule081QuadraticPowerOverLinearSubstitution_holds_of_laws InterpretationLaws.real (.real _) InterpretationLawsNearPoint.real

theorem rubi01_02_01_02Rule081QuadraticPowerOverLinearSubstitution_holds_complex : rubi01_02_01_02Rule081QuadraticPowerOverLinearSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_01_02Rule081QuadraticPowerOverLinearSubstitution_holds_of_laws InterpretationLaws.complex (.complex _) InterpretationLawsNearPoint.complex

end OSR.Rubi
