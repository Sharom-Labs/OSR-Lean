module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_10.StatedRules009To032
public import OSR.Toolkit.SubstitutionDomain
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.HalfAngleSubstitution
import OSR.Toolkit.SubstitutionValues

@[expose] public section

/-! # Rubi section 4.1.10: substitutions that need no branch cut -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi04_01_10Rule009SinOverSqrtLinearSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (hM : NonzeroDerivativeMapsAreOpen 𝕜) (hS : ∀ u, I.sin (u + I.pi * 2⁻¹) = I.cos u) :
    SubstitutionHoldsForAllExponents I P "x" rubi04_01_10Rule009SinOverSqrtLinearSubstitution.conditions rubi04_01_10Rule009SinOverSqrtLinearSubstitution.body rubi04_01_10Rule009SinOverSqrtLinearSubstitution.result rubi04_01_10Rule009SinOverSqrtLinearSubstitution.integrals rubi04_01_10Rule009SinOverSqrtLinearSubstitution.substs := by
  refine L.substitution_holds_of_locally_constant_factor hM (zs := []) (fun _ _ _ h => ⟨h, rfl, by simp⟩) _ (by rfl) (by decide) fun env hc t h0 hz => ?_
  clear hz
  simp only [List.map_cons, List.map_nil, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi04_01_10Rule009SinOverSqrtLinearSubstitution] at hc h0 ⊢
  generalize env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨h1, f0, d0⟩ := hc
  refine ⟨2 * d⁻¹, .of_forall fun x hF => ?_⟩
  obtain ⟨hR, r0⟩ := hF
  have R2 := L.root_sq _ hR
  have X0 : c + d * x ≠ 0 := by rw [← R2]; exact pow_ne_zero 2 r0
  refine ⟨⟨hR, X0⟩, d0, d0, rfl, ?_, mul_ne_zero (mul_ne_zero (inv_ne_zero two_ne_zero) (mul_ne_zero r0 (inv_ne_zero X0))) d0⟩
  rw [show e + I.pi * 2⁻¹ + f * x = e + f * x + I.pi * 2⁻¹ by ring, hS, R2,
    show f * (c + d * x) * d⁻¹ = e + f * x by linear_combination (norm := (field_simp; ring)) (-d⁻¹) * h1]
  generalize I.cos (e + f * x) = C
  have hR' : I.root (c + d * x) 2 * (c + d * x)⁻¹ = (I.root (c + d * x) 2)⁻¹ := by
    rw [mul_inv_eq_iff_eq_mul₀ X0]
    nth_rewrite 3 [← R2]
    field_simp
  rw [hR']
  field_simp

theorem rubi04_01_10Rule009SinOverSqrtLinearSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi04_01_10Rule009SinOverSqrtLinearSubstitution .real := rubi04_01_10Rule009SinOverSqrtLinearSubstitution_holds_of_laws InterpretationLaws.real nonzeroDerivativeMapsAreOpen_real (halfAngleLaws_real (E := .none)).shift

theorem rubi04_01_10Rule009SinOverSqrtLinearSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi04_01_10Rule009SinOverSqrtLinearSubstitution .complex := .of_off_all_cuts (by decide) <| rubi04_01_10Rule009SinOverSqrtLinearSubstitution_holds_of_laws InterpretationLaws.complex nonzeroDerivativeMapsAreOpen_complex (halfAngleLaws_complex (E := .none)).shift

end OSR.Rubi
