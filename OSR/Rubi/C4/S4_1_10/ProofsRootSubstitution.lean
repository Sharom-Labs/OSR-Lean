module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Export
public import OSR.Expr
public import OSR.HeadSemantics
public import OSR.Heads.ImaginaryUnit
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Rule
public import OSR.Rubi.C4.S4_1_10.Stated2
public import OSR.Toolkit.HalfAngleSubstitution
public import OSR.Toolkit.IntegerPowerShift
public import OSR.Toolkit.LawsWithHeads
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.Statements
public import OSR.Toolkit.SubstitutionPowers
public import OSR.Toolkit.SubstitutionValues
public import OSR.Toolkit.TrigReduction

@[expose] public section

/-! # Rubi section 4.1.10: substitutions that need no branch cut -/

namespace OSR.Rubi.S4_1_10

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rule9_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) (hM : OpenMaps 𝕜) (hS : ∀ u, I.sin (u + I.pi * 2⁻¹) = I.cos u) :
    AntiderivSubstHoldsF I P "x" rule9.conditions rule9.body rule9.result rule9.integrals rule9.substs := by
  refine L.subst_value_near hM (zs := []) (fun _ _ _ h => ⟨h, rfl, by simp⟩) _ (by rfl) (by decide) fun env hc t h0 hz => ?_
  clear hz
  simp only [List.map_cons, List.map_nil, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rule9] at hc h0 ⊢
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

theorem rule9_fractional_real : CRule.HoldsF rule9 .real := rule9_substF Laws.real openMaps_real (halfAngle_real (E := .none)).shift

theorem rule9_fractional_complex : CRule.HoldsF rule9 .complex := rule9_substF Laws.complex openMaps_complex (halfAngle_complex (E := .none)).shift

end OSR.Rubi.S4_1_10
