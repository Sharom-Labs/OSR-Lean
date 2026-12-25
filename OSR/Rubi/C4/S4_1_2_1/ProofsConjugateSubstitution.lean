module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Topology.Order.LowerUpperTopology
public import OSR.Export
public import OSR.Expr
public import OSR.HeadSemantics
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Rubi.C4.S4_1_2_1.Stated
public import OSR.Toolkit.LawsWithHeads
public import OSR.Toolkit.ProductsOfRoots
public import OSR.Toolkit.ShiftedRootQuotient
public import OSR.Toolkit.Statements
public import OSR.Toolkit.SubstitutionPowers
public import OSR.Toolkit.SubstitutionValues

@[expose] public section

/-! # Rubi section 4.1.2.1: arcsine substitutions with a^2 = b^2 -/

namespace OSR.Rubi.S4_1_2_1

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rule41_source_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) (hM : OpenMaps 𝕜) (Q : ShiftedRootQuotient I) :
    AntiderivSubstHoldsF I P "x" rule41_source.conditions rule41_source.body rule41_source.result rule41_source.integrals rule41_source.substs := by
  refine L.subst_value_near hM (zs := []) (fun _ _ _ h => ⟨h, rfl, by simp⟩) _ (by rfl) (by decide) fun env hc t h0 hz => ?_
  clear hz
  simp only [List.map_cons, List.map_nil, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  simp only [rule41_source, Statements.Helpers.integrationRecovered_add, Statements.Helpers.integrationRecovered_mul, Statements.Helpers.integrationRecovered_pow, Statements.Helpers.integrationRecovered_root, Statements.Helpers.integrationRecovered_v, Statements.Helpers.integrationRecovered_z] at hc h0 ⊢
  slope_values [rule41_source] at hc h0 ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨h1, ⟨-, hd⟩, a0, b0, f0, d0⟩ := hc
  refine ⟨-2 * f⁻¹, .of_forall fun x hF => ?_⟩
  obtain ⟨hX, hD, y0⟩ := hF
  have q := L.fn.sq (e + f * x)
  have D0 : d * I.sin (e + f * x) ≠ 0 := fun h => y0 ((pow_eq_zero_iff two_ne_zero).1 ((L.root_sq _ hD).trans h))
  have X0 : a + b * I.sin (e + f * x) ≠ 0 := by
    intro h
    refine Q.neg_one ?_
    have : d * I.sin (e + f * x) = -1 := by
      rw [hd]
      linear_combination (norm := (field_simp; ring)) (b⁻¹ ^ 2) * h1 + (a * b⁻¹ ^ 2) * h - 2 * (b⁻¹ ^ 2) * h1
    rwa [this] at hD
  have R2 := L.root_sq _ hX
  have R0 : I.root (a + b * I.sin (e + f * x)) 2 ≠ 0 := fun h => X0 (by rw [← R2, h]; ring)
  have e1 : 1 + -1 * (b * I.cos (e + f * x) * (I.root (a + b * I.sin (e + f * x)) 2)⁻¹) ^ 2 * a⁻¹ = d * I.sin (e + f * x) := by
    rw [mul_pow, mul_pow, inv_pow, R2, hd]
    linear_combination (norm := (field_simp; ring)) (-b ^ 2 / (a * (a + b * I.sin (e + f * x)))) * q + ((b - a * I.sin (e + f * x) - b * I.sin (e + f * x) ^ 2) / (a * b * (a + b * I.sin (e + f * x)))) * h1
  have hRi : (I.root (a + b * I.sin (e + f * x)) 2)⁻¹ = I.root (a + b * I.sin (e + f * x)) 2 * (a + b * I.sin (e + f * x))⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq₀ X0]
    nth_rewrite 2 [← R2]
    field_simp
  have hR2 : I.root (a + b * I.sin (e + f * x)) 2 ^ (-2 : ℤ) = (a + b * I.sin (e + f * x))⁻¹ := by
    rw [zpow_neg, zpow_ofNat, R2]
  have e2 : b * (-I.sin (e + f * x) * f) * (I.root (a + b * I.sin (e + f * x)) 2)⁻¹ + b * I.cos (e + f * x) * (-1 * I.root (a + b * I.sin (e + f * x)) 2 ^ (-2 : ℤ) * (2⁻¹ * (I.root (a + b * I.sin (e + f * x)) 2 * (a + b * I.sin (e + f * x))⁻¹) * (b * (I.cos (e + f * x) * f)))) =
      -(f * I.root (a + b * I.sin (e + f * x)) 2 * 2⁻¹) := by
    rw [hR2, hRi]
    linear_combination (norm := (field_simp; ring)) (f * I.root (a + b * I.sin (e + f * x)) 2 / (2 * (a + b * I.sin (e + f * x)) ^ 2)) * h1 - (f * I.root (a + b * I.sin (e + f * x)) 2 * b ^ 2 / (2 * (a + b * I.sin (e + f * x)) ^ 2)) * q
  rw [e1, e2]
  refine ⟨⟨⟨hX, R0⟩, X0⟩, ⟨⟨a0, hD⟩, y0⟩, f0, rfl, ?_, neg_ne_zero.2 (mul_ne_zero (mul_ne_zero f0 R0) (inv_ne_zero two_ne_zero))⟩
  field_simp

theorem rule41_source_fractional_real : CRule.HoldsF rule41_source .real := rule41_source_substF Laws.real openMaps_real (shiftedRootQuotient_real (E := .none))

theorem rule41_source_fractional_complex : CRule.HoldsF rule41_source .complex := rule41_source_substF Laws.complex openMaps_complex (shiftedRootQuotient_complex (E := .none))

theorem rule48_source_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) (hM : OpenMaps 𝕜) (Q : ShiftedRootQuotient I) :
    AntiderivSubstHoldsF I P "x" rule48_source.conditions rule48_source.body rule48_source.result rule48_source.integrals rule48_source.substs := by
  refine L.subst_value_near hM (zs := []) (fun _ _ _ h => ⟨h, rfl, by simp⟩) _ (by rfl) (by decide) fun env hc t h0 hz => ?_
  clear hz
  simp only [List.map_cons, List.map_nil, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  simp only [rule48_source, Statements.Helpers.integrationRecovered_add, Statements.Helpers.integrationRecovered_mul, Statements.Helpers.integrationRecovered_pow, Statements.Helpers.integrationRecovered_root, Statements.Helpers.integrationRecovered_v, Statements.Helpers.integrationRecovered_z] at hc h0 ⊢
  slope_values [rule48_source] at hc h0 ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨h1, ⟨-, hd⟩, ha, b0, f0, d0⟩ := hc
  have a0 := (L.root_of_pos _ ha).2
  have ra := (L.root_of_pos _ ha).1
  have r2 := L.root_of_pos _ Q.two
  refine ⟨-1 * I.root 2 2 * (I.root a 2 * f)⁻¹, .of_forall fun x hF => ?_⟩
  obtain ⟨⟨hX, hD⟩, n0⟩ := hF
  have q := L.fn.sq (e + f * x)
  have x0 := left_ne_zero_of_mul n0
  have y0 := right_ne_zero_of_mul n0
  have R2 := L.root_sq _ hX
  have D2 := L.root_sq _ hD
  have A2 := L.root_sq _ ra
  have T2 := L.root_sq _ r2.1
  have ra0 : I.root a 2 ≠ 0 := fun h => a0 (by rw [← A2, h]; ring)
  have rt0 : I.root 2 2 ≠ 0 := fun h => r2.2 (by rw [← T2, h]; ring)
  have X0 : a + b * I.sin (e + f * x) ≠ 0 := by rw [← R2]; exact pow_ne_zero 2 x0
  have D0 : d * I.sin (e + f * x) ≠ 0 := by rw [← D2]; exact pow_ne_zero 2 y0
  have eX : a + b * I.sin (e + f * x) = a * (1 + d * I.sin (e + f * x)) := by
    rw [hd]; linear_combination (norm := (field_simp; ring)) (-I.sin (e + f * x) / b) * h1
  obtain ⟨hV, mV⟩ := Q.mul _ _ ha (eX ▸ hX)
  have V0 : 1 + d * I.sin (e + f * x) ≠ 0 := right_ne_zero_of_mul (eX ▸ X0)
  obtain ⟨hZ, mZ⟩ := Q.quotient _ hD D0 hV V0
  have V2 := L.root_sq _ hV
  have v0 : I.root (1 + d * I.sin (e + f * x)) 2 ≠ 0 := fun h => V0 (by rw [← V2, h]; ring)
  have e1 : 1 + -1 * (b * I.cos (e + f * x) * (a + b * I.sin (e + f * x))⁻¹) ^ 2 = 2 * (d * I.sin (e + f * x)) * (1 + d * I.sin (e + f * x))⁻¹ := by
    have e3 : (1 + d * I.sin (e + f * x))⁻¹ = a * (a + b * I.sin (e + f * x))⁻¹ := by rw [eX, mul_inv, mul_inv_cancel_left₀ a0]
    rw [e3, hd]
    linear_combination (norm := (field_simp; ring)) (-b ^ 2 / (a + b * I.sin (e + f * x)) ^ 2) * q + ((b - 2 * a * I.sin (e + f * x) - 2 * b * I.sin (e + f * x) ^ 2) / (b * (a + b * I.sin (e + f * x)) ^ 2)) * h1
  have e2 : b * (-I.sin (e + f * x) * f) * (a + b * I.sin (e + f * x))⁻¹ + b * I.cos (e + f * x) * (-1 * (a + b * I.sin (e + f * x)) ^ (-2 : ℤ) * (b * (I.cos (e + f * x) * f))) = -(f * a * (a + b * I.sin (e + f * x))⁻¹) := by
    rw [zpow_neg, zpow_ofNat]
    linear_combination (norm := (field_simp; ring)) (-f * b ^ 2 / (a + b * I.sin (e + f * x)) ^ 2) * q + (f / (a + b * I.sin (e + f * x)) ^ 2) * h1
  have Z1 : I.root (2 * (d * I.sin (e + f * x)) * (1 + d * I.sin (e + f * x))⁻¹) 2 = I.root 2 2 * I.root (d * I.sin (e + f * x)) 2 * (I.root (1 + d * I.sin (e + f * x)) 2)⁻¹ := by
    rw [← mZ, mul_inv_cancel_right₀ v0]
  rw [e1, e2]
  have Z0 : I.root (2 * (d * I.sin (e + f * x)) * (1 + d * I.sin (e + f * x))⁻¹) 2 ≠ 0 := by
    rw [Z1]; exact mul_ne_zero (mul_ne_zero rt0 y0) (inv_ne_zero v0)
  refine ⟨X0, ⟨hZ, Z0⟩, ⟨r2.1, ra, mul_ne_zero ra0 f0⟩, rfl, ?_, neg_ne_zero.2 (mul_ne_zero (mul_ne_zero f0 a0) (inv_ne_zero X0))⟩
  have mX : I.root (a + b * I.sin (e + f * x)) 2 = I.root a 2 * I.root (1 + d * I.sin (e + f * x)) 2 := by rw [← mV, ← eX]
  have hX2 : a + b * I.sin (e + f * x) = (I.root a 2 * I.root (1 + d * I.sin (e + f * x)) 2) ^ 2 := by rw [← mX, R2]
  rw [Z1, mX, hX2]
  generalize I.root (1 + d * I.sin (e + f * x)) 2 = V at *
  generalize I.root (d * I.sin (e + f * x)) 2 = Y at *
  generalize I.root 2 2 = T at *
  generalize I.root a 2 = A at *
  rw [← A2]
  field_simp

theorem rule48_source_fractional_real : CRule.HoldsF rule48_source .real := rule48_source_substF Laws.real openMaps_real (shiftedRootQuotient_real (E := .none))

theorem rule48_source_fractional_complex : CRule.HoldsF rule48_source .complex := rule48_source_substF Laws.complex openMaps_complex (shiftedRootQuotient_complex (E := .none))

end OSR.Rubi.S4_1_2_1
