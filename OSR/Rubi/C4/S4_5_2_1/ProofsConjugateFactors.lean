module

public import OSR.Rubi.C4.S4_5_2_1.Proofs2
public import OSR.Rubi.C4.S4_5_2_1.Stated
public import OSR.Toolkit.ConjugateRadicands
public import OSR.Toolkit.LawsWithHeads
public import OSR.Toolkit.LinearCombinationFunctions
public import OSR.Toolkit.LocallyConstantSlope
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.Statements
public import OSR.Toolkit.TrigReduction

@[expose] public section

/-! # Rubi section 4.5.2.1: a locally constant factor with the radicands a ± b s -/

namespace OSR.Rubi.S4_5_2_1

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rule36_source_linear {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule36_source.conditions rule36_source.body rule36_source.result rule36_source.integrals := by
  refine L.slope_rule _ (by rfl) (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds
  simp only [rule36_source, Statements.Helpers.integrationRecovered_mul, Statements.Helpers.integrationRecovered_add, Statements.Helpers.integrationRecovered_pow, Statements.Helpers.integrationRecovered_root, Statements.Helpers.integrationRecovered_v, Statements.Helpers.integrationRecovered_z] at hc hF ⊢
  slope_values [rule36_source] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨h3, h2, h4⟩ := hc
  have h1 : b * c + a * d = 0 := (mul_eq_zero.1 (show (b * c + -1 * a * d) * (b * c + a * d) = 0 by
    linear_combination d ^ 2 * -1 * h2 + b ^ 2 * h4)).resolve_left h3
  obtain ⟨⟨⟨hd, hA⟩, -, hC⟩, h0⟩ := hF
  obtain ⟨A0, C0⟩ := mul_ne_zero_iff.1 h0
  have s0 : I.sin (e + f * x) ≠ 0 := fun h => L.fn.csc_ne_zero hd (by rw [L.fn.csc_eq, h, inv_zero])
  have q := L.fn.sq (e + f * x)
  have rA := L.of_root_ne hA A0
  have rC := L.of_root_ne hC C0
  have D1 := L.fn.cot_of _ s0
  have g1 := FnDeriv.cot L.fn D1 rfl
  have g2 := FnDeriv.csc L.fn hd rfl
  have q' : I.fn .csc (e + f * x) ^ 2 = 1 + I.fn .cot (e + f * x) ^ 2 := by
    rw [L.fn.csc_eq, L.fn.cot_eq]
    field_simp
    linear_combination -q
  have b0 : b ≠ 0 := by
    rintro rfl
    exact rA (by rw [pow_eq_zero_iff two_ne_zero |>.1 (show a ^ 2 = 0 by linear_combination h2)]; ring)
  have bd : b * d = -(a * c) := mul_left_cancel₀ b0 (by linear_combination a * h1 - d * h2)
  generalize I.fn .csc (e + f * x) = u at *
  generalize I.fn .cot (e + f * x) = T at *
  have e1 : (a + b * u) * (c + d * u) = -(a * c) * T ^ 2 := by linear_combination u * h1 + u ^ 2 * bd - a * c * q'
  have e2 : b * (c + d * u) + d * (a + b * u) = -2 * (a * c) * u := by linear_combination h1 + 2 * u * bd
  have K0 := e1 ▸ mul_ne_zero rA rC
  have T0 : T ≠ 0 := by
    rintro rfl
    exact K0 (by ring)
  have i1 : (a + b * u)⁻¹ = (c + d * u) * (-(a * c) * T ^ 2)⁻¹ := by rw [← e1, mul_inv, mul_comm (a + b * u)⁻¹, ← mul_assoc, mul_inv_cancel₀ rC, one_mul]
  have i2 : (c + d * u)⁻¹ = (a + b * u) * (-(a * c) * T ^ 2)⁻¹ := by rw [← e1, mul_inv, ← mul_assoc, mul_inv_cancel₀ rA, one_mul]
  have ac : a * c ≠ 0 := neg_ne_zero.1 (left_ne_zero_of_mul K0)
  refine ⟨⟨D1, T0⟩, ⟨⟨D1, T0, g1⟩, ⟨⟨hd, rA, g2⟩, hA⟩, ⟨hd, rC, g2⟩, hC⟩, ?_, ?_⟩
  · rw [i1, i2, ← q', show -(u ^ 2) * f * T⁻¹ + -1 * (2⁻¹ * (b * (-(u * T) * f) * ((c + d * u) * (-(a * c) * T ^ 2)⁻¹)) +
      2⁻¹ * (d * (-(u * T) * f) * ((a + b * u) * (-(a * c) * T ^ 2)⁻¹))) = -(u ^ 2) * f * T⁻¹ + 2⁻¹ * (u * T * f) * (-(a * c) * T ^ 2)⁻¹ *
        (b * (c + d * u) + d * (a + b * u)) by ring, e2]
    generalize a * c = k at *
    field_simp
    ring
  · field_simp

theorem rule36_source_fractional_complex : rule36_source.HoldsF .complex := rule36_source_linear Laws.complex

end OSR.Rubi.S4_5_2_1
