module

public import OSR.Toolkit.LinearCombination

@[expose] public section

/-!
# The power with the exponent 3/2
-/

namespace OSR.Toolkit
open OSR OSR.Calculus OSR.FractionalPower

theorem pow_three_halves_eq_mul_root_of_powDefined {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {u : 𝕜} (h : P.powDefined u (3 * 2⁻¹)) :
    I.rootDefined u 2 ∧ u ≠ 0 ∧ I.root u 2 ≠ 0 ∧ P.pow u (3 * 2⁻¹) = u * I.root u 2 := by
  have u0 := L.pow.ne_zero _ _ h
  have hr : I.rootDefined u 2 := L.root_of_half u _ 2 h (by norm_num)
  refine ⟨hr, u0, fun e => u0 (by rw [← L.root_sq u hr, e]; ring), ?_⟩
  rw [show (3 : 𝕜) * 2⁻¹ = 2⁻¹ + ((1 : ℤ) : 𝕜) by push_cast; norm_num, L.pow.pow_add_int _ _ _ u0, L.pow_half u u0, zpow_one, mul_comm]

end OSR.Toolkit
