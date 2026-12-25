module

public import OSR.Toolkit.LinearCombination
import OSR.Toolkit.PiecewiseLinearIntegrals
import OSR.Toolkit.ReductionFormula

@[expose] public section

/-!
# Powers of a power

For `A = c B^p`, the quotient `A^(n - k) / B^(p (n - k))` is locally constant where both powers are defined and `B`
has a derivative. With an integer `k`, `A^n` is `c^k` times this quotient times `B^(n p)`. The same holds for
`A = c B₁^p B₂^q`.
-/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem InterpretationLaws.hasDerivAt_pow_div_pow_eq_zero_of_eq_const_mul_pow (L : InterpretationLaws I P) {A B : 𝕜 → 𝕜} {B' c p r s t : 𝕜} (hB : HasDerivAt B B' t)
    (hA : ∀ᶠ v in 𝓝 t, A v = c * P.pow (B v) p) (h1 : P.powDefined (A t) r) (h2 : P.powDefined (B t) p)
    (h3 : P.powDefined (B t) s) (hs : s = p * r) :
    HasDerivAt (fun v => P.pow (A v) r * (P.pow (B v) s)⁻¹) 0 t := by
  obtain ⟨a0, -, -, -, a4⟩ := L.pow_shift h1
  obtain ⟨b0, -, -, -, b4⟩ := L.pow_shift h2
  obtain ⟨-, -, -, -, c4⟩ := L.pow_shift h3
  have e := hA.self_of_nhds
  have z := L.alg.ne_zero _ _ h3
  have y := L.alg.ne_zero _ _ h2
  have hc : c ≠ 0 := fun h => a0 (by rw [e, h, zero_mul])
  have dA := ((L.hasDerivAt_pow_comp hB (.inr h2)).const_mul c).congr_of_eventuallyEq hA
  refine ((L.hasDerivAt_pow_comp dA (.inr h1)).fun_mul ((L.hasDerivAt_pow_comp hB (.inr h3)).fun_inv z)).congr_deriv ?_
  rw [a4, b4, c4, hs]
  rw [hs] at z
  generalize P.pow (A t) r = X
  generalize P.pow (B t) (p * r) = Z at *
  rw [e]
  generalize P.pow (B t) p = Y at *
  field_simp
  ring

theorem InterpretationLaws.pow_eq_zpow_mul_weight_mul_pow (L : InterpretationLaws I P) {A B c p n k q s : 𝕜} {j : ℤ} (hk : k = (j : 𝕜))
    (e : A = c * P.pow B p) (h1 : P.powDefined A n) (h2 : P.powDefined B p) (h3 : P.powDefined B q)
    (hq : q = n * p) (hs : s = p * (n + -1 * k)) :
    P.powDefined A (n + -1 * k) ∧ P.powDefined B s ∧
      P.pow A n = c ^ j * P.pow A (n + -1 * k) * (P.pow B s)⁻¹ * P.pow B q := by
  subst hk
  have a0 := L.pow.ne_zero _ _ h1
  have b0 := L.pow.ne_zero _ _ h2
  have y0 := L.alg.ne_zero _ _ h2
  have z0 := L.alg.ne_zero _ _ h3
  have hc : c ≠ 0 := fun h => a0 (by rw [e, h, zero_mul])
  obtain ⟨d1, e1⟩ := L.shift (e := n + -1 * (j : 𝕜)) 1 (-j) h1 rfl (by push_cast; ring) rfl
  obtain ⟨d2, e2⟩ := L.pow_eq_of_two_exponent_integer_shift (e := s) 1 (-j) 0 h3 h2 rfl (by rw [hs, hq]; push_cast; ring) rfl
  refine ⟨d1, d2, ?_⟩
  rw [e1, e2]
  generalize P.pow A n = X at *
  generalize P.pow B q = Z at *
  rw [e]
  generalize P.pow B p = Y at *
  have hY := zpow_ne_zero j y0
  have hC := zpow_ne_zero j hc
  simp only [zpow_neg, mul_zpow, zpow_one, zpow_zero]
  field_simp

theorem InterpretationLaws.hasDerivAt_pow_div_two_powers_eq_zero (L : InterpretationLaws I P) {A B D : 𝕜 → 𝕜} {B' D' p q r s u t : 𝕜} (hB : HasDerivAt B B' t)
    (hD : HasDerivAt D D' t) (hA : ∀ᶠ v in 𝓝 t, A v = P.pow (B v) p * P.pow (D v) q)
    (h1 : P.powDefined (A t) r) (h2 : P.powDefined (B t) p) (h2' : P.powDefined (D t) q)
    (h3 : P.powDefined (B t) s) (h3' : P.powDefined (D t) u) (hs : s = p * r) (hu : u = q * r) :
    HasDerivAt (fun v => P.pow (A v) r * (P.pow (B v) s * P.pow (D v) u)⁻¹) 0 t := by
  obtain ⟨a0, -, -, -, a4⟩ := L.pow_shift h1
  obtain ⟨b0, -, -, -, b4⟩ := L.pow_shift h2
  obtain ⟨-, -, -, -, c4⟩ := L.pow_shift h3
  obtain ⟨d0, -, -, -, b4'⟩ := L.pow_shift h2'
  obtain ⟨-, -, -, -, c4'⟩ := L.pow_shift h3'
  have e := hA.self_of_nhds
  have z := L.alg.ne_zero _ _ h3
  have y := L.alg.ne_zero _ _ h2
  have z' := L.alg.ne_zero _ _ h3'
  have y' := L.alg.ne_zero _ _ h2'
  have dA := ((L.hasDerivAt_pow_comp hB (.inr h2)).fun_mul (L.hasDerivAt_pow_comp hD (.inr h2'))).congr_of_eventuallyEq hA
  refine ((L.hasDerivAt_pow_comp dA (.inr h1)).fun_mul (((L.hasDerivAt_pow_comp hB (.inr h3)).fun_mul
    (L.hasDerivAt_pow_comp hD (.inr h3'))).fun_inv (mul_ne_zero z z'))).congr_deriv ?_
  rw [a4, b4, c4, b4', c4']
  generalize P.pow (A t) r = X
  generalize P.pow (B t) s = Z at *
  generalize P.pow (D t) u = Z' at *
  rw [e, hs, hu]
  generalize P.pow (B t) p = Y at *
  generalize P.pow (D t) q = Y' at *
  field_simp
  ring

theorem InterpretationLaws.pow_eq_weight_mul_two_powers (L : InterpretationLaws I P) {A B D p q n k p' q' s u : 𝕜} {j : ℤ} (hk : k = (j : 𝕜))
    (e : A = P.pow B p * P.pow D q) (h1 : P.powDefined A n) (h2 : P.powDefined B p) (h2' : P.powDefined D q)
    (h3 : P.powDefined B p') (h3' : P.powDefined D q') (hp : p' = p * n) (hq : q' = q * n)
    (hs : s = p * (n + -1 * k)) (hu : u = q * (n + -1 * k)) :
    P.powDefined A (n + -1 * k) ∧ P.powDefined B s ∧ P.powDefined D u ∧
      P.pow A n = P.pow A (n + -1 * k) * (P.pow B s * P.pow D u)⁻¹ * (P.pow B p' * P.pow D q') := by
  subst hk
  have y0 := L.alg.ne_zero _ _ h2
  have z0 := L.alg.ne_zero _ _ h3
  have y0' := L.alg.ne_zero _ _ h2'
  have z0' := L.alg.ne_zero _ _ h3'
  obtain ⟨d1, e1⟩ := L.shift (e := n + -1 * (j : 𝕜)) 1 (-j) h1 rfl (by push_cast; ring) rfl
  obtain ⟨d2, e2⟩ := L.pow_eq_of_two_exponent_integer_shift (e := s) 1 (-j) 0 h3 h2 rfl (by rw [hs, hp]; push_cast; ring) rfl
  obtain ⟨d2', e2'⟩ := L.pow_eq_of_two_exponent_integer_shift (e := u) 1 (-j) 0 h3' h2' rfl (by rw [hu, hq]; push_cast; ring) rfl
  refine ⟨d1, d2, d2', ?_⟩
  rw [e1, e2, e2']
  generalize P.pow A n = X at *
  generalize P.pow B p' = Z at *
  generalize P.pow D q' = Z' at *
  rw [e]
  generalize P.pow B p = Y at *
  generalize P.pow D q = Y' at *
  have hY := zpow_ne_zero j y0
  have hY' := zpow_ne_zero j y0'
  simp only [zpow_neg, mul_zpow, zpow_one, zpow_zero]
  field_simp

end OSR.Toolkit
