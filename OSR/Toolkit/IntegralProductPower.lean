module

public import OSR.Toolkit.LinearCombination
import OSR.Toolkit.LocallyConstantMonomials

@[expose] public section

/-! # An integral power of a product of powers -/

namespace OSR.Toolkit

open OSR.Calculus OSR.FractionalPower

/-- The integer outer power distributes over a product, even when the
individual inner powers are not continuous. -/
theorem InterpretationLaws.integral_product_power {𝕜 : Type} [RCLike 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    {a v w z m n q p : 𝕜} {j : ℤ} (hp : p = j) (ha : a ≠ 0)
    (hv : P.powDefined v m) (hw : P.powDefined w n) (hz : P.powDefined z q) :
    let u := a * P.pow v m * P.pow w n * P.pow z q
    P.powDefined u p ∧ P.powDefined v (m * p) ∧ P.powDefined w (n * p) ∧
      P.powDefined z (q * p) ∧ P.pow v (m * p) * P.pow w (n * p) * P.pow z (q * p) ≠ 0 ∧
      P.pow u p = a ^ j * (P.pow v (m * p) * P.pow w (n * p) * P.pow z (q * p)) := by
  subst p
  dsimp only
  have A := PowerEquals.self hv
  have B := PowerEquals.self hw
  have C := PowerEquals.self hz
  have hd := mul_ne_zero (mul_ne_zero (mul_ne_zero ha (A.ne_zero L)) (B.ne_zero L)) (C.ne_zero L)
  have av := (A.zpow L j).congr (b := m * (j : 𝕜)) (by ring)
  have bw := (B.zpow L j).congr (b := n * (j : 𝕜)) (by ring)
  have cz := (C.zpow L j).congr (b := q * (j : 𝕜)) (by ring)
  refine ⟨L.pow.int_defined _ _ hd, av.1, bw.1, cz.1,
    mul_ne_zero (mul_ne_zero (L.pow_ne av.1) (L.pow_ne bw.1)) (L.pow_ne cz.1), ?_⟩
  rw [L.pow.pow_int, av.2, bw.2, cz.2]
  simp only [mul_zpow]
  ring

/-- The printed extraction factor is `a^p` whenever `p` and the extracted
order `k` are integers. The denominator's three powers are all defined. -/
theorem InterpretationLaws.integral_product_power_factor {𝕜 : Type} [RCLike 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    {a v w z m n q p K : 𝕜} (hp : ∃ j : ℤ, p = j) (hk : ∃ k : ℤ, K = k)
    (hv : P.powDefined v m) (hw : P.powDefined w n) (hz : P.powDefined z q)
    (hu : P.powDefined (a * P.pow v m * P.pow w n * P.pow z q) p) :
    let u := a * P.pow v m * P.pow w n * P.pow z q
    let e := p + -1 * K
    P.powDefined a K ∧ P.powDefined u e ∧ P.powDefined v (m * e) ∧ P.powDefined w (n * e) ∧
      P.powDefined z (q * e) ∧ P.pow v (m * e) * P.pow w (n * e) * P.pow z (q * e) ≠ 0 ∧
      P.powDefined v (m * p) ∧ P.powDefined w (n * p) ∧ P.powDefined z (q * p) ∧
      P.pow a K * P.pow u e * (P.pow v (m * e) * P.pow w (n * e) * P.pow z (q * e))⁻¹ = P.pow a p ∧
      P.pow a p * (P.pow v (m * p) * P.pow w (n * p) * P.pow z (q * p)) = P.pow u p := by
  obtain ⟨j, rfl⟩ := hp
  obtain ⟨k, rfl⟩ := hk
  dsimp only
  have ha : a ≠ 0 := fun h => L.pow.ne_zero _ _ hu (by rw [h]; simp)
  have he : (j : 𝕜) + -1 * (k : 𝕜) = ((j - k : ℤ) : 𝕜) := by push_cast; ring
  rw [he]
  obtain ⟨du, dv, dw, dz, h0, h⟩ := L.integral_product_power (j := j - k) rfl ha hv hw hz
  obtain ⟨_, dpv, dpw, dpz, _, hp⟩ := L.integral_product_power (j := j) rfl ha hv hw hz
  refine ⟨L.pow.int_defined _ _ ha, du, dv, dw, dz, h0, dpv, dpw, dpz, ?_, ?_⟩
  · rw [h, L.pow.pow_int, L.pow.pow_int, ← mul_assoc, ← zpow_add₀ ha,
      show k + (j - k) = j by omega, mul_inv_cancel_right₀ h0]
  · rw [L.pow.pow_int, ← hp]

end OSR.Toolkit
