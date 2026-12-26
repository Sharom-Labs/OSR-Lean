module

public import OSR.Toolkit.LinearCombination
import OSR.Toolkit.FactorSlope

@[expose] public section

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- Extract the power of the variable from a scaled monomial, keeping its actual local factor.
Only the exponents that occur must have values: the variable need not be off its branch cut
when those exponents are integers. -/
theorem InterpretationLaws.hasDerivAt_monomial_factor_zero {𝕜 : Type} [RCLike 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    {a n p e t : 𝕜} {k : ℤ} (he : e = p + -1 * k) (hn : P.powDefined t n)
    (hp : P.powDefined (a * P.pow t n) p) (hx : P.powDefined t (n * p)) :
    a ≠ 0 ∧ P.powDefined (a * P.pow t n) e ∧ P.powDefined t (n * e) ∧
      HasDerivAt (fun v => a ^ k * P.pow (a * P.pow v n) e * (P.pow v (n * e))⁻¹) 0 t ∧
      a ^ k * P.pow (a * P.pow t n) e * (P.pow t (n * e))⁻¹ * P.pow t (n * p) =
        P.pow (a * P.pow t n) p := by
  have n0 := L.pow.ne_zero _ _ hn
  have a0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ hp)
  have dh := L.pow_exponent_split he hp
  have hd : P.powDefined t (n * e) := by
    have key := (L.alg.add t _ _ hx (L.alg.mul_int t n (-k) hn).1).1
    convert key using 1
    rw [he]
    push_cast
    ring
  have st : HasLogarithmicDerivativeAt (fun x : 𝕜 => x) t⁻¹ t :=
    ⟨n0, (hasDerivAt_id' t).congr_deriv (by simp [n0])⟩
  have sU := (HasLogarithmicDerivativeAt.const a0 t).mul (st.pow L hn)
  have sD := st.pow L hd
  refine ⟨a0, dh.1, hd,
    (((HasLogarithmicDerivativeAt.const (zpow_ne_zero k a0) t).mul (sU.pow L dh.1)).mul
      sD.inv).hasDerivAt_zero (by ring), ?_⟩
  rw [dh.2, (L.pow_mul_split he hn hd).2, mul_zpow]
  have h0 := L.alg.ne_zero _ _ hd
  field_simp

end OSR.Toolkit
