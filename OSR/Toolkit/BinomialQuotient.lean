module

public import OSR.Toolkit.LinearCombination
import OSR.Toolkit.PowerWeight

@[expose] public section

/-! The substitution `y = x^n / (a + b x^n)` over ℂ. -/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- The substituted argument has nonzero derivative wherever both source powers are defined. -/
theorem InterpretationLaws.hasStrictDerivAt_pow_div_binomial {𝕜 : Type} [RCLike 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {a b n v : 𝕜}
    (hn : n ≠ 0) (ha : a ≠ 0)
    (hv : P.powDefined v n) (hQ : a + b * P.pow v n ≠ 0) :
    HasStrictDerivAt (fun w : 𝕜 => P.pow w n * (a + b * P.pow w n)⁻¹)
      (n * P.pow v n * v⁻¹ * a * ((a + b * P.pow v n) ^ 2)⁻¹) v ∧
    n * P.pow v n * v⁻¹ * a * ((a + b * P.pow v n) ^ 2)⁻¹ ≠ 0 := by
  have v0 := L.pow.ne_zero _ _ hv
  have p0 := L.alg.ne_zero _ _ hv
  have d := hasStrictDerivAt_mul_pow L.pow hv (1 : 𝕜)
  change HasStrictDerivAt (fun w : 𝕜 => 1 * (P.pow w n)) (n * (1 * P.pow v n) * v⁻¹) v at d
  simp only [one_mul] at d
  have di : HasStrictDerivAt (fun w : 𝕜 => (a + b * P.pow w n)⁻¹) _ v :=
    (hasStrictDerivAt_inv hQ).comp v ((d.const_mul b).const_add a)
  refine ⟨(d.mul di).congr_deriv ?_,
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hn p0) (inv_ne_zero v0)) ha)
      (inv_ne_zero (pow_ne_zero 2 hQ))⟩
  change n * P.pow v n * v⁻¹ * (a + b * P.pow v n)⁻¹ + P.pow v n *
    (-((a + b * P.pow v n) ^ 2)⁻¹ * (b * (n * P.pow v n * v⁻¹))) = _
  generalize P.pow v n = X at hQ ⊢
  field_simp
  ring

end OSR.Toolkit
