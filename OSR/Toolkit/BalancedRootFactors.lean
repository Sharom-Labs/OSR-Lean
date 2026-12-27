module

public import OSR.Toolkit.LinearCombinationNear
import OSR.Toolkit.HalfRoot
import OSR.Toolkit.RootQuotient

@[expose] public section

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower

/-- A nonzero root splits into balanced factors after a positive square scaling. The statement
uses the actual roots, not a sign chosen from the squared identity. -/
theorem InterpretationLawsNearPoint.balanced_root_factors {𝕜 : Type} [RCLike 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I}
    (N : InterpretationLawsNearPoint I P) [PowerOfConjugatesLaw I P]
    {r s u v w : 𝕜} (hr : I.lt 0 r) (hs : I.lt 0 s) (hw : I.rootDefined w 2)
    (hw0 : I.root w 2 ≠ 0) (hsum : u + v = 2 * r) (hprod : u * v = (s * s) * w) :
    I.rootDefined u 2 ∧ I.rootDefined v 2 ∧ I.root u 2 ≠ 0 ∧ I.root v 2 ≠ 0 ∧
      I.root u 2 * I.root v 2 = s * I.root w 2 := by
  have L := N.toInterpretationLaws
  have s0 := (N.root_of_pos s hs).2
  have w0 := (L.radicand_ne_zero_of_root_ne_zero ⟨hw, hw0⟩).2
  have uv0 : u * v ≠ 0 := hprod ▸ mul_ne_zero (mul_ne_zero s0 s0) w0
  have hpos := N.lt_mul _ _ hs hs
  have scaled := N.scale_mul (s * s) w 2⁻¹ (.inr hpos) (mul_ne_zero s0 s0) (N.root_pow _ _ hw w0)
  have hw' := N.root_of_half (s * s * w) _ 1 scaled (by norm_num [← two_mul])
  have huv : I.rootDefined (u * v) 2 := hprod ▸ hw'
  have fac := N.root_mul_of_positive_weighted_sum u v r r hr hr (by linear_combination r * hsum)
  obtain ⟨hu, hv⟩ := fac.1.mp huv
  refine ⟨hu, hv, (L.root_sq_eq_and_root_ne_zero ⟨hu, left_ne_zero_of_mul uv0⟩).2.2.2,
    (L.root_sq_eq_and_root_ne_zero ⟨hv, right_ne_zero_of_mul uv0⟩).2.2.2, ?_⟩
  rw [← fac.2 huv, hprod, (N.root_mul_eq_root_mul_root _ _ hpos hw').2, N.root_mul_self hs]

/-- Split the nonzero square root of an even quartic with positive discriminant and negative leading coefficient. -/
theorem InterpretationLawsNearPoint.even_quartic_root_factors {𝕜 : Type} [RCLike 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I}
    (N : InterpretationLawsNearPoint I P) [PowerOfConjugatesLaw I P]
    {a b c x : 𝕜} (hc : I.lt c 0) (hd : I.lt 0 (b ^ 2 + -1 * 4 * a * c))
    (hw : I.rootDefined (a + b * x ^ 2 + c * x ^ 4) 2)
    (hw0 : I.root (a + b * x ^ 2 + c * x ^ 4) 2 ≠ 0) :
    let Δ := b ^ 2 + -1 * 4 * a * c
    let u := b + I.root Δ 2 + 2 * c * x ^ 2
    let v := -1 * b + I.root Δ 2 + -1 * 2 * c * x ^ 2
    I.rootDefined u 2 ∧ I.rootDefined v 2 ∧ I.root u 2 ≠ 0 ∧ I.root v 2 ≠ 0 ∧
      I.root u 2 * I.root v 2 = (2 * I.root (-1 * c) 2) * I.root (a + b * x ^ 2 + c * x ^ 4) 2 := by
  dsimp
  have hc' : I.lt 0 (-1 * c) := by simpa using N.lt_neg _ hc
  have hs := N.lt_mul _ _ (N.lt_nat 2 two_ne_zero) (N.root_lt _ hc')
  have hd2 := N.root_sq _ (N.root_of_pos _ hd).1
  have hc2 := N.root_sq _ (N.root_of_pos _ hc').1
  refine N.balanced_root_factors (N.root_lt _ hd) hs hw hw0 (by ring) ?_
  rw [show (2 * I.root (-1 * c) 2) * (2 * I.root (-1 * c) 2) = -4 * c by
    linear_combination 4 * hc2]
  linear_combination hd2

/-- The corresponding factorization when the middle coefficient vanishes. -/
theorem InterpretationLawsNearPoint.even_quartic_binomial_root_factors {𝕜 : Type} [RCLike 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I}
    (N : InterpretationLawsNearPoint I P) [PowerOfConjugatesLaw I P]
    {a c x : 𝕜} (ha : I.lt 0 a) (hc : I.lt c 0)
    (hw : I.rootDefined (a + c * x ^ 4) 2) (hw0 : I.root (a + c * x ^ 4) 2 ≠ 0) :
    let Δ := -1 * a * c
    let u := I.root Δ 2 + c * x ^ 2
    let v := I.root Δ 2 + -1 * c * x ^ 2
    I.rootDefined u 2 ∧ I.rootDefined v 2 ∧ I.root u 2 ≠ 0 ∧ I.root v 2 ≠ 0 ∧
      I.root u 2 * I.root v 2 = I.root (-1 * c) 2 * I.root (a + c * x ^ 4) 2 := by
  dsimp
  have hc' : I.lt 0 (-1 * c) := by simpa using N.lt_neg _ hc
  have hd : I.lt 0 (-1 * a * c) := by
    rw [show -1 * a * c = a * (-1 * c) by ring]
    exact N.lt_mul _ _ ha hc'
  have hd2 := N.root_sq _ (N.root_of_pos _ hd).1
  have hc2 := N.root_sq _ (N.root_of_pos _ hc').1
  refine N.balanced_root_factors (N.root_lt _ hd) (N.root_lt _ hc') hw hw0 (by ring) ?_
  rw [← pow_two, hc2]
  linear_combination hd2

end OSR.Toolkit
