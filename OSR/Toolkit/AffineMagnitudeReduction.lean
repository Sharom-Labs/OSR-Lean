module

public import OSR.Toolkit.MagnitudePowerTransfer
public import OSR.Toolkit.PositiveFactor
import OSR.Toolkit.ReductionTwoIntegrals
import OSR.Toolkit.ScaledBase
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-! # Normalize an affine base by the sum of its coefficient magnitudes -/

namespace OSR.Toolkit
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit.MagnitudePowerTransfer

/-- The scale is positive whenever the source affine power is defined. -/
def affineMagnitudeScale : Expr := add (magnitude (v "a")) (magnitude (v "b"))

/-- The base is scaled by a positive number; neither a signed nor a complex factor is split. -/
def normalizedAffinePower (W q : Expr) : Expr :=
  .pow (mul (add (v "a") (mul (v "b") W)) (inv affineMagnitudeScale)) q

variable {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- Domain laws for the coefficient scale in the affine normalization. -/
structure AffineMagnitudeLaws (I : FieldInterpretation 𝕜) (P : PowerExtension I) : Prop where
  absDefined : ∀ a, I.fnDefined .abs a
  positive : ∀ a b, a ≠ 0 ∨ b ≠ 0 → I.lt 0 (I.fn .abs a + I.fn .abs b)
  factor : PositiveFactor I P

theorem AffineMagnitudeLaws.real : AffineMagnitudeLaws .real .real where
  absDefined := fun _ => trivial
  positive := by
    intro a b h
    change 0 < |a| + |b|
    rcases h with h | h
    · exact add_pos_of_pos_of_nonneg (abs_pos.2 h) (abs_nonneg _)
    · exact add_pos_of_nonneg_of_pos (abs_nonneg _) (abs_pos.2 h)
  factor := PositiveFactor.realWithHeads .none

theorem AffineMagnitudeLaws.complex : AffineMagnitudeLaws .complex .complex where
  absDefined := fun _ => trivial
  positive := by
    intro a b h
    have hr : 0 < ‖a‖ + ‖b‖ := by
      rcases h with h | h
      · exact add_pos_of_pos_of_nonneg (norm_pos_iff.2 h) (norm_nonneg _)
      · exact add_pos_of_nonneg_of_pos (norm_nonneg _) (norm_pos_iff.2 h)
    change FieldInterpretation.complex.lt 0 ((‖a‖ : ℂ) + (‖b‖ : ℂ))
    rw [← Complex.ofReal_add]
    exact ⟨rfl, by simp, by simpa using hr⟩
  factor := ⟨(PositiveFactor.complexWithHeads .none).defined, fun _ _ _ => pow_defined_of_scaled_complex⟩

private theorem affine_magnitude_values (L : InterpretationLaws I P) (S : AffineMagnitudeLaws I P)
    {a b w q : 𝕜} (h : P.powDefined (a + b*w) q) :
    let k := I.fn .abs a + I.fn .abs b
    k ≠ 0 ∧ P.powDefined k q ∧ P.powDefined ((a + b*w) * k⁻¹) q ∧
      P.pow k q * P.pow ((a + b*w) * k⁻¹) q = P.pow (a + b*w) q := by
  intro k
  have hm := L.pow.ne_zero _ _ h
  have hk := S.positive a b (by by_contra! hn; simp [hn.1, hn.2] at hm)
  have hd : P.powDefined k q := S.factor.defined _ _ hk
  have h0 := L.pow.ne_zero _ _ hd
  have he : k * ((a + b*w) * k⁻¹) = a + b*w := by field_simp
  have hh : P.powDefined (k * ((a + b*w) * k⁻¹)) q := by rw [he]; exact h
  have h' := S.factor.cancel _ _ _ hk hh
  have hv := (L.alg.mul_base k _ q (.inr hk) hh h').2
  rw [he] at hv
  exact ⟨h0, hd, h', hv.symm⟩

/-- Factor the coefficient magnitude out of an unweighted affine power. -/
theorem affine_magnitude_reduction_holds (L : InterpretationLaws I P) (S : AffineMagnitudeLaws I P) (W : Expr) (q : String)
    (hqx : q ≠ "x") (hqi : q ≠ "I1") :
    ReductionHoldsForAllExponents I P "x" [] (.pow (add (v "a") (mul (v "b") W)) (v q))
      (mul (.pow affineMagnitudeScale (v q)) (v "I1")) [("I1", normalizedAffinePower W (v q))] := by
  refine L.one_integral_reduction_holds fun env _ t hF => ?_
  have ht := hF.self_of_nhds
  simp only [normalizedAffinePower, affineMagnitudeScale, magnitude, mul, add, inv, v] at ht ⊢
  read_rule at ht ⊢
  simp only [Function.update_of_ne hqx, hqi, ite_false] at ht ⊢
  obtain ⟨hw, hp⟩ := ht
  obtain ⟨h0, hd, hr, he⟩ := affine_magnitude_values L S hp
  exact ⟨fun _ => 0, fun _ => P.pow (I.fn .abs (env "a") + I.fn .abs (env "b")) (env q), 0,
    fun _ _ => by simp, hasDerivAt_const _ _, hasDerivAt_const _ _,
    ⟨⟨hw, ⟨⟨S.absDefined _, S.absDefined _⟩, h0⟩⟩, hr⟩, (fun _ => ⟨⟨S.absDefined _, S.absDefined _⟩, hd⟩),
    by rw [zero_add, he]⟩

/-- The magnitude scale for any named pair of affine coefficients. -/
abbrev coefficientMagnitude (a b : String) := add (magnitude (v a)) (magnitude (v b))

/-- Normalize only the affine power, leaving the second factor unchanged. -/
theorem weighted_named_affine_magnitude_reduction_holds (L : InterpretationLaws I P) (S : AffineMagnitudeLaws I P)
    (a b : String) (W V : Expr) (hax : a ≠ "x") (hbx : b ≠ "x") (hai : a ≠ "I1") (hbi : b ≠ "I1") :
    ReductionHoldsForAllExponents I P "x" [] (mul (.pow (add (v a) (mul (v b) W)) (v "m")) V)
      (mul (.pow (coefficientMagnitude a b) (v "m")) (v "I1"))
      [("I1", mul (.pow (mul (add (v a) (mul (v b) W)) (inv (coefficientMagnitude a b))) (v "m")) V)] := by
  refine L.one_integral_reduction_holds fun env _ t hF => ?_
  have ht := hF.self_of_nhds
  simp only [coefficientMagnitude, magnitude, mul, add, inv, v] at ht ⊢
  read_rule at ht ⊢
  simp only [Function.update_of_ne hax, Function.update_of_ne hbx, hai, hbi, ite_false] at ht ⊢
  obtain ⟨⟨hw, hp⟩, hv⟩ := ht
  obtain ⟨h0, hd, hr, he⟩ := affine_magnitude_values L S hp
  exact ⟨fun _ => 0, fun _ => P.pow (I.fn .abs (env a) + I.fn .abs (env b)) (env "m"), 0,
    fun _ _ => by simp, hasDerivAt_const _ _, hasDerivAt_const _ _,
    ⟨⟨⟨hw, ⟨⟨S.absDefined _, S.absDefined _⟩, h0⟩⟩, hr⟩, hv⟩,
    (fun _ => ⟨⟨S.absDefined _, S.absDefined _⟩, hd⟩), by rw [zero_add, ← mul_assoc, he]⟩

/-- An independent weight is not normalized or split. -/
theorem weighted_affine_magnitude_reduction_holds (L : InterpretationLaws I P) (S : AffineMagnitudeLaws I P) (W V : Expr) :
    ReductionHoldsForAllExponents I P "x" [] (mul (.pow (add (v "a") (mul (v "b") W)) (v "m")) V)
      (mul (.pow affineMagnitudeScale (v "m")) (v "I1")) [("I1", mul (normalizedAffinePower W (v "m")) V)] :=
  weighted_named_affine_magnitude_reduction_holds L S "a" "b" W V (by decide) (by decide) (by decide) (by decide)

/-- Real coefficient magnitudes are unaffected by the interpretation of the other heads. -/
theorem AffineMagnitudeLaws.realWithHeads (E : HeadInterpretation ℝ) :
    AffineMagnitudeLaws (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) :=
  ⟨real.absDefined, real.positive, PositiveFactor.realWithHeads E⟩

end OSR.Toolkit
