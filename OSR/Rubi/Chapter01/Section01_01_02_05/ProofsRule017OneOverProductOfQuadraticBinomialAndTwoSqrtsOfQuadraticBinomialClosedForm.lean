module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_05.StatedRules017To019
import OSR.FractionalPower.WithExt
import OSR.Rubi.Stated.Common
import OSR.Toolkit.EllipticPi
import OSR.Toolkit.EllipticRoot

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.5: proofs (core v2 layout, docs/core-v2.md)

`∫ 1/((a + b x²) √(c + d x²) √(e + f x²)) dx` for `c, e > 0` and `d/c < 0`.  With
`y = √(-d/c) x`, `a + b x² = a (1 - n y²)` for `n = b c/(a d)` and `e + f x² = e (1 - m y²)` for
`m = c f/(d e)`.  The result also holds past the poles of the integrand, where `EllipticPi` is a
principal value. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

theorem rubi01_01_02_05Rule017OneOverProductOfQuadraticBinomialAndTwoSqrtsOfQuadraticBinomialClosedForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_05Rule017OneOverProductOfQuadraticBinomialAndTwoSqrtsOfQuadraticBinomialClosedForm.heads rubi01_01_02_05Rule017OneOverProductOfQuadraticBinomialAndTwoSqrtsOfQuadraticBinomialClosedForm .real := by
  refine ⟨ellipticPi_allHeadsHaveMeaning_real, fun E hE env hcs t hF => ?_⟩
  have K := PowerDerivativeLaws.realWithHeads E
  have hv : ∀ n φ m, E.head ⟨"rubi1", "EllipticPi"⟩ [n, φ, m] = _ :=
    fun n φ m => (ReadsPi.real hE n φ m).1
  have hd : ∀ n φ m, E.headDefined ⟨"rubi1", "EllipticPi"⟩ [n, φ, m] ↔ _ :=
    fun n φ m => (ReadsPi.real hE n φ m).2
  simp [rubi01_01_02_05Rule017OneOverProductOfQuadraticBinomialAndTwoSqrtsOfQuadraticBinomialClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hv, hd, K.pow_two,
    K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, intValue?_two_real,
    intValue?_neg_one_real] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨hr, hc, he, ha⟩ := hcs
  have hdc : d * c⁻¹ < 0 :=
    neg_pos.1 (Real.sqrt_pos.1 (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hr.2)))
  have hd0 : d ≠ 0 := by
    rintro rfl
    simp at hdc
  have hq : 0 < √(-(d * c⁻¹)) := Real.sqrt_pos.2 (by linarith)
  have hq2 : √(-(d * c⁻¹)) ^ 2 = -(d * c⁻¹) := Real.sq_sqrt (by linarith)
  generalize √(-(d * c⁻¹)) = q at *
  obtain ⟨⟨h1, h2⟩, h3⟩ := hF
  have hw : ∀ v, a + b * v ^ 2 = a * (1 - b * c * (d⁻¹ * a⁻¹) * (q * v) ^ 2) := fun v => by
    rw [mul_pow, hq2]; field_simp; ring
  have hr : ∀ v, c + d * v ^ 2 = c * (1 - (q * v) ^ 2) := fun v => by
    rw [mul_pow, hq2]; field_simp; ring
  have hs : ∀ v, e + f * v ^ 2 = e * (1 - c * f * (e⁻¹ * d⁻¹) * (q * v) ^ 2) := fun v => by
    rw [mul_pow, hq2]; field_simp; ring
  have h : ∀ᶠ v in 𝓝 t, a + b * v ^ 2 ≠ 0 ∧ 0 < c + d * v ^ 2 ∧ 0 < e + f * v ^ 2 := by
    filter_upwards [h1, h2, h3] with v g1 g2 g3
    have g := K.ne_zero_of_ne_zero_or_powDefined_neg_one (g3.imp_left fun h =>
      mul_ne_zero (mul_ne_zero h.1.1 h.1.2) h.2)
    have g4 := left_ne_zero_of_mul g
    exact ⟨left_ne_zero_of_mul g4, Real.sqrt_pos.1 (lt_of_le_of_ne (Real.sqrt_nonneg _)
      (right_ne_zero_of_mul g4).symm), Real.sqrt_pos.1 (lt_of_le_of_ne (Real.sqrt_nonneg _)
      (right_ne_zero_of_mul g).symm)⟩
  obtain ⟨g1, g2, g3⟩ := hasDerivAt_ellipticPi_arcsin ha hc he hw hr hs h
  have hc0 := (Real.sqrt_pos.2 hc).ne'
  have he0 := (Real.sqrt_pos.2 he).ne'
  refine ⟨⟨⟨⟨⟨hc.le, he.le⟩, Or.inl hc.ne', hdc.le⟩, Or.inl ⟨⟨⟨ha, hc0⟩, he0⟩, hq.ne'⟩⟩,
    ⟨Or.inl ⟨ha, hd0⟩, ⟨⟨Or.inl hc.ne', hdc.le⟩, g1.mono fun _ h => h.1, g1.mono fun _ h => h.2⟩,
      Or.inl ⟨hd0, he.ne'⟩⟩, g2⟩,
    (g3.const_mul (q⁻¹ * ((√e)⁻¹ * ((√c)⁻¹ * a⁻¹)))).congr_deriv ?_⟩
  field_simp

end

end OSR.Rubi
