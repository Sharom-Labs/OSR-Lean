module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_07_04.StatedRules018To033OfTwoPowersOfSinOrCos
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # Rubi section 4.7.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.7.4 #26: lowering `p` by 1. -/
theorem rubi04_07_04Rule026SinPowerOverCosRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_04Rule026SinPowerOverCosRewriting.conditions
      rubi04_07_04Rule026SinPowerOverCosRewriting.body rubi04_07_04Rule026SinPowerOverCosRewriting.result
      rubi04_07_04Rule026SinPowerOverCosRewriting.integrals := by
  intro env hcs t hF
  simp [rubi04_07_04Rule026SinPowerOverCosRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "g" = g, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨he1, ⟨hn1, he2⟩, -, hi1⟩ := hcs
  have hn1 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hn1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (g * I.sin (c + d * x)) (p + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1.const_mul _).congr_deriv ?_
  have hp1 : P.pow (g * I.sin (c + d * t)) (p + (-1)) = P.pow (g * I.sin (c + d * t)) p /
    (g * I.sin (c + d * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1]
  clear hba hbb hd1 h1 hp1
  have hb2 : d * b⁻¹ = 2 := by assumption
  have hb3 : b ≠ 0 := by
    rintro rfl
    simp at hb2
  have hb4 : d = 2 * b := by
    field_simp at hb2
    linear_combination hb2
  have hb5 : c = 2 * a := mul_left_cancel₀ hb3 (by
    have h0 : b * c + -(a * d) = 0 := by assumption
    rw [hb4] at h0
    linear_combination h0)
  have hb6 : c + d * t = 2 * (a + b * t) := by
    rw [hb4, hb5]
    ring
  have hb7 := fc.sin_two (a + b * t)
  have hb8 := fc.cos_two (a + b * t)
  rw [← hb6] at hb7 hb8
  generalize P.pow (g * I.sin (c + d * t)) (p + (-1)) = W1 at *
  generalize P.pow (g * I.sin (c + d * t)) p = W2 at *
  have hsc2 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn1 at *
  generalize I.cos (c + d * t) = cs1 at *
  have hsc4 := fc.sq (a + b * t)
  generalize I.sin (a + b * t) = sn2 at *
  generalize I.cos (a + b * t) = cs2 at *
  have hba_g : g ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hba0
  field_simp
  grind

theorem rubi04_07_04Rule026SinPowerOverCosRewriting_holds_real : rubi04_07_04Rule026SinPowerOverCosRewriting.HoldsForAllExponents .real :=
  rubi04_07_04Rule026SinPowerOverCosRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_07_04Rule026SinPowerOverCosRewriting_holds_complex : rubi04_07_04Rule026SinPowerOverCosRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_07_04Rule026SinPowerOverCosRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

/-- 4.7.4 #27: lowering `p` by 1. -/
theorem rubi04_07_04Rule027SinPowerOverSinRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_04Rule027SinPowerOverSinRewriting.conditions
      rubi04_07_04Rule027SinPowerOverSinRewriting.body rubi04_07_04Rule027SinPowerOverSinRewriting.result
      rubi04_07_04Rule027SinPowerOverSinRewriting.integrals := by
  intro env hcs t hF
  simp [rubi04_07_04Rule027SinPowerOverSinRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "g" = g, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨he1, ⟨hn1, he2⟩, -, hi1⟩ := hcs
  have hn1 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hn1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (g * I.sin (c + d * x)) (p + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1.const_mul _).congr_deriv ?_
  have hp1 : P.pow (g * I.sin (c + d * t)) (p + (-1)) = P.pow (g * I.sin (c + d * t)) p /
    (g * I.sin (c + d * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1]
  clear hba hbb hd1 h1 hp1
  have hb2 : d * b⁻¹ = 2 := by assumption
  have hb3 : b ≠ 0 := by
    rintro rfl
    simp at hb2
  have hb4 : d = 2 * b := by
    field_simp at hb2
    linear_combination hb2
  have hb5 : c = 2 * a := mul_left_cancel₀ hb3 (by
    have h0 : b * c + -(a * d) = 0 := by assumption
    rw [hb4] at h0
    linear_combination h0)
  have hb6 : c + d * t = 2 * (a + b * t) := by
    rw [hb4, hb5]
    ring
  have hb7 := fc.sin_two (a + b * t)
  have hb8 := fc.cos_two (a + b * t)
  rw [← hb6] at hb7 hb8
  generalize P.pow (g * I.sin (c + d * t)) (p + (-1)) = W1 at *
  generalize P.pow (g * I.sin (c + d * t)) p = W2 at *
  have hsc2 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn1 at *
  generalize I.cos (c + d * t) = cs1 at *
  have hsc4 := fc.sq (a + b * t)
  generalize I.sin (a + b * t) = sn2 at *
  generalize I.cos (a + b * t) = cs2 at *
  have hba_g : g ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hba0
  field_simp
  grind

theorem rubi04_07_04Rule027SinPowerOverSinRewriting_holds_real : rubi04_07_04Rule027SinPowerOverSinRewriting.HoldsForAllExponents .real :=
  rubi04_07_04Rule027SinPowerOverSinRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_07_04Rule027SinPowerOverSinRewriting_holds_complex : rubi04_07_04Rule027SinPowerOverSinRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_07_04Rule027SinPowerOverSinRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

end

end OSR.Rubi
