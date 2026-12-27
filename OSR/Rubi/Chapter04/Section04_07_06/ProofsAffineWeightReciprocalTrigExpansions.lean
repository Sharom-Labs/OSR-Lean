module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_07_06.StatedRules001To024
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # Expand reciprocal trigonometric powers under an affine weight -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

def rubi04_07_06Rule012LinearPowerTimesCscTimesCotPowerExpansionWithoutSelectionTests : CalculusRule := { rubi04_07_06Rule012LinearPowerTimesCscTimesCotPowerExpansion with
  id := "integration.rubi04_07_06Rule012LinearPowerTimesCscTimesCotPowerExpansionWithoutSelectionTests"
  legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.6 (c+d x)^m trig(a+b x)^n trig(a+b x)^p:12"
  conditions := [] }

theorem rubi04_07_06Rule012LinearPowerTimesCscTimesCotPowerExpansionWithoutSelectionTests_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_06Rule012LinearPowerTimesCscTimesCotPowerExpansionWithoutSelectionTests.conditions
      rubi04_07_06Rule012LinearPowerTimesCscTimesCotPowerExpansionWithoutSelectionTests.body rubi04_07_06Rule012LinearPowerTimesCscTimesCotPowerExpansionWithoutSelectionTests.result
      rubi04_07_06Rule012LinearPowerTimesCscTimesCotPowerExpansionWithoutSelectionTests.integrals := by
  intro env _ t hF
  simp [rubi04_07_06Rule012LinearPowerTimesCscTimesCotPowerExpansionWithoutSelectionTests, rubi04_07_06Rule012LinearPowerTimesCscTimesCotPowerExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "p" = p at *
  have e3 (x : 𝕜) : P.pow x 3 = x ^ 3 := by exact_mod_cast K.pow_int x 3
  simp only [e3] at *
  obtain ⟨⟨hb1, hb2⟩, hb3, hb4⟩ := hF
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := fc.csc_ne _ hb2.self_of_nhds
  have hb30 := fc.cot_ne _ hb3.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn UnaryOperation.cot (a + b * x)) (p + (-2)) :=
    hb4.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ?_⟩
  refine ((h1.fun_neg).fun_add h2).congr_deriv ?_
  have hp1 : P.pow (I.fn UnaryOperation.cot (a + b * t)) (p + (-2)) = P.pow (I.fn UnaryOperation.cot (a + b * t)) p /
    (I.fn UnaryOperation.cot (a + b * t)) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb40 p (p + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb40)).symm
  simp only [hp1]
  clear hb1 hb2 hb3 hb4 hd1 h1 h2 hp1
  simp only [fc.cot_eq, fc.csc_eq] at *
  generalize P.pow (I.cos (a + b * t) * (I.sin (a + b * t))⁻¹) (p + (-2)) = W1 at *
  generalize P.pow (I.cos (a + b * t) * (I.sin (a + b * t))⁻¹) p = W2 at *
  generalize P.pow (c + d * t) m = W3 at *
  have hsc3 := fc.sq (a + b * t)
  generalize I.sin (a + b * t) = sn1 at *
  generalize I.cos (a + b * t) = cs1 at *
  generalize hz1 : c + d * t = z1 at *
  have hb4_cs1 : cs1 ≠ 0 := by
    rintro rfl
    simp at hb40
  have hb4_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hb40
  field_simp
  subst hz1
  grind

theorem rubi04_07_06Rule012LinearPowerTimesCscTimesCotPowerExpansionWithoutSelectionTests_holds_real : rubi04_07_06Rule012LinearPowerTimesCscTimesCotPowerExpansionWithoutSelectionTests.HoldsForAllExponents .real :=
  rubi04_07_06Rule012LinearPowerTimesCscTimesCotPowerExpansionWithoutSelectionTests_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_07_06Rule012LinearPowerTimesCscTimesCotPowerExpansionWithoutSelectionTests_holds_complex : rubi04_07_06Rule012LinearPowerTimesCscTimesCotPowerExpansionWithoutSelectionTests.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_07_06Rule012LinearPowerTimesCscTimesCotPowerExpansionWithoutSelectionTests_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

def rubi04_07_06Rule013LinearPowerTimesCscPowerTimesCotPowerExpansionWithoutSelectionTests : CalculusRule := { rubi04_07_06Rule013LinearPowerTimesCscPowerTimesCotPowerExpansion with
  id := "integration.rubi04_07_06Rule013LinearPowerTimesCscPowerTimesCotPowerExpansionWithoutSelectionTests"
  legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.6 (c+d x)^m trig(a+b x)^n trig(a+b x)^p:13"
  conditions := [] }

theorem rubi04_07_06Rule013LinearPowerTimesCscPowerTimesCotPowerExpansionWithoutSelectionTests_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_06Rule013LinearPowerTimesCscPowerTimesCotPowerExpansionWithoutSelectionTests.conditions
      rubi04_07_06Rule013LinearPowerTimesCscPowerTimesCotPowerExpansionWithoutSelectionTests.body rubi04_07_06Rule013LinearPowerTimesCscPowerTimesCotPowerExpansionWithoutSelectionTests.result
      rubi04_07_06Rule013LinearPowerTimesCscPowerTimesCotPowerExpansionWithoutSelectionTests.integrals := by
  intro env _ t hF
  simp [rubi04_07_06Rule013LinearPowerTimesCscPowerTimesCotPowerExpansionWithoutSelectionTests, rubi04_07_06Rule013LinearPowerTimesCscPowerTimesCotPowerExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env
    "p" = p at *
  obtain ⟨⟨hb1, hb2, hb3⟩, hb4, hb5⟩ := hF
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := fc.csc_ne _ hb2.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hb40 := fc.cot_ne _ hb4.self_of_nhds
  have hb50 := K.ne_zero _ _ hb5.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn UnaryOperation.cot (a + b * x)) (p + (-2)) :=
    hb5.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn UnaryOperation.csc (a + b * x)) (n + 2) :=
    hb3.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ?_⟩
  refine ((h1.fun_neg).fun_add h2).congr_deriv ?_
  have hp1 : P.pow (I.fn UnaryOperation.cot (a + b * t)) (p + (-2)) = P.pow (I.fn UnaryOperation.cot (a + b * t)) p /
    (I.fn UnaryOperation.cot (a + b * t)) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb50 p (p + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb50)).symm
  have hp2 : P.pow (I.fn UnaryOperation.csc (a + b * t)) (n + 2) = P.pow (I.fn UnaryOperation.csc (a + b * t)) n *
    (I.fn UnaryOperation.csc (a + b * t)) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb30 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hb1 hb2 hb3 hb4 hb5 hd1 hd2 h1 h2 hp1 hp2
  simp only [fc.cot_eq, fc.csc_eq] at *
  generalize P.pow (I.cos (a + b * t) * (I.sin (a + b * t))⁻¹) (p + (-2)) = W1 at *
  generalize P.pow (I.cos (a + b * t) * (I.sin (a + b * t))⁻¹) p = W2 at *
  generalize P.pow ((I.sin (a + b * t))⁻¹) (n + 2) = W3 at *
  generalize P.pow ((I.sin (a + b * t))⁻¹) n = W4 at *
  generalize P.pow (c + d * t) m = W5 at *
  have hsc5 := fc.sq (a + b * t)
  generalize I.sin (a + b * t) = sn1 at *
  generalize I.cos (a + b * t) = cs1 at *
  generalize hz1 : c + d * t = z1 at *
  have hb3_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hb30
  have hb5_cs1 : cs1 ≠ 0 := by
    rintro rfl
    simp at hb50
  have hb5_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hb50
  field_simp
  subst hz1
  grind

theorem rubi04_07_06Rule013LinearPowerTimesCscPowerTimesCotPowerExpansionWithoutSelectionTests_holds_real : rubi04_07_06Rule013LinearPowerTimesCscPowerTimesCotPowerExpansionWithoutSelectionTests.HoldsForAllExponents .real :=
  rubi04_07_06Rule013LinearPowerTimesCscPowerTimesCotPowerExpansionWithoutSelectionTests_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_07_06Rule013LinearPowerTimesCscPowerTimesCotPowerExpansionWithoutSelectionTests_holds_complex : rubi04_07_06Rule013LinearPowerTimesCscPowerTimesCotPowerExpansionWithoutSelectionTests.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_07_06Rule013LinearPowerTimesCscPowerTimesCotPowerExpansionWithoutSelectionTests_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

def rubi04_07_06Rule010LinearPowerTimesSecTimesTanPowerExpansionWithoutSelectionTests : CalculusRule := { rubi04_07_06Rule010LinearPowerTimesSecTimesTanPowerExpansion with
  id := "integration.rubi04_07_06Rule010LinearPowerTimesSecTimesTanPowerExpansionWithoutSelectionTests"
  legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.6 (c+d x)^m trig(a+b x)^n trig(a+b x)^p:10"
  conditions := [] }

theorem rubi04_07_06Rule010LinearPowerTimesSecTimesTanPowerExpansionWithoutSelectionTests_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_06Rule010LinearPowerTimesSecTimesTanPowerExpansionWithoutSelectionTests.conditions
      rubi04_07_06Rule010LinearPowerTimesSecTimesTanPowerExpansionWithoutSelectionTests.body rubi04_07_06Rule010LinearPowerTimesSecTimesTanPowerExpansionWithoutSelectionTests.result
      rubi04_07_06Rule010LinearPowerTimesSecTimesTanPowerExpansionWithoutSelectionTests.integrals := by
  intro env _ t hF
  simp [rubi04_07_06Rule010LinearPowerTimesSecTimesTanPowerExpansionWithoutSelectionTests, rubi04_07_06Rule010LinearPowerTimesSecTimesTanPowerExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "p" = p at *
  have e3 (x : 𝕜) : P.pow x 3 = x ^ 3 := by exact_mod_cast K.pow_int x 3
  simp only [e3] at *
  obtain ⟨⟨hb1, hb2⟩, hb3, hb4⟩ := hF
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := fc.sec_ne _ hb2.self_of_nhds
  have hb30 := fc.tan_ne _ hb3.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.tan (a + b * x)) (p + (-2)) :=
    hb4.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ?_⟩
  refine ((h1.fun_neg).fun_add h2).congr_deriv ?_
  have hp1 : P.pow (I.tan (a + b * t)) (p + (-2)) = P.pow (I.tan (a + b * t)) p /
    (I.tan (a + b * t)) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb40 p (p + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb40)).symm
  simp only [hp1]
  clear hb1 hb2 hb3 hb4 hd1 h1 h2 hp1
  simp only [fc.tan_eq, fc.sec_eq] at *
  generalize P.pow (I.sin (a + b * t) * (I.cos (a + b * t))⁻¹) (p + (-2)) = W1 at *
  generalize P.pow (I.sin (a + b * t) * (I.cos (a + b * t))⁻¹) p = W2 at *
  generalize P.pow (c + d * t) m = W3 at *
  have hsc3 := fc.sq (a + b * t)
  generalize I.sin (a + b * t) = sn1 at *
  generalize I.cos (a + b * t) = cs1 at *
  generalize hz1 : c + d * t = z1 at *
  have hb4_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hb40
  have hb4_cs1 : cs1 ≠ 0 := by
    rintro rfl
    simp at hb40
  field_simp
  subst hz1
  grind

theorem rubi04_07_06Rule010LinearPowerTimesSecTimesTanPowerExpansionWithoutSelectionTests_holds_real : rubi04_07_06Rule010LinearPowerTimesSecTimesTanPowerExpansionWithoutSelectionTests.HoldsForAllExponents .real :=
  rubi04_07_06Rule010LinearPowerTimesSecTimesTanPowerExpansionWithoutSelectionTests_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_07_06Rule010LinearPowerTimesSecTimesTanPowerExpansionWithoutSelectionTests_holds_complex : rubi04_07_06Rule010LinearPowerTimesSecTimesTanPowerExpansionWithoutSelectionTests.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_07_06Rule010LinearPowerTimesSecTimesTanPowerExpansionWithoutSelectionTests_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

def rubi04_07_06Rule011LinearPowerTimesSecPowerTimesTanPowerExpansionWithoutSelectionTests : CalculusRule := { rubi04_07_06Rule011LinearPowerTimesSecPowerTimesTanPowerExpansion with
  id := "integration.rubi04_07_06Rule011LinearPowerTimesSecPowerTimesTanPowerExpansionWithoutSelectionTests"
  legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.6 (c+d x)^m trig(a+b x)^n trig(a+b x)^p:11"
  conditions := [] }

theorem rubi04_07_06Rule011LinearPowerTimesSecPowerTimesTanPowerExpansionWithoutSelectionTests_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_06Rule011LinearPowerTimesSecPowerTimesTanPowerExpansionWithoutSelectionTests.conditions
      rubi04_07_06Rule011LinearPowerTimesSecPowerTimesTanPowerExpansionWithoutSelectionTests.body rubi04_07_06Rule011LinearPowerTimesSecPowerTimesTanPowerExpansionWithoutSelectionTests.result
      rubi04_07_06Rule011LinearPowerTimesSecPowerTimesTanPowerExpansionWithoutSelectionTests.integrals := by
  intro env _ t hF
  simp [rubi04_07_06Rule011LinearPowerTimesSecPowerTimesTanPowerExpansionWithoutSelectionTests, rubi04_07_06Rule011LinearPowerTimesSecPowerTimesTanPowerExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env
    "p" = p at *
  obtain ⟨⟨hb1, hb2, hb3⟩, hb4, hb5⟩ := hF
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := fc.sec_ne _ hb2.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hb40 := fc.tan_ne _ hb4.self_of_nhds
  have hb50 := K.ne_zero _ _ hb5.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.tan (a + b * x)) (p + (-2)) :=
    hb5.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn UnaryOperation.sec (a + b * x)) (n + 2) :=
    hb3.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ?_⟩
  refine ((h1.fun_neg).fun_add h2).congr_deriv ?_
  have hp1 : P.pow (I.fn UnaryOperation.sec (a + b * t)) (n + 2) = P.pow (I.fn UnaryOperation.sec (a + b * t)) n *
    (I.fn UnaryOperation.sec (a + b * t)) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb30 _ _ 2 (by push_cast; ring)
  have hp2 : P.pow (I.tan (a + b * t)) (p + (-2)) = P.pow (I.tan (a + b * t)) p /
    (I.tan (a + b * t)) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb50 p (p + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb50)).symm
  simp only [hp1, hp2]
  clear hb1 hb2 hb3 hb4 hb5 hd1 hd2 h1 h2 hp1 hp2
  simp only [fc.tan_eq, fc.sec_eq] at *
  generalize P.pow (I.sin (a + b * t) * (I.cos (a + b * t))⁻¹) (p + (-2)) = W1 at *
  generalize P.pow (I.sin (a + b * t) * (I.cos (a + b * t))⁻¹) p = W2 at *
  generalize P.pow ((I.cos (a + b * t))⁻¹) (n + 2) = W3 at *
  generalize P.pow ((I.cos (a + b * t))⁻¹) n = W4 at *
  generalize P.pow (c + d * t) m = W5 at *
  have hsc5 := fc.sq (a + b * t)
  generalize I.sin (a + b * t) = sn1 at *
  generalize I.cos (a + b * t) = cs1 at *
  generalize hz1 : c + d * t = z1 at *
  have hb3_cs1 : cs1 ≠ 0 := by
    rintro rfl
    simp at hb30
  have hb5_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hb50
  have hb5_cs1 : cs1 ≠ 0 := by
    rintro rfl
    simp at hb50
  field_simp
  subst hz1
  grind

theorem rubi04_07_06Rule011LinearPowerTimesSecPowerTimesTanPowerExpansionWithoutSelectionTests_holds_real : rubi04_07_06Rule011LinearPowerTimesSecPowerTimesTanPowerExpansionWithoutSelectionTests.HoldsForAllExponents .real :=
  rubi04_07_06Rule011LinearPowerTimesSecPowerTimesTanPowerExpansionWithoutSelectionTests_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_07_06Rule011LinearPowerTimesSecPowerTimesTanPowerExpansionWithoutSelectionTests_holds_complex : rubi04_07_06Rule011LinearPowerTimesSecPowerTimesTanPowerExpansionWithoutSelectionTests.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_07_06Rule011LinearPowerTimesSecPowerTimesTanPowerExpansionWithoutSelectionTests_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

end OSR.Rubi
