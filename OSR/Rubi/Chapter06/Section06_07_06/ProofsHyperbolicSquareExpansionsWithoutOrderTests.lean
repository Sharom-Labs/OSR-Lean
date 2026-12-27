module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter06.Section06_07_06.StatedRules001To024
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # Hyperbolic square expansions for arbitrary exponents. -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

def rubi06_07_06Rule010LinearPowerTimesSechTimesTanhPowerExpansionWithoutOrderOrIntegerTests : CalculusRule := { rubi06_07_06Rule010LinearPowerTimesSechTimesTanhPowerExpansion with
  id := "integration.rubi06_07_06Rule010LinearPowerTimesSechTimesTanhPowerExpansionWithoutOrderOrIntegerTests"
  legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.6 (c+d x)^m hyper(a+b x)^n hyper(a+b x)^p:10"
  conditions := [] }

theorem rubi06_07_06Rule010LinearPowerTimesSechTimesTanhPowerExpansionWithoutOrderOrIntegerTests_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_06Rule010LinearPowerTimesSechTimesTanhPowerExpansionWithoutOrderOrIntegerTests.conditions
      rubi06_07_06Rule010LinearPowerTimesSechTimesTanhPowerExpansionWithoutOrderOrIntegerTests.body rubi06_07_06Rule010LinearPowerTimesSechTimesTanhPowerExpansionWithoutOrderOrIntegerTests.result
      rubi06_07_06Rule010LinearPowerTimesSechTimesTanhPowerExpansionWithoutOrderOrIntegerTests.integrals := by
  intro env hcs t hF
  simp [rubi06_07_06Rule010LinearPowerTimesSechTimesTanhPowerExpansionWithoutOrderOrIntegerTests, rubi06_07_06Rule010LinearPowerTimesSechTimesTanhPowerExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "p" = p at *
  try simp only [K.pow_neg_one] at *
  have e3 (x : 𝕜) : P.pow x 3 = x ^ 3 := by exact_mod_cast K.pow_int x 3
  simp only [e3] at *
  obtain ⟨⟨hb1, hb2⟩, hb3, hb4⟩ := hF
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := fc.sech_ne _ hb2.self_of_nhds
  have hb30 := fc.tanh_ne _ hb3.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn UnaryOperation.tanh (a + b * x)) (p + (-2)) :=
    hb4.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ?_⟩
  refine (h1.fun_add (h2.fun_neg)).congr_deriv ?_
  have hp1 : P.pow (I.fn UnaryOperation.tanh (a + b * t)) (p + (-2)) = P.pow (I.fn UnaryOperation.tanh (a + b * t)) p /
    (I.fn UnaryOperation.tanh (a + b * t)) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb40 p (p + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb40)).symm
  simp only [hp1]
  clear hb1 hb2 hb3 hb4 hd1 h1 h2 hp1
  simp only [fc.tanh_eq, fc.sech_eq] at *
  generalize P.pow (I.fn UnaryOperation.sinh (a + b * t) * (I.fn UnaryOperation.cosh (a + b * t))⁻¹) (p + (-2)) = W1 at *
  generalize P.pow (I.fn UnaryOperation.sinh (a + b * t) * (I.fn UnaryOperation.cosh (a + b * t))⁻¹) p = W2 at *
  have hsc2 := fc.hsq (a + b * t)
  generalize I.fn UnaryOperation.sinh (a + b * t) = sh1 at *
  generalize I.fn UnaryOperation.cosh (a + b * t) = ch1 at *
  generalize P.pow (c + d * t) m = W3 at *
  generalize hz1 : c + d * t = z1 at *
  have hb4_sh1 : sh1 ≠ 0 := by
    rintro rfl
    simp at hb40
  have hb4_ch1 : ch1 ≠ 0 := by
    rintro rfl
    simp at hb40
  field_simp
  subst hz1
  grind

theorem rubi06_07_06Rule010LinearPowerTimesSechTimesTanhPowerExpansionWithoutOrderOrIntegerTests_holds_real : rubi06_07_06Rule010LinearPowerTimesSechTimesTanhPowerExpansionWithoutOrderOrIntegerTests.HoldsForAllExponents .real :=
  rubi06_07_06Rule010LinearPowerTimesSechTimesTanhPowerExpansionWithoutOrderOrIntegerTests_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi06_07_06Rule010LinearPowerTimesSechTimesTanhPowerExpansionWithoutOrderOrIntegerTests_holds_complex : rubi06_07_06Rule010LinearPowerTimesSechTimesTanhPowerExpansionWithoutOrderOrIntegerTests.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi06_07_06Rule010LinearPowerTimesSechTimesTanhPowerExpansionWithoutOrderOrIntegerTests_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

def rubi06_07_06Rule011LinearPowerTimesSechPowerTimesTanhPowerExpansionWithoutOrderOrIntegerTests : CalculusRule := { rubi06_07_06Rule011LinearPowerTimesSechPowerTimesTanhPowerExpansion with
  id := "integration.rubi06_07_06Rule011LinearPowerTimesSechPowerTimesTanhPowerExpansionWithoutOrderOrIntegerTests"
  legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.6 (c+d x)^m hyper(a+b x)^n hyper(a+b x)^p:11"
  conditions := [] }

theorem rubi06_07_06Rule011LinearPowerTimesSechPowerTimesTanhPowerExpansionWithoutOrderOrIntegerTests_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_06Rule011LinearPowerTimesSechPowerTimesTanhPowerExpansionWithoutOrderOrIntegerTests.conditions
      rubi06_07_06Rule011LinearPowerTimesSechPowerTimesTanhPowerExpansionWithoutOrderOrIntegerTests.body rubi06_07_06Rule011LinearPowerTimesSechPowerTimesTanhPowerExpansionWithoutOrderOrIntegerTests.result
      rubi06_07_06Rule011LinearPowerTimesSechPowerTimesTanhPowerExpansionWithoutOrderOrIntegerTests.integrals := by
  intro env hcs t hF
  simp [rubi06_07_06Rule011LinearPowerTimesSechPowerTimesTanhPowerExpansionWithoutOrderOrIntegerTests, rubi06_07_06Rule011LinearPowerTimesSechPowerTimesTanhPowerExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env
    "p" = p at *
  try simp only [K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2, hb3⟩, hb4, hb5⟩ := hF
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := fc.sech_ne _ hb2.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hb40 := fc.tanh_ne _ hb4.self_of_nhds
  have hb50 := K.ne_zero _ _ hb5.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn UnaryOperation.tanh (a + b * x)) (p + (-2)) :=
    hb5.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn UnaryOperation.sech (a + b * x)) (n + 2) :=
    hb3.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ?_⟩
  refine (h1.fun_add (h2.fun_neg)).congr_deriv ?_
  have hp1 : P.pow (I.fn UnaryOperation.tanh (a + b * t)) (p + (-2)) = P.pow (I.fn UnaryOperation.tanh (a + b * t)) p /
    (I.fn UnaryOperation.tanh (a + b * t)) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb50 p (p + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb50)).symm
  have hp2 : P.pow (I.fn UnaryOperation.sech (a + b * t)) (n + 2) = P.pow (I.fn UnaryOperation.sech (a + b * t)) n *
    (I.fn UnaryOperation.sech (a + b * t)) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb30 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hb1 hb2 hb3 hb4 hb5 hd1 hd2 h1 h2 hp1 hp2
  simp only [fc.tanh_eq, fc.sech_eq] at *
  generalize P.pow (I.fn UnaryOperation.sinh (a + b * t) * (I.fn UnaryOperation.cosh (a + b * t))⁻¹) (p + (-2)) = W1 at *
  generalize P.pow (I.fn UnaryOperation.sinh (a + b * t) * (I.fn UnaryOperation.cosh (a + b * t))⁻¹) p = W2 at *
  generalize P.pow ((I.fn UnaryOperation.cosh (a + b * t))⁻¹) (n + 2) = W3 at *
  generalize P.pow ((I.fn UnaryOperation.cosh (a + b * t))⁻¹) n = W4 at *
  have hsc4 := fc.hsq (a + b * t)
  generalize I.fn UnaryOperation.sinh (a + b * t) = sh1 at *
  generalize I.fn UnaryOperation.cosh (a + b * t) = ch1 at *
  generalize P.pow (c + d * t) m = W5 at *
  generalize hz1 : c + d * t = z1 at *
  have hb3_ch1 : ch1 ≠ 0 := by
    rintro rfl
    simp at hb30
  have hb5_sh1 : sh1 ≠ 0 := by
    rintro rfl
    simp at hb50
  have hb5_ch1 : ch1 ≠ 0 := by
    rintro rfl
    simp at hb50
  field_simp
  subst hz1
  grind

theorem rubi06_07_06Rule011LinearPowerTimesSechPowerTimesTanhPowerExpansionWithoutOrderOrIntegerTests_holds_real : rubi06_07_06Rule011LinearPowerTimesSechPowerTimesTanhPowerExpansionWithoutOrderOrIntegerTests.HoldsForAllExponents .real :=
  rubi06_07_06Rule011LinearPowerTimesSechPowerTimesTanhPowerExpansionWithoutOrderOrIntegerTests_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi06_07_06Rule011LinearPowerTimesSechPowerTimesTanhPowerExpansionWithoutOrderOrIntegerTests_holds_complex : rubi06_07_06Rule011LinearPowerTimesSechPowerTimesTanhPowerExpansionWithoutOrderOrIntegerTests.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi06_07_06Rule011LinearPowerTimesSechPowerTimesTanhPowerExpansionWithoutOrderOrIntegerTests_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

def rubi06_07_06Rule012LinearPowerTimesCschTimesCothPowerExpansionWithoutOrderOrIntegerTests : CalculusRule := { rubi06_07_06Rule012LinearPowerTimesCschTimesCothPowerExpansion with
  id := "integration.rubi06_07_06Rule012LinearPowerTimesCschTimesCothPowerExpansionWithoutOrderOrIntegerTests"
  legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.6 (c+d x)^m hyper(a+b x)^n hyper(a+b x)^p:12"
  conditions := [] }

theorem rubi06_07_06Rule012LinearPowerTimesCschTimesCothPowerExpansionWithoutOrderOrIntegerTests_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_06Rule012LinearPowerTimesCschTimesCothPowerExpansionWithoutOrderOrIntegerTests.conditions
      rubi06_07_06Rule012LinearPowerTimesCschTimesCothPowerExpansionWithoutOrderOrIntegerTests.body rubi06_07_06Rule012LinearPowerTimesCschTimesCothPowerExpansionWithoutOrderOrIntegerTests.result
      rubi06_07_06Rule012LinearPowerTimesCschTimesCothPowerExpansionWithoutOrderOrIntegerTests.integrals := by
  intro env hcs t hF
  simp [rubi06_07_06Rule012LinearPowerTimesCschTimesCothPowerExpansionWithoutOrderOrIntegerTests, rubi06_07_06Rule012LinearPowerTimesCschTimesCothPowerExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "p" = p at *
  try simp only [K.pow_neg_one] at *
  have e3 (x : 𝕜) : P.pow x 3 = x ^ 3 := by exact_mod_cast K.pow_int x 3
  simp only [e3] at *
  obtain ⟨⟨hb1, hb2⟩, hb3, hb4⟩ := hF
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := fc.csch_ne _ hb2.self_of_nhds
  have hb30 := fc.coth_ne _ hb3.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn UnaryOperation.coth (a + b * x)) (p + (-2)) :=
    hb4.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ?_⟩
  refine (h1.fun_add h2).congr_deriv ?_
  have hp1 : P.pow (I.fn UnaryOperation.coth (a + b * t)) (p + (-2)) = P.pow (I.fn UnaryOperation.coth (a + b * t)) p /
    (I.fn UnaryOperation.coth (a + b * t)) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb40 p (p + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb40)).symm
  simp only [hp1]
  clear hb1 hb2 hb3 hb4 hd1 h1 h2 hp1
  simp only [fc.coth_eq, fc.csch_eq] at *
  generalize P.pow (I.fn UnaryOperation.cosh (a + b * t) * (I.fn UnaryOperation.sinh (a + b * t))⁻¹) (p + (-2)) = W1 at *
  generalize P.pow (I.fn UnaryOperation.cosh (a + b * t) * (I.fn UnaryOperation.sinh (a + b * t))⁻¹) p = W2 at *
  have hsc2 := fc.hsq (a + b * t)
  generalize I.fn UnaryOperation.sinh (a + b * t) = sh1 at *
  generalize I.fn UnaryOperation.cosh (a + b * t) = ch1 at *
  generalize P.pow (c + d * t) m = W3 at *
  generalize hz1 : c + d * t = z1 at *
  have hb4_ch1 : ch1 ≠ 0 := by
    rintro rfl
    simp at hb40
  have hb4_sh1 : sh1 ≠ 0 := by
    rintro rfl
    simp at hb40
  field_simp
  subst hz1
  grind

theorem rubi06_07_06Rule012LinearPowerTimesCschTimesCothPowerExpansionWithoutOrderOrIntegerTests_holds_real : rubi06_07_06Rule012LinearPowerTimesCschTimesCothPowerExpansionWithoutOrderOrIntegerTests.HoldsForAllExponents .real :=
  rubi06_07_06Rule012LinearPowerTimesCschTimesCothPowerExpansionWithoutOrderOrIntegerTests_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi06_07_06Rule012LinearPowerTimesCschTimesCothPowerExpansionWithoutOrderOrIntegerTests_holds_complex : rubi06_07_06Rule012LinearPowerTimesCschTimesCothPowerExpansionWithoutOrderOrIntegerTests.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi06_07_06Rule012LinearPowerTimesCschTimesCothPowerExpansionWithoutOrderOrIntegerTests_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

def rubi06_07_06Rule013LinearPowerTimesCschPowerTimesCothPowerExpansionWithoutOrderOrIntegerTests : CalculusRule := { rubi06_07_06Rule013LinearPowerTimesCschPowerTimesCothPowerExpansion with
  id := "integration.rubi06_07_06Rule013LinearPowerTimesCschPowerTimesCothPowerExpansionWithoutOrderOrIntegerTests"
  legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.6 (c+d x)^m hyper(a+b x)^n hyper(a+b x)^p:13"
  conditions := [] }

theorem rubi06_07_06Rule013LinearPowerTimesCschPowerTimesCothPowerExpansionWithoutOrderOrIntegerTests_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_06Rule013LinearPowerTimesCschPowerTimesCothPowerExpansionWithoutOrderOrIntegerTests.conditions
      rubi06_07_06Rule013LinearPowerTimesCschPowerTimesCothPowerExpansionWithoutOrderOrIntegerTests.body rubi06_07_06Rule013LinearPowerTimesCschPowerTimesCothPowerExpansionWithoutOrderOrIntegerTests.result
      rubi06_07_06Rule013LinearPowerTimesCschPowerTimesCothPowerExpansionWithoutOrderOrIntegerTests.integrals := by
  intro env hcs t hF
  simp [rubi06_07_06Rule013LinearPowerTimesCschPowerTimesCothPowerExpansionWithoutOrderOrIntegerTests, rubi06_07_06Rule013LinearPowerTimesCschPowerTimesCothPowerExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env
    "p" = p at *
  try simp only [K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2, hb3⟩, hb4, hb5⟩ := hF
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := fc.csch_ne _ hb2.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hb40 := fc.coth_ne _ hb4.self_of_nhds
  have hb50 := K.ne_zero _ _ hb5.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn UnaryOperation.coth (a + b * x)) (p + (-2)) :=
    hb5.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn UnaryOperation.csch (a + b * x)) (n + 2) :=
    hb3.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ?_⟩
  refine (h1.fun_add h2).congr_deriv ?_
  have hp1 : P.pow (I.fn UnaryOperation.coth (a + b * t)) (p + (-2)) = P.pow (I.fn UnaryOperation.coth (a + b * t)) p /
    (I.fn UnaryOperation.coth (a + b * t)) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb50 p (p + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb50)).symm
  have hp2 : P.pow (I.fn UnaryOperation.csch (a + b * t)) (n + 2) = P.pow (I.fn UnaryOperation.csch (a + b * t)) n *
    (I.fn UnaryOperation.csch (a + b * t)) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb30 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hb1 hb2 hb3 hb4 hb5 hd1 hd2 h1 h2 hp1 hp2
  simp only [fc.coth_eq, fc.csch_eq] at *
  generalize P.pow (I.fn UnaryOperation.cosh (a + b * t) * (I.fn UnaryOperation.sinh (a + b * t))⁻¹) (p + (-2)) = W1 at *
  generalize P.pow (I.fn UnaryOperation.cosh (a + b * t) * (I.fn UnaryOperation.sinh (a + b * t))⁻¹) p = W2 at *
  generalize P.pow ((I.fn UnaryOperation.sinh (a + b * t))⁻¹) (n + 2) = W3 at *
  generalize P.pow ((I.fn UnaryOperation.sinh (a + b * t))⁻¹) n = W4 at *
  have hsc4 := fc.hsq (a + b * t)
  generalize I.fn UnaryOperation.sinh (a + b * t) = sh1 at *
  generalize I.fn UnaryOperation.cosh (a + b * t) = ch1 at *
  generalize P.pow (c + d * t) m = W5 at *
  generalize hz1 : c + d * t = z1 at *
  have hb3_sh1 : sh1 ≠ 0 := by
    rintro rfl
    simp at hb30
  have hb5_ch1 : ch1 ≠ 0 := by
    rintro rfl
    simp at hb50
  have hb5_sh1 : sh1 ≠ 0 := by
    rintro rfl
    simp at hb50
  field_simp
  subst hz1
  grind

theorem rubi06_07_06Rule013LinearPowerTimesCschPowerTimesCothPowerExpansionWithoutOrderOrIntegerTests_holds_real : rubi06_07_06Rule013LinearPowerTimesCschPowerTimesCothPowerExpansionWithoutOrderOrIntegerTests.HoldsForAllExponents .real :=
  rubi06_07_06Rule013LinearPowerTimesCschPowerTimesCothPowerExpansionWithoutOrderOrIntegerTests_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi06_07_06Rule013LinearPowerTimesCschPowerTimesCothPowerExpansionWithoutOrderOrIntegerTests_holds_complex : rubi06_07_06Rule013LinearPowerTimesCschPowerTimesCothPowerExpansionWithoutOrderOrIntegerTests.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi06_07_06Rule013LinearPowerTimesCschPowerTimesCothPowerExpansionWithoutOrderOrIntegerTests_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

end OSR.Rubi
