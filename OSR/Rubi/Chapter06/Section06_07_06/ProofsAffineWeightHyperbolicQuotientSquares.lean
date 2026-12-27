module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter06.Section06_07_06.StatedRules001To024
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section

/-! # Two hyperbolic squares under affine weights, for all exponents -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- Expand by shifting powers by two without splitting their bases. -/
def rubi06_07_06Rule004LinearPowerTimesSinhPowerTimesTanhPowerExpansionWithoutOrderTests : CalculusRule := { rubi06_07_06Rule004LinearPowerTimesSinhPowerTimesTanhPowerExpansion with
  id := "integration.rubi06_07_06Rule004LinearPowerTimesSinhPowerTimesTanhPowerExpansionWithoutOrderTests"
  conditions := [] }

theorem rubi06_07_06Rule004LinearPowerTimesSinhPowerTimesTanhPowerExpansionWithoutOrderTests_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_06Rule004LinearPowerTimesSinhPowerTimesTanhPowerExpansionWithoutOrderTests.conditions
      rubi06_07_06Rule004LinearPowerTimesSinhPowerTimesTanhPowerExpansionWithoutOrderTests.body rubi06_07_06Rule004LinearPowerTimesSinhPowerTimesTanhPowerExpansionWithoutOrderTests.result
      rubi06_07_06Rule004LinearPowerTimesSinhPowerTimesTanhPowerExpansionWithoutOrderTests.integrals := by
  intro env _ t hF
  simp [rubi06_07_06Rule004LinearPowerTimesSinhPowerTimesTanhPowerExpansionWithoutOrderTests, rubi06_07_06Rule004LinearPowerTimesSinhPowerTimesTanhPowerExpansion, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env
    "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2, hb3⟩, hb4, hb5⟩ := hF
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hb40 := fc.tanh_ne _ hb4.self_of_nhds
  have hb50 := K.ne_zero _ _ hb5.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn UnaryOperation.tanh (a + b * x)) (p + (-2)) :=
    hb5.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn UnaryOperation.sinh (a + b * x)) (n + (-2)) :=
    hb3.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ?_⟩
  refine (h1.fun_add h2.fun_neg).congr_deriv ?_
  have hp1 : P.pow (I.fn UnaryOperation.tanh (a + b * t)) (p + (-2)) = P.pow (I.fn UnaryOperation.tanh (a + b * t)) p /
    (I.fn UnaryOperation.tanh (a + b * t)) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb50 p (p + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb50)).symm
  have hp2 : P.pow (I.fn UnaryOperation.sinh (a + b * t)) (n + (-2)) = P.pow (I.fn UnaryOperation.sinh (a + b * t)) n /
    (I.fn UnaryOperation.sinh (a + b * t)) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb30 n (n + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb30)).symm
  simp only [hp1, hp2]
  clear hb1 hb2 hb3 hb4 hb5 hd1 hd2 h1 h2 hp1 hp2
  simp only [fc.tanh_eq] at hb50 ⊢
  have hh := fc.hsq (a + b * t)
  generalize I.fn .sinh (a + b * t) = S at *
  generalize I.fn .cosh (a + b * t) = C at *
  have hS : S ≠ 0 := by rintro rfl; simp at hb50
  have hC : C ≠ 0 := by rintro rfl; simp at hb50
  field_simp
  simp only [div_eq_mul_inv, hh]
  ring

theorem rubi06_07_06Rule004LinearPowerTimesSinhPowerTimesTanhPowerExpansionWithoutOrderTests_holds_real : rubi06_07_06Rule004LinearPowerTimesSinhPowerTimesTanhPowerExpansionWithoutOrderTests.HoldsForAllExponents .real :=
  rubi06_07_06Rule004LinearPowerTimesSinhPowerTimesTanhPowerExpansionWithoutOrderTests_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi06_07_06Rule004LinearPowerTimesSinhPowerTimesTanhPowerExpansionWithoutOrderTests_holds_complex : rubi06_07_06Rule004LinearPowerTimesSinhPowerTimesTanhPowerExpansionWithoutOrderTests.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi06_07_06Rule004LinearPowerTimesSinhPowerTimesTanhPowerExpansionWithoutOrderTests_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

/-- Expand by shifting powers by two without splitting their bases. -/
def rubi06_07_06Rule005LinearPowerTimesCoshPowerTimesCothPowerExpansionWithoutOrderTests : CalculusRule := { rubi06_07_06Rule005LinearPowerTimesCoshPowerTimesCothPowerExpansion with
  id := "integration.rubi06_07_06Rule005LinearPowerTimesCoshPowerTimesCothPowerExpansionWithoutOrderTests"
  conditions := [] }

theorem rubi06_07_06Rule005LinearPowerTimesCoshPowerTimesCothPowerExpansionWithoutOrderTests_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_06Rule005LinearPowerTimesCoshPowerTimesCothPowerExpansionWithoutOrderTests.conditions
      rubi06_07_06Rule005LinearPowerTimesCoshPowerTimesCothPowerExpansionWithoutOrderTests.body rubi06_07_06Rule005LinearPowerTimesCoshPowerTimesCothPowerExpansionWithoutOrderTests.result
      rubi06_07_06Rule005LinearPowerTimesCoshPowerTimesCothPowerExpansionWithoutOrderTests.integrals := by
  intro env _ t hF
  simp [rubi06_07_06Rule005LinearPowerTimesCoshPowerTimesCothPowerExpansionWithoutOrderTests, rubi06_07_06Rule005LinearPowerTimesCoshPowerTimesCothPowerExpansion, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env
    "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2, hb3⟩, hb4, hb5⟩ := hF
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hb40 := fc.coth_ne _ hb4.self_of_nhds
  have hb50 := K.ne_zero _ _ hb5.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn UnaryOperation.coth (a + b * x)) (p + (-2)) :=
    hb5.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn UnaryOperation.cosh (a + b * x)) (n + (-2)) :=
    hb3.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ?_⟩
  refine (h1.fun_add h2).congr_deriv ?_
  have hp1 : P.pow (I.fn UnaryOperation.coth (a + b * t)) (p + (-2)) = P.pow (I.fn UnaryOperation.coth (a + b * t)) p /
    (I.fn UnaryOperation.coth (a + b * t)) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb50 p (p + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb50)).symm
  have hp2 : P.pow (I.fn UnaryOperation.cosh (a + b * t)) (n + (-2)) = P.pow (I.fn UnaryOperation.cosh (a + b * t)) n /
    (I.fn UnaryOperation.cosh (a + b * t)) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb30 n (n + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb30)).symm
  simp only [hp1, hp2]
  clear hb1 hb2 hb3 hb4 hb5 hd1 hd2 h1 h2 hp1 hp2
  simp only [fc.coth_eq] at hb50 ⊢
  have hh := fc.hsq (a + b * t)
  generalize I.fn .sinh (a + b * t) = S at *
  generalize I.fn .cosh (a + b * t) = C at *
  have hS : S ≠ 0 := by rintro rfl; simp at hb50
  have hC : C ≠ 0 := by rintro rfl; simp at hb50
  field_simp
  simp only [div_eq_mul_inv, hh]
  ring

theorem rubi06_07_06Rule005LinearPowerTimesCoshPowerTimesCothPowerExpansionWithoutOrderTests_holds_real : rubi06_07_06Rule005LinearPowerTimesCoshPowerTimesCothPowerExpansionWithoutOrderTests.HoldsForAllExponents .real :=
  rubi06_07_06Rule005LinearPowerTimesCoshPowerTimesCothPowerExpansionWithoutOrderTests_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi06_07_06Rule005LinearPowerTimesCoshPowerTimesCothPowerExpansionWithoutOrderTests_holds_complex : rubi06_07_06Rule005LinearPowerTimesCoshPowerTimesCothPowerExpansionWithoutOrderTests.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi06_07_06Rule005LinearPowerTimesCoshPowerTimesCothPowerExpansionWithoutOrderTests_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

end OSR.Rubi
