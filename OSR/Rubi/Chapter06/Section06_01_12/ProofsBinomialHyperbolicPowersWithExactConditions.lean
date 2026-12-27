module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter06.Section06_01_12.StatedRules001To074
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Binomial hyperbolic power reductions with exact conditions. -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
variable {I : FieldInterpretation 𝕜} {P : PowerExtension I}

def rubi06_01_12Rule031XPowerTimesSinhOfBinomialExpansionWithoutOrderOrIntegerTests : CalculusRule := { rubi06_01_12Rule031XPowerTimesSinhOfBinomialExpansion with
  id := "integration.rubi06_01_12Rule031XPowerTimesSinhOfBinomialExpansionWithoutOrderOrIntegerTests"
  legacyId := some "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p:29"
  conditions := [] }

theorem rubi06_01_12Rule031XPowerTimesSinhOfBinomialExpansionWithoutOrderOrIntegerTests_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi06_01_12Rule031XPowerTimesSinhOfBinomialExpansionWithoutOrderOrIntegerTests.conditions
      rubi06_01_12Rule031XPowerTimesSinhOfBinomialExpansionWithoutOrderOrIntegerTests.body rubi06_01_12Rule031XPowerTimesSinhOfBinomialExpansionWithoutOrderOrIntegerTests.result
      rubi06_01_12Rule031XPowerTimesSinhOfBinomialExpansionWithoutOrderOrIntegerTests.integrals := by
  intro env hcs t hF
  simp [rubi06_01_12Rule031XPowerTimesSinhOfBinomialExpansionWithoutOrderOrIntegerTests, rubi06_01_12Rule031XPowerTimesSinhOfBinomialExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hb1, hb2, hb3⟩ := hF
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  refine ⟨by tauto, fun Φ h1 h2 => ?_⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  clear hb1 hb2 hb3 h1 h2
  have hx1 := fc.exp_eq_cosh_add_sinh (c + d * P.pow t n) (c + d * P.pow t n) (by ring)
  have hx2 := fc.exp_neg_eq_cosh_sub_sinh (-c + (-(d * P.pow t n))) (c + d * P.pow t n) (by ring)
  have hsc0 := fc.hsq (c + d * P.pow t n)
  generalize I.fn UnaryOperation.sinh (c + d * P.pow t n) = sh1 at *
  generalize I.fn UnaryOperation.cosh (c + d * P.pow t n) = ch1 at *
  have hex2 := fc.exp_ne (-c + (-(d * P.pow t n)))
  generalize I.exp (-c + (-(d * P.pow t n))) = ex1 at *
  have hex3 := fc.exp_ne (c + d * P.pow t n)
  generalize I.exp (c + d * P.pow t n) = ex2 at *
  generalize P.pow (e * t) m = W1 at *
  generalize P.pow t n = W2 at *
  have hb1_e : e ≠ 0 := by
    rintro rfl
    simp at hb10
  have hb1_t : t ≠ 0 := by
    rintro rfl
    simp at hb10
  field_simp
  grind

theorem rubi06_01_12Rule031XPowerTimesSinhOfBinomialExpansionWithoutOrderOrIntegerTests_holds_real : rubi06_01_12Rule031XPowerTimesSinhOfBinomialExpansionWithoutOrderOrIntegerTests.HoldsForAllExponents .real :=
  rubi06_01_12Rule031XPowerTimesSinhOfBinomialExpansionWithoutOrderOrIntegerTests_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi06_01_12Rule031XPowerTimesSinhOfBinomialExpansionWithoutOrderOrIntegerTests_holds_complex : rubi06_01_12Rule031XPowerTimesSinhOfBinomialExpansionWithoutOrderOrIntegerTests.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi06_01_12Rule031XPowerTimesSinhOfBinomialExpansionWithoutOrderOrIntegerTests_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

def rubi06_01_12Rule032XPowerTimesCoshOfBinomialExpansionWithoutOrderOrIntegerTests : CalculusRule := { rubi06_01_12Rule032XPowerTimesCoshOfBinomialExpansion with
  id := "integration.rubi06_01_12Rule032XPowerTimesCoshOfBinomialExpansionWithoutOrderOrIntegerTests"
  legacyId := some "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p:30"
  conditions := [] }

theorem rubi06_01_12Rule032XPowerTimesCoshOfBinomialExpansionWithoutOrderOrIntegerTests_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi06_01_12Rule032XPowerTimesCoshOfBinomialExpansionWithoutOrderOrIntegerTests.conditions
      rubi06_01_12Rule032XPowerTimesCoshOfBinomialExpansionWithoutOrderOrIntegerTests.body rubi06_01_12Rule032XPowerTimesCoshOfBinomialExpansionWithoutOrderOrIntegerTests.result
      rubi06_01_12Rule032XPowerTimesCoshOfBinomialExpansionWithoutOrderOrIntegerTests.integrals := by
  intro env hcs t hF
  simp [rubi06_01_12Rule032XPowerTimesCoshOfBinomialExpansionWithoutOrderOrIntegerTests, rubi06_01_12Rule032XPowerTimesCoshOfBinomialExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hb1, hb2, hb3⟩ := hF
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  refine ⟨by tauto, fun Φ h1 h2 => ?_⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  clear hb1 hb2 hb3 h1 h2
  have hx1 := fc.exp_eq_cosh_add_sinh (c + d * P.pow t n) (c + d * P.pow t n) (by ring)
  have hx2 := fc.exp_neg_eq_cosh_sub_sinh (-c + (-(d * P.pow t n))) (c + d * P.pow t n) (by ring)
  have hsc0 := fc.hsq (c + d * P.pow t n)
  generalize I.fn UnaryOperation.sinh (c + d * P.pow t n) = sh1 at *
  generalize I.fn UnaryOperation.cosh (c + d * P.pow t n) = ch1 at *
  have hex2 := fc.exp_ne (-c + (-(d * P.pow t n)))
  generalize I.exp (-c + (-(d * P.pow t n))) = ex1 at *
  have hex3 := fc.exp_ne (c + d * P.pow t n)
  generalize I.exp (c + d * P.pow t n) = ex2 at *
  generalize P.pow (e * t) m = W1 at *
  generalize P.pow t n = W2 at *
  have hb1_e : e ≠ 0 := by
    rintro rfl
    simp at hb10
  have hb1_t : t ≠ 0 := by
    rintro rfl
    simp at hb10
  field_simp
  grind

theorem rubi06_01_12Rule032XPowerTimesCoshOfBinomialExpansionWithoutOrderOrIntegerTests_holds_real : rubi06_01_12Rule032XPowerTimesCoshOfBinomialExpansionWithoutOrderOrIntegerTests.HoldsForAllExponents .real :=
  rubi06_01_12Rule032XPowerTimesCoshOfBinomialExpansionWithoutOrderOrIntegerTests_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi06_01_12Rule032XPowerTimesCoshOfBinomialExpansionWithoutOrderOrIntegerTests_holds_complex : rubi06_01_12Rule032XPowerTimesCoshOfBinomialExpansionWithoutOrderOrIntegerTests.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi06_01_12Rule032XPowerTimesCoshOfBinomialExpansionWithoutOrderOrIntegerTests_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

def rubi06_01_12Rule033XPowerTimesPowerOfSinhOfBinomialReductionDenominatorConditions : CalculusRule := { rubi06_01_12Rule033XPowerTimesPowerOfSinhOfBinomialReduction with
  id := "integration.rubi06_01_12Rule033XPowerTimesPowerOfSinhOfBinomialReductionDenominatorConditions"
  legacyId := some "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p:31"
  conditions := [.eq (.app2 .add (.var "m") (.var "n")) (.int 0),
    .ne (.var "n") (.int 1)] }

theorem rubi06_01_12Rule033XPowerTimesPowerOfSinhOfBinomialReductionDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_01_12Rule033XPowerTimesPowerOfSinhOfBinomialReductionDenominatorConditions.conditions rubi06_01_12Rule033XPowerTimesPowerOfSinhOfBinomialReductionDenominatorConditions.body rubi06_01_12Rule033XPowerTimesPowerOfSinhOfBinomialReductionDenominatorConditions.result rubi06_01_12Rule033XPowerTimesPowerOfSinhOfBinomialReductionDenominatorConditions.integrals := by
  refine L.reduction_holds (derivative% rubi06_01_12Rule033XPowerTimesPowerOfSinhOfBinomialReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi06_01_12Rule033XPowerTimesPowerOfSinhOfBinomialReductionDenominatorConditions, rubi06_01_12Rule033XPowerTimesPowerOfSinhOfBinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    IsDifferentiableTerm] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p at *
  obtain ⟨hq1, H1⟩ := hc
  obtain rfl : m = -n := by linear_combination hq1
  obtain ⟨H5, ⟨H6, H7⟩, H8⟩ := hF
  have hp1 := L.shift (v := x) (e := -n) (r := (P.pow x n)⁻¹) (-1) 0 H6 rfl
    (by push_cast; ring) (by simp [zpow_neg])
  have hp3 := L.shift (v := x) (e := n + -1 * 1) (r := P.pow x n * x⁻¹) 1 (-1) H6 rfl
    (by push_cast; ring) (by simp [zpow_neg])
  have hp4 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H6 rfl
    (by push_cast; ring) (by simp [zpow_neg])
  have hp5 := L.shift (v := x) (e := n + -1 * 1 + -1) (r := P.pow x n * (x ^ 2)⁻¹) 1 (-2) H6 rfl
    (by push_cast; ring) (by simp [zpow_neg, zpow_ofNat])
  simp only [hp1.2, hp3.2, hp4.2, hp5.2]
  have hp7 := L.shift (v := I.fn .sinh (a + b * P.pow x n)) (e := p + -1) (r := P.pow (I.fn .sinh (a + b * P.pow x n)) p * (I.fn .sinh (a + b * P.pow x n))⁻¹) 1 (-1) H8 rfl
    (by push_cast; ring) (by simp [zpow_neg])
  have hp8 := L.shift (v := I.fn .sinh (a + b * P.pow x n)) (e := p + -1 * 1) (r := P.pow (I.fn .sinh (a + b * P.pow x n)) p * (I.fn .sinh (a + b * P.pow x n))⁻¹) 1 (-1) H8 rfl
    (by push_cast; ring) (by simp [zpow_neg])
  simp only [hp7.2, hp8.2]
  have hx1 : x ≠ 0 := (L.pow.ne_zero _ _ H5)
  have hn1 : (n + -1 * 1) * (P.pow x n * x⁻¹) ≠ 0 := by
    rw [show (n + -1 * 1) * (P.pow x n * x⁻¹) = ((n - 1)
        * P.pow x n) / (x) by (generalize P.pow x n = X1 at *; field_simp; ring)]
    exact div_ne_zero (mul_ne_zero ((sub_ne_zero.2 H1)) ((L.alg.ne_zero _ _ H6)))
        ((L.pow.ne_zero _ _ H5))
  have hn2 : n + -1 * 1 ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination h)
  refine ⟨⟨⟨⟨H6, L.sinh_defined _⟩, hp8.1⟩, H6, L.cosh_defined _⟩, ⟨⟨⟨⟨H6,
      L.sinh_defined _⟩, H8⟩, hp3.1, hn1⟩, hn2⟩, ?_⟩
  have hx2 : P.pow x n ≠ 0 := (L.alg.ne_zero _ _ H6)
  have hx3 : I.fn .sinh (a + b * P.pow x n) ≠ 0 := (L.pow.ne_zero _ _ H8)
  generalize P.pow x n = X1 at *
  generalize I.fn .sinh (a + b * X1) = X2 at *
  generalize P.pow X2 p = X3 at *
  generalize I.fn .cosh (a + b * X1) = X4 at *
  generalize eD1 : n + -1 * 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi06_01_12Rule033XPowerTimesPowerOfSinhOfBinomialReductionDenominatorConditions_holds_real : rubi06_01_12Rule033XPowerTimesPowerOfSinhOfBinomialReductionDenominatorConditions.HoldsForAllExponents .real := rubi06_01_12Rule033XPowerTimesPowerOfSinhOfBinomialReductionDenominatorConditions_holds_of_laws InterpretationLaws.real

theorem rubi06_01_12Rule033XPowerTimesPowerOfSinhOfBinomialReductionDenominatorConditions_holds_complex : rubi06_01_12Rule033XPowerTimesPowerOfSinhOfBinomialReductionDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi06_01_12Rule033XPowerTimesPowerOfSinhOfBinomialReductionDenominatorConditions_holds_of_laws InterpretationLaws.complex

def rubi06_01_12Rule034XPowerTimesPowerOfCoshOfBinomialReductionDenominatorConditions : CalculusRule := { rubi06_01_12Rule034XPowerTimesPowerOfCoshOfBinomialReduction with
  id := "integration.rubi06_01_12Rule034XPowerTimesPowerOfCoshOfBinomialReductionDenominatorConditions"
  legacyId := some "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p:32"
  conditions := [.eq (.app2 .add (.var "m") (.var "n")) (.int 0),
    .ne (.var "n") (.int 1)] }

theorem rubi06_01_12Rule034XPowerTimesPowerOfCoshOfBinomialReductionDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_01_12Rule034XPowerTimesPowerOfCoshOfBinomialReductionDenominatorConditions.conditions rubi06_01_12Rule034XPowerTimesPowerOfCoshOfBinomialReductionDenominatorConditions.body rubi06_01_12Rule034XPowerTimesPowerOfCoshOfBinomialReductionDenominatorConditions.result rubi06_01_12Rule034XPowerTimesPowerOfCoshOfBinomialReductionDenominatorConditions.integrals := by
  refine L.reduction_holds (derivative% rubi06_01_12Rule034XPowerTimesPowerOfCoshOfBinomialReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi06_01_12Rule034XPowerTimesPowerOfCoshOfBinomialReductionDenominatorConditions, rubi06_01_12Rule034XPowerTimesPowerOfCoshOfBinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    IsDifferentiableTerm] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p at *
  obtain ⟨hq1, H1⟩ := hc
  obtain rfl : m = -n := by linear_combination hq1
  obtain ⟨H5, ⟨H6, H7⟩, H8⟩ := hF
  have hp1 := L.shift (v := x) (e := -n) (r := (P.pow x n)⁻¹) (-1) 0 H6 rfl
    (by push_cast; ring) (by simp [zpow_neg])
  have hp3 := L.shift (v := x) (e := n + -1 * 1) (r := P.pow x n * x⁻¹) 1 (-1) H6 rfl
    (by push_cast; ring) (by simp [zpow_neg])
  have hp4 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H6 rfl
    (by push_cast; ring) (by simp [zpow_neg])
  have hp5 := L.shift (v := x) (e := n + -1 * 1 + -1) (r := P.pow x n * (x ^ 2)⁻¹) 1 (-2) H6 rfl
    (by push_cast; ring) (by simp [zpow_neg, zpow_ofNat])
  simp only [hp1.2, hp3.2, hp4.2, hp5.2]
  have hp7 := L.shift (v := I.fn .cosh (a + b * P.pow x n)) (e := p + -1) (r := P.pow (I.fn .cosh (a + b * P.pow x n)) p * (I.fn .cosh (a + b * P.pow x n))⁻¹) 1 (-1) H8 rfl
    (by push_cast; ring) (by simp [zpow_neg])
  have hp8 := L.shift (v := I.fn .cosh (a + b * P.pow x n)) (e := p + -1 * 1) (r := P.pow (I.fn .cosh (a + b * P.pow x n)) p * (I.fn .cosh (a + b * P.pow x n))⁻¹) 1 (-1) H8 rfl
    (by push_cast; ring) (by simp [zpow_neg])
  simp only [hp7.2, hp8.2]
  have hx1 : x ≠ 0 := (L.pow.ne_zero _ _ H5)
  have hn1 : (n + -1 * 1) * (P.pow x n * x⁻¹) ≠ 0 := by
    rw [show (n + -1 * 1) * (P.pow x n * x⁻¹) = ((n - 1)
        * P.pow x n) / (x) by (generalize P.pow x n = X1 at *; field_simp; ring)]
    exact div_ne_zero (mul_ne_zero ((sub_ne_zero.2 H1)) ((L.alg.ne_zero _ _ H6)))
        ((L.pow.ne_zero _ _ H5))
  have hn2 : n + -1 * 1 ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination h)
  refine ⟨⟨⟨⟨H6, L.cosh_defined _⟩, hp8.1⟩, H6, L.sinh_defined _⟩, ⟨⟨⟨⟨H6,
      L.cosh_defined _⟩, H8⟩, hp3.1, hn1⟩, hn2⟩, ?_⟩
  have hx2 : P.pow x n ≠ 0 := (L.alg.ne_zero _ _ H6)
  have hx3 : I.fn .cosh (a + b * P.pow x n) ≠ 0 := (L.pow.ne_zero _ _ H8)
  generalize P.pow x n = X1 at *
  generalize I.fn .cosh (a + b * X1) = X2 at *
  generalize P.pow X2 p = X3 at *
  generalize I.fn .sinh (a + b * X1) = X4 at *
  generalize eD1 : n + -1 * 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi06_01_12Rule034XPowerTimesPowerOfCoshOfBinomialReductionDenominatorConditions_holds_real : rubi06_01_12Rule034XPowerTimesPowerOfCoshOfBinomialReductionDenominatorConditions.HoldsForAllExponents .real := rubi06_01_12Rule034XPowerTimesPowerOfCoshOfBinomialReductionDenominatorConditions_holds_of_laws InterpretationLaws.real

theorem rubi06_01_12Rule034XPowerTimesPowerOfCoshOfBinomialReductionDenominatorConditions_holds_complex : rubi06_01_12Rule034XPowerTimesPowerOfCoshOfBinomialReductionDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi06_01_12Rule034XPowerTimesPowerOfCoshOfBinomialReductionDenominatorConditions_holds_of_laws InterpretationLaws.complex

def rubi06_01_12Rule001SinhOfBinomialExpansionWithoutOrderOrIntegerTests : CalculusRule := { rubi06_01_12Rule001SinhOfBinomialExpansion with
  id := "integration.rubi06_01_12Rule001SinhOfBinomialExpansionWithoutOrderOrIntegerTests"
  legacyId := some "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p:1"
  conditions := [] }

theorem rubi06_01_12Rule001SinhOfBinomialExpansionWithoutOrderOrIntegerTests_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I)
    (K : PowerDerivativeLaws I P) (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi06_01_12Rule001SinhOfBinomialExpansionWithoutOrderOrIntegerTests.conditions
      rubi06_01_12Rule001SinhOfBinomialExpansionWithoutOrderOrIntegerTests.body rubi06_01_12Rule001SinhOfBinomialExpansionWithoutOrderOrIntegerTests.result rubi06_01_12Rule001SinhOfBinomialExpansionWithoutOrderOrIntegerTests.integrals := by
  intro env _ t hF
  simp [rubi06_01_12Rule001SinhOfBinomialExpansionWithoutOrderOrIntegerTests, rubi06_01_12Rule001SinhOfBinomialExpansion, DefinedWithPowers, evalWithPowers,
    assignmentWithIntegralValues] at hF ⊢
  simp only [K.pow_neg_one, K.pow_one] at *
  refine ⟨?_, fun Φ h1 h2 => ((h1.const_mul _).fun_add (h2.const_mul _).fun_neg).congr_deriv ?_⟩
  · exact hF.1
  let u := env "c" + env "d" * P.pow t (env "n")
  have h1 := fc.exp_eq_cosh_add_sinh u u rfl
  have h2 := fc.exp_neg_eq_cosh_sub_sinh (-env "c" + -(env "d" * P.pow t (env "n"))) u (by dsimp [u]; ring)
  dsimp [u] at h1 h2
  rw [h1, h2]
  ring

theorem rubi06_01_12Rule001SinhOfBinomialExpansionWithoutOrderOrIntegerTests_holds_real : rubi06_01_12Rule001SinhOfBinomialExpansionWithoutOrderOrIntegerTests.HoldsForAllExponents .real :=
  rubi06_01_12Rule001SinhOfBinomialExpansionWithoutOrderOrIntegerTests_holds_of_laws .real .real .real .real

theorem rubi06_01_12Rule001SinhOfBinomialExpansionWithoutOrderOrIntegerTests_holds_complex : rubi06_01_12Rule001SinhOfBinomialExpansionWithoutOrderOrIntegerTests.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi06_01_12Rule001SinhOfBinomialExpansionWithoutOrderOrIntegerTests_holds_of_laws .complex .complex .complex .complex

def rubi06_01_12Rule002CoshOfBinomialExpansionWithoutOrderOrIntegerTests : CalculusRule := { rubi06_01_12Rule002CoshOfBinomialExpansion with
  id := "integration.rubi06_01_12Rule002CoshOfBinomialExpansionWithoutOrderOrIntegerTests"
  legacyId := some "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p:2"
  conditions := [] }

theorem rubi06_01_12Rule002CoshOfBinomialExpansionWithoutOrderOrIntegerTests_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I)
    (K : PowerDerivativeLaws I P) (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi06_01_12Rule002CoshOfBinomialExpansionWithoutOrderOrIntegerTests.conditions
      rubi06_01_12Rule002CoshOfBinomialExpansionWithoutOrderOrIntegerTests.body rubi06_01_12Rule002CoshOfBinomialExpansionWithoutOrderOrIntegerTests.result rubi06_01_12Rule002CoshOfBinomialExpansionWithoutOrderOrIntegerTests.integrals := by
  intro env _ t hF
  simp [rubi06_01_12Rule002CoshOfBinomialExpansionWithoutOrderOrIntegerTests, rubi06_01_12Rule002CoshOfBinomialExpansion, DefinedWithPowers, evalWithPowers,
    assignmentWithIntegralValues] at hF ⊢
  simp only [K.pow_neg_one, K.pow_one] at *
  refine ⟨?_, fun Φ h1 h2 => ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_⟩
  · exact hF.1
  let u := env "c" + env "d" * P.pow t (env "n")
  have h1 := fc.exp_eq_cosh_add_sinh u u rfl
  have h2 := fc.exp_neg_eq_cosh_sub_sinh (-env "c" + -(env "d" * P.pow t (env "n"))) u (by dsimp [u]; ring)
  dsimp [u] at h1 h2
  rw [h1, h2]
  ring

theorem rubi06_01_12Rule002CoshOfBinomialExpansionWithoutOrderOrIntegerTests_holds_real : rubi06_01_12Rule002CoshOfBinomialExpansionWithoutOrderOrIntegerTests.HoldsForAllExponents .real :=
  rubi06_01_12Rule002CoshOfBinomialExpansionWithoutOrderOrIntegerTests_holds_of_laws .real .real .real .real

theorem rubi06_01_12Rule002CoshOfBinomialExpansionWithoutOrderOrIntegerTests_holds_complex : rubi06_01_12Rule002CoshOfBinomialExpansionWithoutOrderOrIntegerTests.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi06_01_12Rule002CoshOfBinomialExpansionWithoutOrderOrIntegerTests_holds_of_laws .complex .complex .complex .complex

end OSR.Rubi
