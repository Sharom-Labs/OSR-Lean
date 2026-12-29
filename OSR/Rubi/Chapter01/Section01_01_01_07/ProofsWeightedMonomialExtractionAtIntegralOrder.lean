module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_01_07.StatedRules001To014AndVersion4_16Rules003To011
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public noncomputable section

/-! # Extracting a monomial at integral order -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

def rubi01_01_01_07Version4_16Rule003FunctionTimesXPowerTimesPowerOfXPowerSumRewritingAtEveryIntegralOrder : CalculusRule := { rubi01_01_01_07Version4_16Rule003FunctionTimesXPowerTimesPowerOfXPowerSumRewriting with
  id := "integration.rubi01_01_01_07Version4_16Rule003FunctionTimesXPowerTimesPowerOfXPowerSumRewritingAtEveryIntegralOrder"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.7 P(x) (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q:3"
  conditions := [.int (.var "n")] }

theorem rubi01_01_01_07Version4_16Rule003FunctionTimesXPowerTimesPowerOfXPowerSumRewritingAtEveryIntegralOrder_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_07Version4_16Rule003FunctionTimesXPowerTimesPowerOfXPowerSumRewritingAtEveryIntegralOrder.conditions rubi01_01_01_07Version4_16Rule003FunctionTimesXPowerTimesPowerOfXPowerSumRewritingAtEveryIntegralOrder.body rubi01_01_01_07Version4_16Rule003FunctionTimesXPowerTimesPowerOfXPowerSumRewritingAtEveryIntegralOrder.result rubi01_01_01_07Version4_16Rule003FunctionTimesXPowerTimesPowerOfXPowerSumRewritingAtEveryIntegralOrder.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_01_07Version4_16Rule003FunctionTimesXPowerTimesPowerOfXPowerSumRewritingAtEveryIntegralOrder, rubi01_01_01_07Version4_16Rule003FunctionTimesXPowerTimesPowerOfXPowerSumRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and,
    and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.cast_neg,
    Int.cast_one, Int.cast_zero] at hc hF ⊢
  generalize env "u" = u, env "m" = m, env "a" = a, env "p" = p, env "b" = b, env "q" = q,
      env "n" = n at *
  obtain ⟨k1, rfl⟩ := hc
  obtain ⟨H8, ⟨H9, H10⟩, H11⟩ := hF
  have hp1 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := m + (k1 : 𝕜) * p) (r := P.pow x m
      * P.pow x p ^ k1) 1 k1 0 H8 H9
      rfl (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp2 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := q + -1 * p) (r := P.pow x q * (P.pow x p)⁻¹) 1 (-1) 0 H10 H9
      rfl (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2]
  have hn1 : P.pow x p * a + P.pow x q
      * b ≠ 0 := fun h => (L.pow.ne_zero _ _ H11) (by linear_combination h)
  have hp3 := L.pow_eq_of_zpow_eq (v := a * P.pow x p + b * P.pow x q) (e := (k1 : 𝕜)) (r := (P.pow x p
      * a + P.pow x q * b) ^ k1) k1 (L.pow.ne_zero _ _ H11)
      (by ring) (by
      rw [show a * P.pow x p + b * P.pow x q = (P.pow x p * a + P.pow x q * b) by ring, ])
  have hx1 : P.pow x p ≠ 0 := (L.pow_ne H9)
  have hn2 : a + b * (P.pow x q * (P.pow x p)⁻¹) ≠ 0 := by
    rw [show a + b * (P.pow x q * (P.pow x p)⁻¹) = ((P.pow x p * a + P.pow x q
        * b)) / (P.pow x p) by (generalize P.pow x q = X3 at *; generalize P.pow x p = X2 at *; field_simp)]
    exact div_ne_zero (hn1) ((L.pow_ne H9))
  have hz1 : P.pow x p ^ (-k1) = (P.pow x p ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow_ne H9) (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := a + b * (P.pow x q
      * (P.pow x p)⁻¹)) (e := (k1 : 𝕜)) (r := (P.pow x p * a + P.pow x q * b) ^ k1
      * (P.pow x p ^ k1)⁻¹) k1 (hn2)
      (by ring) (by
      rw [show a + b * (P.pow x q * (P.pow x p)⁻¹) = (P.pow x p * a + P.pow x q * b)
          * P.pow x p ^ (-1 : ℤ) by (generalize P.pow x q = X3 at *; generalize P.pow x p = X2 at *; field_simp), mul_zpow, ← zpow_mul (P.pow x p), show (-1 : ℤ) * k1 = -k1 by ring, hz1])
  simp only [hp3.2, hp4.2]
  refine ⟨⟨hp1.1, hp2.1, hp4.1⟩, ?_⟩
  have hx2 : P.pow x p ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow_ne H9))
  generalize P.pow x m = X1 at *
  generalize P.pow x p = X2 at *
  generalize P.pow x q = X3 at *
  generalize X2 ^ k1 = X4 at *
  generalize (X2 * a + X3 * b) ^ k1 = X5 at *
  field_simp


theorem rubi01_01_01_07Version4_16Rule003FunctionTimesXPowerTimesPowerOfXPowerSumRewritingAtEveryIntegralOrder_holds_real : rubi01_01_01_07Version4_16Rule003FunctionTimesXPowerTimesPowerOfXPowerSumRewritingAtEveryIntegralOrder.HoldsForAllExponents .real := rubi01_01_01_07Version4_16Rule003FunctionTimesXPowerTimesPowerOfXPowerSumRewritingAtEveryIntegralOrder_holds_of_laws InterpretationLaws.real


theorem rubi01_01_01_07Version4_16Rule003FunctionTimesXPowerTimesPowerOfXPowerSumRewritingAtEveryIntegralOrder_holds_off_all_cuts : rubi01_01_01_07Version4_16Rule003FunctionTimesXPowerTimesPowerOfXPowerSumRewritingAtEveryIntegralOrder.HoldsOffAllCuts .complex := rubi01_01_01_07Version4_16Rule003FunctionTimesXPowerTimesPowerOfXPowerSumRewritingAtEveryIntegralOrder_holds_of_laws InterpretationLaws.complex


theorem rubi01_01_01_07Version4_16Rule003FunctionTimesXPowerTimesPowerOfXPowerSumRewritingAtEveryIntegralOrder_holds_complex : rubi01_01_01_07Version4_16Rule003FunctionTimesXPowerTimesPowerOfXPowerSumRewritingAtEveryIntegralOrder.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi01_01_01_07Version4_16Rule003FunctionTimesXPowerTimesPowerOfXPowerSumRewritingAtEveryIntegralOrder_holds_off_all_cuts


theorem rubi01_01_01_07Version4_16Rule003FunctionTimesXPowerTimesPowerOfXPowerSumRewritingAtEveryIntegralOrder_instance_real :
    let env : String → ℝ := fun k => if k = "n" ∨ k = "p" ∨ k = "m" then 0 else 1
    (∀ c ∈ rubi01_01_01_07Version4_16Rule003FunctionTimesXPowerTimesPowerOfXPowerSumRewritingAtEveryIntegralOrder.conditions, ConditionHoldsWithPowers .real .real env c) ∧
      DefinedWithPowers .real .real (Function.update env "x" 1) rubi01_01_01_07Version4_16Rule003FunctionTimesXPowerTimesPowerOfXPowerSumRewritingAtEveryIntegralOrder.body := by
  norm_num [rubi01_01_01_07Version4_16Rule003FunctionTimesXPowerTimesPowerOfXPowerSumRewritingAtEveryIntegralOrder, rubi01_01_01_07Version4_16Rule003FunctionTimesXPowerTimesPowerOfXPowerSumRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.real, PowerExtension.real, Function.update, intValue?_eq_some_iff]

theorem rubi01_01_01_07Version4_16Rule003FunctionTimesXPowerTimesPowerOfXPowerSumRewritingAtEveryIntegralOrder_instance_complex :
    let env : String → ℂ := fun k => if k = "n" ∨ k = "p" ∨ k = "m" then 0 else 1
    (∀ c ∈ rubi01_01_01_07Version4_16Rule003FunctionTimesXPowerTimesPowerOfXPowerSumRewritingAtEveryIntegralOrder.conditions, ConditionHoldsWithPowers .complex .complex env c) ∧
      DefinedWithPowers .complex .complex (Function.update env "x" 1) rubi01_01_01_07Version4_16Rule003FunctionTimesXPowerTimesPowerOfXPowerSumRewritingAtEveryIntegralOrder.body := by
  norm_num [rubi01_01_01_07Version4_16Rule003FunctionTimesXPowerTimesPowerOfXPowerSumRewritingAtEveryIntegralOrder, rubi01_01_01_07Version4_16Rule003FunctionTimesXPowerTimesPowerOfXPowerSumRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.complex, PowerExtension.complex, Function.update, intValue?_eq_some_iff]

def rubi01_01_01_07Version4_16Rule004FunctionTimesXPowerTimesPowerOfXPowerSumRewritingAtEveryIntegralOrder : CalculusRule := { rubi01_01_01_07Version4_16Rule004FunctionTimesXPowerTimesPowerOfXPowerSumRewriting with
  id := "integration.rubi01_01_01_07Version4_16Rule004FunctionTimesXPowerTimesPowerOfXPowerSumRewritingAtEveryIntegralOrder"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.7 P(x) (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q:4"
  conditions := [.int (.var "n")] }

theorem rubi01_01_01_07Version4_16Rule004FunctionTimesXPowerTimesPowerOfXPowerSumRewritingAtEveryIntegralOrder_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_07Version4_16Rule004FunctionTimesXPowerTimesPowerOfXPowerSumRewritingAtEveryIntegralOrder.conditions rubi01_01_01_07Version4_16Rule004FunctionTimesXPowerTimesPowerOfXPowerSumRewritingAtEveryIntegralOrder.body rubi01_01_01_07Version4_16Rule004FunctionTimesXPowerTimesPowerOfXPowerSumRewritingAtEveryIntegralOrder.result rubi01_01_01_07Version4_16Rule004FunctionTimesXPowerTimesPowerOfXPowerSumRewritingAtEveryIntegralOrder.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_01_07Version4_16Rule004FunctionTimesXPowerTimesPowerOfXPowerSumRewritingAtEveryIntegralOrder, rubi01_01_01_07Version4_16Rule004FunctionTimesXPowerTimesPowerOfXPowerSumRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and,
    and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.cast_neg,
    Int.cast_one, Int.cast_zero] at hc hF ⊢
  generalize env "u" = u, env "m" = m, env "a" = a, env "p" = p, env "b" = b, env "q" = q,
      env "c" = c, env "r" = r, env "n" = n at *
  obtain ⟨k1, rfl⟩ := hc
  obtain ⟨H10, ⟨⟨H11, H12⟩, H13⟩, H14⟩ := hF
  have hp1 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := m + (k1 : 𝕜) * p) (r := P.pow x m
      * P.pow x p ^ k1) 1 k1 0 H10 H11
      rfl (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp2 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := q + -1 * p) (r := P.pow x q * (P.pow x p)⁻¹) 1 (-1) 0 H12 H11
      rfl (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := r + -1 * p) (r := P.pow x r * (P.pow x p)⁻¹) 1 (-1) 0 H13 H11
      rfl (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2]
  have hn1 : P.pow x p * a + P.pow x q * b + P.pow x r
      * c ≠ 0 := fun h => (L.pow.ne_zero _ _ H14) (by linear_combination h)
  have hp4 := L.pow_eq_of_zpow_eq (v := a * P.pow x p + b * P.pow x q + c
      * P.pow x r) (e := (k1 : 𝕜)) (r := (P.pow x p * a + P.pow x q * b + P.pow x r
      * c) ^ k1) k1 (L.pow.ne_zero _ _ H14)
      (by ring) (by
      rw [show a * P.pow x p + b * P.pow x q + c * P.pow x r = (P.pow x p * a + P.pow x q
          * b + P.pow x r * c) by ring, ])
  have hx1 : P.pow x p ≠ 0 := (L.pow_ne H11)
  have hn2 : a + b * (P.pow x q * (P.pow x p)⁻¹) + c * (P.pow x r * (P.pow x p)⁻¹) ≠ 0 := by
    rw [show a + b * (P.pow x q * (P.pow x p)⁻¹) + c * (P.pow x r * (P.pow x p)⁻¹) = ((P.pow x p
        * a + P.pow x q * b + P.pow x r
        * c)) / (P.pow x p) by (generalize P.pow x r = X4 at *; generalize P.pow x q = X3 at *; generalize P.pow x p = X2 at *; field_simp)]
    exact div_ne_zero (hn1) ((L.pow_ne H11))
  have hz1 : P.pow x p ^ (-k1) = (P.pow x p ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow_ne H11) (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.pow_eq_of_zpow_eq (v := a + b * (P.pow x q * (P.pow x p)⁻¹) + c * (P.pow x r
      * (P.pow x p)⁻¹)) (e := (k1 : 𝕜)) (r := (P.pow x p * a + P.pow x q * b + P.pow x r
      * c) ^ k1 * (P.pow x p ^ k1)⁻¹) k1 (hn2)
      (by ring) (by
      rw [show a + b * (P.pow x q * (P.pow x p)⁻¹) + c * (P.pow x r * (P.pow x p)⁻¹) = (P.pow x p
          * a + P.pow x q * b + P.pow x r * c)
          * P.pow x p ^ (-1 : ℤ) by (generalize P.pow x r = X4 at *; generalize P.pow x q = X3 at *; generalize P.pow x p = X2 at *; field_simp), mul_zpow, ← zpow_mul (P.pow x p), show (-1 : ℤ) * k1 = -k1 by ring, hz1])
  simp only [hp4.2, hp5.2]
  refine ⟨⟨hp1.1, ⟨hp2.1, hp3.1⟩, hp5.1⟩, ?_⟩
  have hx2 : P.pow x p ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow_ne H11))
  generalize P.pow x m = X1 at *
  generalize P.pow x p = X2 at *
  generalize P.pow x q = X3 at *
  generalize P.pow x r = X4 at *
  generalize X2 ^ k1 = X5 at *
  generalize (X2 * a + X3 * b + X4 * c) ^ k1 = X6 at *
  field_simp


theorem rubi01_01_01_07Version4_16Rule004FunctionTimesXPowerTimesPowerOfXPowerSumRewritingAtEveryIntegralOrder_holds_real : rubi01_01_01_07Version4_16Rule004FunctionTimesXPowerTimesPowerOfXPowerSumRewritingAtEveryIntegralOrder.HoldsForAllExponents .real := rubi01_01_01_07Version4_16Rule004FunctionTimesXPowerTimesPowerOfXPowerSumRewritingAtEveryIntegralOrder_holds_of_laws InterpretationLaws.real


theorem rubi01_01_01_07Version4_16Rule004FunctionTimesXPowerTimesPowerOfXPowerSumRewritingAtEveryIntegralOrder_holds_off_all_cuts : rubi01_01_01_07Version4_16Rule004FunctionTimesXPowerTimesPowerOfXPowerSumRewritingAtEveryIntegralOrder.HoldsOffAllCuts .complex := rubi01_01_01_07Version4_16Rule004FunctionTimesXPowerTimesPowerOfXPowerSumRewritingAtEveryIntegralOrder_holds_of_laws InterpretationLaws.complex


theorem rubi01_01_01_07Version4_16Rule004FunctionTimesXPowerTimesPowerOfXPowerSumRewritingAtEveryIntegralOrder_holds_complex : rubi01_01_01_07Version4_16Rule004FunctionTimesXPowerTimesPowerOfXPowerSumRewritingAtEveryIntegralOrder.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi01_01_01_07Version4_16Rule004FunctionTimesXPowerTimesPowerOfXPowerSumRewritingAtEveryIntegralOrder_holds_off_all_cuts


theorem rubi01_01_01_07Version4_16Rule004FunctionTimesXPowerTimesPowerOfXPowerSumRewritingAtEveryIntegralOrder_instance_real :
    let env : String → ℝ := fun k => if k = "n" ∨ k = "p" ∨ k = "m" then 0 else 1
    (∀ c ∈ rubi01_01_01_07Version4_16Rule004FunctionTimesXPowerTimesPowerOfXPowerSumRewritingAtEveryIntegralOrder.conditions, ConditionHoldsWithPowers .real .real env c) ∧
      DefinedWithPowers .real .real (Function.update env "x" 1) rubi01_01_01_07Version4_16Rule004FunctionTimesXPowerTimesPowerOfXPowerSumRewritingAtEveryIntegralOrder.body := by
  norm_num [rubi01_01_01_07Version4_16Rule004FunctionTimesXPowerTimesPowerOfXPowerSumRewritingAtEveryIntegralOrder, rubi01_01_01_07Version4_16Rule004FunctionTimesXPowerTimesPowerOfXPowerSumRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.real, PowerExtension.real, Function.update, intValue?_eq_some_iff]

theorem rubi01_01_01_07Version4_16Rule004FunctionTimesXPowerTimesPowerOfXPowerSumRewritingAtEveryIntegralOrder_instance_complex :
    let env : String → ℂ := fun k => if k = "n" ∨ k = "p" ∨ k = "m" then 0 else 1
    (∀ c ∈ rubi01_01_01_07Version4_16Rule004FunctionTimesXPowerTimesPowerOfXPowerSumRewritingAtEveryIntegralOrder.conditions, ConditionHoldsWithPowers .complex .complex env c) ∧
      DefinedWithPowers .complex .complex (Function.update env "x" 1) rubi01_01_01_07Version4_16Rule004FunctionTimesXPowerTimesPowerOfXPowerSumRewritingAtEveryIntegralOrder.body := by
  norm_num [rubi01_01_01_07Version4_16Rule004FunctionTimesXPowerTimesPowerOfXPowerSumRewritingAtEveryIntegralOrder, rubi01_01_01_07Version4_16Rule004FunctionTimesXPowerTimesPowerOfXPowerSumRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.complex, PowerExtension.complex, Function.update, intValue?_eq_some_iff]

end OSR.Rubi
