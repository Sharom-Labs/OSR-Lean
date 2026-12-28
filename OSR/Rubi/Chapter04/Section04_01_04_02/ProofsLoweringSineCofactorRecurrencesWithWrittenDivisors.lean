module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_04_02.StatedRules015To029WithPowersOfLinearInSin
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The recurrence needs only the nonzero scalar factors of the written divisors. -/
def rubi04_01_04_02Rule027TwoPowersOfLinearInSinTimesQuadraticInSinReductionWithWrittenDivisors : CalculusRule := { rubi04_01_04_02Rule027TwoPowersOfLinearInSinTimesQuadraticInSinReduction with
  id := "integration.rubi04_01_04_02Rule027TwoPowersOfLinearInSinTimesQuadraticInSinReductionWithWrittenDivisors"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.4.2 (a+b sin)^m (c+d sin)^n (A+B sin+C sin^2):27"
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.app2 .add (.var "m") (.int 1)) (.int 0)] }

theorem rubi04_01_04_02Rule027TwoPowersOfLinearInSinTimesQuadraticInSinReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_04_02Rule027TwoPowersOfLinearInSinTimesQuadraticInSinReductionWithWrittenDivisors.conditions rubi04_01_04_02Rule027TwoPowersOfLinearInSinTimesQuadraticInSinReductionWithWrittenDivisors.body rubi04_01_04_02Rule027TwoPowersOfLinearInSinTimesQuadraticInSinReductionWithWrittenDivisors.result rubi04_01_04_02Rule027TwoPowersOfLinearInSinTimesQuadraticInSinReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_04_02Rule027TwoPowersOfLinearInSinTimesQuadraticInSinReductionWithWrittenDivisors) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_04_02Rule027TwoPowersOfLinearInSinTimesQuadraticInSinReductionWithWrittenDivisors, rubi04_01_04_02Rule027TwoPowersOfLinearInSinTimesQuadraticInSinReduction,  AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "c" = c,
      env "d" = d, env "n" = n, env "A" = A, env "B" = B, env "C" = C at *
  obtain ⟨H1, H2, H5, hn1⟩ := hc
  obtain ⟨H10, H11⟩ := hF
  have hp1 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + 1) (r := P.pow (a + b * I.sin
      (e + f * x)) m * (a + b * I.sin (e + f * x))) 1 1 H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := c + d * I.sin (e + f * x)) (e := n + 1) (r := P.pow (c + d * I.sin
      (e + f * x)) n * (c + d * I.sin (e + f * x))) 1 1 H11 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + 1 + -1) (r := P.pow (a + b * I.sin
      (e + f * x)) m) 1 0 H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := c + d * I.sin (e + f * x)) (e := n + 1 + -1) (r := P.pow (c + d * I.sin
      (e + f * x)) n) 1 0 H11 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  have hn2 : a - b ≠ 0 := fun h => H2 (by linear_combination (a + b) * h)
  have hn3 : a + b ≠ 0 := fun h => H2 (by linear_combination (a - b) * h)
  have hn4 : a * d - b * c ≠ 0 := fun h => H1 (by linear_combination -1 * h)
  have hn5 : f * (m + 1) * (b * c + -1 * a * d) * (a ^ 2 + -1 * b ^ 2) ≠ 0 := by
    rw [show f * (m + 1) * (b * c + -1 * a * d) * (a ^ 2 + -1 * b ^ 2) = (-1) * (m + 1) * f *
        (a - b) * (a + b) * (a * d - b * c) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1))
        (H5)) (hn2)) (hn3)) (hn4)
  have hn6 : (m + 1) * (b * c + -1 * a * d) * (a ^ 2 + -1 * b ^ 2) ≠ 0 := by
    rw [show (m + 1) * (b * c + -1 * a * d) * (a ^ 2 + -1 * b ^ 2) = (-1) * (m + 1) * (a - b) *
        (a + b) * (a * d - b * c) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (hn2)) (hn3))
        (hn4)
  refine ⟨⟨hp1.1, H11⟩, ⟨⟨⟨hp1.1, hp2.1⟩, hn5⟩, hn6⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (a + b * I.sin (e + f * x)) m * P.pow (c + d * I.sin
      (e + f * x)) n * (A * b ^ 2 - B * a * b + C * a ^ 2) * (a * d * n + a * d + b * c * m + b * c
      + b * d * m * I.sin (e + f * x) + b * d * n * I.sin (e + f * x) + 2 * b * d * I.sin
      (e + f * x))) / ((m + 1) * (a - b) * (a + b) * (a * d - b * c))) (L.fn.cos_sq_eq
      (e + f * x)) ?_
  have hn7 : m + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  have hn8 : a - b ≠ 0 := fun h => hn2 (by linear_combination h)
  have hn9 : a + b ≠ 0 := fun h => hn3 (by linear_combination h)
  rw [show a * d - b * c = -1 * (b * c + -1 * a * d) by ring]
  generalize I.sin (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize P.pow (c + d * X1) n = X3 at *
  generalize I.cos (e + f * x) = X4 at *
  generalize eD1 : m + 1 = D1 at *
  generalize eD2 : b * c + -1 * a * d = D2 at *
  generalize eD3 : a ^ 2 + -1 * b ^ 2 = D3 at *
  generalize eD4 : a - b = D4 at *
  generalize eD5 : a + b = D5 at *
  field_simp
  subst eD1 eD2 eD3 eD4 eD5
  ring

theorem rubi04_01_04_02Rule027TwoPowersOfLinearInSinTimesQuadraticInSinReductionWithWrittenDivisors_holds_real : rubi04_01_04_02Rule027TwoPowersOfLinearInSinTimesQuadraticInSinReductionWithWrittenDivisors.HoldsForAllExponents .real := rubi04_01_04_02Rule027TwoPowersOfLinearInSinTimesQuadraticInSinReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.real

theorem rubi04_01_04_02Rule027TwoPowersOfLinearInSinTimesQuadraticInSinReductionWithWrittenDivisors_holds_complex : rubi04_01_04_02Rule027TwoPowersOfLinearInSinTimesQuadraticInSinReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_01_04_02Rule027TwoPowersOfLinearInSinTimesQuadraticInSinReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex

theorem rubi04_01_04_02Rule027TwoPowersOfLinearInSinTimesQuadraticInSinReductionWithWrittenDivisors_instance_real :
    let r := rubi04_01_04_02Rule027TwoPowersOfLinearInSinTimesQuadraticInSinReductionWithWrittenDivisors
    let I := FieldInterpretation.real
    let P := PowerExtension.real
    let env : String → ℝ := fun s => if s = "a" then 2 else if s = "c" then 3 else
      if s ∈ (["A", "b", "d", "f"] : List String) then 1 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 0) r.body := by
  have K := PowerDerivativeLaws.real
  norm_num [rubi04_01_04_02Rule027TwoPowersOfLinearInSinTimesQuadraticInSinReductionWithWrittenDivisors, rubi04_01_04_02Rule027TwoPowersOfLinearInSinTimesQuadraticInSinReduction, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.real, PowerExtension.real, K.pow_two]

theorem rubi04_01_04_02Rule027TwoPowersOfLinearInSinTimesQuadraticInSinReductionWithWrittenDivisors_instance_complex :
    let r := rubi04_01_04_02Rule027TwoPowersOfLinearInSinTimesQuadraticInSinReductionWithWrittenDivisors
    let I := FieldInterpretation.complex
    let P := PowerExtension.complex
    let env : String → ℂ := fun s => if s = "a" then 2 else if s = "c" then 3 else
      if s ∈ (["A", "b", "d", "f"] : List String) then 1 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 0) r.body := by
  have K := PowerDerivativeLaws.complex
  norm_num [rubi04_01_04_02Rule027TwoPowersOfLinearInSinTimesQuadraticInSinReductionWithWrittenDivisors, rubi04_01_04_02Rule027TwoPowersOfLinearInSinTimesQuadraticInSinReduction, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.complex, PowerExtension.complex, K.pow_two]

/-- The recurrence needs only the nonzero scalar factors of the written divisors. -/
def rubi04_01_04_02Rule028TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors : CalculusRule := { rubi04_01_04_02Rule028TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction with
  id := "integration.rubi04_01_04_02Rule028TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.4.2 (a+b sin)^m (c+d sin)^n (A+B sin+C sin^2):28"
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.app2 .add (.var "m") (.int 1)) (.int 0)] }

theorem rubi04_01_04_02Rule028TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_04_02Rule028TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors.conditions rubi04_01_04_02Rule028TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors.body rubi04_01_04_02Rule028TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors.result rubi04_01_04_02Rule028TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_04_02Rule028TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_04_02Rule028TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors, rubi04_01_04_02Rule028TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction,  AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "c" = c,
      env "d" = d, env "n" = n, env "A" = A, env "C" = C at *
  obtain ⟨H1, H2, H5, hn1⟩ := hc
  obtain ⟨H9, H10⟩ := hF
  have hp1 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + 1) (r := P.pow (a + b * I.sin
      (e + f * x)) m * (a + b * I.sin (e + f * x))) 1 1 H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := c + d * I.sin (e + f * x)) (e := n + 1) (r := P.pow (c + d * I.sin
      (e + f * x)) n * (c + d * I.sin (e + f * x))) 1 1 H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + 1 + -1) (r := P.pow (a + b * I.sin
      (e + f * x)) m) 1 0 H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := c + d * I.sin (e + f * x)) (e := n + 1 + -1) (r := P.pow (c + d * I.sin
      (e + f * x)) n) 1 0 H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  have hn2 : a - b ≠ 0 := fun h => H2 (by linear_combination (a + b) * h)
  have hn3 : a + b ≠ 0 := fun h => H2 (by linear_combination (a - b) * h)
  have hn4 : a * d - b * c ≠ 0 := fun h => H1 (by linear_combination -1 * h)
  have hn5 : f * (m + 1) * (b * c + -1 * a * d) * (a ^ 2 + -1 * b ^ 2) ≠ 0 := by
    rw [show f * (m + 1) * (b * c + -1 * a * d) * (a ^ 2 + -1 * b ^ 2) = (-1) * (m + 1) * f *
        (a - b) * (a + b) * (a * d - b * c) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1))
        (H5)) (hn2)) (hn3)) (hn4)
  have hn6 : (m + 1) * (b * c + -1 * a * d) * (a ^ 2 + -1 * b ^ 2) ≠ 0 := by
    rw [show (m + 1) * (b * c + -1 * a * d) * (a ^ 2 + -1 * b ^ 2) = (-1) * (m + 1) * (a - b) *
        (a + b) * (a * d - b * c) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (hn2)) (hn3))
        (hn4)
  refine ⟨⟨hp1.1, H10⟩, ⟨⟨⟨hp1.1, hp2.1⟩, hn5⟩, hn6⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (a + b * I.sin (e + f * x)) m * P.pow (c + d * I.sin
      (e + f * x)) n * (A * b ^ 2 + C * a ^ 2) * (a * d * n + a * d + b * c * m + b * c + b * d * m
      * I.sin (e + f * x) + b * d * n * I.sin (e + f * x) + 2 * b * d * I.sin (e + f * x))) /
      ((m + 1) * (a - b) * (a + b) * (a * d - b * c))) (L.fn.cos_sq_eq (e + f * x)) ?_
  have hn7 : m + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  have hn8 : a - b ≠ 0 := fun h => hn2 (by linear_combination h)
  have hn9 : a + b ≠ 0 := fun h => hn3 (by linear_combination h)
  rw [show a * d - b * c = -1 * (b * c + -1 * a * d) by ring]
  generalize I.sin (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize P.pow (c + d * X1) n = X3 at *
  generalize I.cos (e + f * x) = X4 at *
  generalize eD1 : m + 1 = D1 at *
  generalize eD2 : b * c + -1 * a * d = D2 at *
  generalize eD3 : a ^ 2 + -1 * b ^ 2 = D3 at *
  generalize eD4 : a - b = D4 at *
  generalize eD5 : a + b = D5 at *
  field_simp
  subst eD1 eD2 eD3 eD4 eD5
  ring

theorem rubi04_01_04_02Rule028TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors_holds_real : rubi04_01_04_02Rule028TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors.HoldsForAllExponents .real := rubi04_01_04_02Rule028TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.real

theorem rubi04_01_04_02Rule028TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors_holds_complex : rubi04_01_04_02Rule028TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_01_04_02Rule028TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex

theorem rubi04_01_04_02Rule028TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors_instance_real :
    let r := rubi04_01_04_02Rule028TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors
    let I := FieldInterpretation.real
    let P := PowerExtension.real
    let env : String → ℝ := fun s => if s = "a" then 2 else if s = "c" then 3 else
      if s ∈ (["A", "b", "d", "f"] : List String) then 1 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 0) r.body := by
  have K := PowerDerivativeLaws.real
  norm_num [rubi04_01_04_02Rule028TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors, rubi04_01_04_02Rule028TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.real, PowerExtension.real, K.pow_two]

theorem rubi04_01_04_02Rule028TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors_instance_complex :
    let r := rubi04_01_04_02Rule028TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors
    let I := FieldInterpretation.complex
    let P := PowerExtension.complex
    let env : String → ℂ := fun s => if s = "a" then 2 else if s = "c" then 3 else
      if s ∈ (["A", "b", "d", "f"] : List String) then 1 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 0) r.body := by
  have K := PowerDerivativeLaws.complex
  norm_num [rubi04_01_04_02Rule028TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors, rubi04_01_04_02Rule028TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.complex, PowerExtension.complex, K.pow_two]

end

end OSR.Rubi
