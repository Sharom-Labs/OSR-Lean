module

public import OSR.Rubi.Chapter04.Section04_01_04_02.ProofsRules020To021OfTwoPowersOfLinearInSinByReduction
public import OSR.Rubi.Chapter04.Section04_01_04_02.ProofsRules022To025OfPowersOfLinearInSinAndThreeTrigPowers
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
def rubi04_01_04_02Rule021TwoPowersOfLinearInSinTimesQuadraticInSinReductionWithWrittenDivisors : CalculusRule := { rubi04_01_04_02Rule021TwoPowersOfLinearInSinTimesQuadraticInSinReductionNondegenerate with
  id := "integration.rubi04_01_04_02Rule021TwoPowersOfLinearInSinTimesQuadraticInSinReductionWithWrittenDivisors"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.4.2 (a+b sin)^m (c+d sin)^n (A+B sin+C sin^2):21"
  conditions := [.ne (.var "f") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 2)) (.int 0)] }

theorem rubi04_01_04_02Rule021TwoPowersOfLinearInSinTimesQuadraticInSinReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_04_02Rule021TwoPowersOfLinearInSinTimesQuadraticInSinReductionWithWrittenDivisors.conditions rubi04_01_04_02Rule021TwoPowersOfLinearInSinTimesQuadraticInSinReductionWithWrittenDivisors.body
        rubi04_01_04_02Rule021TwoPowersOfLinearInSinTimesQuadraticInSinReductionWithWrittenDivisors.result rubi04_01_04_02Rule021TwoPowersOfLinearInSinTimesQuadraticInSinReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_04_02Rule021TwoPowersOfLinearInSinTimesQuadraticInSinReductionWithWrittenDivisors) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_04_02Rule021TwoPowersOfLinearInSinTimesQuadraticInSinReductionWithWrittenDivisors, rubi04_01_04_02Rule021TwoPowersOfLinearInSinTimesQuadraticInSinReductionNondegenerate, rubi04_01_04_02Rule021TwoPowersOfLinearInSinTimesQuadraticInSinReduction,  rubi04_01_04_02Rule021TwoPowersOfLinearInSinTimesQuadraticInSinReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined,
      TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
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
  obtain ⟨H5, H6, H10⟩ := hc
  obtain ⟨H11, H12⟩ := hF
  have hp1 := L.shift (v := c + d * I.sin (e + f * x)) (e := n + 1) (r := P.pow (c + d * I.sin
      (e + f * x)) n * (c + d * I.sin (e + f * x))) 1 1 H12 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + -1) (r := P.pow (a + b * I.sin
      (e + f * x)) m * (a + b * I.sin (e + f * x))⁻¹) 1 (-1) H11 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := c + d * I.sin (e + f * x)) (e := n + 1 + -1) (r := P.pow (c + d * I.sin
      (e + f * x)) n) 1 0 H12 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + -1 * 1) (r := P.pow (a + b * I.sin
      (e + f * x)) m * (a + b * I.sin (e + f * x))⁻¹) 1 (-1) H11 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  refine ⟨⟨hp4.1, H12⟩, ⟨⟨⟨H11, hp1.1⟩, mul_ne_zero (mul_ne_zero (H6) (H5)) (H10)⟩, mul_ne_zero
      (H6) (H10)⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (a + b * I.sin (e + f * x)) m * P.pow (c + d * I.sin
      (e + f * x)) n * C * (a * d * n + a * d + b * c * m + b * d * m * I.sin
      (e + f * x) + b * d * n * I.sin (e + f * x) + b * d * I.sin (e + f * x)))) / (d *
      (m + n + 2) * (a + b * I.sin (e + f * x)))) (L.fn.cos_sq_eq (e + f * x)) ?_
  have hx1 : a + b * I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H11)
  generalize I.sin (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize P.pow (c + d * X1) n = X3 at *
  generalize I.cos (e + f * x) = X4 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : m + n + 2 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi04_01_04_02Rule021TwoPowersOfLinearInSinTimesQuadraticInSinReductionWithWrittenDivisors_holds_real : rubi04_01_04_02Rule021TwoPowersOfLinearInSinTimesQuadraticInSinReductionWithWrittenDivisors.HoldsForAllExponents .real :=
    rubi04_01_04_02Rule021TwoPowersOfLinearInSinTimesQuadraticInSinReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.real

theorem rubi04_01_04_02Rule021TwoPowersOfLinearInSinTimesQuadraticInSinReductionWithWrittenDivisors_holds_complex : rubi04_01_04_02Rule021TwoPowersOfLinearInSinTimesQuadraticInSinReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi04_01_04_02Rule021TwoPowersOfLinearInSinTimesQuadraticInSinReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex

theorem rubi04_01_04_02Rule021TwoPowersOfLinearInSinTimesQuadraticInSinReductionWithWrittenDivisors_instance_real :
    let r := rubi04_01_04_02Rule021TwoPowersOfLinearInSinTimesQuadraticInSinReductionWithWrittenDivisors
    let I := FieldInterpretation.real
    let P := PowerExtension.real
    let env : String → ℝ := fun s => if s = "a" then 2 else if s = "c" then 3 else
      if s ∈ (["A", "b", "d", "f"] : List String) then 1 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 0) r.body := by
  have K := PowerDerivativeLaws.real
  norm_num [rubi04_01_04_02Rule021TwoPowersOfLinearInSinTimesQuadraticInSinReductionWithWrittenDivisors, rubi04_01_04_02Rule021TwoPowersOfLinearInSinTimesQuadraticInSinReductionNondegenerate, rubi04_01_04_02Rule021TwoPowersOfLinearInSinTimesQuadraticInSinReduction, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.real, PowerExtension.real, K.pow_two]

theorem rubi04_01_04_02Rule021TwoPowersOfLinearInSinTimesQuadraticInSinReductionWithWrittenDivisors_instance_complex :
    let r := rubi04_01_04_02Rule021TwoPowersOfLinearInSinTimesQuadraticInSinReductionWithWrittenDivisors
    let I := FieldInterpretation.complex
    let P := PowerExtension.complex
    let env : String → ℂ := fun s => if s = "a" then 2 else if s = "c" then 3 else
      if s ∈ (["A", "b", "d", "f"] : List String) then 1 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 0) r.body := by
  have K := PowerDerivativeLaws.complex
  norm_num [rubi04_01_04_02Rule021TwoPowersOfLinearInSinTimesQuadraticInSinReductionWithWrittenDivisors, rubi04_01_04_02Rule021TwoPowersOfLinearInSinTimesQuadraticInSinReductionNondegenerate, rubi04_01_04_02Rule021TwoPowersOfLinearInSinTimesQuadraticInSinReduction, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.complex, PowerExtension.complex, K.pow_two]

/-- The recurrence needs only the nonzero scalar factors of the written divisors. -/
def rubi04_01_04_02Rule022TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors : CalculusRule := { rubi04_01_04_02Rule022TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate with
  id := "integration.rubi04_01_04_02Rule022TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.4.2 (a+b sin)^m (c+d sin)^n (A+B sin+C sin^2):22"
  conditions := [.ne (.var "f") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 2)) (.int 0)] }

theorem rubi04_01_04_02Rule022TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_04_02Rule022TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors.conditions rubi04_01_04_02Rule022TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors.body
        rubi04_01_04_02Rule022TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors.result rubi04_01_04_02Rule022TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_04_02Rule022TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_04_02Rule022TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors, rubi04_01_04_02Rule022TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate, rubi04_01_04_02Rule022TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction,  rubi04_01_04_02Rule022TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined,
      TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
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
  obtain ⟨H5, H6, H9⟩ := hc
  obtain ⟨H10, H11⟩ := hF
  have hp1 := L.shift (v := c + d * I.sin (e + f * x)) (e := n + 1) (r := P.pow (c + d * I.sin
      (e + f * x)) n * (c + d * I.sin (e + f * x))) 1 1 H11 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + -1) (r := P.pow (a + b * I.sin
      (e + f * x)) m * (a + b * I.sin (e + f * x))⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := c + d * I.sin (e + f * x)) (e := n + 1 + -1) (r := P.pow (c + d * I.sin
      (e + f * x)) n) 1 0 H11 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + -1 * 1) (r := P.pow (a + b * I.sin
      (e + f * x)) m * (a + b * I.sin (e + f * x))⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  refine ⟨⟨hp4.1, H11⟩, ⟨⟨⟨H10, hp1.1⟩, mul_ne_zero (mul_ne_zero (H6) (H5)) (H9)⟩, mul_ne_zero (H6)
      (H9)⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (a + b * I.sin (e + f * x)) m * P.pow (c + d * I.sin
      (e + f * x)) n * C * (a * d * n + a * d + b * c * m + b * d * m * I.sin
      (e + f * x) + b * d * n * I.sin (e + f * x) + b * d * I.sin (e + f * x)))) / (d *
      (m + n + 2) * (a + b * I.sin (e + f * x)))) (L.fn.cos_sq_eq (e + f * x)) ?_
  have hx1 : a + b * I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H10)
  generalize I.sin (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize P.pow (c + d * X1) n = X3 at *
  generalize I.cos (e + f * x) = X4 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : m + n + 2 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi04_01_04_02Rule022TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors_holds_real : rubi04_01_04_02Rule022TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors.HoldsForAllExponents .real :=
    rubi04_01_04_02Rule022TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.real

theorem rubi04_01_04_02Rule022TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors_holds_complex : rubi04_01_04_02Rule022TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi04_01_04_02Rule022TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex

theorem rubi04_01_04_02Rule022TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors_instance_real :
    let r := rubi04_01_04_02Rule022TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors
    let I := FieldInterpretation.real
    let P := PowerExtension.real
    let env : String → ℝ := fun s => if s = "a" then 2 else if s = "c" then 3 else
      if s ∈ (["A", "b", "d", "f"] : List String) then 1 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 0) r.body := by
  have K := PowerDerivativeLaws.real
  norm_num [rubi04_01_04_02Rule022TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors, rubi04_01_04_02Rule022TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate, rubi04_01_04_02Rule022TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.real, PowerExtension.real, K.pow_two]

theorem rubi04_01_04_02Rule022TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors_instance_complex :
    let r := rubi04_01_04_02Rule022TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors
    let I := FieldInterpretation.complex
    let P := PowerExtension.complex
    let env : String → ℂ := fun s => if s = "a" then 2 else if s = "c" then 3 else
      if s ∈ (["A", "b", "d", "f"] : List String) then 1 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 0) r.body := by
  have K := PowerDerivativeLaws.complex
  norm_num [rubi04_01_04_02Rule022TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors, rubi04_01_04_02Rule022TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate, rubi04_01_04_02Rule022TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.complex, PowerExtension.complex, K.pow_two]

end

end OSR.Rubi
