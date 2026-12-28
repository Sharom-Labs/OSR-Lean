module

public import OSR.Rubi.Chapter04.Section04_03_04_02.ProofsRules008To019OfTwoPowersOfLinearInTanByReduction
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section
namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The recurrence on the domain of its written divisors. -/
def rubi04_03_04_02Rule016TwoPowersOfLinearInTanTimesQuadraticInTanReductionWithWrittenDivisors : CalculusRule := { rubi04_03_04_02Rule016TwoPowersOfLinearInTanTimesQuadraticInTanReductionNondegenerate with
  id := "integration.rubi04_03_04_02Rule016TwoPowersOfLinearInTanTimesQuadraticInTanReductionWithWrittenDivisors"
  legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.4.2 (a+b tan)^m (c+d tan)^n (A+B tan+C tan^2):16"
  conditions := [.ne (.var "f") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1)) (.int 0)] }

theorem rubi04_03_04_02Rule016TwoPowersOfLinearInTanTimesQuadraticInTanReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_04_02Rule016TwoPowersOfLinearInTanTimesQuadraticInTanReductionWithWrittenDivisors.conditions rubi04_03_04_02Rule016TwoPowersOfLinearInTanTimesQuadraticInTanReductionWithWrittenDivisors.body
        rubi04_03_04_02Rule016TwoPowersOfLinearInTanTimesQuadraticInTanReductionWithWrittenDivisors.result rubi04_03_04_02Rule016TwoPowersOfLinearInTanTimesQuadraticInTanReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi04_03_04_02Rule016TwoPowersOfLinearInTanTimesQuadraticInTanReductionWithWrittenDivisors) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_03_04_02Rule016TwoPowersOfLinearInTanTimesQuadraticInTanReductionWithWrittenDivisors, rubi04_03_04_02Rule016TwoPowersOfLinearInTanTimesQuadraticInTanReductionNondegenerate, rubi04_03_04_02Rule016TwoPowersOfLinearInTanTimesQuadraticInTanReduction,  rubi04_03_04_02Rule016TwoPowersOfLinearInTanTimesQuadraticInTanReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined,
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
  obtain ⟨⟨⟨H11, H12⟩, H13, H14⟩, H15, H16⟩ := hF
  have hp1 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + 1) (r := P.pow (c + d * I.tan
      (e + f * x)) n * (c + d * I.tan (e + f * x))) 1 1 H14 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := a + b * I.tan (e + f * x)) (e := m + -1) (r := P.pow (a + b * I.tan
      (e + f * x)) m * (a + b * I.tan (e + f * x))⁻¹) 1 (-1) H12 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + 1 + -1) (r := P.pow (c + d * I.tan
      (e + f * x)) n) 1 0 H14 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := a + b * I.tan (e + f * x)) (e := m + -1 * 1) (r := P.pow (a + b * I.tan
      (e + f * x)) m * (a + b * I.tan (e + f * x))⁻¹) 1 (-1) H12 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  refine ⟨⟨⟨⟨H16, hp4.1⟩, H16, H14⟩, H16, H16⟩, ⟨⟨⟨⟨⟨H16, H12⟩, H16, hp1.1⟩, mul_ne_zero
      (mul_ne_zero (H6) (H5)) (H10)⟩, mul_ne_zero (H6) (H10)⟩, fun _ => FunctionHasDerivativeAt.tan L.fn H16 rfl,
      fun _ => FunctionHasDerivativeAt.tan L.fn H16 rfl⟩, ?_⟩
  have hx1 : a + b * I.tan (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H12)
  generalize I.tan (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize P.pow (c + d * X1) n = X3 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : m + n + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi04_03_04_02Rule016TwoPowersOfLinearInTanTimesQuadraticInTanReductionWithWrittenDivisors_holds_real : rubi04_03_04_02Rule016TwoPowersOfLinearInTanTimesQuadraticInTanReductionWithWrittenDivisors.HoldsForAllExponents .real :=
    rubi04_03_04_02Rule016TwoPowersOfLinearInTanTimesQuadraticInTanReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.real

theorem rubi04_03_04_02Rule016TwoPowersOfLinearInTanTimesQuadraticInTanReductionWithWrittenDivisors_holds_complex : rubi04_03_04_02Rule016TwoPowersOfLinearInTanTimesQuadraticInTanReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi04_03_04_02Rule016TwoPowersOfLinearInTanTimesQuadraticInTanReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex

theorem rubi04_03_04_02Rule016TwoPowersOfLinearInTanTimesQuadraticInTanReductionWithWrittenDivisors_instance_real :
    let r := rubi04_03_04_02Rule016TwoPowersOfLinearInTanTimesQuadraticInTanReductionWithWrittenDivisors
    let I := FieldInterpretation.real
    let P := PowerExtension.real
    let env : String → ℝ := fun s => if s ∈ (["a", "b", "d", "f", "m"] : List String) then 1 else if s = "c" then 2 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 0) r.body := by
  have K := PowerDerivativeLaws.real
  norm_num [rubi04_03_04_02Rule016TwoPowersOfLinearInTanTimesQuadraticInTanReductionWithWrittenDivisors, rubi04_03_04_02Rule016TwoPowersOfLinearInTanTimesQuadraticInTanReductionNondegenerate, rubi04_03_04_02Rule016TwoPowersOfLinearInTanTimesQuadraticInTanReduction, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.real, PowerExtension.real, K.pow_two]

theorem rubi04_03_04_02Rule016TwoPowersOfLinearInTanTimesQuadraticInTanReductionWithWrittenDivisors_instance_complex :
    let r := rubi04_03_04_02Rule016TwoPowersOfLinearInTanTimesQuadraticInTanReductionWithWrittenDivisors
    let I := FieldInterpretation.complex
    let P := PowerExtension.complex
    let env : String → ℂ := fun s => if s ∈ (["a", "b", "d", "f", "m"] : List String) then 1 else if s = "c" then 2 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 0) r.body := by
  have K := PowerDerivativeLaws.complex
  norm_num [rubi04_03_04_02Rule016TwoPowersOfLinearInTanTimesQuadraticInTanReductionWithWrittenDivisors, rubi04_03_04_02Rule016TwoPowersOfLinearInTanTimesQuadraticInTanReductionNondegenerate, rubi04_03_04_02Rule016TwoPowersOfLinearInTanTimesQuadraticInTanReduction, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.complex, PowerExtension.complex, K.pow_two, Complex.one_mem_slitPlane, Complex.I_sq, Complex.ofReal_mem_slitPlane]

/-- The recurrence on the domain of its written divisors. -/
def rubi04_03_04_02Rule017TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReductionWithWrittenDivisors : CalculusRule := { rubi04_03_04_02Rule017TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReductionNondegenerate with
  id := "integration.rubi04_03_04_02Rule017TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReductionWithWrittenDivisors"
  legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.4.2 (a+b tan)^m (c+d tan)^n (A+B tan+C tan^2):17"
  conditions := [.ne (.var "f") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1)) (.int 0)] }

theorem rubi04_03_04_02Rule017TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_04_02Rule017TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReductionWithWrittenDivisors.conditions rubi04_03_04_02Rule017TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReductionWithWrittenDivisors.body
        rubi04_03_04_02Rule017TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReductionWithWrittenDivisors.result rubi04_03_04_02Rule017TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi04_03_04_02Rule017TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReductionWithWrittenDivisors) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_03_04_02Rule017TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReductionWithWrittenDivisors, rubi04_03_04_02Rule017TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReductionNondegenerate, rubi04_03_04_02Rule017TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReduction,  rubi04_03_04_02Rule017TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined,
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
  obtain ⟨⟨⟨H10, H11⟩, H12, H13⟩, H14⟩ := hF
  have hp1 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + 1) (r := P.pow (c + d * I.tan
      (e + f * x)) n * (c + d * I.tan (e + f * x))) 1 1 H13 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := a + b * I.tan (e + f * x)) (e := m + -1) (r := P.pow (a + b * I.tan
      (e + f * x)) m * (a + b * I.tan (e + f * x))⁻¹) 1 (-1) H11 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + 1 + -1) (r := P.pow (c + d * I.tan
      (e + f * x)) n) 1 0 H13 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := a + b * I.tan (e + f * x)) (e := m + -1 * 1) (r := P.pow (a + b * I.tan
      (e + f * x)) m * (a + b * I.tan (e + f * x))⁻¹) 1 (-1) H11 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  refine ⟨⟨⟨⟨H14, hp4.1⟩, H14, H13⟩, H14, H14⟩, ⟨⟨⟨⟨⟨H14, H11⟩, H14, hp1.1⟩, mul_ne_zero
      (mul_ne_zero (H6) (H5)) (H9)⟩, mul_ne_zero (H6) (H9)⟩, fun _ => FunctionHasDerivativeAt.tan L.fn H14 rfl,
      fun _ => FunctionHasDerivativeAt.tan L.fn H14 rfl⟩, ?_⟩
  have hx1 : a + b * I.tan (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H11)
  generalize I.tan (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize P.pow (c + d * X1) n = X3 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : m + n + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi04_03_04_02Rule017TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReductionWithWrittenDivisors_holds_real : rubi04_03_04_02Rule017TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReductionWithWrittenDivisors.HoldsForAllExponents .real :=
    rubi04_03_04_02Rule017TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.real

theorem rubi04_03_04_02Rule017TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReductionWithWrittenDivisors_holds_complex : rubi04_03_04_02Rule017TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi04_03_04_02Rule017TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex

theorem rubi04_03_04_02Rule017TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReductionWithWrittenDivisors_instance_real :
    let r := rubi04_03_04_02Rule017TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReductionWithWrittenDivisors
    let I := FieldInterpretation.real
    let P := PowerExtension.real
    let env : String → ℝ := fun s => if s ∈ (["a", "b", "d", "f", "m"] : List String) then 1 else if s = "c" then 2 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 0) r.body := by
  have K := PowerDerivativeLaws.real
  norm_num [rubi04_03_04_02Rule017TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReductionWithWrittenDivisors, rubi04_03_04_02Rule017TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReductionNondegenerate, rubi04_03_04_02Rule017TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReduction, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.real, PowerExtension.real, K.pow_two]

theorem rubi04_03_04_02Rule017TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReductionWithWrittenDivisors_instance_complex :
    let r := rubi04_03_04_02Rule017TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReductionWithWrittenDivisors
    let I := FieldInterpretation.complex
    let P := PowerExtension.complex
    let env : String → ℂ := fun s => if s ∈ (["a", "b", "d", "f", "m"] : List String) then 1 else if s = "c" then 2 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 0) r.body := by
  have K := PowerDerivativeLaws.complex
  norm_num [rubi04_03_04_02Rule017TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReductionWithWrittenDivisors, rubi04_03_04_02Rule017TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReductionNondegenerate, rubi04_03_04_02Rule017TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReduction, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.complex, PowerExtension.complex, K.pow_two, Complex.one_mem_slitPlane, Complex.I_sq, Complex.ofReal_mem_slitPlane]

/-- The recurrence on the domain of its written divisors. -/
def rubi04_03_04_02Rule018TwoPowersOfLinearInTanTimesQuadraticInTanReductionWithWrittenDivisors : CalculusRule := { rubi04_03_04_02Rule018TwoPowersOfLinearInTanTimesQuadraticInTanReduction with
  id := "integration.rubi04_03_04_02Rule018TwoPowersOfLinearInTanTimesQuadraticInTanReductionWithWrittenDivisors"
  legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.4.2 (a+b tan)^m (c+d tan)^n (A+B tan+C tan^2):18"
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0),
    .ne (.app2 .add (.var "m") (.int 1)) (.int 0),
    .ne (.var "f") (.int 0)] }

theorem rubi04_03_04_02Rule018TwoPowersOfLinearInTanTimesQuadraticInTanReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_04_02Rule018TwoPowersOfLinearInTanTimesQuadraticInTanReductionWithWrittenDivisors.conditions rubi04_03_04_02Rule018TwoPowersOfLinearInTanTimesQuadraticInTanReductionWithWrittenDivisors.body rubi04_03_04_02Rule018TwoPowersOfLinearInTanTimesQuadraticInTanReductionWithWrittenDivisors.result rubi04_03_04_02Rule018TwoPowersOfLinearInTanTimesQuadraticInTanReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi04_03_04_02Rule018TwoPowersOfLinearInTanTimesQuadraticInTanReductionWithWrittenDivisors) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_03_04_02Rule018TwoPowersOfLinearInTanTimesQuadraticInTanReductionWithWrittenDivisors, rubi04_03_04_02Rule018TwoPowersOfLinearInTanTimesQuadraticInTanReduction,  AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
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
  obtain ⟨H1, H2, hn1, H5⟩ := hc
  obtain ⟨⟨⟨H10, H11⟩, H12, H13⟩, H14, H15⟩ := hF
  have hp1 := L.shift (v := a + b * I.tan (e + f * x)) (e := m + 1) (r := P.pow (a + b * I.tan
      (e + f * x)) m * (a + b * I.tan (e + f * x))) 1 1 H11 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + 1) (r := P.pow (c + d * I.tan
      (e + f * x)) n * (c + d * I.tan (e + f * x))) 1 1 H13 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := a + b * I.tan (e + f * x)) (e := m + 1 + -1) (r := P.pow (a + b * I.tan
      (e + f * x)) m) 1 0 H11 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + 1 + -1) (r := P.pow (c + d * I.tan
      (e + f * x)) n) 1 0 H13 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  have hn2 : a * d - b * c ≠ 0 := fun h => H1 (by linear_combination -1 * h)
  have hn3 : f * (m + 1) * (b * c + -1 * a * d) * (a ^ 2 + b ^ 2) ≠ 0 := by
    rw [show f * (m + 1) * (b * c + -1 * a * d) * (a ^ 2 + b ^ 2) = (-1) * (m + 1) * f *
        (a * d - b * c) * (a ^ 2 + b ^ 2) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (H5)) (hn2)) (H2)
  have hn4 : (m + 1) * (b * c + -1 * a * d) * (a ^ 2 + b ^ 2) ≠ 0 := by
    rw [show (m + 1) * (b * c + -1 * a * d) * (a ^ 2 + b ^ 2) = (-1) * (m + 1) * (a * d - b * c) *
        (a ^ 2 + b ^ 2) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (hn2)) (H2)
  refine ⟨⟨⟨⟨H15, hp1.1⟩, H15, H13⟩, H15, H15⟩, ⟨⟨⟨⟨⟨H15, hp1.1⟩, H15, hp2.1⟩, hn3⟩, hn4⟩,
      fun _ => FunctionHasDerivativeAt.tan L.fn H15 rfl, fun _ => FunctionHasDerivativeAt.tan L.fn H15 rfl⟩, ?_⟩
  have hn5 : m + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize I.tan (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize P.pow (c + d * X1) n = X3 at *
  generalize eD1 : m + 1 = D1 at *
  generalize eD2 : b * c + -1 * a * d = D2 at *
  generalize eD3 : a ^ 2 + b ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi04_03_04_02Rule018TwoPowersOfLinearInTanTimesQuadraticInTanReductionWithWrittenDivisors_holds_real : rubi04_03_04_02Rule018TwoPowersOfLinearInTanTimesQuadraticInTanReductionWithWrittenDivisors.HoldsForAllExponents .real := rubi04_03_04_02Rule018TwoPowersOfLinearInTanTimesQuadraticInTanReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.real

theorem rubi04_03_04_02Rule018TwoPowersOfLinearInTanTimesQuadraticInTanReductionWithWrittenDivisors_holds_complex : rubi04_03_04_02Rule018TwoPowersOfLinearInTanTimesQuadraticInTanReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_03_04_02Rule018TwoPowersOfLinearInTanTimesQuadraticInTanReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex

theorem rubi04_03_04_02Rule018TwoPowersOfLinearInTanTimesQuadraticInTanReductionWithWrittenDivisors_instance_real :
    let r := rubi04_03_04_02Rule018TwoPowersOfLinearInTanTimesQuadraticInTanReductionWithWrittenDivisors
    let I := FieldInterpretation.real
    let P := PowerExtension.real
    let env : String → ℝ := fun s => if s ∈ (["a", "b", "d", "f", "m"] : List String) then 1 else if s = "c" then 2 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 0) r.body := by
  have K := PowerDerivativeLaws.real
  norm_num [rubi04_03_04_02Rule018TwoPowersOfLinearInTanTimesQuadraticInTanReductionWithWrittenDivisors, rubi04_03_04_02Rule018TwoPowersOfLinearInTanTimesQuadraticInTanReduction, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.real, PowerExtension.real, K.pow_two]

theorem rubi04_03_04_02Rule018TwoPowersOfLinearInTanTimesQuadraticInTanReductionWithWrittenDivisors_instance_complex :
    let r := rubi04_03_04_02Rule018TwoPowersOfLinearInTanTimesQuadraticInTanReductionWithWrittenDivisors
    let I := FieldInterpretation.complex
    let P := PowerExtension.complex
    let env : String → ℂ := fun s => if s ∈ (["a", "b", "d", "f", "m"] : List String) then 1 else if s = "c" then 2 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 0) r.body := by
  have K := PowerDerivativeLaws.complex
  norm_num [rubi04_03_04_02Rule018TwoPowersOfLinearInTanTimesQuadraticInTanReductionWithWrittenDivisors, rubi04_03_04_02Rule018TwoPowersOfLinearInTanTimesQuadraticInTanReduction, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.complex, PowerExtension.complex, K.pow_two, Complex.one_mem_slitPlane, Complex.I_sq, Complex.ofReal_mem_slitPlane]

/-- The recurrence on the domain of its written divisors. -/
def rubi04_03_04_02Rule019TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReductionWithWrittenDivisors : CalculusRule := { rubi04_03_04_02Rule019TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReduction with
  id := "integration.rubi04_03_04_02Rule019TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReductionWithWrittenDivisors"
  legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.4.2 (a+b tan)^m (c+d tan)^n (A+B tan+C tan^2):19"
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0),
    .ne (.app2 .add (.var "m") (.int 1)) (.int 0),
    .ne (.var "f") (.int 0)] }

theorem rubi04_03_04_02Rule019TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_04_02Rule019TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReductionWithWrittenDivisors.conditions rubi04_03_04_02Rule019TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReductionWithWrittenDivisors.body rubi04_03_04_02Rule019TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReductionWithWrittenDivisors.result rubi04_03_04_02Rule019TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi04_03_04_02Rule019TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReductionWithWrittenDivisors) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_03_04_02Rule019TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReductionWithWrittenDivisors, rubi04_03_04_02Rule019TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReduction,  AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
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
  obtain ⟨H1, H2, hn1, H5⟩ := hc
  obtain ⟨⟨⟨H9, H10⟩, H11, H12⟩, H13⟩ := hF
  have hp1 := L.shift (v := a + b * I.tan (e + f * x)) (e := m + 1) (r := P.pow (a + b * I.tan
      (e + f * x)) m * (a + b * I.tan (e + f * x))) 1 1 H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + 1) (r := P.pow (c + d * I.tan
      (e + f * x)) n * (c + d * I.tan (e + f * x))) 1 1 H12 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := a + b * I.tan (e + f * x)) (e := m + 1 + -1) (r := P.pow (a + b * I.tan
      (e + f * x)) m) 1 0 H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + 1 + -1) (r := P.pow (c + d * I.tan
      (e + f * x)) n) 1 0 H12 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  have hn2 : a * d - b * c ≠ 0 := fun h => H1 (by linear_combination -1 * h)
  have hn3 : f * (m + 1) * (b * c + -1 * a * d) * (a ^ 2 + b ^ 2) ≠ 0 := by
    rw [show f * (m + 1) * (b * c + -1 * a * d) * (a ^ 2 + b ^ 2) = (-1) * (m + 1) * f *
        (a * d - b * c) * (a ^ 2 + b ^ 2) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (H5)) (hn2)) (H2)
  have hn4 : (m + 1) * (b * c + -1 * a * d) * (a ^ 2 + b ^ 2) ≠ 0 := by
    rw [show (m + 1) * (b * c + -1 * a * d) * (a ^ 2 + b ^ 2) = (-1) * (m + 1) * (a * d - b * c) *
        (a ^ 2 + b ^ 2) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (hn2)) (H2)
  refine ⟨⟨⟨⟨H13, hp1.1⟩, H13, H12⟩, H13, H13⟩, ⟨⟨⟨⟨⟨H13, hp1.1⟩, H13, hp2.1⟩, hn3⟩, hn4⟩,
      fun _ => FunctionHasDerivativeAt.tan L.fn H13 rfl, fun _ => FunctionHasDerivativeAt.tan L.fn H13 rfl⟩, ?_⟩
  have hn5 : m + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize I.tan (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize P.pow (c + d * X1) n = X3 at *
  generalize eD1 : m + 1 = D1 at *
  generalize eD2 : b * c + -1 * a * d = D2 at *
  generalize eD3 : a ^ 2 + b ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi04_03_04_02Rule019TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReductionWithWrittenDivisors_holds_real : rubi04_03_04_02Rule019TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReductionWithWrittenDivisors.HoldsForAllExponents .real := rubi04_03_04_02Rule019TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.real

theorem rubi04_03_04_02Rule019TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReductionWithWrittenDivisors_holds_complex : rubi04_03_04_02Rule019TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_03_04_02Rule019TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex

theorem rubi04_03_04_02Rule019TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReductionWithWrittenDivisors_instance_real :
    let r := rubi04_03_04_02Rule019TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReductionWithWrittenDivisors
    let I := FieldInterpretation.real
    let P := PowerExtension.real
    let env : String → ℝ := fun s => if s ∈ (["a", "b", "d", "f", "m"] : List String) then 1 else if s = "c" then 2 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 0) r.body := by
  have K := PowerDerivativeLaws.real
  norm_num [rubi04_03_04_02Rule019TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReductionWithWrittenDivisors, rubi04_03_04_02Rule019TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReduction, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.real, PowerExtension.real, K.pow_two]

theorem rubi04_03_04_02Rule019TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReductionWithWrittenDivisors_instance_complex :
    let r := rubi04_03_04_02Rule019TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReductionWithWrittenDivisors
    let I := FieldInterpretation.complex
    let P := PowerExtension.complex
    let env : String → ℂ := fun s => if s ∈ (["a", "b", "d", "f", "m"] : List String) then 1 else if s = "c" then 2 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 0) r.body := by
  have K := PowerDerivativeLaws.complex
  norm_num [rubi04_03_04_02Rule019TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReductionWithWrittenDivisors, rubi04_03_04_02Rule019TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReduction, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.complex, PowerExtension.complex, K.pow_two, Complex.one_mem_slitPlane, Complex.I_sq, Complex.ofReal_mem_slitPlane]

end OSR.Rubi
