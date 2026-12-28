module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_03_04_02.StatedRules001To023
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section
namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The recurrence on the domain of its written divisors. -/
def rubi04_03_04_02Rule008TwoPowersOfLinearInTanTimesQuadraticInTanReductionWithWrittenDivisors : CalculusRule := { rubi04_03_04_02Rule008TwoPowersOfLinearInTanTimesQuadraticInTanReduction with
  id := "integration.rubi04_03_04_02Rule008TwoPowersOfLinearInTanTimesQuadraticInTanReductionWithWrittenDivisors"
  legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.4.2 (a+b tan)^m (c+d tan)^n (A+B tan+C tan^2):8"
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .eq (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0)] }

theorem rubi04_03_04_02Rule008TwoPowersOfLinearInTanTimesQuadraticInTanReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_04_02Rule008TwoPowersOfLinearInTanTimesQuadraticInTanReductionWithWrittenDivisors.conditions rubi04_03_04_02Rule008TwoPowersOfLinearInTanTimesQuadraticInTanReductionWithWrittenDivisors.body rubi04_03_04_02Rule008TwoPowersOfLinearInTanTimesQuadraticInTanReductionWithWrittenDivisors.result rubi04_03_04_02Rule008TwoPowersOfLinearInTanTimesQuadraticInTanReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi04_03_04_02Rule008TwoPowersOfLinearInTanTimesQuadraticInTanReductionWithWrittenDivisors) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_03_04_02Rule008TwoPowersOfLinearInTanTimesQuadraticInTanReductionWithWrittenDivisors, rubi04_03_04_02Rule008TwoPowersOfLinearInTanTimesQuadraticInTanReduction,  AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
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
  obtain ⟨H1, hq1, H4, H5⟩ := hc
  obtain ⟨⟨⟨H10, H11⟩, H12, H13⟩, H14, H15⟩ := hF
  have H2 : a ≠ 0 := by
    intro ha
    have hb : b = 0 := by simpa [ha, pow_eq_zero_iff (by decide : 2 ≠ 0)] using hq1
    exact (L.pow.ne_zero _ _ H11) (by simp [ha, hb])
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
  have hp4 := L.shift (v := a + b * I.tan (e + f * x)) (e := m + 1) (r := P.pow (a + b * I.tan
      (e + f * x)) m * (a + b * I.tan (e + f * x))) 1 1 H11 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  refine ⟨⟨⟨⟨H15, hp4.1⟩, H15, H13⟩, H15⟩, ⟨⟨⟨⟨⟨H15, H11⟩, H15, hp1.1⟩, mul_ne_zero (mul_ne_zero
      (mul_ne_zero (by norm_num) (H4)) (H5)) (H1)⟩, mul_ne_zero (mul_ne_zero (mul_ne_zero
      (by norm_num) (H2)) (H5)) (H1)⟩, fun _ => FunctionHasDerivativeAt.tan L.fn H15 rfl,
      fun _ => FunctionHasDerivativeAt.tan L.fn H15 rfl⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (a + b * I.tan (e + f * x)) m * P.pow (c + d * I.tan
      (e + f * x)) n * (A * a * d * n * I.tan (e + f * x) ^ 2 + A * a * d * I.tan
      (e + f * x) ^ 2 + A * b * c * m * I.tan (e + f * x) ^ 2 + A * b * d * m * I.tan
      (e + f * x) ^ 3 + A * b * d * n * I.tan (e + f * x) ^ 3 + A * b * d * I.tan
      (e + f * x) ^ 3 + B * a * c * m + B * a * d * m * I.tan (e + f * x) - B * a * d * n * I.tan
      (e + f * x) - B * a * d * I.tan (e + f * x) - B * b * d * n * I.tan
      (e + f * x) ^ 2 - B * b * d * I.tan (e + f * x) ^ 2 + 2 * C * a * c * m * I.tan
      (e + f * x) + 2 * C * a * d * m * I.tan (e + f * x) ^ 2 - C * a * d * n * I.tan
      (e + f * x) ^ 2 - C * a * d * I.tan (e + f * x) ^ 2 + C * b * c * m * I.tan
      (e + f * x) ^ 2 + C * b * d * m * I.tan (e + f * x) ^ 3 - C * b * d * n * I.tan
      (e + f * x) ^ 3 - C * b * d * I.tan (e + f * x) ^ 3))) / (2 * a * m * (a + b * I.tan
      (e + f * x)) * (a * d - b * c))) hq1 ?_
  have hx1 : a + b * I.tan (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H11)
  rw [show a * d - b * c = -1 * (b * c + -1 * a * d) by ring]
  generalize I.tan (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize P.pow (c + d * X1) n = X3 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : b * c + -1 * a * d = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi04_03_04_02Rule008TwoPowersOfLinearInTanTimesQuadraticInTanReductionWithWrittenDivisors_holds_complex : rubi04_03_04_02Rule008TwoPowersOfLinearInTanTimesQuadraticInTanReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_03_04_02Rule008TwoPowersOfLinearInTanTimesQuadraticInTanReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex

theorem rubi04_03_04_02Rule008TwoPowersOfLinearInTanTimesQuadraticInTanReductionWithWrittenDivisors_instance_complex :
    let r := rubi04_03_04_02Rule008TwoPowersOfLinearInTanTimesQuadraticInTanReductionWithWrittenDivisors
    let I := FieldInterpretation.complex
    let P := PowerExtension.complex
    let env : String → ℂ := fun s => if s = "b" then Complex.I else if s ∈ (["a", "c", "d", "f", "m"] : List String) then 1 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 0) r.body := by
  have K := PowerDerivativeLaws.complex
  norm_num [rubi04_03_04_02Rule008TwoPowersOfLinearInTanTimesQuadraticInTanReductionWithWrittenDivisors, rubi04_03_04_02Rule008TwoPowersOfLinearInTanTimesQuadraticInTanReduction, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.complex, PowerExtension.complex, K.pow_two, Complex.one_mem_slitPlane, Complex.I_sq, Complex.ofReal_mem_slitPlane]
  intro h
  have hi := congrArg Complex.im h
  norm_num at hi

/-- The recurrence on the domain of its written divisors. -/
def rubi04_03_04_02Rule009TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReductionWithWrittenDivisors : CalculusRule := { rubi04_03_04_02Rule009TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReduction with
  id := "integration.rubi04_03_04_02Rule009TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReductionWithWrittenDivisors"
  legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.4.2 (a+b tan)^m (c+d tan)^n (A+B tan+C tan^2):9"
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .eq (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0)] }

theorem rubi04_03_04_02Rule009TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_04_02Rule009TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReductionWithWrittenDivisors.conditions rubi04_03_04_02Rule009TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReductionWithWrittenDivisors.body rubi04_03_04_02Rule009TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReductionWithWrittenDivisors.result rubi04_03_04_02Rule009TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi04_03_04_02Rule009TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReductionWithWrittenDivisors) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_03_04_02Rule009TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReductionWithWrittenDivisors, rubi04_03_04_02Rule009TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReduction,  AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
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
  obtain ⟨H1, hq1, H4, H5⟩ := hc
  obtain ⟨⟨⟨H9, H10⟩, H11, H12⟩, H13⟩ := hF
  have H2 : a ≠ 0 := by
    intro ha
    have hb : b = 0 := by simpa [ha, pow_eq_zero_iff (by decide : 2 ≠ 0)] using hq1
    exact (L.pow.ne_zero _ _ H10) (by simp [ha, hb])
  have hp1 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + 1) (r := P.pow (c + d * I.tan
      (e + f * x)) n * (c + d * I.tan (e + f * x))) 1 1 H12 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := a + b * I.tan (e + f * x)) (e := m + -1) (r := P.pow (a + b * I.tan
      (e + f * x)) m * (a + b * I.tan (e + f * x))⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + 1 + -1) (r := P.pow (c + d * I.tan
      (e + f * x)) n) 1 0 H12 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := a + b * I.tan (e + f * x)) (e := m + 1) (r := P.pow (a + b * I.tan
      (e + f * x)) m * (a + b * I.tan (e + f * x))) 1 1 H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  refine ⟨⟨⟨⟨H13, hp4.1⟩, H13, H12⟩, H13⟩, ⟨⟨⟨⟨⟨H13, H10⟩, H13, hp1.1⟩, mul_ne_zero (mul_ne_zero
      (mul_ne_zero (by norm_num) (H4)) (H5)) (H1)⟩, mul_ne_zero (mul_ne_zero (mul_ne_zero
      (by norm_num) (H2)) (H5)) (H1)⟩, fun _ => FunctionHasDerivativeAt.tan L.fn H13 rfl,
      fun _ => FunctionHasDerivativeAt.tan L.fn H13 rfl⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (a + b * I.tan (e + f * x)) m * P.pow (c + d * I.tan
      (e + f * x)) n * I.tan (e + f * x) * (A * a * d * n * I.tan (e + f * x) + A * a * d * I.tan
      (e + f * x) + A * b * c * m * I.tan (e + f * x) + A * b * d * m * I.tan
      (e + f * x) ^ 2 + A * b * d * n * I.tan (e + f * x) ^ 2 + A * b * d * I.tan
      (e + f * x) ^ 2 + 2 * C * a * c * m + 2 * C * a * d * m * I.tan
      (e + f * x) - C * a * d * n * I.tan (e + f * x) - C * a * d * I.tan
      (e + f * x) + C * b * c * m * I.tan (e + f * x) + C * b * d * m * I.tan
      (e + f * x) ^ 2 - C * b * d * n * I.tan (e + f * x) ^ 2 - C * b * d * I.tan
      (e + f * x) ^ 2))) / (2 * a * m * (a + b * I.tan (e + f * x)) * (a * d - b * c))) hq1 ?_
  have hx1 : a + b * I.tan (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H10)
  rw [show a * d - b * c = -1 * (b * c + -1 * a * d) by ring]
  generalize I.tan (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize P.pow (c + d * X1) n = X3 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : b * c + -1 * a * d = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi04_03_04_02Rule009TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReductionWithWrittenDivisors_holds_complex : rubi04_03_04_02Rule009TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_03_04_02Rule009TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex

theorem rubi04_03_04_02Rule009TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReductionWithWrittenDivisors_instance_complex :
    let r := rubi04_03_04_02Rule009TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReductionWithWrittenDivisors
    let I := FieldInterpretation.complex
    let P := PowerExtension.complex
    let env : String → ℂ := fun s => if s = "b" then Complex.I else if s ∈ (["a", "c", "d", "f", "m"] : List String) then 1 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 0) r.body := by
  have K := PowerDerivativeLaws.complex
  norm_num [rubi04_03_04_02Rule009TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReductionWithWrittenDivisors, rubi04_03_04_02Rule009TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReduction, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.complex, PowerExtension.complex, K.pow_two, Complex.one_mem_slitPlane, Complex.I_sq, Complex.ofReal_mem_slitPlane]
  intro h
  have hi := congrArg Complex.im h
  norm_num at hi

/-- The recurrence on the domain of its written divisors. -/
def rubi04_03_04_02Rule012TwoPowersOfLinearInTanTimesQuadraticInTanReductionWithWrittenDivisors : CalculusRule := { rubi04_03_04_02Rule012TwoPowersOfLinearInTanTimesQuadraticInTanReduction with
  id := "integration.rubi04_03_04_02Rule012TwoPowersOfLinearInTanTimesQuadraticInTanReductionWithWrittenDivisors"
  legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.4.2 (a+b tan)^m (c+d tan)^n (A+B tan+C tan^2):12"
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1)) (.int 0)] }

theorem rubi04_03_04_02Rule012TwoPowersOfLinearInTanTimesQuadraticInTanReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_04_02Rule012TwoPowersOfLinearInTanTimesQuadraticInTanReductionWithWrittenDivisors.conditions rubi04_03_04_02Rule012TwoPowersOfLinearInTanTimesQuadraticInTanReductionWithWrittenDivisors.body rubi04_03_04_02Rule012TwoPowersOfLinearInTanTimesQuadraticInTanReductionWithWrittenDivisors.result rubi04_03_04_02Rule012TwoPowersOfLinearInTanTimesQuadraticInTanReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi04_03_04_02Rule012TwoPowersOfLinearInTanTimesQuadraticInTanReductionWithWrittenDivisors) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_03_04_02Rule012TwoPowersOfLinearInTanTimesQuadraticInTanReductionWithWrittenDivisors, rubi04_03_04_02Rule012TwoPowersOfLinearInTanTimesQuadraticInTanReduction,  AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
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
  obtain ⟨hq1, H5, H7, H2⟩ := hc
  obtain ⟨⟨⟨H11, H12⟩, H13, H14⟩, H15, H16⟩ := hF
  have H4 : b ≠ 0 := by
    intro hb
    have ha : a = 0 := by simpa [hb, pow_eq_zero_iff (by decide : 2 ≠ 0)] using hq1
    exact (L.pow.ne_zero _ _ H12) (by simp [ha, hb])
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
  simp only [hp1.2, hp2.2, hp3.2, and_true]
  refine ⟨⟨⟨⟨H16, H12⟩, H16, H14⟩, H16⟩, ⟨⟨⟨⟨⟨H16, H12⟩, H16, hp1.1⟩, mul_ne_zero (mul_ne_zero (H7)
      (H5)) (H2)⟩, mul_ne_zero (mul_ne_zero (H4) (H7)) (H2)⟩, fun _ => FunctionHasDerivativeAt.tan L.fn H16 rfl,
      fun _ => FunctionHasDerivativeAt.tan L.fn H16 rfl⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (a + b * I.tan (e + f * x)) m * P.pow (c + d * I.tan
      (e + f * x)) n * C * m * (c + d * I.tan (e + f * x))) / (b * d * (m + n + 1) * (a + b * I.tan
      (e + f * x)))) hq1 ?_
  have hx1 : a + b * I.tan (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H12)
  generalize I.tan (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize P.pow (c + d * X1) n = X3 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : m + n + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi04_03_04_02Rule012TwoPowersOfLinearInTanTimesQuadraticInTanReductionWithWrittenDivisors_holds_complex : rubi04_03_04_02Rule012TwoPowersOfLinearInTanTimesQuadraticInTanReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_03_04_02Rule012TwoPowersOfLinearInTanTimesQuadraticInTanReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex

theorem rubi04_03_04_02Rule012TwoPowersOfLinearInTanTimesQuadraticInTanReductionWithWrittenDivisors_instance_complex :
    let r := rubi04_03_04_02Rule012TwoPowersOfLinearInTanTimesQuadraticInTanReductionWithWrittenDivisors
    let I := FieldInterpretation.complex
    let P := PowerExtension.complex
    let env : String → ℂ := fun s => if s = "b" then Complex.I else if s ∈ (["a", "c", "d", "f", "m"] : List String) then 1 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 0) r.body := by
  have K := PowerDerivativeLaws.complex
  norm_num [rubi04_03_04_02Rule012TwoPowersOfLinearInTanTimesQuadraticInTanReductionWithWrittenDivisors, rubi04_03_04_02Rule012TwoPowersOfLinearInTanTimesQuadraticInTanReduction, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.complex, PowerExtension.complex, K.pow_two, Complex.one_mem_slitPlane, Complex.I_sq, Complex.ofReal_mem_slitPlane]

/-- The recurrence on the domain of its written divisors. -/
def rubi04_03_04_02Rule013TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReductionWithWrittenDivisors : CalculusRule := { rubi04_03_04_02Rule013TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReduction with
  id := "integration.rubi04_03_04_02Rule013TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReductionWithWrittenDivisors"
  legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.4.2 (a+b tan)^m (c+d tan)^n (A+B tan+C tan^2):13"
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1)) (.int 0)] }

theorem rubi04_03_04_02Rule013TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_04_02Rule013TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReductionWithWrittenDivisors.conditions rubi04_03_04_02Rule013TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReductionWithWrittenDivisors.body rubi04_03_04_02Rule013TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReductionWithWrittenDivisors.result rubi04_03_04_02Rule013TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi04_03_04_02Rule013TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReductionWithWrittenDivisors) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_03_04_02Rule013TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReductionWithWrittenDivisors, rubi04_03_04_02Rule013TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReduction,  AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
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
  obtain ⟨hq1, H5, H7, H2⟩ := hc
  obtain ⟨⟨⟨H10, H11⟩, H12, H13⟩, H14⟩ := hF
  have H4 : b ≠ 0 := by
    intro hb
    have ha : a = 0 := by simpa [hb, pow_eq_zero_iff (by decide : 2 ≠ 0)] using hq1
    exact (L.pow.ne_zero _ _ H11) (by simp [ha, hb])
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
  simp only [hp1.2, hp2.2, hp3.2, and_true]
  refine ⟨⟨⟨⟨H14, H11⟩, H14, H13⟩, H14⟩, ⟨⟨⟨⟨⟨H14, H11⟩, H14, hp1.1⟩, mul_ne_zero (mul_ne_zero (H7)
      (H5)) (H2)⟩, mul_ne_zero (mul_ne_zero (H4) (H7)) (H2)⟩, fun _ => FunctionHasDerivativeAt.tan L.fn H14 rfl,
      fun _ => FunctionHasDerivativeAt.tan L.fn H14 rfl⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (a + b * I.tan (e + f * x)) m * P.pow (c + d * I.tan
      (e + f * x)) n * C * m * (c + d * I.tan (e + f * x))) / (b * d * (m + n + 1) * (a + b * I.tan
      (e + f * x)))) hq1 ?_
  have hx1 : a + b * I.tan (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H11)
  generalize I.tan (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize P.pow (c + d * X1) n = X3 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : m + n + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi04_03_04_02Rule013TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReductionWithWrittenDivisors_holds_complex : rubi04_03_04_02Rule013TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_03_04_02Rule013TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex

theorem rubi04_03_04_02Rule013TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReductionWithWrittenDivisors_instance_complex :
    let r := rubi04_03_04_02Rule013TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReductionWithWrittenDivisors
    let I := FieldInterpretation.complex
    let P := PowerExtension.complex
    let env : String → ℂ := fun s => if s = "b" then Complex.I else if s ∈ (["a", "c", "d", "f", "m"] : List String) then 1 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 0) r.body := by
  have K := PowerDerivativeLaws.complex
  norm_num [rubi04_03_04_02Rule013TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReductionWithWrittenDivisors, rubi04_03_04_02Rule013TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReduction, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.complex, PowerExtension.complex, K.pow_two, Complex.one_mem_slitPlane, Complex.I_sq, Complex.ofReal_mem_slitPlane]

end OSR.Rubi
