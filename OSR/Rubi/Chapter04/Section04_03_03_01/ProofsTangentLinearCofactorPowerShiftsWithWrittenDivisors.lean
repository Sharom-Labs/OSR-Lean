module

public import OSR.Rubi.Chapter04.Section04_03_03_01.ProofsRules020To022OfLinearInTanByReduction
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section
namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The recurrence on the domain of its written divisors. -/
def rubi04_03_03_01Rule021TwoPowersOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors : CalculusRule := { rubi04_03_03_01Rule021TwoPowersOfLinearInTanTimesLinearInTanReductionNondegenerate with
  id := "integration.rubi04_03_03_01Rule021TwoPowersOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors"
  legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.3.1 (a+b tan)^m (c+d tan)^n (A+B tan):20"
  conditions := [.ne (.var "f") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.app2 .add (.var "m") (.var "n")) (.int 0)] }

theorem rubi04_03_03_01Rule021TwoPowersOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_03_01Rule021TwoPowersOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors.conditions rubi04_03_03_01Rule021TwoPowersOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors.body
        rubi04_03_03_01Rule021TwoPowersOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors.result rubi04_03_03_01Rule021TwoPowersOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi04_03_03_01Rule021TwoPowersOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_03_03_01Rule021TwoPowersOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors, rubi04_03_03_01Rule021TwoPowersOfLinearInTanTimesLinearInTanReductionNondegenerate, rubi04_03_03_01Rule021TwoPowersOfLinearInTanTimesLinearInTanReduction,  rubi04_03_03_01Rule021TwoPowersOfLinearInTanTimesLinearInTanReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined,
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
      env "d" = d, env "n" = n, env "A" = A, env "B" = B at *
  obtain ⟨H5, H6, H9⟩ := hc
  obtain ⟨⟨⟨H10, H11⟩, H12, H13⟩, H14⟩ := hF
  have hp1 := L.shift (v := a + b * I.tan (e + f * x)) (e := m + -1 * 1) (r := P.pow (a + b * I.tan
      (e + f * x)) m * (a + b * I.tan (e + f * x))⁻¹) 1 (-1) H11 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + 1) (r := P.pow (c + d * I.tan
      (e + f * x)) n * (c + d * I.tan (e + f * x))) 1 1 H13 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := a + b * I.tan (e + f * x)) (e := m + -1 * 1 + -1) (r := P.pow
      (a + b * I.tan (e + f * x)) m * ((a + b * I.tan (e + f * x)) ^ 2)⁻¹) 1 (-2) H11 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + 1 + -1) (r := P.pow (c + d * I.tan
      (e + f * x)) n) 1 0 H13 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp5 := L.shift (v := a + b * I.tan (e + f * x)) (e := m + -1 * 2) (r := P.pow (a + b * I.tan
      (e + f * x)) m * ((a + b * I.tan (e + f * x)) ^ 2)⁻¹) 1 (-2) H11 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, and_true]
  refine ⟨⟨⟨⟨H14, hp5.1⟩, H14, H13⟩, H14, H14⟩, ⟨⟨⟨⟨⟨H14, hp1.1⟩, H14, hp2.1⟩, mul_ne_zero
      (mul_ne_zero (H6) (H5)) (H9)⟩, mul_ne_zero (H6) (H9)⟩, fun _ => FunctionHasDerivativeAt.tan L.fn H14 rfl,
      fun _ => FunctionHasDerivativeAt.tan L.fn H14 rfl⟩, ?_⟩
  have hx1 : a + b * I.tan (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H11)
  generalize I.tan (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize P.pow (c + d * X1) n = X3 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : m + n = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi04_03_03_01Rule021TwoPowersOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors_holds_real : rubi04_03_03_01Rule021TwoPowersOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors.HoldsForAllExponents .real :=
    rubi04_03_03_01Rule021TwoPowersOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.real

theorem rubi04_03_03_01Rule021TwoPowersOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors_instance_real :
    let r := rubi04_03_03_01Rule021TwoPowersOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors
    let I := FieldInterpretation.real
    let P := PowerExtension.real
    let env : String → ℝ := fun s => if s ∈ (["a", "b", "d", "f", "m"] : List String) then 1 else if s = "c" then 2 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 0) r.body := by
  have K := PowerDerivativeLaws.real
  norm_num [rubi04_03_03_01Rule021TwoPowersOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors, rubi04_03_03_01Rule021TwoPowersOfLinearInTanTimesLinearInTanReductionNondegenerate, rubi04_03_03_01Rule021TwoPowersOfLinearInTanTimesLinearInTanReduction, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.real, PowerExtension.real, K.pow_two]

theorem rubi04_03_03_01Rule021TwoPowersOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors_holds_complex : rubi04_03_03_01Rule021TwoPowersOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors.HoldsForAllExponents .complex :=
    .of_off_all_cuts (by decide) <| rubi04_03_03_01Rule021TwoPowersOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex

theorem rubi04_03_03_01Rule021TwoPowersOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors_instance_complex :
    let r := rubi04_03_03_01Rule021TwoPowersOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors
    let I := FieldInterpretation.complex
    let P := PowerExtension.complex
    let env : String → ℂ := fun s => if s ∈ (["a", "b", "d", "f", "m"] : List String) then 1 else if s = "c" then 2 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 0) r.body := by
  have K := PowerDerivativeLaws.complex
  norm_num [rubi04_03_03_01Rule021TwoPowersOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors, rubi04_03_03_01Rule021TwoPowersOfLinearInTanTimesLinearInTanReductionNondegenerate, rubi04_03_03_01Rule021TwoPowersOfLinearInTanTimesLinearInTanReduction, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.complex, PowerExtension.complex, K.pow_two, Complex.one_mem_slitPlane, Complex.I_sq, Complex.ofReal_mem_slitPlane]

/-- The recurrence on the domain of its written divisors. -/
def rubi04_03_03_01Rule022TwoPowersOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors : CalculusRule := { rubi04_03_03_01Rule022TwoPowersOfLinearInTanTimesLinearInTanReduction with
  id := "integration.rubi04_03_03_01Rule022TwoPowersOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors"
  legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.3.1 (a+b tan)^m (c+d tan)^n (A+B tan):21"
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.app2 .add (.var "m") (.int 1)) (.int 0)] }

theorem rubi04_03_03_01Rule022TwoPowersOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_03_01Rule022TwoPowersOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors.conditions rubi04_03_03_01Rule022TwoPowersOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors.body rubi04_03_03_01Rule022TwoPowersOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors.result rubi04_03_03_01Rule022TwoPowersOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi04_03_03_01Rule022TwoPowersOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_03_03_01Rule022TwoPowersOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors, rubi04_03_03_01Rule022TwoPowersOfLinearInTanTimesLinearInTanReduction,  AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "c" = c,
      env "d" = d, env "n" = n, env "A" = A, env "B" = B at *
  obtain ⟨H2, H4, H5, hn1⟩ := hc
  obtain ⟨⟨⟨H9, H10⟩, H11, H12⟩, H13⟩ := hF
  have hp1 := L.shift (v := a + b * I.tan (e + f * x)) (e := m + 1) (r := P.pow (a + b * I.tan
      (e + f * x)) m * (a + b * I.tan (e + f * x))) 1 1 H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := a + b * I.tan (e + f * x)) (e := m + 1 + -1) (r := P.pow (a + b * I.tan
      (e + f * x)) m) 1 0 H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + -1) (r := P.pow (c + d * I.tan
      (e + f * x)) n * (c + d * I.tan (e + f * x))⁻¹) 1 (-1) H12 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + -1 * 1) (r := P.pow (c + d * I.tan
      (e + f * x)) n * (c + d * I.tan (e + f * x))⁻¹) 1 (-1) H12 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  have hn2 : f * (m + 1) * (a ^ 2 + b ^ 2) ≠ 0 := by
    rw [show f * (m + 1) * (a ^ 2 + b ^ 2) = (m + 1) * f * (a ^ 2 + b ^ 2) by ring]
    exact mul_ne_zero (mul_ne_zero (hn1) (H5)) (H2)
  have hn3 : b * (m + 1) * (a ^ 2 + b ^ 2) ≠ 0 := by
    rw [show b * (m + 1) * (a ^ 2 + b ^ 2) = (m + 1) * b * (a ^ 2 + b ^ 2) by ring]
    exact mul_ne_zero (mul_ne_zero (hn1) (H4)) (H2)
  refine ⟨⟨⟨⟨H13, hp1.1⟩, H13, hp4.1⟩, H13, H13⟩, ⟨⟨⟨⟨⟨H13, hp1.1⟩, H13, H12⟩, hn2⟩, hn3⟩,
      fun _ => FunctionHasDerivativeAt.tan L.fn H13 rfl, fun _ => FunctionHasDerivativeAt.tan L.fn H13 rfl⟩, ?_⟩
  have hx1 : c + d * I.tan (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H12)
  have hn4 : m + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize I.tan (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize P.pow (c + d * X1) n = X3 at *
  generalize eD1 : c + d * X1 = D1 at *
  generalize eD2 : m + 1 = D2 at *
  generalize eD3 : a ^ 2 + b ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi04_03_03_01Rule022TwoPowersOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors_holds_real : rubi04_03_03_01Rule022TwoPowersOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors.HoldsForAllExponents .real :=
    rubi04_03_03_01Rule022TwoPowersOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.real

theorem rubi04_03_03_01Rule022TwoPowersOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors_instance_real :
    let r := rubi04_03_03_01Rule022TwoPowersOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors
    let I := FieldInterpretation.real
    let P := PowerExtension.real
    let env : String → ℝ := fun s => if s ∈ (["a", "b", "d", "f", "m"] : List String) then 1 else if s = "c" then 2 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 0) r.body := by
  have K := PowerDerivativeLaws.real
  norm_num [rubi04_03_03_01Rule022TwoPowersOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors, rubi04_03_03_01Rule022TwoPowersOfLinearInTanTimesLinearInTanReduction,  ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.real, PowerExtension.real, K.pow_two]

theorem rubi04_03_03_01Rule022TwoPowersOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors_holds_complex : rubi04_03_03_01Rule022TwoPowersOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors.HoldsForAllExponents .complex :=
    .of_off_all_cuts (by decide) <| rubi04_03_03_01Rule022TwoPowersOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex

theorem rubi04_03_03_01Rule022TwoPowersOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors_instance_complex :
    let r := rubi04_03_03_01Rule022TwoPowersOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors
    let I := FieldInterpretation.complex
    let P := PowerExtension.complex
    let env : String → ℂ := fun s => if s ∈ (["a", "b", "d", "f", "m"] : List String) then 1 else if s = "c" then 2 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 0) r.body := by
  have K := PowerDerivativeLaws.complex
  norm_num [rubi04_03_03_01Rule022TwoPowersOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors, rubi04_03_03_01Rule022TwoPowersOfLinearInTanTimesLinearInTanReduction,  ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.complex, PowerExtension.complex, K.pow_two, Complex.one_mem_slitPlane, Complex.I_sq, Complex.ofReal_mem_slitPlane]

/-- The recurrence on the domain of its written divisors. -/
def rubi04_03_03_01Rule023TwoPowersOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors : CalculusRule := { rubi04_03_03_01Rule023TwoPowersOfLinearInTanTimesLinearInTanReduction with
  id := "integration.rubi04_03_03_01Rule023TwoPowersOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors"
  legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.3.1 (a+b tan)^m (c+d tan)^n (A+B tan):22"
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.app2 .add (.var "m") (.int 1)) (.int 0)] }

theorem rubi04_03_03_01Rule023TwoPowersOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_03_01Rule023TwoPowersOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors.conditions rubi04_03_03_01Rule023TwoPowersOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors.body rubi04_03_03_01Rule023TwoPowersOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors.result rubi04_03_03_01Rule023TwoPowersOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi04_03_03_01Rule023TwoPowersOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_03_03_01Rule023TwoPowersOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors, rubi04_03_03_01Rule023TwoPowersOfLinearInTanTimesLinearInTanReduction,  AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "c" = c,
      env "d" = d, env "n" = n, env "A" = A, env "B" = B at *
  obtain ⟨H1, H2, H5, hn1⟩ := hc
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

theorem rubi04_03_03_01Rule023TwoPowersOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors_holds_real : rubi04_03_03_01Rule023TwoPowersOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors.HoldsForAllExponents .real :=
    rubi04_03_03_01Rule023TwoPowersOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.real

theorem rubi04_03_03_01Rule023TwoPowersOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors_instance_real :
    let r := rubi04_03_03_01Rule023TwoPowersOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors
    let I := FieldInterpretation.real
    let P := PowerExtension.real
    let env : String → ℝ := fun s => if s ∈ (["a", "b", "d", "f", "m"] : List String) then 1 else if s = "c" then 2 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 0) r.body := by
  have K := PowerDerivativeLaws.real
  norm_num [rubi04_03_03_01Rule023TwoPowersOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors, rubi04_03_03_01Rule023TwoPowersOfLinearInTanTimesLinearInTanReduction,  ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.real, PowerExtension.real, K.pow_two]

theorem rubi04_03_03_01Rule023TwoPowersOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors_holds_complex : rubi04_03_03_01Rule023TwoPowersOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors.HoldsForAllExponents .complex :=
    .of_off_all_cuts (by decide) <| rubi04_03_03_01Rule023TwoPowersOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex

theorem rubi04_03_03_01Rule023TwoPowersOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors_instance_complex :
    let r := rubi04_03_03_01Rule023TwoPowersOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors
    let I := FieldInterpretation.complex
    let P := PowerExtension.complex
    let env : String → ℂ := fun s => if s ∈ (["a", "b", "d", "f", "m"] : List String) then 1 else if s = "c" then 2 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 0) r.body := by
  have K := PowerDerivativeLaws.complex
  norm_num [rubi04_03_03_01Rule023TwoPowersOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors, rubi04_03_03_01Rule023TwoPowersOfLinearInTanTimesLinearInTanReduction,  ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.complex, PowerExtension.complex, K.pow_two, Complex.one_mem_slitPlane, Complex.I_sq, Complex.ofReal_mem_slitPlane]

/-- The recurrence on the domain of its written divisors. -/
def rubi04_03_03_01Rule024TwoPowersOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors : CalculusRule := { rubi04_03_03_01Rule024TwoPowersOfLinearInTanTimesLinearInTanReduction with
  id := "integration.rubi04_03_03_01Rule024TwoPowersOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors"
  legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.3.1 (a+b tan)^m (c+d tan)^n (A+B tan):23"
  conditions := [.ne (.var "f") (.int 0),
    .ne (.app2 .add (.var "m") (.var "n")) (.int 0)] }

theorem rubi04_03_03_01Rule024TwoPowersOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_03_01Rule024TwoPowersOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors.conditions rubi04_03_03_01Rule024TwoPowersOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors.body rubi04_03_03_01Rule024TwoPowersOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors.result rubi04_03_03_01Rule024TwoPowersOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi04_03_03_01Rule024TwoPowersOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_03_03_01Rule024TwoPowersOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors, rubi04_03_03_01Rule024TwoPowersOfLinearInTanTimesLinearInTanReduction,  AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "c" = c,
      env "d" = d, env "n" = n, env "A" = A, env "B" = B at *
  obtain ⟨H5, hn1⟩ := hc
  obtain ⟨⟨⟨H10, H11⟩, H12, H13⟩, H14⟩ := hF
  have hp1 := L.shift (v := a + b * I.tan (e + f * x)) (e := m + -1) (r := P.pow (a + b * I.tan
      (e + f * x)) m * (a + b * I.tan (e + f * x))⁻¹) 1 (-1) H11 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + -1) (r := P.pow (c + d * I.tan
      (e + f * x)) n * (c + d * I.tan (e + f * x))⁻¹) 1 (-1) H13 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := a + b * I.tan (e + f * x)) (e := m + -1 * 1) (r := P.pow (a + b * I.tan
      (e + f * x)) m * (a + b * I.tan (e + f * x))⁻¹) 1 (-1) H11 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + -1 * 1) (r := P.pow (c + d * I.tan
      (e + f * x)) n * (c + d * I.tan (e + f * x))⁻¹) 1 (-1) H13 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  have hn2 : f * (m + n) ≠ 0 := by
    rw [show f * (m + n) = f * (m + n) by ring]
    exact mul_ne_zero (H5) (hn1)
  have hn3 : m + n ≠ 0 := fun h => hn1 (by linear_combination h)
  refine ⟨⟨⟨⟨H14, hp3.1⟩, H14, hp4.1⟩, H14, H14⟩, ⟨⟨⟨⟨⟨H14, H11⟩, H14, H13⟩, hn2⟩, hn3⟩,
      fun _ => FunctionHasDerivativeAt.tan L.fn H14 rfl, fun _ => FunctionHasDerivativeAt.tan L.fn H14 rfl⟩, ?_⟩
  have hx1 : a + b * I.tan (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H11)
  have hx2 : c + d * I.tan (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H13)
  generalize I.tan (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize P.pow (c + d * X1) n = X3 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : c + d * X1 = D2 at *
  generalize eD3 : m + n = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi04_03_03_01Rule024TwoPowersOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors_holds_real : rubi04_03_03_01Rule024TwoPowersOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors.HoldsForAllExponents .real :=
    rubi04_03_03_01Rule024TwoPowersOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.real

theorem rubi04_03_03_01Rule024TwoPowersOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors_instance_real :
    let r := rubi04_03_03_01Rule024TwoPowersOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors
    let I := FieldInterpretation.real
    let P := PowerExtension.real
    let env : String → ℝ := fun s => if s ∈ (["a", "b", "d", "f", "m"] : List String) then 1 else if s = "c" then 2 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 0) r.body := by
  have K := PowerDerivativeLaws.real
  norm_num [rubi04_03_03_01Rule024TwoPowersOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors, rubi04_03_03_01Rule024TwoPowersOfLinearInTanTimesLinearInTanReduction,  ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.real, PowerExtension.real, K.pow_two]

theorem rubi04_03_03_01Rule024TwoPowersOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors_holds_complex : rubi04_03_03_01Rule024TwoPowersOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors.HoldsForAllExponents .complex :=
    .of_off_all_cuts (by decide) <| rubi04_03_03_01Rule024TwoPowersOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex

theorem rubi04_03_03_01Rule024TwoPowersOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors_instance_complex :
    let r := rubi04_03_03_01Rule024TwoPowersOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors
    let I := FieldInterpretation.complex
    let P := PowerExtension.complex
    let env : String → ℂ := fun s => if s ∈ (["a", "b", "d", "f", "m"] : List String) then 1 else if s = "c" then 2 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 0) r.body := by
  have K := PowerDerivativeLaws.complex
  norm_num [rubi04_03_03_01Rule024TwoPowersOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors, rubi04_03_03_01Rule024TwoPowersOfLinearInTanTimesLinearInTanReduction,  ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.complex, PowerExtension.complex, K.pow_two, Complex.one_mem_slitPlane, Complex.I_sq, Complex.ofReal_mem_slitPlane]

end OSR.Rubi
