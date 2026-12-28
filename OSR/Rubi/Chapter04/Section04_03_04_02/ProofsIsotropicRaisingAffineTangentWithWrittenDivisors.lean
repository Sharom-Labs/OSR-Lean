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
def rubi04_03_04_02Rule010TwoPowersOfLinearInTanTimesQuadraticInTanReductionWithWrittenDivisors : CalculusRule := { rubi04_03_04_02Rule010TwoPowersOfLinearInTanTimesQuadraticInTanReduction with
  id := "integration.rubi04_03_04_02Rule010TwoPowersOfLinearInTanTimesQuadraticInTanReductionWithWrittenDivisors"
  legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.4.2 (a+b tan)^m (c+d tan)^n (A+B tan+C tan^2):10"
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0),
    .ne (.app2 .add (.pow (.var "c") (.int 2)) (.pow (.var "d") (.int 2))) (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.app2 .add (.var "n") (.int 1)) (.int 0)] }

theorem rubi04_03_04_02Rule010TwoPowersOfLinearInTanTimesQuadraticInTanReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_04_02Rule010TwoPowersOfLinearInTanTimesQuadraticInTanReductionWithWrittenDivisors.conditions rubi04_03_04_02Rule010TwoPowersOfLinearInTanTimesQuadraticInTanReductionWithWrittenDivisors.body rubi04_03_04_02Rule010TwoPowersOfLinearInTanTimesQuadraticInTanReductionWithWrittenDivisors.result rubi04_03_04_02Rule010TwoPowersOfLinearInTanTimesQuadraticInTanReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi04_03_04_02Rule010TwoPowersOfLinearInTanTimesQuadraticInTanReductionWithWrittenDivisors) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_03_04_02Rule010TwoPowersOfLinearInTanTimesQuadraticInTanReductionWithWrittenDivisors, rubi04_03_04_02Rule010TwoPowersOfLinearInTanTimesQuadraticInTanReduction,  AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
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
  obtain ⟨hq1, H2, H5, H7, hn1⟩ := hc
  obtain ⟨⟨⟨H10, H11⟩, H12, H13⟩, H14, H15⟩ := hF
  have H3 : a ≠ 0 := by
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
  simp only [hp1.2, hp2.2, hp3.2, and_true]
  have hn2 : d * f * (n + 1) * (c ^ 2 + d ^ 2) ≠ 0 := by
    rw [show d * f * (n + 1) * (c ^ 2 + d ^ 2) = (n + 1) * d * f * (c ^ 2 + d ^ 2) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (hn1) (H7)) (H5)) (H2)
  have hn3 : a * d * (n + 1) * (c ^ 2 + d ^ 2) ≠ 0 := by
    rw [show a * d * (n + 1) * (c ^ 2 + d ^ 2) = (n + 1) * a * d * (c ^ 2 + d ^ 2) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (hn1) (H3)) (H7)) (H2)
  refine ⟨⟨⟨⟨H15, H11⟩, H15, hp1.1⟩, H15⟩, ⟨⟨⟨⟨⟨H15, H11⟩, H15, hp1.1⟩, hn2⟩, hn3⟩,
      fun _ => FunctionHasDerivativeAt.tan L.fn H15 rfl, fun _ => FunctionHasDerivativeAt.tan L.fn H15 rfl⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (a + b * I.tan (e + f * x)) m * P.pow (c + d * I.tan
      (e + f * x)) n * m * I.tan (e + f * x) * (c + d * I.tan (e + f * x)) *
      (A * d ^ 2 - B * c * d + C * c ^ 2))) / (a * d * (n + 1) * (a + b * I.tan (e + f * x)) *
      (c ^ 2 + d ^ 2))) hq1 ?_
  have hx1 : a + b * I.tan (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H11)
  have hn4 : n + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize I.tan (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize P.pow (c + d * X1) n = X3 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : n + 1 = D2 at *
  generalize eD3 : c ^ 2 + d ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi04_03_04_02Rule010TwoPowersOfLinearInTanTimesQuadraticInTanReductionWithWrittenDivisors_holds_complex : rubi04_03_04_02Rule010TwoPowersOfLinearInTanTimesQuadraticInTanReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_03_04_02Rule010TwoPowersOfLinearInTanTimesQuadraticInTanReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex

theorem rubi04_03_04_02Rule010TwoPowersOfLinearInTanTimesQuadraticInTanReductionWithWrittenDivisors_instance_complex :
    let r := rubi04_03_04_02Rule010TwoPowersOfLinearInTanTimesQuadraticInTanReductionWithWrittenDivisors
    let I := FieldInterpretation.complex
    let P := PowerExtension.complex
    let env : String → ℂ := fun s => if s = "b" then Complex.I else if s ∈ (["a", "c", "d", "f", "m"] : List String) then 1 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 0) r.body := by
  have K := PowerDerivativeLaws.complex
  norm_num [rubi04_03_04_02Rule010TwoPowersOfLinearInTanTimesQuadraticInTanReductionWithWrittenDivisors, rubi04_03_04_02Rule010TwoPowersOfLinearInTanTimesQuadraticInTanReduction, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.complex, PowerExtension.complex, K.pow_two, Complex.one_mem_slitPlane, Complex.I_sq, Complex.ofReal_mem_slitPlane]

/-- The recurrence on the domain of its written divisors. -/
def rubi04_03_04_02Rule011TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReductionWithWrittenDivisors : CalculusRule := { rubi04_03_04_02Rule011TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReduction with
  id := "integration.rubi04_03_04_02Rule011TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReductionWithWrittenDivisors"
  legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.4.2 (a+b tan)^m (c+d tan)^n (A+B tan+C tan^2):11"
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0),
    .ne (.app2 .add (.pow (.var "c") (.int 2)) (.pow (.var "d") (.int 2))) (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.app2 .add (.var "n") (.int 1)) (.int 0)] }

theorem rubi04_03_04_02Rule011TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_04_02Rule011TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReductionWithWrittenDivisors.conditions rubi04_03_04_02Rule011TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReductionWithWrittenDivisors.body rubi04_03_04_02Rule011TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReductionWithWrittenDivisors.result rubi04_03_04_02Rule011TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi04_03_04_02Rule011TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReductionWithWrittenDivisors) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_03_04_02Rule011TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReductionWithWrittenDivisors, rubi04_03_04_02Rule011TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReduction,  AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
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
  obtain ⟨hq1, H2, H5, H7, hn1⟩ := hc
  obtain ⟨⟨⟨H9, H10⟩, H11, H12⟩, H13⟩ := hF
  have H3 : a ≠ 0 := by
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
  simp only [hp1.2, hp2.2, hp3.2, and_true]
  have hn2 : d * f * (n + 1) * (c ^ 2 + d ^ 2) ≠ 0 := by
    rw [show d * f * (n + 1) * (c ^ 2 + d ^ 2) = (n + 1) * d * f * (c ^ 2 + d ^ 2) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (hn1) (H7)) (H5)) (H2)
  have hn3 : a * d * (n + 1) * (c ^ 2 + d ^ 2) ≠ 0 := by
    rw [show a * d * (n + 1) * (c ^ 2 + d ^ 2) = (n + 1) * a * d * (c ^ 2 + d ^ 2) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (hn1) (H3)) (H7)) (H2)
  refine ⟨⟨⟨⟨H13, H10⟩, H13, hp1.1⟩, H13⟩, ⟨⟨⟨⟨⟨H13, H10⟩, H13, hp1.1⟩, hn2⟩, hn3⟩,
      fun _ => FunctionHasDerivativeAt.tan L.fn H13 rfl, fun _ => FunctionHasDerivativeAt.tan L.fn H13 rfl⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (a + b * I.tan (e + f * x)) m * P.pow (c + d * I.tan
      (e + f * x)) n * m * I.tan (e + f * x) * (c + d * I.tan (e + f * x)) *
      (A * d ^ 2 + C * c ^ 2))) / (a * d * (n + 1) * (a + b * I.tan (e + f * x)) *
      (c ^ 2 + d ^ 2))) hq1 ?_
  have hx1 : a + b * I.tan (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H10)
  have hn4 : n + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize I.tan (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize P.pow (c + d * X1) n = X3 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : n + 1 = D2 at *
  generalize eD3 : c ^ 2 + d ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi04_03_04_02Rule011TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReductionWithWrittenDivisors_holds_complex : rubi04_03_04_02Rule011TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_03_04_02Rule011TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex

theorem rubi04_03_04_02Rule011TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReductionWithWrittenDivisors_instance_complex :
    let r := rubi04_03_04_02Rule011TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReductionWithWrittenDivisors
    let I := FieldInterpretation.complex
    let P := PowerExtension.complex
    let env : String → ℂ := fun s => if s = "b" then Complex.I else if s ∈ (["a", "c", "d", "f", "m"] : List String) then 1 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 0) r.body := by
  have K := PowerDerivativeLaws.complex
  norm_num [rubi04_03_04_02Rule011TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReductionWithWrittenDivisors, rubi04_03_04_02Rule011TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReduction, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.complex, PowerExtension.complex, K.pow_two, Complex.one_mem_slitPlane, Complex.I_sq, Complex.ofReal_mem_slitPlane]

end OSR.Rubi
