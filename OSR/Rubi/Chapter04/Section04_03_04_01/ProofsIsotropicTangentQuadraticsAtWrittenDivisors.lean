module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_03_04_01.StatedRules001To015
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionFormula
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

/-! # Quadratic-weight tangent recurrences at the written divisors -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

def rubi04_03_04_01Rule005PowerOfLinearInTanTimesQuadraticInTanReductionWithWrittenDivisors : CalculusRule := { rubi04_03_04_01Rule005PowerOfLinearInTanTimesQuadraticInTanReduction with
  id := "integration.rubi04_03_04_01Rule005PowerOfLinearInTanTimesQuadraticInTanReductionWithWrittenDivisors"
  legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.4.1 (a+b tan)^m (A+B tan+C tan^2):5"
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0),
    .ne (.var "f") (.int 0), .ne (.var "m") (.int 0)] }

theorem rubi04_03_04_01Rule005PowerOfLinearInTanTimesQuadraticInTanReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_04_01Rule005PowerOfLinearInTanTimesQuadraticInTanReductionWithWrittenDivisors.conditions rubi04_03_04_01Rule005PowerOfLinearInTanTimesQuadraticInTanReductionWithWrittenDivisors.body rubi04_03_04_01Rule005PowerOfLinearInTanTimesQuadraticInTanReductionWithWrittenDivisors.result rubi04_03_04_01Rule005PowerOfLinearInTanTimesQuadraticInTanReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi04_03_04_01Rule005PowerOfLinearInTanTimesQuadraticInTanReductionWithWrittenDivisors) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_03_04_01Rule005PowerOfLinearInTanTimesQuadraticInTanReductionWithWrittenDivisors, rubi04_03_04_01Rule005PowerOfLinearInTanTimesQuadraticInTanReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "A" = A,
      env "B" = B, env "C" = C at *
  obtain ⟨hq1, H3, hn1⟩ := hc
  obtain ⟨⟨H6, H7⟩, H8, H9⟩ := hF
  have hBase := L.pow.ne_zero _ _ H7
  have hv1 : a ≠ 0 := by
    intro ha
    have hb : b = 0 := by simpa [ha] using hq1
    simp [ha, hb] at hBase
  have hp1 := L.shift (v := a + b * I.tan (e + f * x)) (e := m + -1) (r := P.pow (a + b * I.tan
      (e + f * x)) m * (a + b * I.tan (e + f * x))⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * I.tan (e + f * x)) (e := m + 1) (r := P.pow (a + b * I.tan
      (e + f * x)) m * (a + b * I.tan (e + f * x))) 1 1 H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2]
  have hn2 : 2 * a * f * m ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hv1)) (H3)) (hn1)
  have hn3 : 2 * a ^ 2 * m ≠ 0 := by
    rw [show 2 * a ^ 2 * m = 2 * m * a ^ 2 by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (pow_ne_zero _ hv1)
  refine ⟨⟨⟨H9, hp2.1⟩, H9⟩, ⟨⟨⟨⟨H9, H9, H7⟩, hn2⟩, hn3⟩, fun _ => FunctionHasDerivativeAt.tan L.fn H9 rfl,
      fun _ => FunctionHasDerivativeAt.tan L.fn H9 rfl⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (a + b * I.tan (e + f * x)) m * I.tan (e + f * x) *
      (A * a * I.tan (e + f * x) + A * b * m * I.tan (e + f * x) ^ 2 + A * b * I.tan
      (e + f * x) ^ 2 + B * a * m - B * a - B * b * I.tan (e + f * x) + 2 * C * a * m * I.tan
      (e + f * x) - C * a * I.tan (e + f * x) + C * b * m * I.tan (e + f * x) ^ 2 - C * b * I.tan
      (e + f * x) ^ 2))) / (2 * m * a ^ 2 * (a + b * I.tan (e + f * x)))) hq1 ?_
  have hx1 : a + b * I.tan (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H7)
  generalize I.tan (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize eD1 : a + b * X1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_03_04_01Rule005PowerOfLinearInTanTimesQuadraticInTanReductionWithWrittenDivisors_holds_complex : rubi04_03_04_01Rule005PowerOfLinearInTanTimesQuadraticInTanReductionWithWrittenDivisors.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| rubi04_03_04_01Rule005PowerOfLinearInTanTimesQuadraticInTanReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex

theorem rubi04_03_04_01Rule005PowerOfLinearInTanTimesQuadraticInTanReductionWithWrittenDivisors_instance_complex :
    let r := rubi04_03_04_01Rule005PowerOfLinearInTanTimesQuadraticInTanReductionWithWrittenDivisors
    let env : String → ℂ := fun s =>
      if s = "x" ∨ s = "e" then 0 else if s = "b" then Complex.I else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex env c) ∧
      DefinedWithPowers FieldInterpretation.complex PowerExtension.complex env r.body := by
  simp only [rubi04_03_04_01Rule005PowerOfLinearInTanTimesQuadraticInTanReductionWithWrittenDivisors, rubi04_03_04_01Rule005PowerOfLinearInTanTimesQuadraticInTanReduction, List.mem_cons, forall_eq_or_imp]
  read_rule
  norm_num [FieldInterpretation.complex, PowerExtension.complex]

def rubi04_03_04_01Rule006PowerOfLinearInTanTimesQuadraticBinomialInTanReductionWithWrittenDivisors : CalculusRule := { rubi04_03_04_01Rule006PowerOfLinearInTanTimesQuadraticBinomialInTanReduction with
  id := "integration.rubi04_03_04_01Rule006PowerOfLinearInTanTimesQuadraticBinomialInTanReductionWithWrittenDivisors"
  legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.4.1 (a+b tan)^m (A+B tan+C tan^2):6"
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0),
    .ne (.var "f") (.int 0), .ne (.var "m") (.int 0)] }

theorem rubi04_03_04_01Rule006PowerOfLinearInTanTimesQuadraticBinomialInTanReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_04_01Rule006PowerOfLinearInTanTimesQuadraticBinomialInTanReductionWithWrittenDivisors.conditions rubi04_03_04_01Rule006PowerOfLinearInTanTimesQuadraticBinomialInTanReductionWithWrittenDivisors.body rubi04_03_04_01Rule006PowerOfLinearInTanTimesQuadraticBinomialInTanReductionWithWrittenDivisors.result rubi04_03_04_01Rule006PowerOfLinearInTanTimesQuadraticBinomialInTanReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi04_03_04_01Rule006PowerOfLinearInTanTimesQuadraticBinomialInTanReductionWithWrittenDivisors) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_03_04_01Rule006PowerOfLinearInTanTimesQuadraticBinomialInTanReductionWithWrittenDivisors, rubi04_03_04_01Rule006PowerOfLinearInTanTimesQuadraticBinomialInTanReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "A" = A,
      env "C" = C at *
  obtain ⟨hq1, H3, hn1⟩ := hc
  obtain ⟨⟨H5, H6⟩, H7⟩ := hF
  have hBase := L.pow.ne_zero _ _ H6
  have hv1 : a ≠ 0 := by
    intro ha
    have hb : b = 0 := by simpa [ha] using hq1
    simp [ha, hb] at hBase
  have hp1 := L.shift (v := a + b * I.tan (e + f * x)) (e := m + -1) (r := P.pow (a + b * I.tan
      (e + f * x)) m * (a + b * I.tan (e + f * x))⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * I.tan (e + f * x)) (e := m + 1) (r := P.pow (a + b * I.tan
      (e + f * x)) m * (a + b * I.tan (e + f * x))) 1 1 H6 rfl
      (by push_cast; ring) (by
          simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2]
  have hn2 : 2 * a * f * m ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hv1)) (H3)) (hn1)
  have hn3 : 2 * a ^ 2 * m ≠ 0 := by
    rw [show 2 * a ^ 2 * m = 2 * m * a ^ 2 by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (pow_ne_zero _ hv1)
  refine ⟨⟨⟨H7, hp2.1⟩, H7⟩, ⟨⟨⟨⟨H7, H7, H6⟩, hn2⟩, hn3⟩, fun _ => FunctionHasDerivativeAt.tan L.fn H7 rfl,
      fun _ => FunctionHasDerivativeAt.tan L.fn H7 rfl⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (a + b * I.tan (e + f * x)) m * I.tan (e + f * x) ^ 2 *
      (A * a + A * b * m * I.tan (e + f * x) + A * b * I.tan (e + f * x) + 2 * C * a * m - C * a +
      C * b * m * I.tan (e + f * x) - C * b * I.tan (e + f * x)))) / (2 * m * a ^ 2 *
      (a + b * I.tan (e + f * x)))) hq1 ?_
  have hx1 : a + b * I.tan (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H6)
  generalize I.tan (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize eD1 : a + b * X1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_03_04_01Rule006PowerOfLinearInTanTimesQuadraticBinomialInTanReductionWithWrittenDivisors_holds_complex : rubi04_03_04_01Rule006PowerOfLinearInTanTimesQuadraticBinomialInTanReductionWithWrittenDivisors.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| rubi04_03_04_01Rule006PowerOfLinearInTanTimesQuadraticBinomialInTanReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex

theorem rubi04_03_04_01Rule006PowerOfLinearInTanTimesQuadraticBinomialInTanReductionWithWrittenDivisors_instance_complex :
    let r := rubi04_03_04_01Rule006PowerOfLinearInTanTimesQuadraticBinomialInTanReductionWithWrittenDivisors
    let env : String → ℂ := fun s =>
      if s = "x" ∨ s = "e" then 0 else if s = "b" then Complex.I else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex env c) ∧
      DefinedWithPowers FieldInterpretation.complex PowerExtension.complex env r.body := by
  simp only [rubi04_03_04_01Rule006PowerOfLinearInTanTimesQuadraticBinomialInTanReductionWithWrittenDivisors, rubi04_03_04_01Rule006PowerOfLinearInTanTimesQuadraticBinomialInTanReduction, List.mem_cons, forall_eq_or_imp]
  read_rule
  norm_num [FieldInterpretation.complex, PowerExtension.complex]

end OSR.Rubi
