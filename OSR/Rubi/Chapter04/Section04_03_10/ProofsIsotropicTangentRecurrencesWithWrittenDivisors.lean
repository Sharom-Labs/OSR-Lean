module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_03_10.StatedRules005To028
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- #8: the power shifts use only the written divisors. -/
def rubi04_03_10Rule008LinearPowerOverLinearInTanReductionWithWrittenDivisors : CalculusRule := { rubi04_03_10Rule008LinearPowerOverLinearInTanReduction with
  id := "integration.rubi04_03_10Rule008LinearPowerOverLinearInTanReductionWithWrittenDivisors"
  legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.10 (c+d x)^m (a+b tan)^n:8"
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0),
    .ne (.app2 .add (.var "m") (.int 1)) (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "f") (.int 0)] }

theorem rubi04_03_10Rule008LinearPowerOverLinearInTanReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_10Rule008LinearPowerOverLinearInTanReductionWithWrittenDivisors.conditions rubi04_03_10Rule008LinearPowerOverLinearInTanReductionWithWrittenDivisors.body rubi04_03_10Rule008LinearPowerOverLinearInTanReductionWithWrittenDivisors.result rubi04_03_10Rule008LinearPowerOverLinearInTanReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi04_03_10Rule008LinearPowerOverLinearInTanReductionWithWrittenDivisors) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_03_10Rule008LinearPowerOverLinearInTanReductionWithWrittenDivisors, rubi04_03_10Rule008LinearPowerOverLinearInTanReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "e" = e,
      env "f" = f at *
  obtain ⟨hq1, hn1, H1, H3, H4⟩ := hc
  have H2 : a ≠ 0 := fun ha => H3 ((pow_eq_zero_iff two_ne_zero).1 (by simpa [ha] using hq1))
  obtain ⟨H5, H6, H7⟩ := hF
  have hp1 := L.shift (v := c + d * x) (e := m + 1) (r := P.pow (c + d * x) m *
      (c + d * x)) 1 1 H5 rfl
      (by push_cast; ring) (by
          simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := c + d * x) (e := m + 1 + -1) (r := P.pow (c + d * x) m) 1 0 H5 rfl
      (by push_cast; ring) (by
          simp only [zpow_ofNat, pow_zero, pow_one,
            mul_one])
  have hp3 := L.shift (v := c + d * x) (e := m + -1) (r := P.pow (c + d * x) m * (c + d * x)⁻¹) 1
      (-1) H5 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := c + d * x) (e := m + -1 * 1) (r := P.pow (c + d * x) m *
      (c + d * x)⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp2.2, hp3.2, hp4.2]
  have hn2 : 2 * a * d * (m + 1) ≠ 0 := by
    rw [show 2 * a * d * (m + 1) = 2 * a * d * (m + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H2)) (H1)) (hn1)
  refine ⟨⟨hp4.1, H6, H7⟩, ⟨⟨⟨⟨hp1.1, hn2⟩, H5, H6, mul_ne_zero (mul_ne_zero (mul_ne_zero
      (by norm_num) (H3)) (H4)) (H7)⟩, mul_ne_zero (mul_ne_zero (by norm_num) (H3)) (H4)⟩,
      fun _ => FunctionHasDerivativeAt.tan L.fn H6 rfl⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (c + d * x) m * I.tan (e + f * x) ^ 2) / (2 * a * (a + b * I.tan
      (e + f * x)) ^ 2)) hq1 ?_
  have hn3 : m + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  have hx1 : c + d * x ≠ 0 := (L.pow.ne_zero _ _ H5)
  generalize P.pow (c + d * x) m = X1 at *
  generalize I.tan (e + f * x) = X2 at *
  generalize eD1 : m + 1 = D1 at *
  generalize eD2 : c + d * x = D2 at *
  generalize eD3 : a + b * X2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi04_03_10Rule008LinearPowerOverLinearInTanReductionWithWrittenDivisors_holds_complex : rubi04_03_10Rule008LinearPowerOverLinearInTanReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_03_10Rule008LinearPowerOverLinearInTanReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex

theorem rubi04_03_10Rule008LinearPowerOverLinearInTanReductionWithWrittenDivisors_instance_complex :
    let r := rubi04_03_10Rule008LinearPowerOverLinearInTanReductionWithWrittenDivisors
    let I := FieldInterpretation.complex
    let P := PowerExtension.complex
    let env : String → ℂ := fun s => if s = "b" then Complex.I else if s ∈ (["a", "c", "d", "f"] : List String) then 1 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧ DefinedWithPowers I P env r.body := by
  have K := PowerDerivativeLaws.complex
  norm_num [rubi04_03_10Rule008LinearPowerOverLinearInTanReductionWithWrittenDivisors, rubi04_03_10Rule008LinearPowerOverLinearInTanReduction, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.complex, PowerExtension.complex, K.pow_two, Complex.I_sq, Complex.I_ne_zero, Complex.one_mem_slitPlane]

/-- #10: the power shifts use only the written divisors. -/
def rubi04_03_10Rule010LinearPowerOverLinearInTanReductionWithWrittenDivisors : CalculusRule := { rubi04_03_10Rule010LinearPowerOverLinearInTanReduction with
  id := "integration.rubi04_03_10Rule010LinearPowerOverLinearInTanReductionWithWrittenDivisors"
  legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.10 (c+d x)^m (a+b tan)^n:10"
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0),
    .ne (.app2 .add (.var "m") (.int 1)) (.int 0),
    .ne (.var "m") (.int (-2)),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)] }

theorem rubi04_03_10Rule010LinearPowerOverLinearInTanReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_10Rule010LinearPowerOverLinearInTanReductionWithWrittenDivisors.conditions rubi04_03_10Rule010LinearPowerOverLinearInTanReductionWithWrittenDivisors.body rubi04_03_10Rule010LinearPowerOverLinearInTanReductionWithWrittenDivisors.result rubi04_03_10Rule010LinearPowerOverLinearInTanReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi04_03_10Rule010LinearPowerOverLinearInTanReductionWithWrittenDivisors) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_03_10Rule010LinearPowerOverLinearInTanReductionWithWrittenDivisors, rubi04_03_10Rule010LinearPowerOverLinearInTanReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "e" = e,
      env "f" = f at *
  obtain ⟨hq1, hn1, H1, H2, H4⟩ := hc
  have H3 : a ≠ 0 := fun ha => H4 ((pow_eq_zero_iff two_ne_zero).1 (by simpa [ha] using hq1))
  obtain ⟨H6, H7, H8⟩ := hF
  have hp1 := L.shift (v := c + d * x) (e := m + 2) (r := P.pow (c + d * x) m *
      (c + d * x) ^ 2) 1 2 H6 rfl
      (by push_cast; ring) (by
          simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := c + d * x) (e := m + 1) (r := P.pow (c + d * x) m *
      (c + d * x)) 1 1 H6 rfl
      (by push_cast; ring) (by
          simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := c + d * x) (e := m + 2 + -1) (r := P.pow (c + d * x) m *
      (c + d * x)) 1 1 H6 rfl
      (by push_cast; ring) (by
          simp only [zpow_ofNat, pow_one])
  have hp4 := L.shift (v := c + d * x) (e := m + 1 + -1) (r := P.pow (c + d * x) m) 1 0 H6 rfl
      (by push_cast; ring) (by
          simp only [zpow_ofNat, pow_zero, pow_one,
            mul_one])
  simp only [hp2.2, hp3.2, hp4.2]
  have hn2 : m + 2 ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination h)
  have hn3 : b * d ^ 2 * (m + 1) * (m + 2) ≠ 0 := by
    rw [show b * d ^ 2 * (m + 1) * (m + 2) = b * (m + 1) * (m + 2) * d ^ 2 by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H4) (hn1)) (hn2)) (pow_ne_zero _ H2)
  have hn4 : d * (m + 1) * (a + b * I.tan (e + f * x)) ≠ 0 := by
    rw [show d * (m + 1) * (a + b * I.tan (e + f * x)) = (m + 1) * d * (a + b * I.tan
        (e + f * x)) by ring]
    exact mul_ne_zero (mul_ne_zero (hn1) (H2)) (H8)
  have hn5 : a * d * (m + 1) ≠ 0 := by
    rw [show a * d * (m + 1) = a * d * (m + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H3) (H2)) (hn1)
  refine ⟨⟨hp2.1, H7, H8⟩, ⟨⟨⟨⟨hp1.1, hn3⟩, hp2.1, H7, hn4⟩, hn5⟩,
      fun _ => FunctionHasDerivativeAt.tan L.fn H7 rfl⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (c + d * x) m * f * (a + 2 * b * I.tan (e + f * x)) *
      (c + d * x)) / (a * b * d * (m + 1) * (a + b * I.tan (e + f * x)) ^ 2)) hq1 ?_
  have hn6 : m + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  have hn7 : m + 2 ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize P.pow (c + d * x) m = X1 at *
  generalize I.tan (e + f * x) = X2 at *
  generalize eD1 : m + 1 = D1 at *
  generalize eD2 : m + 2 = D2 at *
  generalize eD3 : a + b * X2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi04_03_10Rule010LinearPowerOverLinearInTanReductionWithWrittenDivisors_holds_complex : rubi04_03_10Rule010LinearPowerOverLinearInTanReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_03_10Rule010LinearPowerOverLinearInTanReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex

theorem rubi04_03_10Rule010LinearPowerOverLinearInTanReductionWithWrittenDivisors_instance_complex :
    let r := rubi04_03_10Rule010LinearPowerOverLinearInTanReductionWithWrittenDivisors
    let I := FieldInterpretation.complex
    let P := PowerExtension.complex
    let env : String → ℂ := fun s => if s = "b" then Complex.I else if s ∈ (["a", "c", "d", "f"] : List String) then 1 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧ DefinedWithPowers I P env r.body := by
  have K := PowerDerivativeLaws.complex
  norm_num [rubi04_03_10Rule010LinearPowerOverLinearInTanReductionWithWrittenDivisors, rubi04_03_10Rule010LinearPowerOverLinearInTanReduction, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.complex, PowerExtension.complex, K.pow_two, Complex.I_sq, Complex.I_ne_zero, Complex.one_mem_slitPlane]

end OSR.Rubi
