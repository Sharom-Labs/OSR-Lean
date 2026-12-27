module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_02_02.StatedRules001To044
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

/-! Cosecant-weighted affine powers, with arbitrary exponents. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- #2: raise the first affine power with no exponent-selection conditions. -/
def rubi04_05_02_02Rule002CscTimesTwoPowersOfLinearInCscReductionWithWrittenDivisors : CalculusRule := { rubi04_05_02_02Rule002CscTimesTwoPowersOfLinearInCscReduction with
  id := "integration.rubi04_05_02_02Rule002CscTimesTwoPowersOfLinearInCscReductionWithWrittenDivisors"
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int 0),
    .eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1)) (.int 0),
    .ne (.var "f") (.int 0)] }

theorem rubi04_05_02_02Rule002CscTimesTwoPowersOfLinearInCscReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_02_02Rule002CscTimesTwoPowersOfLinearInCscReductionWithWrittenDivisors.conditions rubi04_05_02_02Rule002CscTimesTwoPowersOfLinearInCscReductionWithWrittenDivisors.body rubi04_05_02_02Rule002CscTimesTwoPowersOfLinearInCscReductionWithWrittenDivisors.result rubi04_05_02_02Rule002CscTimesTwoPowersOfLinearInCscReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi04_05_02_02Rule002CscTimesTwoPowersOfLinearInCscReductionWithWrittenDivisors) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_02_02Rule002CscTimesTwoPowersOfLinearInCscReductionWithWrittenDivisors, rubi04_05_02_02Rule002CscTimesTwoPowersOfLinearInCscReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "a" = a, env "b" = b, env "m" = m, env "c" = c,
      env "d" = d, env "n" = n at *
  obtain ⟨hq1, hq2, H1, H2⟩ := hc
  obtain ⟨⟨H9, H10, H11⟩, H12, H13⟩ := hF
  have H3 : a ≠ 0 := by
    intro ha
    have hb : b = 0 := by simpa [ha] using hq2
    exact L.pow.ne_zero _ _ H11 (by simp [ha, hb])
  have H4 : b ≠ 0 := by
    intro hb
    exact H3 (by simpa [hb] using hq2)
  obtain rfl : c = -(a * d) / b := (eq_div_iff H4).2 (by linear_combination hq1)
  have hp1 := L.shift (v := a + b * I.fn .csc (e + f * x)) (e := m + -1) (r :=
      P.pow (a + b * I.fn .csc (e + f * x)) (m) * (a + b * I.fn .csc
      (e + f * x))⁻¹) 1 (-1) H11 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := -(a * d) / b + d * I.fn .csc (e + f * x)) (e := n + -1) (r := P.pow
      (-(a * d) / b + d * I.fn .csc (e + f * x)) n * (-(a * d) / b + d * I.fn .csc
      (e + f * x))⁻¹) 1 (-1) H13 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := a + b * I.fn .csc (e + f * x)) (e := m + 1) (r := P.pow
      (a + b * I.fn .csc (e + f * x)) (m) * (a + b * I.fn .csc
      (e + f * x))) 1 1 H11 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, and_true]
  refine ⟨⟨⟨H12, H12, hp3.1⟩, H12, H13⟩, ⟨⟨⟨⟨⟨(L.fn.cot_of _ (L.fn.csc_ne _ H9)), H12, H11⟩, H12,
      H13⟩, mul_ne_zero (mul_ne_zero (H3) (H2)) (H1)⟩, mul_ne_zero (H3) (H1)⟩,
      ⟨fun _ => FunctionHasDerivativeAt.cot L.fn (L.fn.cot_of _ (L.fn.csc_ne _ H9)) rfl,
      fun _ => FunctionHasDerivativeAt.csc L.fn H12 rfl⟩, fun _ => FunctionHasDerivativeAt.csc L.fn H12 rfl⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (-(a * d) / b + d * I.fn .csc (e + f * x)) n * P.pow
      (a + b * I.fn .csc (e + f * x)) (m) * b * (a ^ 2 - 2 * a * b * I.fn .csc
      (e + f * x) * n + a * b * I.fn .csc (e + f * x) * (m + n + 1) - a * b * I.fn .csc
      (e + f * x) - b ^ 2 * I.fn .csc (e + f * x) ^ 2 * (m + n + 1))) / (a * ((-1 * (2 * m + 1))) * (a - b * I.fn .csc (e + f * x)) * (a + b * I.fn .csc (e + f * x))))
      (L.fn.cot_sq_eq_csc_sq_sub_one (L.fn.csc_ne _ H9)) ?_
  refine eq_of_eq_add_mul_sub ((-(P.pow (-(a * d) / b + d * I.fn .csc (e + f * x)) n * P.pow
      (a + b * I.fn .csc (e + f * x)) (m) * I.fn .csc (e + f * x) *
      (2 * a * n - a * (m + n + 1) + a + b * I.fn .csc (e + f * x) * (m + n + 1) - b * I.fn .csc
      (e + f * x)))) / (a * ((-1 * (2 * m + 1))) * (a - b * I.fn .csc (e + f * x)) *
      (a + b * I.fn .csc (e + f * x)))) hq2 ?_
  have hx1 : a + b * I.fn .csc (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H11)
  have hx2 : -(a * d) / b + d * I.fn .csc (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H13)
  have hn1 : a - b * I.fn .csc (e + f * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H13) (by
    rw [show -(a * d) / b + d * I.fn .csc (e + f * x) = (a - b * I.fn .csc (e + f * x)) *
        (-d / b) by (generalize I.fn .csc (e + f * x) = X1 at *; field_simp <;> ring), h, zero_mul])
  have hn2 : a - b * I.fn .csc (e + f * x) ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize I.fn .csc (e + f * x) = X1 at *
  generalize P.pow (-(a * d) / b + d * X1) n = X2 at *
  generalize P.pow (a + b * X1) (m) = X3 at *
  generalize I.fn .cot (e + f * x) = X4 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : -(a * d) / b + d * X1 = D2 at *
  generalize eD3 : 2 * (m) + 1 = D3 at *
  generalize eD4 : a - b * X1 = D4 at *
  field_simp
  subst eD1 eD2 eD3 eD4
  field_simp
  ring

theorem rubi04_05_02_02Rule002CscTimesTwoPowersOfLinearInCscReductionWithWrittenDivisors_holds_real : rubi04_05_02_02Rule002CscTimesTwoPowersOfLinearInCscReductionWithWrittenDivisors.HoldsForAllExponents .real := rubi04_05_02_02Rule002CscTimesTwoPowersOfLinearInCscReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.real

theorem rubi04_05_02_02Rule002CscTimesTwoPowersOfLinearInCscReductionWithWrittenDivisors_holds_complex : rubi04_05_02_02Rule002CscTimesTwoPowersOfLinearInCscReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_05_02_02Rule002CscTimesTwoPowersOfLinearInCscReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex

end OSR.Rubi
