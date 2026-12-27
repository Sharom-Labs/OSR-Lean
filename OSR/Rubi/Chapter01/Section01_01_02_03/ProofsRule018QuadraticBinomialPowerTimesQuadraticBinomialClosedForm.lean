module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_03.StatedRules002To056
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.3: proofs for every exponent -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- `rubi01_01_02_03Rule018QuadraticBinomialPowerTimesQuadraticBinomialClosedForm` with the condition `a ≠ 0`, which is necessary: for `a = 0` the result divides by 0. -/
def rubi01_01_02_03Rule018QuadraticBinomialPowerTimesQuadraticBinomialClosedFormNondegenerate : CalculusRule := {rubi01_01_02_03Rule018QuadraticBinomialPowerTimesQuadraticBinomialClosedForm with
  id := rubi01_01_02_03Rule018QuadraticBinomialPowerTimesQuadraticBinomialClosedForm.id ++ "Nondegenerate"
  conditions := rubi01_01_02_03Rule018QuadraticBinomialPowerTimesQuadraticBinomialClosedForm.conditions ++ [.ne (.var "a") (.int 0)]}

theorem rubi01_01_02_03Rule018QuadraticBinomialPowerTimesQuadraticBinomialClosedFormNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_03Rule018QuadraticBinomialPowerTimesQuadraticBinomialClosedFormNondegenerate.conditions rubi01_01_02_03Rule018QuadraticBinomialPowerTimesQuadraticBinomialClosedFormNondegenerate.body
        rubi01_01_02_03Rule018QuadraticBinomialPowerTimesQuadraticBinomialClosedFormNondegenerate.result rubi01_01_02_03Rule018QuadraticBinomialPowerTimesQuadraticBinomialClosedFormNondegenerate.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_03Rule018QuadraticBinomialPowerTimesQuadraticBinomialClosedFormNondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_03Rule018QuadraticBinomialPowerTimesQuadraticBinomialClosedFormNondegenerate, rubi01_01_02_03Rule018QuadraticBinomialPowerTimesQuadraticBinomialClosedForm, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined,
      TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
      Function.update_of_ne, Function.update_self, true_and, and_true, Bool.and_true,
      Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
      zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
      IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "p" = p, env "c" = c, env "d" = d at *
  obtain ⟨H1, hq1, H4⟩ := hc
  have H2 : b ≠ 0 := fun h => H1 (by linear_combination -hq1 - 2 * c * (p + 1) * h)
  have H3 : c ≠ 0 := fun h => H1 (by linear_combination -hq1 - 2 * b * (p + 1) * h)
  have hn1 : (-1) * 2 * b * c ≠ 0 := by
    rw [show (-1) * 2 * b * c = (-2) * b * c by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H2)) (H3)
  obtain rfl : p = (-(a * d) + 3 * b * c) / ((-1) * 2 * b * c) := (eq_div_iff (hn1)).2
      (by linear_combination hq1)
  have hp1 := L.shift (v := a + b * x ^ 2) (e := (-(a * d) + 3 * b * c) / ((-1) * 2 * b * c) + 1)
      (r := P.pow (a + b * x ^ 2) ((-(a * d) + 3 * b * c) / ((-1) * 2 * b * c)) *
      (a + b * x ^ 2)) 1 1 hF rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * x ^ 2) (e := (-(a * d) + 3 * b * c) /
      ((-1) * 2 * b * c) + 1 + -1) (r := P.pow (a + b * x ^ 2) ((-(a * d) + 3 * b * c) /
      ((-1) * 2 * b * c))) 1 0 hF rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2]
  refine ⟨⟨hp1.1, H4⟩, ?_⟩
  generalize P.pow (a + b * x ^ 2) ((-(a * d) + 3 * b * c) / ((-1) * 2 * b * c)) = X1 at *
  field_simp
  ring

theorem rubi01_01_02_03Rule018QuadraticBinomialPowerTimesQuadraticBinomialClosedFormNondegenerate_holds_real : rubi01_01_02_03Rule018QuadraticBinomialPowerTimesQuadraticBinomialClosedFormNondegenerate.HoldsForAllExponents .real :=
    (rubi01_01_02_03Rule018QuadraticBinomialPowerTimesQuadraticBinomialClosedFormNondegenerate_holds_of_laws InterpretationLaws.real).antiderivative_holds_of_no_integrals

theorem rubi01_01_02_03Rule018QuadraticBinomialPowerTimesQuadraticBinomialClosedFormNondegenerate_holds_complex : rubi01_01_02_03Rule018QuadraticBinomialPowerTimesQuadraticBinomialClosedFormNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    (rubi01_01_02_03Rule018QuadraticBinomialPowerTimesQuadraticBinomialClosedFormNondegenerate_holds_of_laws InterpretationLaws.complex).antiderivative_holds_of_no_integrals

end OSR.Rubi
