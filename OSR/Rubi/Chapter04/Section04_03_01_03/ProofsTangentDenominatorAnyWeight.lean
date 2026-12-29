module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_03_01_03.StatedRules001To006
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.LinearCombination

@[expose] public section
noncomputable section
set_option linter.unusedSimpArgs false

/-! # Rubi section 4.3.1.3: linear combinations and reductions, for every exponent, over ℝ and ℂ -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The untouched sine power does not participate in clearing the tangent denominator. -/
def rubi04_03_01_03Rule003SinPowerTimesPowerOfLinearInTanRewritingAtAnySineOrder : CalculusRule := { rubi04_03_01_03Rule003SinPowerTimesPowerOfLinearInTanRewriting with
  id := "integration.rubi04_03_01_03Rule003SinPowerTimesPowerOfLinearInTanRewritingAtAnySineOrder"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.3 Tangent/4.3.1.3 (d sin)^m (a+b tan)^n.m:3"
  conditions := [.int (.var "n")] }

private theorem rubi04_03_01_03Rule003SinPowerTimesPowerOfLinearInTanRewritingAtAnySineOrder_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_01_03Rule003SinPowerTimesPowerOfLinearInTanRewritingAtAnySineOrder.conditions rubi04_03_01_03Rule003SinPowerTimesPowerOfLinearInTanRewritingAtAnySineOrder.body rubi04_03_01_03Rule003SinPowerTimesPowerOfLinearInTanRewritingAtAnySineOrder.result
      rubi04_03_01_03Rule003SinPowerTimesPowerOfLinearInTanRewritingAtAnySineOrder.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_03_01_03Rule003SinPowerTimesPowerOfLinearInTanRewritingAtAnySineOrder, rubi04_03_01_03Rule003SinPowerTimesPowerOfLinearInTanRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg,
    pow_eq_zero_iff] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "a" = a, env "b" = b, env "n" = n at *
  obtain ⟨k, rfl⟩ := hc
  simp only [L.pow_int_defined_iff_ne_zero, L.pow_int] at hF ⊢
  obtain ⟨hs, ht, hu⟩ := hF
  have C0 := L.fn.tan_ne _ ht
  have h1 : a + b * I.tan (e + f * x) =
      (a * I.cos (e + f * x) + b * I.sin (e + f * x)) * (I.cos (e + f * x))⁻¹ := by
    rw [L.fn.tan_eq]
    field_simp
  rw [h1] at hu ⊢
  rw [mul_zpow, inv_zpow]
  exact ⟨⟨⟨hs, left_ne_zero_of_mul hu⟩, C0, zpow_ne_zero _ C0⟩, by ring⟩

theorem rubi04_03_01_03Rule003SinPowerTimesPowerOfLinearInTanRewritingAtAnySineOrder_holds_real : rubi04_03_01_03Rule003SinPowerTimesPowerOfLinearInTanRewritingAtAnySineOrder.HoldsForAllExponents .real :=
  rubi04_03_01_03Rule003SinPowerTimesPowerOfLinearInTanRewritingAtAnySineOrder_holds_of_laws InterpretationLaws.real

theorem rubi04_03_01_03Rule003SinPowerTimesPowerOfLinearInTanRewritingAtAnySineOrder_holds_complex : rubi04_03_01_03Rule003SinPowerTimesPowerOfLinearInTanRewritingAtAnySineOrder.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_03_01_03Rule003SinPowerTimesPowerOfLinearInTanRewritingAtAnySineOrder_holds_of_laws InterpretationLaws.complex

private noncomputable def tangentDenominatorSample (s : String) : ℝ :=
  if s = "e" then Real.pi / 4 else if s = "a" ∨ s = "n" then 1 else 0

/-- An even sine order and positive denominator order satisfy the wider chart. -/
private theorem tangent_denominator_applies_real :
    let r := rubi04_03_01_03Rule003SinPowerTimesPowerOfLinearInTanRewritingAtAnySineOrder
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real tangentDenominatorSample c) ∧
    DefinedWithPowers FieldInterpretation.real PowerExtension.real tangentDenominatorSample r.body ∧
    DefinedWithPowers FieldInterpretation.real PowerExtension.real tangentDenominatorSample r.integrals.head!.2 ∧
    ¬ ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real tangentDenominatorSample (.gt (.int 0) (.var "n")) := by
  have hs : 0 < Real.sin (Real.pi / 4) := by
    rw [Real.sin_pi_div_four]; positivity
  have hc : 0 < Real.cos (Real.pi / 4) := by
    rw [Real.cos_pi_div_four]; positivity
  have hs' : 0 < FieldInterpretation.real.sin (Real.pi / 4) := hs
  have hc' : 0 < FieldInterpretation.real.cos (Real.pi / 4) := hc
  have htan : FieldInterpretation.real.tanDefined (Real.pi / 4) := TrigAndExpLaws.real.tan_of _ hc.ne'
  simp only [rubi04_03_01_03Rule003SinPowerTimesPowerOfLinearInTanRewritingAtAnySineOrder, rubi04_03_01_03Rule003SinPowerTimesPowerOfLinearInTanRewriting, List.head!_cons]
  norm_num [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, tangentDenominatorSample,
    FieldInterpretation.toInt?_cast, RealCounterexample.real_powDefined_iff, htan, hs', hc', hc'.ne',
    PowerDerivativeLaws.real.pow_one, PowerDerivativeLaws.real.pow_neg_one, RealCounterexample.real_lt]

private noncomputable def tangentNegativeCosineSample (s : String) : ℝ :=
  if s = "e" then 3 * Real.pi / 4 else if s = "n" then -1 / 2 else if s = "a" ∨ s = "m" then 1 else 0

/-- Without the denominator-order condition the transferred base can be negative. -/
private theorem tangent_denominator_requires_order_real :
    let r := rubi04_03_01_03Rule003SinPowerTimesPowerOfLinearInTanRewritingAtAnySineOrder
    DefinedWithPowers FieldInterpretation.real PowerExtension.real tangentNegativeCosineSample r.body ∧
    ¬ DefinedWithPowers FieldInterpretation.real PowerExtension.real tangentNegativeCosineSample r.integrals.head!.2 := by
  have hs : 0 < FieldInterpretation.real.sin (3 * Real.pi / 4) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hc : FieldInterpretation.real.cos (3 * Real.pi / 4) < 0 :=
    Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have htan := TrigAndExpLaws.real.tan_of (3 * Real.pi / 4) hc.ne
  have hHalf : ¬ ∃ j : ℤ, -(1 / 2 : ℝ) = j := by
    rintro ⟨j, hj⟩
    have h₁ : (-1 : ℝ) < (j : ℝ) := by linarith
    have h₂ : (j : ℝ) < 0 := by linarith
    exact (not_lt_of_ge (Int.add_one_le_of_lt (show -1 < j by exact_mod_cast h₁))) (by exact_mod_cast h₂)
  simp only [rubi04_03_01_03Rule003SinPowerTimesPowerOfLinearInTanRewritingAtAnySineOrder,
    rubi04_03_01_03Rule003SinPowerTimesPowerOfLinearInTanRewriting, List.head!_cons]
  norm_num [DefinedWithPowers, evalWithPowers, tangentNegativeCosineSample, htan,
    RealCounterexample.real_powDefined_iff, hs, hc.not_gt, hHalf]

end OSR.Rubi
