module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_07_05.StatedRules001To085
import OSR.FractionalPower.WithExt
import OSR.Toolkit.ReductionFormula
import OSR.Toolkit.TrigUnknown

@[expose] public section
noncomputable section
set_option linter.unusedSimpArgs false

/-! # Factoring the real powers in sums of tangent and secant, or cotangent and cosecant

The source powers determine their real domains. At a nonintegral order
both powered source factors must be positive, making the power split valid.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

private theorem factor_real_trig_sum {a b v w n : ℝ} (k : ℤ)
    (ht : PowerExtension.real.powDefined (v*w) n) (hw : PowerExtension.real.powDefined w n)
    (hp : PowerExtension.real.powDefined (a * (v*w)^n + b*w^n) (k : ℝ)) :
    PowerExtension.real.powDefined w (n * k) ∧ PowerExtension.real.powDefined v n ∧
      PowerExtension.real.powDefined (b + a*v^n) (k : ℝ) ∧
      (a*(v*w)^n + b*w^n) ^ (k : ℝ) = w^(n*k) * (b+a*v^n)^(k : ℝ) := by
  let K := PowerDerivativeLaws.real
  have hv0 := left_ne_zero_of_mul (K.ne_zero _ _ ht)
  have split : (v*w)^n = v^n*w^n := by
    by_cases h : ∃ j : ℤ, n = j
    · obtain ⟨j, rfl⟩ := h
      simp only [Real.rpow_intCast, mul_zpow]
    · have hw1 := hw.elim id fun h' => False.elim (h h'.2)
      have ht1 := ht.elim id fun h' => False.elim (h h'.2)
      exact Real.mul_rpow (pos_of_mul_pos_left ht1 hw1.le |>.le) hw1.le
  have main : a * (v*w)^n + b*w^n = w^n * (b+a*v^n) := by rw [split]; ring
  rw [main] at hp ⊢
  have h0 := K.ne_zero _ _ hp
  have powmul : w^(n*(k : ℝ)) = (w^n)^k := by
    exact (PowerAlgebraLaws.real.mul_int _ _ k hw).2
  have hshift : PowerExtension.real.powDefined w (n * (k : ℝ)) := (PowerAlgebraLaws.real.mul_int _ _ k hw).1
  have hvp : PowerExtension.real.powDefined v n := by
    by_cases h : ∃ j : ℤ, n = j
    · exact .inr ⟨hv0, h⟩
    · have hw1 := hw.elim id fun h' => False.elim (h h'.2)
      have ht1 := ht.elim id fun h' => False.elim (h h'.2)
      exact .inl (pos_of_mul_pos_left ht1 hw1.le)
  refine ⟨hshift, hvp, K.int_defined _ _ (right_ne_zero_of_mul h0), ?_⟩
  rw [powmul, Real.rpow_intCast, Real.rpow_intCast, mul_zpow]

/-- The real source domain handles the inner order without an integer selector. -/
def rubi04_07_05Rule072FunctionTimesPowerOfSumOfTanAndSecRewritingAtAnyRealInnerOrder : CalculusRule := { rubi04_07_05Rule072FunctionTimesPowerOfSumOfTanAndSecRewriting with
  id := "integration.rubi04_07_05Rule072FunctionTimesPowerOfSumOfTanAndSecRewritingAtAnyRealInnerOrder"
  legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:6"
  conditions := [.int (.var "p")] }

noncomputable def rubi04_07_05Rule072FunctionTimesPowerOfSumOfTanAndSecRewritingAtAnyRealInnerOrder.heads : List HeadSemantics := []

private theorem rubi04_07_05Rule072FunctionTimesPowerOfSumOfTanAndSecRewritingAtAnyRealInnerOrder_holds_with_heads (E : HeadInterpretation ℝ) :
    ReductionHoldsForAllExponents (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) "x" rubi04_07_05Rule072FunctionTimesPowerOfSumOfTanAndSecRewritingAtAnyRealInnerOrder.conditions rubi04_07_05Rule072FunctionTimesPowerOfSumOfTanAndSecRewritingAtAnyRealInnerOrder.body rubi04_07_05Rule072FunctionTimesPowerOfSumOfTanAndSecRewritingAtAnyRealInnerOrder.result rubi04_07_05Rule072FunctionTimesPowerOfSumOfTanAndSecRewritingAtAnyRealInnerOrder.integrals := by
  let I := FieldInterpretation.real.withHeadInterpretation E
  let P := PowerExtension.realWithHeads E
  let L := InterpretationLaws.realWithHeads E
  refine L.reduction_holds (derivative% rubi04_07_05Rule072FunctionTimesPowerOfSumOfTanAndSecRewritingAtAnyRealInnerOrder) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_05Rule072FunctionTimesPowerOfSumOfTanAndSecRewritingAtAnyRealInnerOrder, rubi04_07_05Rule072FunctionTimesPowerOfSumOfTanAndSecRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "a" = a, env "b" = b, env "n" = n, env "p" = p at *
  generalize I.ext.fn "u" [x] = u at *
  obtain ⟨k, rfl⟩ := hc
  have heq : I.tan (c+d*x) = I.sin (c+d*x) * (I.fn .sec (c+d*x)) := by
    rw [L.fn.tan_eq, L.fn.sec_eq]
  have ht : P.powDefined (I.sin (c+d*x) * (I.fn .sec (c+d*x))) n := by rw [← heq]; exact hF.2.1.1.2
  have hw : P.powDefined (I.fn .sec (c+d*x)) n := hF.2.1.2.2
  have hp : P.powDefined (a * (I.sin (c+d*x) * (I.fn .sec (c+d*x))) ^ n + b * (I.fn .sec (c+d*x)) ^ n) (k : ℝ) := by
    rw [← heq]
    exact hF.2.2
  obtain ⟨h₁, h₂, h₃, he⟩ := factor_real_trig_sum k ht hw hp
  rw [← heq] at he
  refine ⟨by tauto, ?_⟩
  rw [mul_assoc]
  congr 1
  exact he.symm

theorem rubi04_07_05Rule072FunctionTimesPowerOfSumOfTanAndSecRewritingAtAnyRealInnerOrder_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule072FunctionTimesPowerOfSumOfTanAndSecRewritingAtAnyRealInnerOrder.heads rubi04_07_05Rule072FunctionTimesPowerOfSumOfTanAndSecRewritingAtAnyRealInnerOrder .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule072FunctionTimesPowerOfSumOfTanAndSecRewritingAtAnyRealInnerOrder.heads], fun E _ => rubi04_07_05Rule072FunctionTimesPowerOfSumOfTanAndSecRewritingAtAnyRealInnerOrder_holds_with_heads E⟩


/-- The real source domain handles the inner order without an integer selector. -/
def rubi04_07_05Rule073FunctionTimesPowerOfSumOfCotAndCscRewritingAtAnyRealInnerOrder : CalculusRule := { rubi04_07_05Rule073FunctionTimesPowerOfSumOfCotAndCscRewriting with
  id := "integration.rubi04_07_05Rule073FunctionTimesPowerOfSumOfCotAndCscRewritingAtAnyRealInnerOrder"
  legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:7"
  conditions := [.int (.var "p")] }

noncomputable def rubi04_07_05Rule073FunctionTimesPowerOfSumOfCotAndCscRewritingAtAnyRealInnerOrder.heads : List HeadSemantics := []

private theorem rubi04_07_05Rule073FunctionTimesPowerOfSumOfCotAndCscRewritingAtAnyRealInnerOrder_holds_with_heads (E : HeadInterpretation ℝ) :
    ReductionHoldsForAllExponents (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) "x" rubi04_07_05Rule073FunctionTimesPowerOfSumOfCotAndCscRewritingAtAnyRealInnerOrder.conditions rubi04_07_05Rule073FunctionTimesPowerOfSumOfCotAndCscRewritingAtAnyRealInnerOrder.body rubi04_07_05Rule073FunctionTimesPowerOfSumOfCotAndCscRewritingAtAnyRealInnerOrder.result rubi04_07_05Rule073FunctionTimesPowerOfSumOfCotAndCscRewritingAtAnyRealInnerOrder.integrals := by
  let I := FieldInterpretation.real.withHeadInterpretation E
  let P := PowerExtension.realWithHeads E
  let L := InterpretationLaws.realWithHeads E
  refine L.reduction_holds (derivative% rubi04_07_05Rule073FunctionTimesPowerOfSumOfCotAndCscRewritingAtAnyRealInnerOrder) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_05Rule073FunctionTimesPowerOfSumOfCotAndCscRewritingAtAnyRealInnerOrder, rubi04_07_05Rule073FunctionTimesPowerOfSumOfCotAndCscRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "a" = a, env "b" = b, env "n" = n, env "p" = p at *
  generalize I.ext.fn "u" [x] = u at *
  obtain ⟨k, rfl⟩ := hc
  have heq : I.fn .cot (c+d*x) = I.cos (c+d*x) * (I.fn .csc (c+d*x)) := by
    rw [L.fn.cot_eq, L.fn.csc_eq]
  have ht : P.powDefined (I.cos (c+d*x) * (I.fn .csc (c+d*x))) n := by rw [← heq]; exact hF.2.1.1.2
  have hw : P.powDefined (I.fn .csc (c+d*x)) n := hF.2.1.2.2
  have hp : P.powDefined (a * (I.cos (c+d*x) * (I.fn .csc (c+d*x))) ^ n + b * (I.fn .csc (c+d*x)) ^ n) (k : ℝ) := by
    rw [← heq]
    exact hF.2.2
  obtain ⟨h₁, h₂, h₃, he⟩ := factor_real_trig_sum k ht hw hp
  rw [← heq] at he
  refine ⟨by tauto, ?_⟩
  rw [mul_assoc]
  congr 1
  exact he.symm

theorem rubi04_07_05Rule073FunctionTimesPowerOfSumOfCotAndCscRewritingAtAnyRealInnerOrder_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule073FunctionTimesPowerOfSumOfCotAndCscRewritingAtAnyRealInnerOrder.heads rubi04_07_05Rule073FunctionTimesPowerOfSumOfCotAndCscRewritingAtAnyRealInnerOrder .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule073FunctionTimesPowerOfSumOfCotAndCscRewritingAtAnyRealInnerOrder.heads], fun E _ => rubi04_07_05Rule073FunctionTimesPowerOfSumOfCotAndCscRewritingAtAnyRealInnerOrder_holds_with_heads E⟩


end OSR.Rubi
