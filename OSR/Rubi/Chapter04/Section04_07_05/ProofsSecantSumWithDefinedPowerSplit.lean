module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_07_05.StatedRules001To085
public import OSR.Toolkit.RealPowers
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section
set_option linter.unusedSimpArgs false

/-! # Factoring the real powers in a tangent–secant sum

The source already forces a positive secant when the inner order is not
integral. At even inner order the sign of the secant drops out precisely
when the combined order is also even.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- The two positive powers make the flattened power of a signed base agree
with the power of the positive factor. -/
theorem Section04_07_05.flatten_positive_power {w n p : ℝ}
    (hn : RealPowerIsDefined w n) (hw : 0 < w ^ n)
    (hnp : RealPowerIsDefined w (n * p)) (hwp : 0 < w ^ (n * p)) :
    (w ^ n) ^ p = w ^ (n * p) := by
  have hw0 : w ≠ 0 := hn.ne_zero
  by_cases hpos : 0 < w
  · exact (Real.rpow_mul hpos.le n p).symm
  refine hn.rpow_rpow_of_rpow_pos hw (fun _ _ _ => ?_) |>.2
  have hneg : w < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hw0
  obtain ⟨i, hi⟩ := hnp.exists_int_of_not_pos hpos
  refine ⟨i, hi, ?_⟩
  by_contra he
  rw [hi, RealPowerIsDefined.rpow_odd_of_neg_base hneg (Int.not_even_iff_odd.1 he)] at hwp
  linarith [Real.rpow_pos_of_pos (neg_pos.mpr hneg) (i : ℝ)]

private theorem split_trig_base {v w n : ℝ} (ht : RealPowerIsDefined (v*w) n)
    (hw : RealPowerIsDefined w n) : RealPowerIsDefined v n ∧ (v*w)^n = v^n*w^n := by
  have hv0 := left_ne_zero_of_mul ht.ne_zero
  by_cases h : ∃ j : ℤ, n = j
  · obtain ⟨j, rfl⟩ := h
    exact ⟨.inr ⟨hv0, j, rfl⟩, by simp only [Real.rpow_intCast, mul_zpow]⟩
  · have hw1 := hw.pos h
    have hv1 := pos_of_mul_pos_left (ht.pos h) hw1.le
    exact ⟨.inl hv1, Real.mul_rpow hv1.le hw1.le⟩

private theorem factor_on_positive_power_chart {a b v w n p : ℝ}
    (ht : RealPowerIsDefined (v*w) n) (hw : RealPowerIsDefined w n)
    (hp : RealPowerIsDefined (a * (v*w)^n + b*w^n) p)
    (hW : 0 < w^n) (hWP : RealPowerIsDefined w (n*p)) (hWp : 0 < w^(n*p)) :
    RealPowerIsDefined v n ∧ RealPowerIsDefined (b + a*v^n) p ∧
      (a*(v*w)^n + b*w^n) ^ p = w^(n*p) * (b+a*v^n)^p := by
  obtain ⟨hv, split⟩ := split_trig_base ht hw
  have main : a * (v*w)^n + b*w^n = w^n * (b+a*v^n) := by rw [split]; ring
  rw [main] at hp ⊢
  obtain ⟨hd, he⟩ := hp.const_mul (.inr hW)
  exact ⟨hv, hd, he.trans (by rw [Section04_07_05.flatten_positive_power hw hW hWP hWp])⟩

/-- At a nonintegral outer order the two positive-power tests are necessary
as well as sufficient for the literal split at a source point. -/
theorem Section04_07_05.trig_sum_split_iff {a b v w n p : ℝ}
    (ht : RealPowerIsDefined (v*w) n) (hw : RealPowerIsDefined w n)
    (hp : RealPowerIsDefined (a * (v*w)^n + b*w^n) p) (hnp : ¬ ∃ k : ℤ, p = k) :
    (RealPowerIsDefined w (n*p) ∧ RealPowerIsDefined (b+a*v^n) p ∧
      (a*(v*w)^n + b*w^n)^p = w^(n*p) * (b+a*v^n)^p) ↔
    0 < w^n ∧ RealPowerIsDefined w (n*p) ∧ 0 < w^(n*p) := by
  constructor
  · rintro ⟨hD, hR, he⟩
    have hP := hp.pos hnp
    have hQ := hR.pos hnp
    have h := (split_trig_base ht hw).2
    have hM : a * (v*w)^n + b*w^n = w^n * (b+a*v^n) := by rw [h]; ring
    rw [hM] at hP
    have hprod : 0 < w^(n*p) * (b+a*v^n)^p := he ▸ Real.rpow_pos_of_pos (hp.pos hnp) _
    exact ⟨pos_of_mul_pos_left hP hQ.le, hD,
      pos_of_mul_pos_left hprod (Real.rpow_pos_of_pos hQ _).le⟩
  · rintro ⟨hW, hD, hWP⟩
    exact ⟨hD, (factor_on_positive_power_chart ht hw hp hW hD hWP).2⟩

/-- Allow a nonintegral outer power without restricting the sign of the secant. -/
def rubi04_07_05Rule072FunctionTimesPowerOfSumOfTanAndSecRewritingWithDefinedPowerSplit : CalculusRule := { rubi04_07_05Rule072FunctionTimesPowerOfSumOfTanAndSecRewriting with
  id := "integration.rubi04_07_05Rule072FunctionTimesPowerOfSumOfTanAndSecRewritingWithDefinedPowerSplit"
  legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:6"
  conditions := [
    .or (.nint (.var "n")) (.int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))),
    .or (.nint (.var "n")) (.int (.app2 .mul (.app2 .mul (.var "n") (.var "p")) (.pow (.int 2) (.int (-1)))))] }

private theorem positive_even_power {w r : ℝ} (hw : w ≠ 0) (h : ∃ k : ℤ, r = 2 * (k : ℝ)) :
    RealPowerIsDefined w r ∧ 0 < w ^ r := by
  obtain ⟨k, rfl⟩ := h
  have hr : (2 : ℝ) * (k : ℝ) = ((2 * k : ℤ) : ℝ) := by push_cast; rfl
  rw [hr]
  refine ⟨.inr ⟨hw, _, rfl⟩, ?_⟩
  rw [Real.rpow_intCast, zpow_mul]
  exact zpow_pos (by simpa using sq_pos_of_ne_zero hw) _

noncomputable def rubi04_07_05Rule072FunctionTimesPowerOfSumOfTanAndSecRewritingWithDefinedPowerSplit.heads : List HeadSemantics := []

private theorem rubi04_07_05Rule072FunctionTimesPowerOfSumOfTanAndSecRewritingWithDefinedPowerSplit_holds_with_heads (E : HeadInterpretation ℝ) :
    ReductionHoldsForAllExponents (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) "x" rubi04_07_05Rule072FunctionTimesPowerOfSumOfTanAndSecRewritingWithDefinedPowerSplit.conditions rubi04_07_05Rule072FunctionTimesPowerOfSumOfTanAndSecRewritingWithDefinedPowerSplit.body rubi04_07_05Rule072FunctionTimesPowerOfSumOfTanAndSecRewritingWithDefinedPowerSplit.result rubi04_07_05Rule072FunctionTimesPowerOfSumOfTanAndSecRewritingWithDefinedPowerSplit.integrals := by
  let I := FieldInterpretation.real.withHeadInterpretation E
  let P := PowerExtension.realWithHeads E
  let L := InterpretationLaws.realWithHeads E
  refine L.reduction_holds (derivative% rubi04_07_05Rule072FunctionTimesPowerOfSumOfTanAndSecRewritingWithDefinedPowerSplit) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_05Rule072FunctionTimesPowerOfSumOfTanAndSecRewritingWithDefinedPowerSplit, rubi04_07_05Rule072FunctionTimesPowerOfSumOfTanAndSecRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil] at hc hF ⊢
  obtain ⟨hn, hnp⟩ := hc
  generalize env "c" = c, env "d" = d, env "a" = a, env "b" = b, env "n" = n, env "p" = p at *
  generalize I.ext.fn "u" [x] = u at *
  have heq : I.tan (c+d*x) = I.sin (c+d*x) * (I.fn .sec (c+d*x)) := by
    rw [L.fn.tan_eq, L.fn.sec_eq]
  have ht : P.powDefined (I.sin (c+d*x) * (I.fn .sec (c+d*x))) n := by rw [← heq]; exact hF.2.1.1.2
  have hw : P.powDefined (I.fn .sec (c+d*x)) n := hF.2.1.2.2
  have hp : P.powDefined (a * (I.sin (c+d*x) * (I.fn .sec (c+d*x))) ^ n + b * (I.fn .sec (c+d*x)) ^ n) p := by
    rw [← heq]
    exact hF.2.2
  have even_of_test (r : ℝ) (hr : ∃ k : ℤ, r * (2 : ℝ)⁻¹ = k) :
      ∃ k : ℤ, r = 2 * (k : ℝ) := by
    obtain ⟨k, hk⟩ := hr
    refine ⟨k, ?_⟩
    linarith
  have hW : 0 < (I.fn .sec (c+d*x)) ^ n := by
    rcases hn with hn | he
    · exact Real.rpow_pos_of_pos (RealPowerIsDefined.pos hw hn) _
    · exact (positive_even_power (RealPowerIsDefined.ne_zero hw) (even_of_test _ he)).2
  have ⟨h₁, hWp⟩ : RealPowerIsDefined (I.fn .sec (c+d*x)) (n*p) ∧ 0 < (I.fn .sec (c+d*x)) ^ (n*p) := by
    rcases hnp with hn | he
    · have hpos := RealPowerIsDefined.pos hw hn
      exact ⟨.inl hpos, Real.rpow_pos_of_pos hpos _⟩
    · exact positive_even_power (RealPowerIsDefined.ne_zero hw) (even_of_test _ he)
  obtain ⟨h₂, h₃, he⟩ := factor_on_positive_power_chart ht hw hp hW h₁ hWp
  rw [← heq] at he
  refine ⟨by tauto, ?_⟩
  rw [mul_assoc]
  congr 1
  exact he.symm

theorem rubi04_07_05Rule072FunctionTimesPowerOfSumOfTanAndSecRewritingWithDefinedPowerSplit_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule072FunctionTimesPowerOfSumOfTanAndSecRewritingWithDefinedPowerSplit.heads rubi04_07_05Rule072FunctionTimesPowerOfSumOfTanAndSecRewritingWithDefinedPowerSplit .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule072FunctionTimesPowerOfSumOfTanAndSecRewritingWithDefinedPowerSplit.heads], fun E _ => rubi04_07_05Rule072FunctionTimesPowerOfSumOfTanAndSecRewritingWithDefinedPowerSplit_holds_with_heads E⟩


/-- At c = π/4, n = 4 and p = 1/2, the new conditions and source are inhabited. -/
private theorem secant_sum_defined_split_instance :
    let E : HeadInterpretation ℝ := { HeadInterpretation.none with fn := fun _ _ => 1, fnDefined := fun _ _ => True }
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let r := rubi04_07_05Rule072FunctionTimesPowerOfSumOfTanAndSecRewritingWithDefinedPowerSplit
    let env : String → ℝ := fun v => if v = "x" then 0 else if v = "c" then Real.pi/4
      else if v = "n" then 4 else if v = "p" then 1/2 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧ DefinedWithPowers I P env r.body := by
  have hc := Real.cos_pos_of_mem_Ioo (x := Real.pi / 4) (by constructor <;> linarith [Real.pi_pos])
  norm_num [rubi04_07_05Rule072FunctionTimesPowerOfSumOfTanAndSecRewritingWithDefinedPowerSplit,
    rubi04_07_05Rule072FunctionTimesPowerOfSumOfTanAndSecRewriting,
    ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers,
    pow_defined_iff_real, realWithHeads_pow, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
    RealPowerIsDefined, Real.tan_pi_div_four, hc.ne', Real.rpow_neg_one, Real.rpow_natCast,
    intValue?_eq_some_iff, RealFunctions.sec, inv_pos.mpr hc]
  exact Or.inl (by positivity)

end OSR.Rubi
