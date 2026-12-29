module

public import OSR.Toolkit.LinearCombination
import OSR.Toolkit.ConstantFactor
import OSR.Toolkit.RealPowerValues

@[expose] public section

/-! # The real written scale split, with a defined rather than an integral split order

For `u = c v`, the written factor is `c^k u^(m-k)/v^(m-k)`.
On a positive chart no integrality is needed. On a signed chart integral orders
preserve the signs; the nonzero bases follow from the defined source power.
-/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower

/-- The two numerical charts for this split. The equality is for the written
factor, not for a replacement of the negative bases by absolute values. -/
theorem real_scale_split_of_positive_or_integral {c v m k : ℝ}
    (hs : 0 < c ∧ 0 < v ∨ (∃ i : ℤ, m = i) ∧ (∃ j : ℤ, k = j))
    (h : PowerExtension.real.powDefined (c * v) m) :
    PowerExtension.real.powDefined v m ∧
    PowerExtension.real.powDefined c k ∧
    PowerExtension.real.powDefined (c * v) (m - k) ∧
    PowerExtension.real.powDefined v (m - k) ∧
    v ^ (m - k) ≠ 0 ∧
    c ^ k * (c * v) ^ (m - k) * (v ^ (m - k))⁻¹ = c ^ m ∧
    (c * v) ^ m = c ^ m * v ^ m := by
  rcases hs with ⟨hc, hv⟩ | ⟨⟨i, rfl⟩, ⟨j, rfl⟩⟩
  · refine ⟨.inl hv, .inl hc, .inl (mul_pos hc hv), .inl hv,
      (Real.rpow_pos_of_pos hv _).ne', ?_, Real.mul_rpow hc.le hv.le⟩
    rw [Real.mul_rpow hc.le hv.le, ← mul_assoc, mul_inv_cancel_right₀ (Real.rpow_pos_of_pos hv _).ne',
      ← Real.rpow_add hc]
    congr 1
    ring
  · have hn := base_ne_zero_of_pow_defined h
    have hc := left_ne_zero_of_mul hn
    have hv := right_ne_zero_of_mul hn
    rw [← Int.cast_sub]
    refine ⟨.inr ⟨hv, i, rfl⟩, .inr ⟨hc, j, rfl⟩, .inr ⟨hn, i-j, rfl⟩,
      .inr ⟨hv, i-j, rfl⟩, ?_, ?_, ?_⟩
    · rw [Real.rpow_intCast]
      exact zpow_ne_zero _ hv
    · simp only [Real.rpow_intCast, mul_zpow]
      rw [← mul_assoc, mul_inv_cancel_right₀ (zpow_ne_zero _ hv), ← zpow_add₀ hc]
      congr 1
      omega
    · simp only [Real.rpow_intCast, mul_zpow]

/-- The separate powers in a written scale quotient have the same value as
    the power of the quotient, on their positive or integral chart. -/
theorem real_scale_quotient {a d k : ℝ} (ha : a ≠ 0) (hd : d ≠ 0)
    (hs : (∃ j : ℤ, k = j) ∨ 0 < a ∧ 0 < d) :
    PowerExtension.real.powDefined a k ∧ PowerExtension.real.powDefined d k ∧
      d ^ k ≠ 0 ∧ a ^ k * (d ^ k)⁻¹ = (a * d⁻¹) ^ k := by
  rcases hs with ⟨j, rfl⟩ | ⟨ha', hd'⟩
  · exact ⟨.inr ⟨ha, j, rfl⟩, .inr ⟨hd, j, rfl⟩,
      by rw [Real.rpow_intCast]; exact zpow_ne_zero _ hd,
      by simp only [Real.rpow_intCast, mul_zpow, inv_zpow]⟩
  · exact ⟨.inl ha', .inl hd', (Real.rpow_pos_of_pos hd' _).ne',
      by rw [Real.mul_rpow ha'.le (inv_nonneg.mpr hd'.le), Real.inv_rpow hd'.le]⟩

/-- The largest uniform chart for arbitrary weights: positive scale for a
nonintegral order, or an integral split where the original signed chart works.
Definedness of the split-order function is required, independently of its value. -/
def realArbitraryScaleSplitConditions (scale : String) (chart : Option Condition := none) : List Condition :=
  let m := Expr.var "m"
  let k := Expr.fn "k" (.args [m])
  let pos := Condition.gt (.var scale) (.int 0)
  let order := .or (.int k) (.nint m)
  [.defined k, .or (.int m) pos, chart.elim order (Condition.or order)] ++
    chart.elim [] (fun _ => [.or (.int k) pos])

/-- The printed factor and integrands are unchanged. `W` is an arbitrary
weight and its domain is carried through unchanged. -/
theorem real_arbitrary_scale_split_holds (E : HeadInterpretation ℝ) (scale : String)
    (hs : scale ≠ "x") (hs' : scale ≠ "I1") (W : Expr) (chart : Option Condition)
    (positive : ∀ (env : String → ℝ) (t : ℝ),
      (chart.map (ConditionHolds (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) env)).getD False →
      TermIsDefined (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E)
        (Function.update env "x" t) W → 0 < t) :
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let c := Expr.var scale
    let v := Expr.var "x"
    let u := Expr.app2 .mul c v
    let m := Expr.var "m"
    let k := Expr.fn "k" (.args [m])
    let q := Expr.app2 .add m (.app2 .mul (.int (-1)) k)
    ReductionHoldsForAllExponents I P "x" (realArbitraryScaleSplitConditions scale chart)
      (.app2 .mul (.pow u m) W)
      (.app2 .mul (.app2 .mul (.app2 .mul (.pow c k) (.pow u q)) (.pow (.pow v q) (.int (-1)))) (.var "I1"))
      [("I1", .app2 .mul (.pow v m) W)] := by
  dsimp only
  let L := InterpretationLaws.realWithHeads E
  have point (env : String → ℝ)
      (hc : AllConditionsHold (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E)
        env (realArbitraryScaleSplitConditions scale chart))
      (t : ℝ) (hd : PowerExtension.real.powDefined (env scale * t) (env "m"))
      (hw : TermIsDefined (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E)
        (Function.update env "x" t) W) :
      let k := E.fn "k" [env "m"]
      E.fnDefined "k" [env "m"] ∧ PowerExtension.real.powDefined t (env "m") ∧
      PowerExtension.real.powDefined (env scale) k ∧
      PowerExtension.real.powDefined (env scale * t) (env "m" - k) ∧
      PowerExtension.real.powDefined t (env "m" - k) ∧ t ^ (env "m" - k) ≠ 0 ∧
      env scale ^ k * (env scale * t) ^ (env "m" - k) * (t ^ (env "m" - k))⁻¹ = env scale ^ env "m" ∧
      (env scale * t) ^ env "m" = env scale ^ env "m" * t ^ env "m" := by
    have hc' : E.fnDefined "k" [env "m"] ∧
        ((∃ j : ℤ, env "m" = j) ∨ 0 < env scale) ∧
        (((E.fnDefined "k" [env "m"] ∧ ∃ j : ℤ, E.fn "k" [env "m"] = j) ∨ ¬ ∃ j : ℤ, env "m" = j) ∨
          (chart.map (ConditionHolds (FieldInterpretation.real.withHeadInterpretation E)
            (PowerExtension.realWithHeads E) env)).getD False) ∧
        (chart.isSome = true → (E.fnDefined "k" [env "m"] ∧ ∃ j : ℤ, E.fn "k" [env "m"] = j) ∨ 0 < env scale) := by
      cases chart <;> simp only [realArbitraryScaleSplitConditions, AllConditionsHold, ConditionHolds,
        ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers,
        evalArgumentsWithPowers, TermIsDefined, exprValue, FieldInterpretation.withHeadInterpretation,
        FieldInterpretation.real, Option.elim, Option.map, Option.getD, true_and, and_true, Int.cast_zero,
        or_false, List.cons_append, List.nil_append, Option.isSome, Bool.false_eq_true, not_false_eq_true, false_implies, true_implies] at hc ⊢ <;> exact hc
    have h : 0 < env scale ∧ 0 < t ∨ (∃ i : ℤ, env "m" = i) ∧ (∃ j : ℤ, E.fn "k" [env "m"] = j) := by
      by_cases hm : ∃ i : ℤ, env "m" = i
      · rcases hc'.2.2.1 with (hk | hni) | hExtra
        · exact .inr ⟨hm, hk.2⟩
        · exact (hni hm).elim
        · have ht := positive env t hExtra hw
          have hsome : chart.isSome = true := by cases chart <;> simp_all
          rcases hc'.2.2.2 hsome with hk | hp
          · exact .inr ⟨hm, hk.2⟩
          · exact .inl ⟨hp, ht⟩
      · have hp := hc'.2.1.resolve_left hm
        exact .inl ⟨hp, pos_of_mul_pos_right (hd.resolve_right fun h => hm h.2) hp.le⟩
    exact ⟨hc'.1, real_scale_split_of_positive_or_integral h hd⟩
  refine L.reduction_holds_of_constant_quotient ?_ ?_ ?_
  · simp [containsNoIntegral, Expr.varList, hs', Ne.symm hs']
  · intro env hc t hsrc
    simp only [TermIsDefined, exprValue, Expr.closed, Function.update_self, Function.update_of_ne hs,
      Function.update_of_ne (by decide : "m" ≠ "x"), Bool.false_eq_true, false_and, false_or, true_and] at hsrc
    obtain ⟨hk, hv, hd, huq, hvq, hv0, heq, hmul⟩ := point env hc t hsrc.1 hsrc.2
    simp only [AllIntegrandsDefined, TermIsDefined, exprValue, Expr.closed, DefinedWithPowers,
      DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, Function.update_self,
      Function.update_of_ne hs, Function.update_of_ne (by decide : "m" ≠ "x"),
      FieldInterpretation.withHeadInterpretation, Bool.false_eq_true, Bool.false_and, Bool.true_and, false_and, false_or, true_and, and_true,
      Int.cast_neg, Int.cast_one, neg_one_mul, ← sub_eq_add_neg, zpow_neg_one, Int.reduceLT]
    refine ⟨⟨hv, hsrc.2⟩, ⟨⟨⟨hk, hd⟩, ⟨hk, huq⟩⟩, ⟨⟨hk, hvq⟩, fun _ => hv0⟩⟩, ?_⟩
    change (_ ^ _ * _ ^ _ * (_ ^ _)⁻¹) * (_ ^ _ * _) = _ ^ _ * _
    rw [heq, hmul, mul_assoc]
  · intro env hc t w ht hw
    simp only [TermIsDefined, exprValue, Expr.closed, Function.update_self, Function.update_of_ne hs,
      Function.update_of_ne (by decide : "m" ≠ "x"), Bool.false_eq_true, false_and, false_or, true_and] at ht hw
    have h := (point env hc t ht.1 ht.2).2.2.2.2.2.2.1
    have h' := (point env hc w hw.1 hw.2).2.2.2.2.2.2.1
    simp only [exprValue, evalWithPowers, evalArgumentsWithPowers, FieldInterpretation.withHeadInterpretation,
      Function.update_of_ne hs, Function.update_of_ne (by decide : "m" ≠ "x"), Function.update_self,
      Int.cast_neg, Int.cast_one, neg_one_mul, ← sub_eq_add_neg, zpow_neg_one]
    exact h.trans h'.symm


/-- On the source chart of `u^q * (u*v)^p`, the real split is defined precisely
when `p` is integral or `u` is positive. In particular a nonintegral `q`
already forces the positive branch without a separate sign test. -/
theorem real_pow_split_iff {u v p q : ℝ}
    (hu : PowerExtension.real.powDefined u q) (hprod : PowerExtension.real.powDefined (u * v) p) :
    (PowerExtension.real.powDefined u (p + q) ∧ PowerExtension.real.powDefined v p ∧
      u ^ (p + q) * v ^ p = u ^ q * (u * v) ^ p) ↔ (∃ j : ℤ, p = j) ∨ 0 < u := by
  change (0 < u ∨ u ≠ 0 ∧ ∃ j : ℤ, q = j) at hu
  change (0 < u * v ∨ u * v ≠ 0 ∧ ∃ j : ℤ, p = j) at hprod
  have hu0 := hu.elim ne_of_gt And.left
  have huv0 := hprod.elim ne_of_gt And.left
  have hv0 := right_ne_zero_of_mul huv0
  constructor
  · intro h
    by_cases hp : ∃ j : ℤ, p = j
    · exact .inl hp
    · have hv : 0 < v := h.2.1.resolve_right (fun h => hp h.2)
      exact .inr (pos_of_mul_pos_left (hprod.resolve_right (fun h => hp h.2)) hv.le)
  · intro h
    by_cases hp : ∃ j : ℤ, p = j
    · obtain ⟨j, rfl⟩ := hp
      refine ⟨?_, .inr ⟨hv0, j, rfl⟩, ?_⟩
      · rcases hu with h | ⟨h, k, rfl⟩
        · exact .inl h
        · exact .inr ⟨h, j + k, by push_cast; ring⟩
      rw [add_comm (j : ℝ) q, Real.rpow_add_intCast hu0, Real.rpow_intCast, Real.rpow_intCast,
        mul_zpow, mul_assoc]
    · have hup := h.resolve_left hp
      have hv : 0 < v := pos_of_mul_pos_right (hprod.resolve_right (fun h => hp h.2)) hup.le
      exact ⟨.inl hup, .inl hv, by rw [Real.rpow_add hup, Real.mul_rpow hup.le hv.le]; ring⟩
end OSR.Toolkit
