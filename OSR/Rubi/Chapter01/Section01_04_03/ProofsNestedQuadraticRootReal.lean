module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_04_03.ProofsRules029To031WithSqrtOfSumWithSqrtQuadraticBinomial
public import OSR.Toolkit.RuleApplicability
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.NormNum.RealSqrt
import OSR.FractionalPower.LiteralPowers
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.NestedQuadraticRootsReal

@[expose] public section
noncomputable section

/-! # The real nested root of §1.4.3 #29

The printed divisions by the outer root miss its zero at the center. If
`-a/b` is positive, remove the center singularity without removing the point. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

local notation "original" => rubi01_04_03Rule029SqrtOfLinearInSqrtQuadraticBinomialClosedForm

private theorem nested_rules_conds (v : String → ℝ) :
    (∀ c ∈ rubi01_04_03Rule029SqrtOfLinearInSqrtQuadraticBinomialClosedFormCopyFrom01_03_03.conditions, ConditionHoldsWithPowers .real PowerExtension.real v c) ↔
      v "a" ^ 2 = v "b" ^ 2 * v "c" ∧ v "a" ≠ 0 ∧ v "b" ≠ 0 ∧ v "c" ≠ 0 ∧ v "d" ≠ 0 := by
  simp [rubi01_04_03Rule029SqrtOfLinearInSqrtQuadraticBinomialClosedFormCopyFrom01_03_03, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.real,
    PowerExtension.real, Real.rpow_two, sub_eq_zero, ← sub_eq_add_neg, mul_assoc, intValue_real_two]

private theorem nested_body_real (v : String → ℝ) (x : ℝ) :
    (DefinedWithPowers .real PowerExtension.real (Function.update v "x" x) rubi01_04_03Rule029SqrtOfLinearInSqrtQuadraticBinomialClosedFormCopyFrom01_03_03.body ↔
      0 ≤ v "c" + v "d" * x ^ 2 ∧ 0 ≤ v "a" + v "b" * nestedS (v "c") (v "d") x) ∧
    evalWithPowers .real PowerExtension.real (Function.update v "x" x) rubi01_04_03Rule029SqrtOfLinearInSqrtQuadraticBinomialClosedFormCopyFrom01_03_03.body =
      nestedR (v "a") (v "b") (v "c") (v "d") x := by
  norm_num [rubi01_04_03Rule029SqrtOfLinearInSqrtQuadraticBinomialClosedFormCopyFrom01_03_03, DefinedWithPowers, evalWithPowers, FieldInterpretation.real,
    PowerExtension.real, nestedS, nestedR, Real.rpow_two, intValue_real_two]

def nestedSExpr : Expr := .app2 .root (.app2 .add (.var "c")
  (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.int 2)

def nestedS0Expr : Expr := .app2 .div (.app1 .neg (.var "a")) (.var "b")

def nestedRegularizedExpr : Expr :=
  let A := Expr.app2 .add; let M := Expr.app2 .mul; let D := Expr.app2 .div
  let K := A nestedSExpr nestedS0Expr
  M (M (M (D (.int 2) (.int 3)) (.var "x")) rubi01_04_03Rule029SqrtOfLinearInSqrtQuadraticBinomialClosedFormCopyFrom01_03_03.body)
    (A (.int 1) (D (.var "a") (M (M (.var "b") K)
      (A (.int 1) (.app2 .root (D (M (.int 2) nestedS0Expr) K) (.int 2))))))

def nestedOrdinaryExpr : Expr :=
  let M := Expr.app2 .mul; let D := Expr.app2 .div
  M (D (.int 2) (.int 3)) (.app2 .add (M (.var "x") rubi01_04_03Rule029SqrtOfLinearInSqrtQuadraticBinomialClosedFormCopyFrom01_03_03.body) (M (.var "a") (D (.var "x") rubi01_04_03Rule029SqrtOfLinearInSqrtQuadraticBinomialClosedFormCopyFrom01_03_03.body)))

def nestedRealGuard (cancel : Bool) : Condition :=
  if cancel then .gt nestedS0Expr (.int 0) else .gt (.int 0) nestedS0Expr

def nestedRealVariant (r : CalculusRule) (cancel : Bool) : CalculusRule :=
  { r with id := r.id ++ (if cancel then "RealAtCenter" else "RealNonvanishingRoot")
           conditions := r.conditions ++ [nestedRealGuard cancel]
           result := if cancel then nestedRegularizedExpr else nestedOrdinaryExpr }

private theorem nested_read_guard (cancel : Bool) (v : String → ℝ) :
    ConditionHoldsWithPowers .real PowerExtension.real v (nestedRealGuard cancel) ↔
    v "b" ≠ 0 ∧ if cancel then 0 < -v "a" / v "b" else -v "a" / v "b" < 0 := by
  cases cancel <;> simp [nestedRealGuard, nestedS0Expr, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.real]

private theorem nested_regularized_expr (v : String → ℝ) (x : ℝ) (hb : v "b" ≠ 0) (hs₀ : 0 < -v "a" / v "b")
    (hF : 0 ≤ v "c" + v "d" * x ^ 2 ∧ 0 ≤ v "a" + v "b" * nestedS (v "c") (v "d") x) :
    DefinedWithPowers .real PowerExtension.real (Function.update v "x" x) nestedRegularizedExpr ∧
    evalWithPowers .real PowerExtension.real (Function.update v "x" x) nestedRegularizedExpr =
      nestedRootRegularized (v "a") (v "b") (v "c") (v "d") x := by
  have hB := (nested_body_real v x).1.mpr hF
  have hK : 0 < nestedS (v "c") (v "d") x + -v "a" / v "b" :=
    add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) hs₀
  have hT := div_pos (by positivity : 0 < 2 * (-v "a" / v "b")) hK
  have hD : v "b" * (nestedS (v "c") (v "d") x + -v "a" / v "b") *
      (1 + Real.sqrt (2 * (-v "a" / v "b") / (nestedS (v "c") (v "d") x + -v "a" / v "b"))) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hb hK.ne') (by positivity)
  have hv := (nested_body_real v x).2
  simp only [PowerExtension.real] at hB hv
  norm_num [nestedRegularizedExpr, nestedSExpr, nestedS0Expr, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.real, PowerExtension.real, Real.rpow_two, intValue_real_two, hB,
    nestedRootRegularized, hv, nestedS, hF.1, hb] at *
  simp_all [hT.le, hK.ne']

private theorem nested_holds_real (cancel : Bool) : (nestedRealVariant rubi01_04_03Rule029SqrtOfLinearInSqrtQuadraticBinomialClosedFormCopyFrom01_03_03 cancel).HoldsOffAllCuts .real := by
  show AntiderivativeHoldsForAllExponents .real PowerExtension.real "x" (rubi01_04_03Rule029SqrtOfLinearInSqrtQuadraticBinomialClosedFormCopyFrom01_03_03.conditions ++ [nestedRealGuard cancel])
    rubi01_04_03Rule029SqrtOfLinearInSqrtQuadraticBinomialClosedFormCopyFrom01_03_03.body (if cancel then nestedRegularizedExpr else nestedOrdinaryExpr)
  intro v hc t hF
  obtain ⟨he, ha, hb, hc0, hd⟩ := (nested_rules_conds v).mp (fun c hm => hc c (List.mem_append_left _ hm))
  have hs := (nested_read_guard cancel v).mp (hc _ (List.mem_append_right _ (List.mem_singleton_self _))) |>.2
  have hF' := hF.mono fun x hx => (nested_body_real v x).1.mp hx
  let S := nestedS (v "c") (v "d")
  let R := nestedR (v "a") (v "b") (v "c") (v "d")
  have hP := nested_quadratic_inner_pos hc0 hd (hF'.mono fun _ hx => hx.1)
  cases cancel
  · have houter (x : ℝ) (hx : 0 ≤ v "a" + v "b" * S x) : 0 < v "a" + v "b" * S x := by
      refine lt_of_le_of_ne hx fun hh => ?_
      have hneg : S x = -v "a" / v "b" := by rw [eq_div_iff hb]; dsimp [S] at hh ⊢; linarith [hh.symm]
      exact (not_lt_of_ge (Real.sqrt_nonneg _)) (hneg ▸ hs)
    refine ⟨(hF.and hF').mono fun x hx => ?_, ?_⟩
    · have hR0 : R x ≠ 0 := (Real.sqrt_pos.2 (houter x hx.2.2)).ne'
      norm_num [nestedOrdinaryExpr, DefinedWithPowers, evalWithPowers, FieldInterpretation.real,
        hx.1, (nested_body_real v x).2, hR0, R] at *
    · have hU := houter t hF'.self_of_nhds.2
      have hD := hasDerivAt_nested_quadratic_root_ratio (S := S) (R := R) (x := t) he (Real.sq_sqrt hP.le) (Real.sq_sqrt hU.le)
        (Real.sqrt_pos.2 hP).ne' (Real.sqrt_pos.2 hU).ne' (hasDerivAt_nestedR hP hU)
      rw [(nested_body_real v t).2]
      simp only [Bool.false_eq_true, ite_false, nestedOrdinaryExpr, evalWithPowers, (nested_body_real _ _).2]
      simpa only [FieldInterpretation.real, Function.update_self, Function.update_of_ne (by decide : "a" ≠ "x"),
        Int.cast_ofNat] using hD
  · have hbd := nested_root_cancel_sign hb hd he hs hF'
    have hdata := hF'.mono fun x hx => nested_regularized_expr v x hb hs hx
    refine ⟨hdata.mono fun _ hx => hx.1, ?_⟩
    rw [(nested_body_real v t).2]
    exact (nested_root_regularized_deriv hb he hs hbd hP).congr_of_eventuallyEq (hdata.mono fun _ hx => hx.2)

private theorem nested_original_conditions (v : String → ℝ) :
    (∀ c ∈ rubi01_04_03Rule029SqrtOfLinearInSqrtQuadraticBinomialClosedForm.conditions, ConditionHoldsWithPowers .real PowerExtension.real v c) ↔
      ∀ c ∈ rubi01_04_03Rule029SqrtOfLinearInSqrtQuadraticBinomialClosedFormCopyFrom01_03_03.conditions, ConditionHoldsWithPowers .real PowerExtension.real v c := by
  rw [nested_rules_conds v]
  simp [rubi01_04_03Rule029SqrtOfLinearInSqrtQuadraticBinomialClosedForm, rubi01_04_03Rule029SqrtOfLinearInSqrtQuadraticBinomialClosedFormCopyFrom01_03_03, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.real, PowerExtension.real, Real.rpow_two, intValue_real_two,
    sub_eq_zero, ← sub_eq_add_neg, mul_assoc, and_assoc]
  exact fun _ ha hb hc hd => ⟨ha, hb, hc, hd⟩

private theorem nested_real_variant_original (cancel : Bool) : (nestedRealVariant rubi01_04_03Rule029SqrtOfLinearInSqrtQuadraticBinomialClosedForm cancel).HoldsOffAllCuts .real := by
  show AntiderivativeHoldsForAllExponents .real PowerExtension.real "x"
    (rubi01_04_03Rule029SqrtOfLinearInSqrtQuadraticBinomialClosedForm.conditions ++ [nestedRealGuard cancel]) rubi01_04_03Rule029SqrtOfLinearInSqrtQuadraticBinomialClosedFormCopyFrom01_03_03.body
      (if cancel then nestedRegularizedExpr else nestedOrdinaryExpr)
  intro v hc t ht
  exact nested_holds_real cancel v (fun c hm => by
    rcases List.mem_append.1 hm with h | h
    · exact (nested_original_conditions v).1 (fun c hc' => hc c (List.mem_append_left _ hc')) c h
    · exact hc c (List.mem_append_right _ h)) t ht

/-- The center is in the real source domain for either sign of the chosen coefficient. -/
def nestedRealSample (cancel : Bool) (s : String) : ℝ := if s = "a" ∧ cancel then -1 else 1

private theorem nested_sample_body (cancel : Bool) (x : ℝ) :
    DefinedWithPowers .real PowerExtension.real (Function.update (nestedRealSample cancel) "x" x) rubi01_04_03Rule029SqrtOfLinearInSqrtQuadraticBinomialClosedFormCopyFrom01_03_03.body := by
  apply (nested_body_real _ _).1.mpr
  have hs : (1 : ℝ) ≤ Real.sqrt (1 + x ^ 2) := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (le_add_of_nonneg_right (a := (1 : ℝ)) (sq_nonneg x))
  cases cancel <;> norm_num [nestedRealSample, nestedS] <;> constructor <;> linarith [sq_nonneg x]

private theorem nested_sample_conds (cancel : Bool) :
    ∀ c ∈ rubi01_04_03Rule029SqrtOfLinearInSqrtQuadraticBinomialClosedFormCopyFrom01_03_03.conditions, ConditionHoldsWithPowers .real PowerExtension.real (nestedRealSample cancel) c := by
  apply (nested_rules_conds _).mpr
  cases cancel <;> norm_num [nestedRealSample]

private theorem nested_sample_guard (cancel : Bool) :
    ConditionHoldsWithPowers .real PowerExtension.real (nestedRealSample cancel) (nestedRealGuard cancel) := by
  apply (nested_read_guard _ _).mpr
  cases cancel <;> norm_num [nestedRealSample]

private theorem nested_applies_real (useCopy cancel : Bool) :
    RealRuleAppliesAt (nestedRealVariant (if useCopy then rubi01_04_03Rule029SqrtOfLinearInSqrtQuadraticBinomialClosedFormCopyFrom01_03_03
      else rubi01_04_03Rule029SqrtOfLinearInSqrtQuadraticBinomialClosedForm) cancel) (nestedRealSample cancel) 0 := by
  let r := if useCopy then rubi01_04_03Rule029SqrtOfLinearInSqrtQuadraticBinomialClosedFormCopyFrom01_03_03 else rubi01_04_03Rule029SqrtOfLinearInSqrtQuadraticBinomialClosedForm
  have hr : r.body = rubi01_04_03Rule029SqrtOfLinearInSqrtQuadraticBinomialClosedFormCopyFrom01_03_03.body := by cases useCopy <;> rfl
  refine ⟨?_, Filter.Eventually.of_forall fun x => ?_⟩
  · intro c hc
    cases useCopy <;> cases cancel <;> simp [nestedRealVariant, nestedRealGuard, nestedS0Expr,
      rubi01_04_03Rule029SqrtOfLinearInSqrtQuadraticBinomialClosedForm, rubi01_04_03Rule029SqrtOfLinearInSqrtQuadraticBinomialClosedFormCopyFrom01_03_03] at hc <;>
      (repeat' rcases hc with hc | hc) <;> norm_num [Condition.Holds, Defined, eval, FieldInterpretation.real,
        nestedRealSample, zpow_natCast, intValue_real_two]
  · change Defined .real (Function.update (nestedRealSample cancel) "x" x) r.body
    rw [hr]
    exact (evalWithPowers_eq_and_definedWithPowers_iff_of_hasOnlyIntegerLiteralExponents PowerDerivativeLaws.real _
      (e := rubi01_04_03Rule029SqrtOfLinearInSqrtQuadraticBinomialClosedFormCopyFrom01_03_03.body) rfl).2.1.mp (nested_sample_body cancel x)

private theorem nested_refute_real (useCopy : Bool) :
    ¬ (if useCopy then rubi01_04_03Rule029SqrtOfLinearInSqrtQuadraticBinomialClosedFormCopyFrom01_03_03 else rubi01_04_03Rule029SqrtOfLinearInSqrtQuadraticBinomialClosedForm).HoldsOffAllCuts .real := by
  let v := nestedRealSample true
  have bad : ¬ DefinedWithPowers .real PowerExtension.real (Function.update v "x" 0) rubi01_04_03Rule029SqrtOfLinearInSqrtQuadraticBinomialClosedFormCopyFrom01_03_03.result := by
    intro h
    have H := h.2.2.2
    norm_num [evalWithPowers, FieldInterpretation.real, PowerExtension.real, v, nestedRealSample, Real.rpow_two] at H
  cases useCopy
  · apply not_antiderivativeHoldsForAllExponents_of_result_not_defined v 0
    · exact (nested_original_conditions v).2 (nested_sample_conds true)
    · exact Filter.Eventually.of_forall (nested_sample_body true)
    · exact bad
  · exact not_antiderivativeHoldsForAllExponents_of_result_not_defined v 0 (nested_sample_conds true)
      (Filter.Eventually.of_forall (nested_sample_body true)) bad

/-- At `a=-1`, `b=c=d=1`, `x=0`, the source is defined on a neighborhood but the result divides by zero. -/
theorem rubi01_04_03Rule029SqrtOfLinearInSqrtQuadraticBinomialClosedForm_not_holds_real :
    ¬ rubi01_04_03Rule029SqrtOfLinearInSqrtQuadraticBinomialClosedForm.HoldsForAllExponents .real := OSR.Calculus.CalculusRule.HoldsForAllExponents.not_of_off_all_cuts_real <| nested_refute_real false

def rubi01_04_03Rule029SqrtOfLinearInSqrtQuadraticBinomialClosedFormRealAtCenter : CalculusRule :=
  nestedRealVariant rubi01_04_03Rule029SqrtOfLinearInSqrtQuadraticBinomialClosedForm true

theorem rubi01_04_03Rule029SqrtOfLinearInSqrtQuadraticBinomialClosedFormRealAtCenter_holds_real :
    rubi01_04_03Rule029SqrtOfLinearInSqrtQuadraticBinomialClosedFormRealAtCenter.HoldsForAllExponents .real := .of_off_all_cuts_real <| nested_real_variant_original true

theorem rubi01_04_03Rule029SqrtOfLinearInSqrtQuadraticBinomialClosedFormRealAtCenter_applies_real :
    RealRuleAppliesAt rubi01_04_03Rule029SqrtOfLinearInSqrtQuadraticBinomialClosedFormRealAtCenter (nestedRealSample true) 0 := nested_applies_real false true

def rubi01_04_03Rule029SqrtOfLinearInSqrtQuadraticBinomialClosedFormRealNonvanishingRoot : CalculusRule :=
  nestedRealVariant rubi01_04_03Rule029SqrtOfLinearInSqrtQuadraticBinomialClosedForm false

theorem rubi01_04_03Rule029SqrtOfLinearInSqrtQuadraticBinomialClosedFormRealNonvanishingRoot_holds_real :
    rubi01_04_03Rule029SqrtOfLinearInSqrtQuadraticBinomialClosedFormRealNonvanishingRoot.HoldsForAllExponents .real := .of_off_all_cuts_real <| nested_real_variant_original false

theorem rubi01_04_03Rule029SqrtOfLinearInSqrtQuadraticBinomialClosedFormRealNonvanishingRoot_applies_real :
    RealRuleAppliesAt rubi01_04_03Rule029SqrtOfLinearInSqrtQuadraticBinomialClosedFormRealNonvanishingRoot (nestedRealSample false) 0 := nested_applies_real false false

/-- At `a=-1`, `b=c=d=1`, `x=0`, the source is defined on a neighborhood but the result divides by zero. -/
theorem rubi01_04_03Rule029SqrtOfLinearInSqrtQuadraticBinomialClosedFormCopyFrom01_03_03_not_holds_real :
    ¬ rubi01_04_03Rule029SqrtOfLinearInSqrtQuadraticBinomialClosedFormCopyFrom01_03_03.HoldsForAllExponents .real := OSR.Calculus.CalculusRule.HoldsForAllExponents.not_of_off_all_cuts_real <| nested_refute_real true

def rubi01_04_03Rule029SqrtOfLinearInSqrtQuadraticBinomialClosedFormCopyFrom01_03_03RealAtCenter : CalculusRule :=
  nestedRealVariant rubi01_04_03Rule029SqrtOfLinearInSqrtQuadraticBinomialClosedFormCopyFrom01_03_03 true

theorem rubi01_04_03Rule029SqrtOfLinearInSqrtQuadraticBinomialClosedFormCopyFrom01_03_03RealAtCenter_holds_real :
    rubi01_04_03Rule029SqrtOfLinearInSqrtQuadraticBinomialClosedFormCopyFrom01_03_03RealAtCenter.HoldsForAllExponents .real := nested_holds_real true

theorem rubi01_04_03Rule029SqrtOfLinearInSqrtQuadraticBinomialClosedFormCopyFrom01_03_03RealAtCenter_applies_real :
    RealRuleAppliesAt rubi01_04_03Rule029SqrtOfLinearInSqrtQuadraticBinomialClosedFormCopyFrom01_03_03RealAtCenter (nestedRealSample true) 0 := nested_applies_real true true

def rubi01_04_03Rule029SqrtOfLinearInSqrtQuadraticBinomialClosedFormCopyFrom01_03_03RealNonvanishingRoot : CalculusRule :=
  nestedRealVariant rubi01_04_03Rule029SqrtOfLinearInSqrtQuadraticBinomialClosedFormCopyFrom01_03_03 false

theorem rubi01_04_03Rule029SqrtOfLinearInSqrtQuadraticBinomialClosedFormCopyFrom01_03_03RealNonvanishingRoot_holds_real :
    rubi01_04_03Rule029SqrtOfLinearInSqrtQuadraticBinomialClosedFormCopyFrom01_03_03RealNonvanishingRoot.HoldsForAllExponents .real := nested_holds_real false

theorem rubi01_04_03Rule029SqrtOfLinearInSqrtQuadraticBinomialClosedFormCopyFrom01_03_03RealNonvanishingRoot_applies_real :
    RealRuleAppliesAt rubi01_04_03Rule029SqrtOfLinearInSqrtQuadraticBinomialClosedFormCopyFrom01_03_03RealNonvanishingRoot (nestedRealSample false) 0 := nested_applies_real true false

end OSR.Rubi
