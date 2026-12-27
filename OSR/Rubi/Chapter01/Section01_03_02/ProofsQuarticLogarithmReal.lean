module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_03_02.StatedRules001To015
public import OSR.Toolkit.QuarticLogarithmReal
public import OSR.Toolkit.RuleApplicability
import OSR.FractionalPower.LiteralPowers
import OSR.Toolkit.IntegerLiterals

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Set Topology

attribute [local simp] intValue_neg_one intValue_two intValue_three intValue_four intValue_five intValue_six intValue_eight

/-- The same real derivative works after scaling the integration variable,
using the chart selected by the sign of the quartic's leading coefficient. -/
private theorem hasDerivAt_quartic_log_scaled_real {e r x : ℝ} (hr : r ≠ 0) (he : e ≠ 0)
    (h : 0 < e * r ^ 4 * quarticLogQ (x / r)) :
    HasDerivAt (fun t => (if 0 < e then
      Real.log |quarticLogA (t / r) + quarticLogB (t / r) * Real.sqrt (quarticLogQ (t / r))| / 8
      else quarticLogNegativePrimitive (t / r)) / Real.sqrt |e|)
      (x / Real.sqrt (e * r ^ 4 * quarticLogQ (x / r))) x := by
  have hx := (hasDerivAt_id' x).div_const r
  have hr2 : r ^ 2 ≠ 0 := pow_ne_zero _ hr
  have hr4 : 0 < r ^ 4 := pow_pos (sq_pos_of_ne_zero hr) 2 |>.trans_eq (by ring)
  have hs : 0 < Real.sqrt |e| := Real.sqrt_pos.2 (abs_pos.2 he)
  rcases lt_or_gt_of_ne he with hen | hep
  · have hQ : quarticLogQ (x / r) < 0 := by
      by_contra! hQ
      exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hen.le hr4.le) hQ)) h
    have d := ((hasDerivAt_quartic_log_negative_real hQ).comp x hx).div_const (Real.sqrt |e|)
    simp only [ite_eq_right (not_lt_of_ge hen.le)]
    refine d.congr_deriv ?_
    rw [show e * r ^ 4 * quarticLogQ (x / r) = |e| * (r ^ 2) ^ 2 * (-quarticLogQ (x / r)) by rw [abs_of_neg hen]; ring,
      Real.sqrt_mul (mul_nonneg (abs_nonneg e) (sq_nonneg _)), Real.sqrt_mul (abs_nonneg e), Real.sqrt_sq (sq_nonneg r)]
    field_simp [hr, hs.ne', (Real.sqrt_pos.2 (neg_pos.mpr hQ)).ne']
  · have hQ : 0 < quarticLogQ (x / r) := (pos_of_mul_pos_right h (mul_nonneg hep.le hr4.le))
    have d := ((hasDerivAt_quartic_log_real hQ).comp x hx).div_const (Real.sqrt |e|)
    simp only [ite_eq_left hep]
    refine d.congr_deriv ?_
    rw [show e * r ^ 4 * quarticLogQ (x / r) = |e| * (r ^ 2) ^ 2 * quarticLogQ (x / r) by rw [abs_of_pos hep]; ring,
      Real.sqrt_mul (mul_nonneg (abs_nonneg e) (sq_nonneg _)), Real.sqrt_mul (abs_nonneg e), Real.sqrt_sq (sq_nonneg r)]
    field_simp [hr, hs.ne', (Real.sqrt_pos.2 hQ).ne']

/-- The active chart receives the integration variable, and the inactive
chart receives a fixed interior point in its own domain. -/
def quarticLogRealInputs (e t : ℝ) : ℝ × ℝ :=
  let σ := e / |e|
  ((1 + σ) / 2 * t + (1 - σ) / 2, (1 - σ) / 2 * t - (1 + σ) / 2 * 3)

theorem quarticLogRealInputs_pos {e : ℝ} (he : 0 < e) (t : ℝ) :
    quarticLogRealInputs e t = (t, -3) := by
  simp [quarticLogRealInputs, abs_of_pos he, he.ne']

theorem quarticLogRealInputs_neg {e : ℝ} (he : e < 0) (t : ℝ) :
    quarticLogRealInputs e t = (1, t) := by
  simp [quarticLogRealInputs, abs_of_neg he, he.ne]

/-- No artificial holes: both square-root charts and the logarithm factor
are defined throughout the real integrand's domain. -/
theorem quartic_log_real_domain {e t : ℝ} (he : e ≠ 0) (h : 0 < e * quarticLogQ t) :
    let u := (quarticLogRealInputs e t).1
    let v := (quarticLogRealInputs e t).2
    0 < quarticLogQ u ∧
      quarticLogA u + quarticLogB u * Real.sqrt (quarticLogQ u) ≠ 0 ∧
      quarticLogQ (min v (-3)) < 0 ∧ quarticLogQ (max v (-3)) < 0 ∧
      quarticLogNormRoot - quarticLogA (min v (-3)) ≠ 0 ∧
      quarticLogNormRoot + quarticLogA (max v (-3)) ≠ 0 := by
  dsimp only
  let u := (quarticLogRealInputs e t).1
  let v := (quarticLogRealInputs e t).2
  have hQneg : quarticLogQ (-3 : ℝ) < 0 := by norm_num [quarticLogQ]
  have hQpos : 0 < quarticLogQ (1 : ℝ) := by norm_num [quarticLogQ]
  have h1 : 0 < quarticLogQ u := by
    rcases lt_or_gt_of_ne he with hn | hp
    · simpa [u, quarticLogRealInputs_neg hn] using hQpos
    · simpa [u, quarticLogRealInputs_pos hp] using pos_of_mul_pos_right h hp.le
  have h2 : quarticLogQ v < 0 := by
    rcases lt_or_gt_of_ne he with hn | hp
    · simpa [v, quarticLogRealInputs_neg hn] using neg_of_mul_pos_right h hn.le
    · simpa [v, quarticLogRealInputs_pos hp] using hQneg
  obtain ⟨hmin, hmax⟩ : quarticLogQ (min v (-3)) < 0 ∧ quarticLogQ (max v (-3)) < 0 := by
    rcases le_total v (-3) with h | h
    · simpa only [min_eq_left h, max_eq_right h] using And.intro h2 hQneg
    · simpa only [min_eq_right h, max_eq_left h] using And.intro hQneg h2
  refine ⟨h1, ?_, hmin, hmax, (quartic_log_left_denom hmin (min_le_right ..)).ne',
    (quartic_log_right_denom hmax (le_max_right ..)).ne'⟩
  intro hz
  have hm := quartic_log_norm (K := ℝ) u
  let S := Real.sqrt (quarticLogQ u)
  have hs : S ^ 2 = quarticLogQ u := Real.sq_sqrt h1.le
  rw [← hs, show quarticLogA u ^ 2 - S ^ 2 * quarticLogB u ^ 2 =
    (quarticLogA u + quarticLogB u * S) * (quarticLogA u - quarticLogB u * S) by ring, hz, zero_mul] at hm
  norm_num at hm

def quarticLogFullRealPrimitive (e r x : ℝ) : ℝ :=
  let u := (quarticLogRealInputs e (x / r)).1
  let v := (quarticLogRealInputs e (x / r)).2
  (Real.log |quarticLogA u + quarticLogB u * Real.sqrt (quarticLogQ u)| / 8 + quarticLogNegativePrimitive v) /
    Real.sqrt |e|

theorem hasDerivAt_quartic_log_full_real {e r x : ℝ} (hr : r ≠ 0) (he : e ≠ 0)
    (h : 0 < e * r ^ 4 * quarticLogQ (x / r)) :
    HasDerivAt (quarticLogFullRealPrimitive e r) (x / Real.sqrt (e * r ^ 4 * quarticLogQ (x / r))) x := by
  let L := fun y : ℝ => Real.log |quarticLogA y + quarticLogB y * Real.sqrt (quarticLogQ y)| / 8
  have d := hasDerivAt_quartic_log_scaled_real hr he h
  rcases lt_or_gt_of_ne he with hn | hp
  · simp only [ite_eq_right (not_lt_of_ge hn.le)] at d
    refine ((d.const_add (L 1 / Real.sqrt |e|))).congr_of_eventuallyEq (.of_forall fun t => ?_)
    simp only [quarticLogFullRealPrimitive, quarticLogRealInputs_neg hn, L]
    ring
  · simp only [ite_eq_left hp] at d
    refine ((d.add_const (quarticLogNegativePrimitive (-3) / Real.sqrt |e|))).congr_of_eventuallyEq (.of_forall fun t => ?_)
    simp only [quarticLogFullRealPrimitive, quarticLogRealInputs_pos hp]
    ring

def quarticLogQExpr (x : Expr) : Expr :=
  .app2 .sub (.app2 .add (.app2 .add (.pow x (.int 4))
    (.app2 .mul (.int 10) (.pow x (.int 2))))
    (.app2 .mul (.int 96) x))
    (.int 71)

def quarticLogAExpr (x : Expr) : Expr :=
  .app2 .add (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.pow x (.int 8))
    (.app2 .mul (.int 20) (.pow x (.int 6))))
    (.app2 .mul (.int 128) (.pow x (.int 5))))
    (.app2 .mul (.int 54) (.pow x (.int 4))))
    (.app2 .mul (.int 1408) (.pow x (.int 3))))
    (.app2 .mul (.int 3124) (.pow x (.int 2))))
    (.int 10001)

def quarticLogBExpr (x : Expr) : Expr :=
  .app2 .add (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.pow x (.int 6))
    (.app2 .mul (.int 15) (.pow x (.int 4))))
    (.app2 .mul (.int 80) (.pow x (.int 3))))
    (.app2 .mul (.int 27) (.pow x (.int 2))))
    (.app2 .mul (.int 528) x))
    (.int 781)

def quarticLogScaleExpr : Expr :=
  .app2 .div (.app2 .mul (.int 5) (.var "b")) (.app2 .mul (.int 48) (.var "c"))

def quarticLogRealResult : Expr :=
  let e := Expr.var "e"
  let t := Expr.app2 .div (.var "x") quarticLogScaleExpr
  let mul := Expr.app2 .mul
  let add := Expr.app2 .add
  let sub := Expr.app2 .sub
  let div := Expr.app2 .div
  let abs := Expr.app1 .abs
  let sqrt := fun x => Expr.app2 .root x (.int 2)
  let σ := div e (abs e)
  let p := div (add (.int 1) σ) (.int 2)
  let m := div (sub (.int 1) σ) (.int 2)
  let u := add (mul p t) m
  let v := sub (mul m t) (mul p (.int 3))
  let lower := div (sub (sub v (.int 3)) (abs (add v (.int 3)))) (.int 2)
  let upper := div (add (sub v (.int 3)) (abs (add v (.int 3)))) (.int 2)
  let D := sqrt (.int 143327232)
  let J := fun x => mul (quarticLogBExpr x) (sqrt (.app1 .neg (quarticLogQExpr x)))
  let L := div (.app1 .ln (abs (add (quarticLogAExpr u) (mul (quarticLogBExpr u) (sqrt (quarticLogQExpr u)))))) (.int 8)
  let lhs := div (.app1 .arctan (div (J lower) (sub D (quarticLogAExpr lower)))) (.int 4)
  let rhs := div (.app1 .neg (.app1 .arctan (div (J upper) (add D (quarticLogAExpr upper))))) (.int 4)
  div (add L (add lhs rhs)) (sqrt (abs e))

/-- Full real replacement: normalize the quartic, then use either the
logarithm or the joined arctangents, without adding any conditions. -/
def rubi01_03_02Rule015XOverSqrtQuarticClosedFormRealForm : CalculusRule :=
  { rubi01_03_02Rule015XOverSqrtQuarticClosedForm with
    id := rubi01_03_02Rule015XOverSqrtQuarticClosedForm.id ++ "RealForm"
    result := quarticLogRealResult }

private theorem quartic_log_min_expr (v : ℝ) : (v - 3 - |v + 3|) / 2 = min v (-3) := by
  rcases le_total v (-3) with h | h
  · rw [abs_of_nonpos (by linarith), min_eq_left h]; ring
  · rw [abs_of_nonneg (by linarith), min_eq_right h]; ring

private theorem quartic_log_max_expr (v : ℝ) : (v - 3 + |v + 3|) / 2 = max v (-3) := by
  rcases le_total v (-3) with h | h
  · rw [abs_of_nonpos (by linarith), max_eq_right h]; ring
  · rw [abs_of_nonneg (by linarith), max_eq_left h]; ring

private theorem quartic_log_real_eval (env : String → ℝ) (x : ℝ) :
    eval FieldInterpretation.real (Function.update env "x" x) quarticLogRealResult =
      quarticLogFullRealPrimitive (env "e") (5 * env "b" / (48 * env "c")) x := by
  simp [quarticLogRealResult, quarticLogScaleExpr, quarticLogAExpr, quarticLogBExpr, quarticLogQExpr,
    eval, FieldInterpretation.real, Function.update, zpow_natCast, quartic_log_min_expr, quartic_log_max_expr, quarticLogFullRealPrimitive,
    quarticLogRealInputs, quarticLogNegativePrimitive, quarticLogLeft, quarticLogRight, quarticLogJ,
    quarticLogNormRoot, quarticLogA, quarticLogB, quarticLogQ, -Real.sqrt_div, -Real.sqrt_div']

private theorem quartic_log_real_conditions (env : String → ℝ)
    (h : ∀ c ∈ rubi01_03_02Rule015XOverSqrtQuarticClosedForm.conditions,
      ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real env c) :
    let a := env "a"; let b := env "b"; let c := env "c"; let e := env "e"
    b ≠ 0 ∧ c ≠ 0 ∧ e ≠ 0 ∧ 71 * c ^ 2 + 100 * a * e = 0 ∧ 1152 * c ^ 3 - 125 * b ^ 2 * e = 0 := by
  simp only [rubi01_03_02Rule015XOverSqrtQuarticClosedForm, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at h
  simp [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.real,
    PowerExtension.real, Expr.closed, Real.rpow_two, Real.rpow_natCast] at h
  obtain ⟨h₁, h₂, _, hb, hc, he⟩ := h
  exact ⟨hb, hc, he, h₁, by linear_combination h₂⟩

theorem rubi01_03_02Rule015XOverSqrtQuarticClosedFormRealForm_holds_real :
    rubi01_03_02Rule015XOverSqrtQuarticClosedFormRealForm.HoldsForAllExponents .real := by
  intro env hcs t hF
  obtain ⟨hb, hc, he, h₁, h₂⟩ := quartic_log_real_conditions env hcs
  let e := env "e"
  let r := 5 * env "b" / (48 * env "c")
  let F := fun x : ℝ => env "a" + env "b" * x + env "c" * x ^ 2 + e * x ^ 4
  obtain ⟨hr, hn⟩ := quartic_log_normalize hb hc he h₁ h₂
  have hnormal (x : ℝ) : F x = e * r ^ 4 * quarticLogQ (x / r) := hn x
  have hd48 : 48 * env "c" ≠ 0 := mul_ne_zero (by norm_num) hc
  have hF' : ∀ᶠ x in 𝓝 t, 0 < F x := hF.mono fun x hx => by
    change DefinedWithPowers FieldInterpretation.real PowerExtension.real (Function.update env "x" x)
      rubi01_03_02Rule015XOverSqrtQuarticClosedForm.body at hx
    rw [(evalWithPowers_eq_and_definedWithPowers_iff_of_hasOnlyIntegerLiteralExponents PowerDerivativeLaws.real _
      (e := rubi01_03_02Rule015XOverSqrtQuarticClosedForm.body) rfl).2.1] at hx
    have hx' : 0 ≤ F x ∧ Real.sqrt (F x) ≠ 0 := by
      simpa [rubi01_03_02Rule015XOverSqrtQuarticClosedForm, Defined, eval, FieldInterpretation.real,
        Function.update, zpow_natCast, F, e] using hx
    exact lt_of_le_of_ne hx'.1 (fun h => hx'.2 (by simp [← h]))
  refine ⟨?_, ?_⟩
  · filter_upwards [hF'] with x hx
    change DefinedWithPowers FieldInterpretation.real PowerExtension.real (Function.update env "x" x) quarticLogRealResult
    rw [(evalWithPowers_eq_and_definedWithPowers_iff_of_hasOnlyIntegerLiteralExponents PowerDerivativeLaws.real _
      (e := quarticLogRealResult) rfl).2.1]
    have hx' : 0 < e * quarticLogQ (x / r) := by
      refine pos_of_mul_pos_left (b := r ^ 4) ?_ (by positivity)
      calc
        0 < F x := hx
        _ = e * quarticLogQ (x / r) * r ^ 4 := by rw [hnormal x]; ring
    obtain ⟨hu, hL, hnmin, hnmax, hleft, hright⟩ := quartic_log_real_domain he hx'
    have habs : |env "e"| ≠ 0 := abs_ne_zero.2 he
    have hsqrt : Real.sqrt |env "e"| ≠ 0 := (Real.sqrt_pos.2 (abs_pos.2 he)).ne'
    have hposL := abs_pos.2 hL
    simp [quarticLogRealInputs, r, e, quarticLogQ, quarticLogA, quarticLogB, quarticLogNormRoot] at hu hposL hnmin hnmax hleft hright
    simp [quarticLogRealResult, quarticLogScaleExpr, quarticLogAExpr, quarticLogBExpr, quarticLogQExpr,
      Defined, eval, FieldInterpretation.real, Function.update, zpow_natCast, quartic_log_min_expr, quartic_log_max_expr,
      hd48, show 5 * env "b" / (48 * env "c") ≠ 0 from hr, habs, hsqrt, hu.le, hposL, hleft, hright,
      hnmin.le, hnmax.le, -Real.sqrt_div, -Real.sqrt_div']
  · change HasDerivAt (fun x => evalWithPowers FieldInterpretation.real PowerExtension.real (Function.update env "x" x) quarticLogRealResult)
      (evalWithPowers FieldInterpretation.real PowerExtension.real (Function.update env "x" t) rubi01_03_02Rule015XOverSqrtQuarticClosedForm.body) t
    simp only [(evalWithPowers_eq_and_definedWithPowers_iff_of_hasOnlyIntegerLiteralExponents PowerDerivativeLaws.real _
      (e := quarticLogRealResult) rfl).1.1,
      (evalWithPowers_eq_and_definedWithPowers_iff_of_hasOnlyIntegerLiteralExponents PowerDerivativeLaws.real _
        (e := rubi01_03_02Rule015XOverSqrtQuarticClosedForm.body) rfl).1.1, quartic_log_real_eval]
    have ht : 0 < e * r ^ 4 * quarticLogQ (t / r) := (hnormal t) ▸ hF'.self_of_nhds
    refine (hasDerivAt_quartic_log_full_real hr he ht).congr_deriv ?_
    rw [← hnormal t]
    simp [rubi01_03_02Rule015XOverSqrtQuarticClosedForm, eval, FieldInterpretation.real, Function.update, zpow_natCast, F, e, div_eq_mul_inv]

private def quarticLogRealSample (s : String) : ℝ :=
  if s = "a" then 71 else if s = "b" then 96 else if s = "c" then -10 else -1

/-- The full real form applies at the original counterexample. -/
theorem rubi01_03_02Rule015XOverSqrtQuarticClosedFormRealForm_applies_real :
    ∃ env, RuleAppliesAt FieldInterpretation.real rubi01_03_02Rule015XOverSqrtQuarticClosedFormRealForm env 1 := by
  refine ⟨quarticLogRealSample, ?_, ?_⟩
  · norm_num [rubi01_03_02Rule015XOverSqrtQuarticClosedFormRealForm, rubi01_03_02Rule015XOverSqrtQuarticClosedForm,
      quarticLogRealSample, Condition.Holds, Defined, eval, FieldInterpretation.real, zpow_natCast]
  · have h : ContinuousAt (fun x : ℝ => 71 + 96 * x - 10 * x ^ 2 - x ^ 4) 1 := by fun_prop
    have hn := h (Ioi_mem_nhds (show 0 < (fun x : ℝ => 71 + 96 * x - 10 * x ^ 2 - x ^ 4) 1 by norm_num))
    filter_upwards [hn] with x hx
    change 0 < 71 + 96 * x - 10 * x ^ 2 - x ^ 4 at hx
    have heq : (71 : ℝ) + 96 * x + -(10 * x ^ 2) + -(x ^ 4) = 71 + 96 * x - 10 * x ^ 2 - x ^ 4 := by ring
    simp [rubi01_03_02Rule015XOverSqrtQuarticClosedFormRealForm, rubi01_03_02Rule015XOverSqrtQuarticClosedForm,
      quarticLogRealSample, Defined, eval, FieldInterpretation.real, Function.update, zpow_natCast, heq, hx.le, (Real.sqrt_pos.2 hx).ne']

end OSR.Rubi
