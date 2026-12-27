module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_03_04.StatedRules012To016
public import OSR.Toolkit.RuleApplicability
import OSR.FractionalPower.LiteralPowers
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.QuarticRational

@[expose] public section
noncomputable section

/-! # A real primitive for the quartic binomial over a sextic -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

attribute [local simp] intValue_neg_one intValue_two intValue_three intValue_four intValue_six

def quarticBinomialRealResult : Expr :=
  let a := Expr.var "a"
  let c := Expr.var "c"
  let d := Expr.var "d"
  let f := Expr.var "f"
  let g := Expr.var "g"
  let x := Expr.var "x"
  let mul := Expr.app2 .mul
  let add := Expr.app2 .add
  let sub := Expr.app2 .sub
  let div := Expr.app2 .div
  let sqrt := fun z => Expr.app2 .root z (.int 2)
  let atan := Expr.app1 .arctan
  let s := div (sub (mul (mul (.int 3) c) d) (mul a f)) (mul (mul (.int 3) a) g)
  let v := div f g
  let r := sub s v
  let m := sqrt (.pow r (.int 2))
  let B := sqrt (add v (mul (.int 3) s))
  let A := sqrt (div (add m r) (.int 2))
  let C := sqrt (div (sub m r) (.int 2))
  let X := mul (.int 2) x
  let N := mul x (sub (sub (mul s v) (mul (add (mul (.int 2) v) s) (.pow x (.int 2))))
    (mul (.int 2) (.pow x (.int 4))))
  let pair := sub (add (sub (atan (div (add A X) B)) (atan (div (sub A X) B)))
    (add (atan (div X (add B C))) (atan (div X (sub B C))))) (mul (.int 2) (atan (div X B)))
  mul (div c g) (div (sub pair (atan (div N (mul (.pow s (.int 2)) B)))) B)

/-- Use real arctangents for either sign of the printed shift radicand.
The original parameter conditions are unchanged. -/
def rubi01_03_04Rule016QuarticBinomialOverPolynomialClosedFormRealForm : CalculusRule :=
  { rubi01_03_04Rule016QuarticBinomialOverPolynomialClosedForm with
    id := rubi01_03_04Rule016QuarticBinomialOverPolynomialClosedForm.id ++ "RealForm"
    result := quarticBinomialRealResult }

private theorem raw_binomial_coefficients {a c d e f g : ℝ}
    (ha : a ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (hg : g ≠ 0) (hH : 3 * c * d - a * f ≠ 0)
    (h₁ : c * (3 * c * d - a * f) ^ 2 = 12 * a ^ 3 * g ^ 2)
    (h₂ : 3 * c ^ 4 * d ^ 2 * e - 3 * a ^ 2 * c ^ 2 * d * f * g + a ^ 3 * c * f ^ 2 * g -
      12 * a ^ 4 * g ^ 3 - a * c ^ 3 * d * (e * f - 12 * d * g) = 0)
    (hβ : 0 < (-a * c * f ^ 2 + 12 * a ^ 2 * g ^ 2 + 3 * f * c ^ 2 * d) /
      (c * g * (3 * c * d - a * f))) :
    let s := (3 * c * d - a * f) / (3 * a * g)
    let v := f / g
    s ≠ 0 ∧ 0 < v + 3 * s ∧ a / c = 3 * s ^ 2 / 4 ∧
      d / g = s ^ 2 * (v + 3 * s) / 4 ∧ e / g = -s * (v + 3 * s / 4) := by
  have hn : 3 * (d / g) - (a / c) * (f / g) = (3 * c * d - a * f) / (c * g) := by
    field_simp
  have h₁' : (3 * (d / g) - (a / c) * (f / g)) ^ 2 = 12 * (a / c) ^ 3 := by
    rw [hn]
    field_simp
    linear_combination h₁
  have h₂' : (d / g) * (3 * (d / g) - (a / c) * (f / g)) * (e / g) -
      (a / c) ^ 2 * (f / g) * (3 * (d / g) - (a / c) * (f / g)) -
      12 * (a / c) ^ 4 + 12 * (a / c) * (d / g) ^ 2 = 0 := by
    rw [hn]
    field_simp
    linear_combination h₂
  have hs₀ : (3 * (d / g) - (a / c) * (f / g)) / (3 * (a / c)) =
      (3 * c * d - a * f) / (3 * a * g) := by
    rw [hn]
    field_simp
  obtain ⟨hs, hAs, hu, hw⟩ := quartic_rational_binomial_coefficients
    (div_ne_zero ha hc) (div_ne_zero hd hg) (hn ▸ div_ne_zero hH (mul_ne_zero hc hg)) h₁' h₂'
  dsimp only at hs hAs hu hw ⊢
  rw [hs₀] at hs hAs hu hw
  refine ⟨hs, ?_, hAs, hu, hw⟩
  convert hβ using 1
  apply (eq_div_iff (mul_ne_zero (mul_ne_zero hc hg) hH)).2
  field_simp
  linear_combination h₁

private theorem quartic_binomial_real_conditions (env : String → ℝ)
    (h : ∀ c ∈ rubi01_03_04Rule016QuarticBinomialOverPolynomialClosedForm.conditions,
      ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real env c) :
    let a := env "a"; let c := env "c"; let d := env "d"; let e := env "e"
    let f := env "f"; let g := env "g"
    let s := (3 * c * d - a * f) / (3 * a * g); let v := f / g
    a ≠ 0 ∧ c ≠ 0 ∧ g ≠ 0 ∧ s ≠ 0 ∧ 0 < v + 3 * s ∧ a / c = 3 * s ^ 2 / 4 ∧
      d / g = s ^ 2 * (v + 3 * s) / 4 ∧ e / g = -s * (v + 3 * s / 4) := by
  dsimp only
  simp only [rubi01_03_04Rule016QuarticBinomialOverPolynomialClosedForm, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at h
  simp [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.real,
    PowerExtension.real, Expr.closed, Real.rpow_two, Real.rpow_neg_one] at h
  obtain ⟨h₁, h₂, hH, hβ, ha, hc, hd, _, _, hg⟩ := h
  refine ⟨ha, hc, hg, raw_binomial_coefficients ha hc hd hg ?_ ?_ ?_ ?_⟩
  · simpa only [sub_eq_add_neg] using hH
  · linear_combination h₁
  · linear_combination h₂
  · simpa only [div_eq_mul_inv, sub_eq_add_neg, mul_inv_rev, neg_mul, mul_neg, mul_assoc, mul_comm, mul_left_comm] using hβ.2

theorem rubi01_03_04Rule016QuarticBinomialOverPolynomialClosedFormRealForm_holds_real : rubi01_03_04Rule016QuarticBinomialOverPolynomialClosedFormRealForm.HoldsForAllExponents .real := by
  intro env hcs t _
  obtain ⟨ha, hc, hg, hs, hβ, hA, hd, he⟩ := quartic_binomial_real_conditions env hcs
  let s := (3 * env "c" * env "d" - env "a" * env "f") / (3 * env "a" * env "g")
  let v := env "f" / env "g"
  let B := Real.sqrt (v + 3 * s)
  let r := s - v
  have hB : B ≠ 0 := (Real.sqrt_pos.2 hβ).ne'
  obtain ⟨hp, hm, hplus, hminus⟩ := quartic_rational_split_radicals hs hβ
  have hdv : ∀ x : ℝ, env "d" + env "e" * x ^ 2 + env "f" * x ^ 4 + env "g" * x ^ 6 =
      env "g" * quarticRationalD s v x := by
    intro x
    have ed : env "d" = env "g" * (s ^ 2 * (v + 3 * s) / 4) := by
      rw [← hd]; field_simp
    have ee : env "e" = env "g" * (-s * (v + 3 * s / 4)) := by
      rw [← he]; field_simp
    rw [ed, ee]
    unfold quarticRationalD
    dsimp only [v]
    field_simp
    ring
  have hn : ∀ x : ℝ, env "a" + env "c" * x ^ 4 = env "c" * (x ^ 4 + 3 * s ^ 2 / 4) := by
    intro x
    rw [← hA]; field_simp
    ring
  have K := PowerDerivativeLaws.real
  refine ⟨Eventually.of_forall fun x => ?_, ?_⟩
  · change DefinedWithPowers FieldInterpretation.real PowerExtension.real (Function.update env "x" x)
      rubi01_03_04Rule016QuarticBinomialOverPolynomialClosedFormRealForm.result
    rw [(evalWithPowers_eq_and_definedWithPowers_iff_of_hasOnlyIntegerLiteralExponents K _
      (e := rubi01_03_04Rule016QuarticBinomialOverPolynomialClosedFormRealForm.result) rfl).2.1]
    have hden : 3 * env "a" * env "g" ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) ha) hg
    simp [rubi01_03_04Rule016QuarticBinomialOverPolynomialClosedFormRealForm, quarticBinomialRealResult, Defined, eval, FieldInterpretation.real,
      Function.update, zpow_natCast, hden, hg, hp, hm, hB, hplus, hminus, hs, hβ.le, sq_nonneg,
      s, v, B, -Real.sqrt_div, -Real.sqrt_div']
  · simp only [(evalWithPowers_eq_and_definedWithPowers_iff_of_hasOnlyIntegerLiteralExponents K _
      (e := rubi01_03_04Rule016QuarticBinomialOverPolynomialClosedFormRealForm.result) rfl).1.1,
      (evalWithPowers_eq_and_definedWithPowers_iff_of_hasOnlyIntegerLiteralExponents K _
        (e := rubi01_03_04Rule016QuarticBinomialOverPolynomialClosedFormRealForm.body) rfl).1.1]
    have hf : (fun x => eval FieldInterpretation.real (Function.update env "x" x)
          rubi01_03_04Rule016QuarticBinomialOverPolynomialClosedFormRealForm.result) =
        fun x => (env "c" / env "g") * ((quarticRationalPair s v B x -
          Real.arctan (quarticRationalN s v x / (s ^ 2 * B))) / B) := by
      funext x
      rw [quarticRationalPair_eq_four_arctans]
      simp [rubi01_03_04Rule016QuarticBinomialOverPolynomialClosedFormRealForm, quarticBinomialRealResult, eval, FieldInterpretation.real,
        Function.update, zpow_natCast, quarticRationalN, s, v, B]
    rw [show rubi01_03_04Rule016QuarticBinomialOverPolynomialClosedFormRealForm.x = "x" from rfl, hf]
    refine ((hasDerivAt_quartic_rational (t := t) hs hβ).const_mul (env "c" / env "g")).congr_deriv ?_
    simp [rubi01_03_04Rule016QuarticBinomialOverPolynomialClosedFormRealForm, rubi01_03_04Rule016QuarticBinomialOverPolynomialClosedForm, eval,
      FieldInterpretation.real, Function.update, zpow_natCast]
    rw [hn, hdv]
    rw [div_eq_mul_inv, mul_inv_rev]
    ring

private def realQuarticBinomialSample (s : String) : ℝ :=
  if s = "c" then 3 else if s = "d" then -1 else if s = "e" then 4
  else if s = "f" then -5 else if s = "g" then -2 else 1

/-- The replacement applies even at the original negative-shift counterexample. -/
theorem rubi01_03_04Rule016QuarticBinomialOverPolynomialClosedFormRealForm_applies_real :
    ∃ env, RuleAppliesAt FieldInterpretation.real rubi01_03_04Rule016QuarticBinomialOverPolynomialClosedFormRealForm env 0 := by
  refine ⟨realQuarticBinomialSample, ?_, ?_⟩
  · norm_num [rubi01_03_04Rule016QuarticBinomialOverPolynomialClosedFormRealForm, rubi01_03_04Rule016QuarticBinomialOverPolynomialClosedForm, realQuarticBinomialSample, Condition.Holds, Defined, eval,
      FieldInterpretation.real]
  · have h : ContinuousAt (fun x : ℝ => -1 + 4 * x ^ 2 - 5 * x ^ 4 - 2 * x ^ 6) 0 := by fun_prop
    have near := h (isOpen_ne.mem_nhds
      (show (fun x : ℝ => -1 + 4 * x ^ 2 - 5 * x ^ 4 - 2 * x ^ 6) 0 ≠ 0 by norm_num))
    filter_upwards [near] with x hx
    change -1 + 4 * x ^ 2 - 5 * x ^ 4 - 2 * x ^ 6 ≠ 0 at hx
    simpa [rubi01_03_04Rule016QuarticBinomialOverPolynomialClosedFormRealForm, rubi01_03_04Rule016QuarticBinomialOverPolynomialClosedForm, realQuarticBinomialSample, Function.update, Defined, eval, FieldInterpretation.real,
      zpow_natCast, sub_eq_add_neg] using hx

end OSR.Rubi
