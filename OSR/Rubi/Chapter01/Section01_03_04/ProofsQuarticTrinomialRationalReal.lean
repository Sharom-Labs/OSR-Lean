module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_03_04.StatedRules012To016
public import OSR.Toolkit.QuarticRationalCharts
public import OSR.Toolkit.RuleApplicability
import Mathlib.Tactic.TypeStar
import OSR.FractionalPower.LiteralPowers
import OSR.Toolkit.IntegerLiterals

@[expose] public section
noncomputable section

/-! # A full real primitive for Rubi 1.3.4 #15 -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

local notation "sourceRule" => rubi01_03_04Rule015QuarticTrinomialOverPolynomialClosedForm
attribute [local simp] intValue_neg_one intValue_two intValue_three intValue_four intValue_six

/-- The parameters `p`, `m`, and `β` of the cubic representation. -/
def quarticTrinomialParamsExpr : Expr × Expr × Expr :=
  let mul := Expr.app2 .mul
  let add := Expr.app2 .add
  let sub := Expr.app2 .sub
  let div := Expr.app2 .div
  let c := Expr.var "c"
  let g := Expr.var "g"
  let A := div (.var "a") c
  let B := div (.var "b") c
  let u := div (.var "d") g
  let v := div (.var "f") g
  let H := sub (mul (.int 3) u) (mul A v)
  let J := sub (mul (.int 6) A) (mul B v)
  let m := div (mul (.int 2) H) J
  let β := add v (div (mul (mul (.int 2) A) J) H)
  (sub v β, m, β)

def quarticTrinomialParams {K : Type*} [Field K] (env : String → K) : K × K × K :=
  let A := env "a" / env "c"
  let B := env "b" / env "c"
  let u := env "d" / env "g"
  let v := env "f" / env "g"
  let H := 3 * u - A * v
  let J := 6 * A - B * v
  let β := v + 2 * A * J / H
  (v - β, 2 * H / J, β)

/-- The real arctangent formula has no division by an expression that depends on `x`. -/
def quarticTrinomialRealResult : Expr :=
  let (p,m,β) := quarticTrinomialParamsExpr
  let x := Expr.var "x"
  let mul := Expr.app2 .mul
  let add := Expr.app2 .add
  let sub := Expr.app2 .sub
  let div := Expr.app2 .div
  let sq := fun x => Expr.pow x (.int 2)
  let sqrt := fun x => Expr.app2 .root x (.int 2)
  let atan := Expr.app1 .arctan
  let q := div (.app1 .neg (add p m)) (.int 2)
  let B := sqrt β
  let r := sub (mul (.int 4) q) β
  let M := sqrt (sq r)
  let A := sqrt (div (add M r) (.int 2))
  let C := sqrt (div (sub M r) (.int 2))
  let X := mul (.int 2) x
  let pair := sub (add (sub (atan (div (add A X) B)) (atan (div (sub A X) B)))
    (add (atan (div X (add B C))) (atan (div X (sub B C))))) (mul (.int 2) (atan (div X B)))
  let U := add (mul (.int 2) (.pow x (.int 3))) (mul p x)
  let V := sub m (mul (.int 2) (sq x))
  let N := add (mul U (sub q (sq x))) (mul β (mul x V))
  mul (div (.var "c") (.var "g")) (div (sub pair (atan (div N (mul (mul B q) m)))) B)

/-- Fix the shift radicand in the printed rule without shrinking its real domain. -/
def rubi01_03_04Rule015QuarticTrinomialOverPolynomialClosedFormRealForm : CalculusRule := { sourceRule with
  id := "integration.rubi01_03_04Rule015QuarticTrinomialOverPolynomialClosedFormRealForm"
  result := quarticTrinomialRealResult
  description := "Quartic trinomial over a sextic: full real form" }

theorem quartic_trinomial_raw {K : Type*} [Field K] [CharZero K] {a b c d e f g : K}
    (hc : c ≠ 0) (hd : d ≠ 0) (hg : g ≠ 0)
    (hH : 3 * c * d - a * f ≠ 0) (hQ : b * c * d - a * b * f + 4 * a ^ 2 * g ≠ 0)
    (h₁ : c * (3 * c * d - a * f) ^ 2 - c * b ^ 2 * d * f + 2 * a * b * (3 * c * d + a * f) * g - 12 * a ^ 3 * g ^ 2 = 0)
    (h₂ : c ^ 3 * d * (3 * c * d - a * f) * e + 2 * c ^ 3 * d ^ 2 * (6 * a * g - b * f) -
      a ^ 2 * c * f * g * (3 * c * d - a * f) - 2 * a ^ 3 * g ^ 2 * (6 * a * g - b * f) = 0) :
    let A := a / c; let B := b / c; let u := d / g; let v := f / g
    let H := 3 * u - A * v; let J := 6 * A - B * v
    let m := 2 * H / J; let β := v + 2 * A * J / H; let p := v - β
    H ≠ 0 ∧ J ≠ 0 ∧ m ≠ 0 ∧ (-(p + m) / 2) ≠ 0 ∧
      (∀ x, a + b * x ^ 2 + c * x ^ 4 = c * quarticCubicNum p m x) ∧
      (∀ x, d + e * x ^ 2 + f * x ^ 4 + g * x ^ 6 = g * quarticCubicD p m β x) ∧
      β = (-a * c * f ^ 2 + 12 * a ^ 2 * g ^ 2 + f * (3 * c ^ 2 * d - 2 * a * b * g)) /
        (c * g * (3 * c * d - a * f)) := by
  let A := a / c; let B := b / c; let u := d / g; let v := f / g; let w := e / g
  let H := 3 * u - A * v; let J := 6 * A - B * v
  let m := 2 * H / J; let β := v + 2 * A * J / H; let p := v - β
  have hHn : H = (3 * c * d - a * f) / (c * g) := by dsimp [H, A, u, v]; field_simp
  have hJn : J = (6 * a * g - b * f) / (c * g) := by dsimp [J, A, B, v]; field_simp
  have hH' : H ≠ 0 := hHn ▸ div_ne_zero hH (mul_ne_zero hc hg)
  have h₁' : H ^ 2 = (2 * A ^ 2 - B * u) * J := by
    rw [hHn, hJn]; dsimp [A, B, u]
    field_simp
    linear_combination h₁
  have h₂' : u * H * w + 2 * J * u ^ 2 - A ^ 2 * v * H - 2 * A ^ 3 * J = 0 := by
    rw [hHn, hJn]; dsimp [A, u, v, w]
    field_simp
    linear_combination h₂
  obtain ⟨hJ, hm, hU, hW, hB, hA⟩ := quartic_rational_trinomial_coefficients (div_ne_zero hd hg) hH' h₁' h₂'
  change β * m ^ 2 / 4 = u at hU
  change p ^ 2 / 4 - β * m = w at hW
  change -(p + 3 * m) / 2 = B at hB
  change -m * p / 4 = A at hA
  have hQ' : B * u - A * B * v + 4 * A ^ 2 ≠ 0 := by
    have h : B * u - A * B * v + 4 * A ^ 2 = (b * c * d - a * b * f + 4 * a ^ 2 * g) / (c ^ 2 * g) := by
      dsimp [A, B, u, v]; field_simp
    rw [h]; exact div_ne_zero hQ (mul_ne_zero (pow_ne_zero _ hc) hg)
  have hv : v = p + β := by dsimp only [p]; ring
  have hq : -(p + m) / 2 ≠ 0 := by
    intro h
    have h' : p = -m := by linear_combination -2 * h
    apply hQ'
    rw [← hB, ← hU, ← hA, hv, h']
    ring
  refine ⟨hH', hJ, hm, hq, ?_, ?_, ?_⟩
  · intro x
    change a + b * x ^ 2 + c * x ^ 4 = c * quarticCubicNum p m x
    unfold quarticCubicNum
    have hAc : a = c * A := by dsimp [A]; field_simp
    have hBc : b = c * B := by dsimp [B]; field_simp
    rw [hAc, hBc]
    linear_combination -c * x ^ 2 * hB - c * hA
  · intro x
    change d + e * x ^ 2 + f * x ^ 4 + g * x ^ 6 = g * quarticCubicD p m β x
    have h1 : d = g * u := by dsimp [u]; field_simp
    have h2 : e = g * w := by dsimp [w]; field_simp
    have h3 : f = g * v := by dsimp [v]; field_simp
    rw [h1, h2, h3, ← hU, ← hW, hv]
    unfold quarticCubicD quarticCubicU quarticCubicV
    ring
  · change β = _
    rw [show β = v + 2 * A * J / H from rfl, hJn, hHn]
    dsimp [v, A]
    set R := 3 * c * d - a * f with hR
    field_simp
    rw [hR]
    ring

private theorem quartic_trinomial_real_conditions (env : String → ℝ)
    (hcs : ∀ c ∈ (sourceRule).conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real env c) :
    let (p,m,β) := quarticTrinomialParams env
    let A := env "a" / env "c"; let B := env "b" / env "c"; let u := env "d" / env "g"; let v := env "f" / env "g"
    env "c" ≠ 0 ∧ env "g" ≠ 0 ∧ 3 * u - A * v ≠ 0 ∧ 6 * A - B * v ≠ 0 ∧ m ≠ 0 ∧ -(p + m) / 2 ≠ 0 ∧ 0 < β ∧
      (∀ x, env "a" + env "b" * x ^ 2 + env "c" * x ^ 4 = env "c" * quarticCubicNum p m x) ∧
      (∀ x, env "d" + env "e" * x ^ 2 + env "f" * x ^ 4 + env "g" * x ^ 6 = env "g" * quarticCubicD p m β x) := by
  simp only [rubi01_03_04Rule015QuarticTrinomialOverPolynomialClosedForm, List.forall_mem_cons, List.not_mem_nil,
    false_implies, implies_true, and_true] at hcs
  simp [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.real,
    PowerExtension.real, Expr.closed, Real.rpow_two, Real.rpow_natCast, Real.rpow_neg_one] at hcs
  obtain ⟨h₁, h₂, hH, _, hQ, hβ, _, _, hc, hd, _, _, hg⟩ := hcs
  have h := quartic_trinomial_raw (a := env "a") (b := env "b") (e := env "e") (f := env "f") hc hd hg (by simpa only [sub_eq_add_neg] using hH)
    (by simpa only [sub_eq_add_neg, neg_mul, mul_neg] using hQ) (by linear_combination h₁) (by linear_combination h₂)
  obtain ⟨hH', hJ, hm, hq, hn, hD, hβ'⟩ := h
  refine ⟨hc, hg, hH', hJ, hm, hq, ?_, hn, hD⟩
  rw [hβ']
  simpa only [div_eq_mul_inv, sub_eq_add_neg, mul_inv_rev, neg_mul, mul_neg, mul_assoc, mul_comm, mul_left_comm] using hβ.2

private theorem quartic_trinomial_result_eval (env : String → ℝ) (x : ℝ) :
    let (p,m,β) := quarticTrinomialParams env
    let q := -(p + m) / 2
    let B := Real.sqrt β
    eval FieldInterpretation.real (Function.update env "x" x) quarticTrinomialRealResult =
      env "c" / env "g" * ((quarticRationalPair q (β - 3 * q) B x -
        Real.arctan (quarticCubicN p m β q x / (B * q * m))) / B) := by
  have hr (q β : ℝ) : q - (β - 3 * q) = 4 * q - β := by ring
  simp only [quarticTrinomialParams]
  rw [quarticRationalPair_eq_four_arctans, hr]
  simp [quarticTrinomialRealResult, quarticTrinomialParamsExpr, quarticTrinomialParams, Function.update,
    quarticCubicN, quarticCubicU, quarticCubicV, FieldInterpretation.real, eval, zpow_natCast,
    -Real.sqrt_div, -Real.sqrt_div']

private theorem quartic_trinomial_result_domain (env : String → ℝ) (x : ℝ)
    (hcs : ∀ c ∈ (sourceRule).conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real env c) :
    Defined FieldInterpretation.real (Function.update env "x" x) quarticTrinomialRealResult := by
  let p := (quarticTrinomialParams env).1
  let m := (quarticTrinomialParams env).2.1
  let β := (quarticTrinomialParams env).2.2
  let q := -(p + m) / 2
  let v := β - 3 * q
  obtain ⟨hc, hg, hH, hJ, hm, hq, hβ, _, _⟩ := quartic_trinomial_real_conditions env hcs
  have hq' : q ≠ 0 := hq
  have hβ' : 0 < v + 3 * q := by simpa [v, β, quarticTrinomialParams] using hβ
  obtain ⟨hA, hC, hplus, hminus⟩ := quartic_rational_split_radicals hq' hβ'
  have eq₁ : q - v = 4 * q - β := by dsimp only [v]; ring
  have eq₂ : v + 3 * q = β := by dsimp only [v]; ring
  simp only [eq₁, eq₂] at hA hC hplus hminus
  have hB := (Real.sqrt_pos.2 hβ).ne'
  simp [q, p, m, β, quarticTrinomialParams, -Real.sqrt_div, -Real.sqrt_div'] at hA hC hplus hminus hq
  simp [quarticTrinomialRealResult, quarticTrinomialParamsExpr, Defined, eval, FieldInterpretation.real,
    Function.update, zpow_natCast, hc, hg, hH, hJ, hm, hq, hβ.le, hB, hA, hC, hplus, hminus, sq_nonneg, -Real.sqrt_div, -Real.sqrt_div']

theorem rubi01_03_04Rule015QuarticTrinomialOverPolynomialClosedFormRealForm_holds_real :
    rubi01_03_04Rule015QuarticTrinomialOverPolynomialClosedFormRealForm.HoldsForAllExponents .real := by
  intro env hcs t ht
  obtain ⟨hc, hg, _, _, hm, hq, hβ, hNum, hDen⟩ := quartic_trinomial_real_conditions env hcs
  refine ⟨Eventually.of_forall fun x => ?_, ?_⟩
  · change DefinedWithPowers FieldInterpretation.real PowerExtension.real (Function.update env "x" x) quarticTrinomialRealResult
    rw [(evalWithPowers_eq_and_definedWithPowers_iff_of_hasOnlyIntegerLiteralExponents PowerDerivativeLaws.real _
      (e := quarticTrinomialRealResult) rfl).2.1]
    exact quartic_trinomial_result_domain env x hcs
  · change HasDerivAt (fun x => evalWithPowers FieldInterpretation.real PowerExtension.real (Function.update env "x" x) quarticTrinomialRealResult)
      (evalWithPowers FieldInterpretation.real PowerExtension.real (Function.update env "x" t) (sourceRule).body) t
    simp only [(evalWithPowers_eq_and_definedWithPowers_iff_of_hasOnlyIntegerLiteralExponents PowerDerivativeLaws.real _
      (e := quarticTrinomialRealResult) rfl).1.1,
      (evalWithPowers_eq_and_definedWithPowers_iff_of_hasOnlyIntegerLiteralExponents PowerDerivativeLaws.real _
        (e := (sourceRule).body) rfl).1.1]
    have d := (hasDerivAt_quartic_rational_atan (t := t) hm hβ hq).const_mul (env "c" / env "g")
    refine (d.congr_of_eventuallyEq (.of_forall fun x => quartic_trinomial_result_eval env x)).congr_deriv ?_
    simp [rubi01_03_04Rule015QuarticTrinomialOverPolynomialClosedForm, eval, FieldInterpretation.real, Function.update,
      zpow_natCast, hNum, hDen, div_eq_mul_inv, mul_inv_rev]
    ring

private def quarticTrinomialRealSample (s : String) : ℝ :=
  if s = "b" then -1 else if s = "c" then 2 else if s = "d" then -1 else if s = "e" then 3 else if s = "f" then -2 else if s = "g" then -1 else 1

/-- At the original counterexample the full real form is defined near `x = 0`. -/
theorem rubi01_03_04Rule015QuarticTrinomialOverPolynomialClosedFormRealForm_applies_real :
    ∃ env, RuleAppliesAt FieldInterpretation.real rubi01_03_04Rule015QuarticTrinomialOverPolynomialClosedFormRealForm env 0 := by
  refine ⟨quarticTrinomialRealSample, ?_, ?_⟩
  · norm_num [rubi01_03_04Rule015QuarticTrinomialOverPolynomialClosedFormRealForm, rubi01_03_04Rule015QuarticTrinomialOverPolynomialClosedForm,
      quarticTrinomialRealSample, Condition.Holds, Defined, eval, FieldInterpretation.real, zpow_natCast]
  · have h : ContinuousAt (fun x : ℝ => -1 + 3 * x ^ 2 - 2 * x ^ 4 - x ^ 6) 0 := by fun_prop
    have hn := h (isOpen_ne.mem_nhds (show (fun x : ℝ => -1 + 3 * x ^ 2 - 2 * x ^ 4 - x ^ 6) 0 ≠ 0 by norm_num))
    filter_upwards [hn] with x hx
    change -1 + 3 * x ^ 2 - 2 * x ^ 4 - x ^ 6 ≠ 0 at hx
    norm_num [rubi01_03_04Rule015QuarticTrinomialOverPolynomialClosedFormRealForm, rubi01_03_04Rule015QuarticTrinomialOverPolynomialClosedForm,
      quarticTrinomialRealSample, Defined, eval, FieldInterpretation.real, Function.update, zpow_natCast]
    exact hx

end OSR.Rubi
