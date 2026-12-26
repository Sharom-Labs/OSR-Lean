module

public import OSR.Toolkit.ReductionFormula
import OSR.Toolkit.AbsoluteFactors

/-! # Real powers of two trigonometric monomials

The signed factors differ from their absolute powers by locally constant
multipliers. Combining the absolute powers changes their exponents by ordinary
addition, even when the corresponding signed powers have no value.
-/

@[expose] public section
noncomputable section

namespace OSR.Toolkit
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- The exponents of two nonzero positive factors add in a product of powered monomials. -/
theorem positive_monomial_powers_mul {u v A B : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (i j k l m n : ℝ) :
    (A * (u ^ i * v ^ j)) ^ m * (B * (u ^ k * v ^ l)) ^ n =
      (A ^ m * B ^ n) * (u ^ (i*m + k*n) * v ^ (j*m + l*n)) := by
  have hP (a b : ℝ) : 0 ≤ u ^ a * v ^ b :=
    mul_nonneg (Real.rpow_nonneg hu.le _) (Real.rpow_nonneg hv.le _)
  rw [Real.mul_rpow hA (hP i j), Real.mul_rpow hB (hP k l),
    Real.mul_rpow (Real.rpow_nonneg hu.le _) (Real.rpow_nonneg hv.le _),
    Real.mul_rpow (Real.rpow_nonneg hu.le _) (Real.rpow_nonneg hv.le _),
    ← Real.rpow_mul hu.le, ← Real.rpow_mul hv.le, ← Real.rpow_mul hu.le, ← Real.rpow_mul hv.le,
    Real.rpow_add hu, Real.rpow_add hv]
  ring

/-- Factor two signed real powers into a locally constant coefficient and the
product of absolute monomial powers. `U` and `V` need not be positive. -/
theorem eventually_signed_monomial_powers_mul {X Y U V : ℝ → ℝ} {t A B i j k l m n : ℝ}
    (hX : ContinuousAt X t) (hY : ContinuousAt Y t)
    (DX : 0 < X t ∨ X t ≠ 0 ∧ ∃ a : ℤ, m = a)
    (DY : 0 < Y t ∨ Y t ≠ 0 ∧ ∃ a : ℤ, n = a)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hM : ∀ᶠ v in 𝓝 t, 0 < |U v| ∧ 0 < |V v| ∧
      |X v| = A * (|U v| ^ i * |V v| ^ j) ∧ |Y v| = B * (|U v| ^ k * |V v| ^ l)) :
    ∃ K : ℝ, ∀ᶠ v in 𝓝 t, 0 < |U v| ^ (i*m + k*n) * |V v| ^ (j*m + l*n) ∧
      X v ^ m * Y v ^ n = K * (|U v| ^ (i*m + k*n) * |V v| ^ (j*m + l*n)) := by
  obtain ⟨s, hs⟩ := eventually_rpow_eq_const_mul_abs_rpow hX DX
  obtain ⟨q, hq⟩ := eventually_rpow_eq_const_mul_abs_rpow hY DY
  refine ⟨s*q*(A^m*B^n), ?_⟩
  filter_upwards [hs, hq, hM] with v ⟨_, hx⟩ ⟨_, hy⟩ ⟨hu, hv, hU, hV⟩
  refine ⟨mul_pos (Real.rpow_pos_of_pos hu _) (Real.rpow_pos_of_pos hv _), ?_⟩
  rw [hx, hy, hU, hV, mul_mul_mul_comm s, positive_monomial_powers_mul hu hv hA hB]
  ring

/-- Real trigonometric functions whose absolute values are monomials in sine and cosine. -/
inductive TrigMonomial where
  | sin | cos | tan | cot | sec | csc
  deriving DecidableEq

/-- The operation appearing in the input expression. -/
def TrigMonomial.op : TrigMonomial → UnaryOperation
  | .sin => .sin | .cos => .cos | .tan => .tan | .cot => .cot | .sec => .sec | .csc => .csc

/-- Orders of sine and cosine in the monomial. -/
def TrigMonomial.orders : TrigMonomial → ℤ × ℤ
  | .sin => (1, 0) | .cos => (0, 1) | .tan => (1, -1) | .cot => (-1, 1)
  | .sec => (0, -1) | .csc => (-1, 0)

/-- The value in real expression semantics, before any powers are taken. -/
def TrigMonomial.value : TrigMonomial → ℝ → ℝ
  | .sin => Real.sin | .cos => Real.cos | .tan => Real.tan
  | .cot => FieldInterpretation.real.fn .cot
  | .sec => FieldInterpretation.real.fn .sec
  | .csc => FieldInterpretation.real.fn .csc

/-- At a point where both sine and cosine are nonzero the function is continuous. -/
theorem TrigMonomial.continuousAt (k : TrigMonomial) {z : ℝ}
    (hs : Real.sin z ≠ 0) (hc : Real.cos z ≠ 0) : ContinuousAt k.value z := by
  have F := TrigAndExpLaws.real
  have cs : ContinuousAt Real.sin z := Real.continuous_sin.continuousAt
  have cc : ContinuousAt Real.cos z := Real.continuous_cos.continuousAt
  cases k with
  | sin => exact cs
  | cos => exact cc
  | tan => exact Real.continuousAt_tan.2 hc
  | cot =>
    change ContinuousAt (FieldInterpretation.real.fn .cot) z
    rw [show FieldInterpretation.real.fn .cot = fun v => Real.cos v * (Real.sin v)⁻¹ from funext F.cot_eq]
    exact cc.mul (cs.inv₀ hs)
  | sec =>
    change ContinuousAt (FieldInterpretation.real.fn .sec) z
    rw [show FieldInterpretation.real.fn .sec = fun v => (Real.cos v)⁻¹ from funext F.sec_eq]
    exact cc.inv₀ hc
  | csc =>
    change ContinuousAt (FieldInterpretation.real.fn .csc) z
    rw [show FieldInterpretation.real.fn .csc = fun v => (Real.sin v)⁻¹ from funext F.csc_eq]
    exact cs.inv₀ hs

/-- The absolute-value monomial identity, including reciprocal powers. -/
theorem TrigMonomial.abs_value (k : TrigMonomial) (z : ℝ) :
    |k.value z| = |Real.sin z| ^ (k.orders.1 : ℝ) * |Real.cos z| ^ (k.orders.2 : ℝ) := by
  have F := TrigAndExpLaws.real
  have h (a : ℝ) : a ^ (-1 : ℝ) = a⁻¹ := by
    simpa only [Int.cast_neg, Int.cast_one, zpow_neg_one] using Real.rpow_intCast a (-1)
  cases k <;> simp [TrigMonomial.value, TrigMonomial.orders, h, Real.tan_eq_sin_div_cos,
    show FieldInterpretation.real.fn .cot z = Real.cos z * (Real.sin z)⁻¹ from F.cot_eq z,
    show FieldInterpretation.real.fn .sec z = (Real.cos z)⁻¹ from F.sec_eq z,
    show FieldInterpretation.real.fn .csc z = (Real.sin z)⁻¹ from F.csc_eq z,
    abs_mul, abs_inv, abs_div, div_eq_mul_inv, mul_comm]

/-- The phase of the two trigonometric factors. -/
def trigProductPhase : Expr := .app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))

/-- The original power with its scale, phase and exponent unchanged. -/
def trigProductPower (k : TrigMonomial) (scale exponent : String) : Expr :=
  .pow (.app2 .mul (.var scale) (.app1 k.op trigProductPhase)) (.var exponent)

/-- Both powers of the input, without the carried function. -/
def trigProductFactor (k l : TrigMonomial) : Expr :=
  .app2 .mul (trigProductPower k "c" "m") (trigProductPower l "d" "n")

/-- The combined sine and cosine exponents on absolute bases. -/
def trigProductResidual (k l : TrigMonomial) : Expr :=
  let exponent (i j : ℤ) := Expr.app2 .add (.app2 .mul (.int i) (.var "m")) (.app2 .mul (.int j) (.var "n"))
  .app2 .mul (.pow (.app1 .abs (.app1 .sin trigProductPhase)) (exponent k.orders.1 l.orders.1))
    (.pow (.app1 .abs (.app1 .cos trigProductPhase)) (exponent k.orders.2 l.orders.2))

/-- Replace the pair of powers by sine and cosine powers, preserving their local sign. -/
def trigProductReduction (r : CalculusRule) (k l : TrigMonomial) (weight : Expr) : CalculusRule :=
  { r with
    id := r.id ++ "AbsoluteBases"
    conditions := []
    offCutReal := []
    excluded := []
    result := .app2 .mul (.app2 .div (trigProductFactor k l) (trigProductResidual k l)) (.var "I1")
    integrals := [("I1", .app2 .mul weight (trigProductResidual k l))] }

private theorem trigMonomial_eval (E : HeadInterpretation ℝ) (env : String → ℝ) (k : TrigMonomial) (u : Expr) :
    evalWithPowers (FieldInterpretation.real.withHeadInterpretation E) (.realWithHeads E) env (.app1 k.op u) =
      k.value (evalWithPowers (FieldInterpretation.real.withHeadInterpretation E) (.realWithHeads E) env u) := by
  cases k <;> rfl

private theorem trigMonomial_domain (E : HeadInterpretation ℝ) (env : String → ℝ) (k : TrigMonomial) (u : Expr) :
    DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E) (.realWithHeads E) env (.app1 k.op u) ↔
      DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E) (.realWithHeads E) env u ∧
        (match k with
        | .sin | .cos => True
        | .tan | .sec => Real.cos (evalWithPowers (FieldInterpretation.real.withHeadInterpretation E) (.realWithHeads E) env u) ≠ 0
        | .cot | .csc => Real.sin (evalWithPowers (FieldInterpretation.real.withHeadInterpretation E) (.realWithHeads E) env u) ≠ 0) := by
  cases k <;> simp only [TrigMonomial.op, DefinedWithPowers, and_true] <;> rfl

/-- A tangent or cotangent factor known to be nonzero forces sine and cosine both nonzero. -/
theorem TrigMonomial.sin_cos_ne_of_quotient (k : TrigMonomial) (hk : k = .tan ∨ k = .cot)
    {z : ℝ} (hn : k.value z ≠ 0) : Real.sin z ≠ 0 ∧ Real.cos z ≠ 0 := by
  rcases hk with rfl | rfl
  · change Real.tan z ≠ 0 at hn
    rw [Real.tan_eq_sin_div_cos] at hn
    exact ⟨fun h => hn (by rw [h, zero_div]), fun h => hn (by rw [h, div_zero])⟩
  · change FieldInterpretation.real.fn .cot z ≠ 0 at hn
    rw [TrigAndExpLaws.real.cot_eq] at hn
    exact ⟨fun h => hn (by change Real.cos z * (Real.sin z)⁻¹ = 0; rw [h, inv_zero, mul_zero]),
      fun h => hn (by change Real.cos z * (Real.sin z)⁻¹ = 0; rw [h, zero_mul])⟩

private theorem trigProductPower_eval (E : HeadInterpretation ℝ) (env : String → ℝ)
    (k : TrigMonomial) (c m : String) :
    evalWithPowers (FieldInterpretation.real.withHeadInterpretation E) (.realWithHeads E) env (trigProductPower k c m) =
      (env c * k.value (env "a" + env "b" * env "x")) ^ env m := by
  simp only [trigProductPower, evalWithPowers, trigMonomial_eval, trigProductPhase, realWithHeads_pow_eq]

private theorem trigProductPower_domain (E : HeadInterpretation ℝ) (env : String → ℝ)
    (k : TrigMonomial) (c m : String)
    (h : DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E) (.realWithHeads E) env (trigProductPower k c m)) :
    0 < env c * k.value (env "a" + env "b" * env "x") ∨
      env c * k.value (env "a" + env "b" * env "x") ≠ 0 ∧ ∃ j : ℤ, env m = j := by
  simpa only [trigProductPower, DefinedWithPowers, evalWithPowers, Expr.closed, Bool.false_eq_true,
    false_and, false_or, and_true, trigProductPhase, trigMonomial_eval, realWithHeads_pow_defined_iff]
    using h.2.2

private theorem trigProductResidual_eval (E : HeadInterpretation ℝ) (env : String → ℝ)
    (k l : TrigMonomial) :
    evalWithPowers (FieldInterpretation.real.withHeadInterpretation E) (.realWithHeads E) env (trigProductResidual k l) =
      |Real.sin (env "a" + env "b" * env "x")| ^ ((k.orders.1 : ℝ) * env "m" + (l.orders.1 : ℝ) * env "n") *
      |Real.cos (env "a" + env "b" * env "x")| ^ ((k.orders.2 : ℝ) * env "m" + (l.orders.2 : ℝ) * env "n") := by
  simp only [trigProductResidual, trigProductPhase, evalWithPowers, realWithHeads_pow_eq, withHeadInterpretation_abs]
  rfl

private theorem trigProductResidual_domain (E : HeadInterpretation ℝ) (env : String → ℝ)
    (k l : TrigMonomial) (hs : Real.sin (env "a" + env "b" * env "x") ≠ 0)
    (hc : Real.cos (env "a" + env "b" * env "x") ≠ 0) :
    DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E) (.realWithHeads E) env (trigProductResidual k l) := by
  simp only [trigProductResidual, trigProductPhase, DefinedWithPowers, true_and, evalWithPowers,
    Expr.closed, Bool.false_and, Bool.and_false, Bool.false_eq_true, false_and, false_or, and_true,
    withHeadInterpretation_abs_defined, withHeadInterpretation_abs, realWithHeads_pow_defined_iff]
  exact ⟨.inl (abs_pos.2 hs), .inl (abs_pos.2 hc)⟩

/-- The tangent or cotangent input guarantees that both residual bases are nonzero. -/
theorem trigProductReduction_holds (r : CalculusRule) (k l : TrigMonomial) (weight : Expr)
    (hk : k = .tan ∨ k = .cot) (hs : r.shape = .antiderivRec) (hx : r.x = "x")
    (hF : r.body = .app2 .mul (.app2 .mul weight (trigProductPower k "c" "m")) (trigProductPower l "d" "n"))
    (hClean : containsNoIntegral ["I1"] (.app2 .div (trigProductFactor k l) (trigProductResidual k l)) = true) :
    (trigProductReduction r k l weight).HoldsForAllExponentsWithHeads [] .real := by
  refine ⟨by simp [AllHeadsHaveMeaning], fun E _ => ?_⟩
  let I := FieldInterpretation.real.withHeadInterpretation E
  let P := PowerExtension.realWithHeads E
  have L := InterpretationLaws.realWithHeads E
  simp only [trigProductReduction, hs, hx, hF, CalculusRule.HoldsOffBranchCutsWithPowers,
    CalculusRule.HoldsAwayFromExcludedPointsWithPowers, CalculusRule.HoldsForIntegrandWithPowers]
  refine L.reduction_holds_of_factor_values ⟨by decide, hClean⟩ ?_
  intro env _ t ht
  let ρ v := Function.update env "x" v
  let z (v : ℝ) := env "a" + env "b" * v
  let X v := env "c" * k.value (z v)
  let Y v := env "d" * l.value (z v)
  let S v := Real.sin (z v)
  let C v := Real.cos (z v)
  let a := (k.orders.1 : ℝ) * env "m" + (l.orders.1 : ℝ) * env "n"
  let b := (k.orders.2 : ℝ) * env "m" + (l.orders.2 : ℝ) * env "n"
  let H v := |S v| ^ a * |C v| ^ b
  have hUpdate : ∀ v : ℝ, ρ v "a" = env "a" ∧ ρ v "b" = env "b" ∧ ρ v "c" = env "c" ∧
      ρ v "d" = env "d" ∧ ρ v "m" = env "m" ∧ ρ v "n" = env "n" ∧ ρ v "x" = v := by
    intro v
    simp [ρ, Function.update_of_ne (by decide : "a" ≠ "x"), Function.update_of_ne (by decide : "b" ≠ "x"),
      Function.update_of_ne (by decide : "c" ≠ "x"), Function.update_of_ne (by decide : "d" ≠ "x"),
      Function.update_of_ne (by decide : "m" ≠ "x"), Function.update_of_ne (by decide : "n" ≠ "x")]
  have hAt := (L.evalWithPowers_eq_exprValue_and_defined_iff (ρ t) _).2.2 ht
  obtain ⟨ha,hb,hc,hd,hm,hn,hx⟩ := hUpdate t
  have DX := trigProductPower_domain E (ρ t) k _ _ hAt.1.2
  have DY := trigProductPower_domain E (ρ t) l _ _ hAt.2
  rw [ha,hb,hc,hm,hx] at DX
  rw [ha,hb,hd,hn,hx] at DY
  have h0 : k.value (z t) ≠ 0 := right_ne_zero_of_mul (ne_zero_of_rpow_defined DX)
  obtain ⟨hs0,hc0⟩ := k.sin_cos_ne_of_quotient hk h0
  have hz : ContinuousAt z t := (continuousAt_id.const_mul _).const_add _
  have hS : ContinuousAt S t := Real.continuous_sin.continuousAt.comp hz
  have hC : ContinuousAt C t := Real.continuous_cos.continuousAt.comp hz
  have hX : ContinuousAt X t := ((k.continuousAt hs0 hc0).comp hz).const_mul _
  have hY : ContinuousAt Y t := ((l.continuousAt hs0 hc0).comp hz).const_mul _
  have hM : ∀ᶠ v in 𝓝 t, 0 < |S v| ∧ 0 < |C v| ∧
      |X v| = |env "c"| * (|S v| ^ (k.orders.1 : ℝ) * |C v| ^ (k.orders.2 : ℝ)) ∧
      |Y v| = |env "d"| * (|S v| ^ (l.orders.1 : ℝ) * |C v| ^ (l.orders.2 : ℝ)) := by
    filter_upwards [hS.eventually_ne hs0, hC.eventually_ne hc0] with v hS hC
    exact ⟨abs_pos.2 hS, abs_pos.2 hC, by simp only [X,S,C,abs_mul,k.abs_value],
      by simp only [Y,S,C,abs_mul,l.abs_value]⟩
  obtain ⟨K,hK⟩ := eventually_signed_monomial_powers_mul hX hY DX DY (abs_nonneg _) (abs_nonneg _) hM
  refine ⟨K, ?_⟩
  filter_upwards [hK,hM] with v ⟨hH,hProd⟩ ⟨hvs,hvc,_,_⟩ hsrc
  clear ha hb hc hd hm hn hx
  obtain ⟨ha,hb,hc,hd,hm,hn,hx⟩ := hUpdate v
  have hAt := (L.evalWithPowers_eq_exprValue_and_defined_iff (ρ v) _).2.2 hsrc
  have hHdef := trigProductResidual_domain E (ρ v) k l (by rw [ha,hb,hx]; exact abs_pos.1 hvs)
    (by rw [ha,hb,hx]; exact abs_pos.1 hvc)
  have ev := (L.evalWithPowers_eq_exprValue_and_defined_iff (ρ v))
  have h1 : evalWithPowers I P (ρ v) (trigProductPower k "c" "m") = X v ^ env "m" := by
    rw [trigProductPower_eval,ha,hb,hc,hm,hx]
  have h2 : evalWithPowers I P (ρ v) (trigProductPower l "d" "n") = Y v ^ env "n" := by
    rw [trigProductPower_eval,ha,hb,hd,hn,hx]
  have h3 : evalWithPowers I P (ρ v) (trigProductResidual k l) = H v := by
    rw [trigProductResidual_eval,ha,hb,hm,hn,hx]
  have hnz : H v ≠ 0 := hH.ne'
  change X v ^ env "m" * Y v ^ env "n" = K * H v at hProd
  change AllIntegrandsDefined I P (ρ v) [("I1", .app2 .mul weight (trigProductResidual k l))] ∧
    TermIsDefined I P (ρ v) (.app2 .div (trigProductFactor k l) (trigProductResidual k l)) ∧
    exprValue I P (ρ v) (.app2 .div (trigProductFactor k l) (trigProductResidual k l)) = K ∧
    K * exprValue I P (ρ v) (.app2 .mul weight (trigProductResidual k l)) =
      exprValue I P (ρ v) (.app2 .mul (.app2 .mul weight (trigProductPower k "c" "m")) (trigProductPower l "d" "n"))
  dsimp only [I, P] at h1 h2 h3 ⊢

  simp only [AllIntegrandsDefined, ← (ev _).2, ← (ev _).1, DefinedWithPowers, evalWithPowers,
    trigProductFactor, h1,h2,h3, and_true]
  refine ⟨⟨hAt.1.1,hHdef⟩, ⟨⟨hAt.1.2,hAt.2⟩,hHdef,hnz⟩, ?_, ?_⟩
  · rw [hProd, mul_div_cancel_right₀ _ hnz]
  · calc
      K * (evalWithPowers I P (ρ v) weight * H v) = evalWithPowers I P (ρ v) weight * (K * H v) := by ring
      _ = _ := by rw [← hProd, mul_assoc]

/-- For the witness the carried function is the constant `1`. -/
def trigProductExampleHead : HeadInterpretation ℝ :=
  { HeadInterpretation.none with fn := fun _ _ => 1, fnDefined := fun _ _ => True }

/-- Witness with `a = -π/4`, `b = d = 1`, `c = -1`, `m = 1/2`, and `n = -1`. -/
def trigProductExampleEnv : String → ℝ := fun s =>
  if s = "a" then -Real.pi / 4 else if s = "c" ∨ s = "n" then -1 else if s = "m" then 1/2 else 1

/-- Defined source on an interval containing zero, with a negative unscaled tangent or cotangent. -/
def TrigProductExample (r : CalculusRule) : Prop :=
  let E := trigProductExampleHead
  let I := FieldInterpretation.real.withHeadInterpretation E
  let P := PowerExtension.realWithHeads E
  (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P trigProductExampleEnv c) ∧
    ∀ᶠ v : ℝ in 𝓝 0, DefinedWithPowers I P (Function.update trigProductExampleEnv "x" v) r.body

/-- Check one genuine interval simultaneously for the tangent/cotangent product variants. -/
theorem trigProductExample (r : CalculusRule) (k l : TrigMonomial)
    (hk : k = .tan ∨ k = .cot) (hs : r.conditions = [])
    (hF : r.body = .app2 .mul (.app2 .mul (.fn "u" (.args [.var "x"])) (trigProductPower k "c" "m"))
      (trigProductPower l "d" "n")) : TrigProductExample r := by
  let z (v : ℝ) := -Real.pi / 4 + v
  have hz : ContinuousAt z 0 := continuousAt_id.const_add _
  have hR : 0 < Real.sqrt 2 / 2 := by positivity
  have hs₀ : Real.sin (z 0) = -(Real.sqrt 2 / 2) := by
    simp only [z, add_zero, neg_div, Real.sin_neg, Real.sin_pi_div_four]
  have hc₀ : Real.cos (z 0) = Real.sqrt 2 / 2 := by
    simp only [z, add_zero, neg_div, Real.cos_neg, Real.cos_pi_div_four]
  have hs0 : Real.sin (z 0) ≠ 0 := by rw [hs₀]; exact neg_ne_zero.mpr hR.ne'
  have hc0 : Real.cos (z 0) ≠ 0 := by rw [hc₀]; exact hR.ne'
  have ht0 : k.value (z 0) < 0 := by
    rcases hk with rfl | rfl
    · change Real.tan (z 0) < 0
      rw [Real.tan_eq_sin_div_cos, hs₀, hc₀]
      exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hR) hR
    · change FieldInterpretation.real.fn .cot (z 0) < 0
      rw [show FieldInterpretation.real.fn .cot (z 0) = Real.cos (z 0) * (Real.sin (z 0))⁻¹ from
        TrigAndExpLaws.real.cot_eq _]
      rw [hs₀, hc₀]
      exact mul_neg_of_pos_of_neg hR (inv_lt_zero.mpr (neg_lt_zero.mpr hR))
  refine ⟨by simp [hs], ?_⟩
  filter_upwards [(Real.continuous_sin.continuousAt.comp hz).eventually_ne hs0,
    (Real.continuous_cos.continuousAt.comp hz).eventually_ne hc0,
    ((k.continuousAt hs0 hc0).comp hz).eventually_lt_const ht0] with v hvS hvC hvK
  have hL : l.value (z v) ≠ 0 := abs_pos.1 (by
    rw [l.abs_value]
    exact mul_pos (Real.rpow_pos_of_pos (abs_pos.2 hvS) _) (Real.rpow_pos_of_pos (abs_pos.2 hvC) _))
  have hd (j : TrigMonomial) : match j with
      | .sin | .cos => True
      | .tan | .sec => Real.cos (z v) ≠ 0
      | .cot | .csc => Real.sin (z v) ≠ 0 := by
    cases j <;> trivial
  simp only [hF, trigProductPower, DefinedWithPowers, trigMonomial_domain, trigMonomial_eval, trigProductPhase,
    DefinedArgumentsWithPowers, Expr.args, evalWithPowers, Expr.closed, Bool.false_eq_true,
    false_and, false_or, true_and, and_true, realWithHeads_pow_defined_iff, trigProductExampleEnv,
    Function.update_self, Function.update_of_ne (by decide : "a" ≠ "x"), Function.update_of_ne (by decide : "b" ≠ "x"),
    Function.update_of_ne (by decide : "c" ≠ "x"), Function.update_of_ne (by decide : "d" ≠ "x"),
    Function.update_of_ne (by decide : "m" ≠ "x"), Function.update_of_ne (by decide : "n" ≠ "x"),
    String.reduceEq, ite_true, ite_false, or_false, false_or, one_mul, neg_one_mul]
  exact ⟨⟨trivial,hd k, .inl (neg_pos.mpr hvK)⟩, hd l, .inr ⟨hL,-1,by norm_num⟩⟩

end OSR.Toolkit
