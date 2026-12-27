module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_04_03.ProofsLinearWeightedNestedRoot
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.LinearWeightedNestedRoot

@[expose] public section
noncomputable section

/-! # Real closed forms for the linear-weighted nested root -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

local notation "original" => rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedForm
local notation "copyRule" => rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedFormCopyFrom01_03_03

private theorem lin_real_square_conds (useCopy : Bool) (v : String → ℝ) :
    (∀ c ∈ (nestedLinearSquare (if useCopy then copyRule else original)).conditions,
      ConditionHoldsWithPowers .real PowerExtension.real v c) ↔
      (v "e" * v "g" - v "d" * v "h") ^ 2 = v "f" ^ 2 *
        (v "c" * v "g" ^ 2 - v "b" * v "g" * v "h" + v "a" * v "h" ^ 2) ∧
      2 * v "e" * (v "e" * v "g" - v "d" * v "h") = v "f" ^ 2 *
        (2 * v "c" * v "g" - v "b" * v "h") ∧
      v "h" ≠ 0 ∧ v "e" ≠ 0 ∧ v "f" ≠ 0 ∧ v "b" ≠ 0 ∧ v "c" ≠ 0 ∧ linB v = v "e" ^ 2 := by
  have h2 (u : ℝ) : ∃ n : ℤ, (2 : ℝ) = n ∧ (n < 0 → u ≠ 0) := ⟨2, by norm_num, by norm_num⟩
  cases useCopy <;> simp [nestedLinearSquare, linBExpr,
    rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedForm,
    rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedFormCopyFrom01_03_03,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.real,
    PowerExtension.real, Real.rpow_two, intValue_real_two, linB,
    sub_zero, sub_eq_zero, ← sub_eq_add_neg, h2]
  all_goals
    have he : 2 * v "e" ^ 2 * v "g" - 2 * v "d" * v "e" * v "h" =
        2 * v "e" * (v "e" * v "g" - v "d" * v "h") := by ring
    rw [he]
    tauto

private abbrev linRealV (v : String → ℝ) (x : ℝ) := v "f" * Real.sqrt (linQ v x)
private abbrev linRealU (v : String → ℝ) (x : ℝ) := v "d" + v "e" * x + linRealV v x
private abbrev linRealR (v : String → ℝ) (x : ℝ) := Real.sqrt (linRealU v x)

private theorem lin_read_real (v : String → ℝ) (x : ℝ) :
    (DefinedWithPowers .real PowerExtension.real (Function.update v "x" x) (copyRule).body ↔
      0 ≤ linQ v x ∧ 0 ≤ linRealU v x) ∧
    evalWithPowers .real PowerExtension.real (Function.update v "x" x) (copyRule).body =
      (v "g" + v "h" * x) * linRealR v x := by
  norm_num [rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedFormCopyFrom01_03_03,
    DefinedWithPowers, evalWithPowers, FieldInterpretation.real, PowerExtension.real,
    Real.rpow_two, intValue_real_two, linQ, linRealU, linRealV, linRealR]

private theorem lin_square_read_real (v : String → ℝ) (x : ℝ) (hh : v "h" ≠ 0) (he : v "e" ≠ 0)
    (hQ : 0 ≤ linQ v x) (hU : 0 ≤ linRealU v x) :
    DefinedWithPowers .real PowerExtension.real (Function.update v "x" x) nestedLinearSquareResult ∧
    evalWithPowers .real PowerExtension.real (Function.update v "x" x) nestedLinearSquareResult =
      v "h" * linearWeightedSquarePrimitive (linA v) (v "e") (linRealR v x) := by
  simp only [linQ, linRealU, linRealV] at hQ hU
  norm_num [nestedLinearSquareResult, linAExpr, linRealR, linRealU, linRealV, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.real, PowerExtension.real, Real.rpow_two, intValue_real_two, linA, linQ,
    hh, he, hQ, hU, linearWeightedSquarePrimitive, ← sub_eq_add_neg, mul_assoc]

private theorem lin_square_holds_real (useCopy : Bool) :
    (nestedLinearSquare (if useCopy then copyRule else original)).HoldsOffAllCuts .real := by
  suffices AntiderivativeHoldsForAllExponents .real PowerExtension.real "x"
      (nestedLinearSquare (if useCopy then copyRule else original)).conditions (copyRule).body nestedLinearSquareResult by
    cases useCopy <;> exact this
  intro v hc t ht
  obtain ⟨hm, hm', hh, he, _, _, _, hd⟩ := (lin_real_square_conds useCopy v).mp hc
  have hL (x : ℝ) : v "d" + v "e" * x = linA v + v "e" * linZ v x := by
    unfold linA linZ
    ring
  have hsource := ht.mono fun x hx => (lin_read_real v x).1.mp hx
  have hread := hsource.mono fun x hx => lin_square_read_real v x hh he hx.1 hx.2
  have hC : Continuous (linRealR v) := by unfold linRealR linRealU linRealV linQ; fun_prop
  have hbranch : ∀ᶠ x in 𝓝 t, linRealR v x = 0 ∨
      linRealR v x ^ 2 = 2 * (linA v + v "e" * (linZ v t + (x - t))) := by
    filter_upwards [hsource] with x hx
    have hs : linRealV v x ^ 2 = (v "d" + v "e" * x) ^ 2 := by
      rw [hL, show linRealV v x ^ 2 = v "f" ^ 2 * linQ v x by unfold linRealV; rw [mul_pow, Real.sq_sqrt hx.1],
        lin_square hh hm hm' x, hd]
      ring
    have hR := Real.sq_sqrt hx.2
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with hp | hn
    · right
      change linRealR v x ^ 2 = _ at hR
      rw [hR]
      change v "d" + v "e" * x + linRealV v x = _
      rw [hp, hL]
      unfold linZ
      ring
    · left
      change Real.sqrt (v "d" + v "e" * x + linRealV v x) = 0
      rw [hn, add_neg_cancel, Real.sqrt_zero]
  have hF := (hasDerivAt_linearWeightedSquarePrimitive_real he hC.continuousAt (fun x => Real.sqrt_nonneg _) hbranch).const_mul (v "h")
  refine ⟨hread.mono fun _ hx => hx.1, ?_⟩
  rw [(lin_read_real v t).2]
  refine (hF.congr_deriv ?_).congr_of_eventuallyEq (hread.mono fun _ hx => hx.2)
  unfold linZ
  field_simp; ring

def linZExpr : Expr := .app2 .add (.var "x") (.app2 .div (.var "g") (.var "h"))

def linRealVExpr : Expr := .app2 .mul (.var "f")
  (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))
    (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int 2))

def linRealLExpr : Expr := .app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))
def linRealRExpr : Expr := .app2 .root (.app2 .add linRealLExpr linRealVExpr) (.int 2)
def linDExpr : Expr := .app2 .sub linBExpr (.pow (.var "e") (.int 2))
def linRatioExpr : Expr := .app2 .div (.app2 .mul (.int (-2)) linAExpr) linDExpr
def linSignExpr : Expr := .app2 .mul linAExpr (.var "f")

def nestedLinearRegularResult : Expr :=
  let M := Expr.app2 .mul; let P := Expr.app2 .add; let J := Expr.app2 .div; let N := Expr.app2 .sub
  let S := fun u => Expr.pow u (.int 2)
  let A := linAExpr; let B := linBExpr; let D := linDExpr; let E := Expr.var "e"; let z := linZExpr
  let K := N linRealVExpr linRealLExpr
  let W := P (P (M (M (.int 3) (S B)) (S z)) (M (M (M A B) E) z))
    (M (M (.int 2) (S A)) (N B (M (.int 2) (S E))))
  let T := Expr.app2 .root (J (M (.int (-2)) A) K) (.int 2)
  M (.var "h") (M (J (.int 2) (M (.int 15) (S B))) (M linRealRExpr
    (N (P W (M (M A B) K)) (J (M (M (M (M (.int 4) D) (S A)) E)
      (N z (J (M (M (.int 2) E) K) D))) (M K (P (.int 1) T))))))

def nestedLinearZeroResult : Expr :=
  .app2 .mul (.var "h") (.app2 .mul
    (.app2 .mul (.app2 .div (.int 2) (.int 5)) (.pow linZExpr (.int 2))) linRealRExpr)

inductive RealLinearChart | ordinary | regular | zero

def nestedLinearReal (r : CalculusRule) (chart : RealLinearChart) : CalculusRule :=
  let u := nestedLinearOrdinary r
  match chart with
  | .ordinary => { u with id := r.id ++ "CenteredRealNonzeroRoot", conditions := u.conditions ++
      [.ne linAExpr (.int 0), .or (.gt linSignExpr (.int 0)) (.gt (.int 0) linRatioExpr)] }
  | .regular => { u with id := r.id ++ "CenteredRealRegular", conditions := u.conditions ++
      [.gt (.int 0) linSignExpr, .gt linRatioExpr (.int 0)], result := nestedLinearRegularResult }
  | .zero => { u with id := r.id ++ "CenteredRealZeroConstant", conditions := u.conditions ++
      [.eq linAExpr (.int 0)], result := nestedLinearZeroResult }

private theorem lin_real_ordinary_conds (useCopy : Bool) (v : String → ℝ) :
    (∀ c ∈ (nestedLinearOrdinary (if useCopy then copyRule else original)).conditions,
      ConditionHoldsWithPowers .real PowerExtension.real v c) ↔
      (v "e" * v "g" - v "d" * v "h") ^ 2 = v "f" ^ 2 *
        (v "c" * v "g" ^ 2 - v "b" * v "g" * v "h" + v "a" * v "h" ^ 2) ∧
      2 * v "e" * (v "e" * v "g" - v "d" * v "h") = v "f" ^ 2 *
        (2 * v "c" * v "g" - v "b" * v "h") ∧
      v "h" ≠ 0 ∧ v "e" ≠ 0 ∧ v "f" ≠ 0 ∧ v "b" ≠ 0 ∧ v "c" ≠ 0 ∧ linB v ≠ v "e" ^ 2 := by
  have h2 (u : ℝ) : ∃ n : ℤ, (2 : ℝ) = n ∧ (n < 0 → u ≠ 0) := ⟨2, by norm_num, by norm_num⟩
  cases useCopy <;> simp [nestedLinearOrdinary, linBExpr,
    rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedForm,
    rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedFormCopyFrom01_03_03,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.real,
    PowerExtension.real, Real.rpow_two, intValue_real_two, linB,
    sub_zero, sub_eq_zero, ← sub_eq_add_neg, h2]
  all_goals
    have he : 2 * v "e" ^ 2 * v "g" - 2 * v "d" * v "e" * v "h" =
        2 * v "e" * (v "e" * v "g" - v "d" * v "h") := by ring
    rw [he]
    tauto

private def LinRealGuards (chart : RealLinearChart) (v : String → ℝ) : Prop :=
  match chart with
  | .ordinary => linA v ≠ 0 ∧ (0 < linA v * v "f" ∨ (-2 * linA v) / (linB v - v "e" ^ 2) < 0)
  | .regular => linA v * v "f" < 0 ∧ 0 < (-2 * linA v) / (linB v - v "e" ^ 2)
  | .zero => linA v = 0

private theorem lin_real_chart_conditions (r : CalculusRule) (chart : RealLinearChart) (v : String → ℝ)
    (hh : v "h" ≠ 0) (hd : linB v ≠ v "e" ^ 2) :
    (∀ c ∈ (nestedLinearReal r chart).conditions, ConditionHoldsWithPowers .real PowerExtension.real v c) ↔
      (∀ c ∈ (nestedLinearOrdinary r).conditions, ConditionHoldsWithPowers .real PowerExtension.real v c) ∧
      LinRealGuards chart v := by
  have hn := sub_ne_zero.mpr hd
  unfold linB at hn
  cases chart <;> simp only [nestedLinearReal, List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil,
    false_implies, implies_true, and_true] <;>
    (simp [LinRealGuards, linAExpr, linBExpr, linDExpr, linRatioExpr, linSignExpr,
      linA, linB, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.real,
      PowerExtension.real, Real.rpow_two, intValue_real_two, hh, hn, ← sub_eq_add_neg])

private theorem lin_real_chart_read (chart : RealLinearChart) (r : CalculusRule) (v : String → ℝ) (x : ℝ)
    (hh : v "h" ≠ 0) (hB : linB v ≠ 0) (hD : linB v - v "e" ^ 2 ≠ 0)
    (hQ : 0 ≤ linQ v x) (hU : 0 ≤ linRealU v x)
    (hC : match chart with
      | .ordinary => 0 < linRealU v x
      | .regular => linRealV v x - (v "d" + v "e" * x) ≠ 0 ∧
          0 ≤ (-2 * linA v) / (linRealV v x - (v "d" + v "e" * x))
      | .zero => True) :
    DefinedWithPowers .real PowerExtension.real (Function.update v "x" x) (nestedLinearReal r chart).result ∧
    evalWithPowers .real PowerExtension.real (Function.update v "x" x) (nestedLinearReal r chart).result =
      v "h" * match chart with
      | .ordinary => linearWeightedNestedPrimitive (linA v) (v "e") (linB v) (linZ v x) (linRealR v x)
      | .regular => linearWeightedRegularPrimitive (linA v) (v "e") (linB v) (linZ v x) (linRealR v x)
          (linRealV v x - (v "d" + v "e" * x))
      | .zero => (2 / 5 : ℝ) * linZ v x ^ 2 * linRealR v x := by
  have hB' : (v "f" ^ 2 * v "c") ^ 2 ≠ 0 := pow_ne_zero 2 hB
  unfold linB at hD
  cases chart
  · have hr : linRealR v x ≠ 0 := (Real.sqrt_pos.2 hC).ne'
    simp only [linRealU, linRealR, linRealV, linQ] at hU hQ hr
    norm_num [nestedLinearReal, nestedLinearOrdinary, nestedLinearResult, linAExpr, linBExpr,
      linA, linB, linZ, linRealR, linRealU, linRealV, linQ, DefinedWithPowers, evalWithPowers,
      FieldInterpretation.real, PowerExtension.real, Real.rpow_two, intValue_real_two, hh, hB', hU, hQ, hr,
      linearWeightedNestedPrimitive, centeredY, ← sub_eq_add_neg, mul_assoc]
  · have hK := hC.1
    have hT := hC.2
    have hk : 1 + Real.sqrt ((-2 * linA v) / (linRealV v x - (v "d" + v "e" * x))) ≠ 0 := by positivity
    simp only [linRealU, linRealV, linQ, linA, neg_mul] at hU hQ hK hT hk
    norm_num [nestedLinearReal, nestedLinearRegularResult, linAExpr, linBExpr, linDExpr, linZExpr,
      linRealLExpr, linRealVExpr, linRealRExpr, linA, linB, linZ, linRealR, linRealU, linRealV, linQ,
      DefinedWithPowers, evalWithPowers, FieldInterpretation.real, PowerExtension.real, Real.rpow_two,
      intValue_real_two, hh, hB', hD, hQ, hU, hK, hT, hk, linearWeightedRegularPrimitive, centeredW, ← sub_eq_add_neg]
  · simp only [linRealU, linRealV, linQ] at hU hQ
    norm_num [nestedLinearReal, nestedLinearZeroResult, linZExpr, linRealLExpr, linRealVExpr, linRealRExpr,
      linZ, linRealR, linRealU, linRealV, linQ, DefinedWithPowers, evalWithPowers,
      FieldInterpretation.real, PowerExtension.real, Real.rpow_two, intValue_real_two, hh, hQ, hU]

private theorem lin_real_outer_pos {A E B f t : ℝ} {V : ℝ → ℝ}
    (hD : B - E ^ 2 ≠ 0)
    (hV : ContinuousAt V t)
    (hN : ∀ᶠ x in 𝓝 t, V x ^ 2 = A ^ 2 + 2 * A * E * x + B * x ^ 2 ∧
      0 ≤ A + E * x + V x) (hs : 0 ≤ f * V t)
    (hn : 0 < A * f ∨ (-2 * A) / (B - E ^ 2) < 0) : 0 < A + E * t + V t := by
  have hId (x : ℝ) (hx : V x ^ 2 = A ^ 2 + 2 * A * E * x + B * x ^ 2) :
      (A + E * x + V x) * (V x - (A + E * x)) = (B - E ^ 2) * x ^ 2 := by linear_combination hx
  refine lt_of_le_of_ne hN.self_of_nhds.2 (Ne.symm ?_)
  intro hz
  have ht : t = 0 := by
    have H := hId t hN.self_of_nhds.1
    rw [hz, zero_mul] at H
    exact not_imp_not.mp (pow_ne_zero 2) ((mul_eq_zero.mp H.symm).resolve_left hD)
  have hVt : V t = -A := by rw [ht] at hz; rw [ht]; linarith
  rcases hn with h | h
  · rw [hVt] at hs; nlinarith
  · have hK : ContinuousAt (fun x => (V x - (A + E * x)) / (B - E ^ 2)) t := by fun_prop
    have hneg := hK (gt_mem_nhds (show (V t - (A + E * t)) / (B - E ^ 2) < 0 by
      rw [hVt, ht]; simpa only [mul_zero, add_zero, show -(2 : ℝ) * A = -A - A by ring] using h))
    have he : ∀ᶠ x in 𝓝[≠] t, False := by
      filter_upwards [nhdsWithin_le_nhds hN, nhdsWithin_le_nhds hneg, self_mem_nhdsWithin] with x hX hKx hxt
      have hx : x ≠ 0 := by simpa [ht] using hxt
      have hP := hId x hX.1
      have h : (A + E * x + V x) * ((V x - (A + E * x)) / (B - E ^ 2)) = x ^ 2 := by
        rw [← mul_div_assoc, hP, mul_comm, mul_div_cancel_right₀ _ hD]
      have hp : 0 < (A + E * x + V x) * ((V x - (A + E * x)) / (B - E ^ 2)) := h ▸ sq_pos_of_ne_zero hx
      exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hX.2 hKx.le)) hp
    exact he.exists.elim fun _ h => h

private theorem lin_real_regular_k_pos {A E B f x V : ℝ}
    (hD : B - E ^ 2 ≠ 0) (hS : A * f < 0) (hA : 0 < (-2 * A) / (B - E ^ 2))
    (hs : 0 ≤ f * V) (hU : 0 ≤ A + E * x + V)
    (hV : V ^ 2 = A ^ 2 + 2 * A * E * x + B * x ^ 2) : 0 < (V - (A + E * x)) / (B - E ^ 2) := by
  by_cases hx : x = 0
  · subst x
    have h : V ^ 2 = A ^ 2 := by simpa using hV
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h with h | h
    · rw [h] at hs; nlinarith
    · rw [h]; simpa [show -A - A = -2 * A by ring] using hA
  · have H : (A + E * x + V) * ((V - (A + E * x)) / (B - E ^ 2)) = x ^ 2 := by
      rw [← mul_div_assoc, div_eq_iff hD]
      linear_combination hV
    exact (pos_and_pos_or_neg_and_neg_of_mul_pos (H ▸ sq_pos_of_ne_zero hx)).elim And.right
      (fun hn => (not_lt_of_ge hU hn.1).elim)

private theorem lin_real_chart_holds (chart : RealLinearChart) (useCopy : Bool) :
    (nestedLinearReal (if useCopy then copyRule else original) chart).HoldsOffAllCuts .real := by
  let r := if useCopy then copyRule else original
  suffices AntiderivativeHoldsForAllExponents .real PowerExtension.real "x"
      (nestedLinearReal r chart).conditions (copyRule).body (nestedLinearReal r chart).result by
    cases chart <;> cases useCopy <;> exact this
  intro v hc t ht
  have hc₀ : ∀ c ∈ (nestedLinearOrdinary r).conditions, ConditionHoldsWithPowers .real PowerExtension.real v c :=
    fun c hm => hc c (by cases chart <;> exact List.mem_append_left _ hm)
  obtain ⟨hm, hm', hh, _, hf, _, hcv, hd⟩ := (lin_real_ordinary_conds useCopy v).1 hc₀
  have hguards := ((lin_real_chart_conditions r chart v hh hd).1 hc).2
  let A := linA v; let E := v "e"; let B := linB v; let f := v "f"
  let z := linZ v t; let m := v "g" / v "h"
  let Q (x : ℝ) := (A ^ 2 + 2 * A * E * x + B * x ^ 2) / f ^ 2
  let V (x : ℝ) := f * Real.sqrt (Q x)
  let U (x : ℝ) := A + E * x + V x
  let R (x : ℝ) := Real.sqrt (U x)
  let K (x : ℝ) := V x - (A + E * x)
  have hD : B - E ^ 2 ≠ 0 := sub_ne_zero.mpr hd
  have hB : B ≠ 0 := mul_ne_zero (pow_ne_zero _ hf) hcv
  have hz (x : ℝ) : linZ v x = x + m := rfl
  have hL (x : ℝ) : v "d" + v "e" * x = A + E * linZ v x := by unfold A E linA linZ; ring
  have eqQ (x : ℝ) : linQ v x = Q (linZ v x) := (eq_div_iff (pow_ne_zero _ hf)).2 (by
    rw [mul_comm]; exact lin_square hh hm hm' x)
  have eqV (x : ℝ) : linRealV v x = V (linZ v x) := by unfold linRealV V; rw [eqQ]
  have eqU (x : ℝ) : linRealU v x = U (linZ v x) := by unfold linRealU U; rw [eqV, hL]
  have eqR (x : ℝ) : linRealR v x = R (linZ v x) := congrArg Real.sqrt (eqU x)
  have eqK (x : ℝ) : linRealV v x - (v "d" + v "e" * x) = K (linZ v x) := by unfold K; rw [eqV, hL]
  have hsource := ht.mono fun x hx => (lin_read_real v x).1.mp hx
  have hshift : ContinuousAt (fun x : ℝ => x - m) z := by fun_prop
  have hshiftz : z - m = t := add_sub_cancel_right t m
  have hn : ∀ᶠ x in 𝓝 z, 0 ≤ Q x ∧ 0 ≤ U x := by
    have H : ∀ᶠ x in 𝓝 (z - m), 0 ≤ linQ v x ∧ 0 ≤ linRealU v x := hshiftz ▸ hsource
    filter_upwards [hshift H] with x hx
    change 0 ≤ linQ v (x - m) ∧ 0 ≤ linRealU v (x - m) at hx
    rw [eqQ, eqU, hz, sub_add_cancel] at hx
    exact hx
  have hV (x : ℝ) (hx : 0 ≤ Q x) : V x ^ 2 = A ^ 2 + 2 * A * E * x + B * x ^ 2 := by
    unfold V
    rw [mul_pow, Real.sq_sqrt hx]; dsimp only [Q]; field_simp [show f ≠ 0 from hf]
  have hQ (hA : A ≠ 0) : 0 < A ^ 2 + 2 * A * E * z + B * z ^ 2 :=
    centered_quadratic_pos hA hD (hn.mono fun x hx => (div_nonneg_iff.1 hx.1).elim And.left (fun h => ((not_le_of_gt (sq_pos_of_ne_zero hf)) h.2).elim))
  have hs (x : ℝ) : 0 ≤ f * V x := by unfold V; rw [← mul_assoc, ← pow_two]; positivity
  have hZ : HasDerivAt (linZ v) 1 t := (hasDerivAt_id' t).add_const m
  have finish (P : ℝ → ℝ) (hP : HasDerivAt P (z * R z) z)
      (hread : ∀ᶠ x in 𝓝 t, DefinedWithPowers .real PowerExtension.real (Function.update v "x" x)
        (nestedLinearReal r chart).result ∧ evalWithPowers .real PowerExtension.real (Function.update v "x" x)
        (nestedLinearReal r chart).result = v "h" * P (linZ v x)) :
      (∀ᶠ x in 𝓝 t, DefinedWithPowers .real PowerExtension.real (Function.update v "x" x)
        (nestedLinearReal r chart).result) ∧ HasDerivAt
        (fun x => evalWithPowers .real PowerExtension.real (Function.update v "x" x) (nestedLinearReal r chart).result)
        (evalWithPowers .real PowerExtension.real (Function.update v "x" t) (copyRule).body) t := by
    refine ⟨hread.mono fun _ hx => hx.1, ?_⟩
    have hF := (hP.comp t hZ).const_mul (v "h")
    rw [(lin_read_real v t).2]
    refine (hF.congr_deriv ?_).congr_of_eventuallyEq (hread.mono fun _ hx => hx.2)
    rw [eqR, mul_one]; unfold z linZ; field_simp; ring
  cases chart
  · obtain ⟨hA, ho⟩ := hguards
    have hp := lin_real_outer_pos hD (by unfold V Q; fun_prop)
      (hn.mono fun x hx => ⟨hV x hx.1, hx.2⟩) (hs z) ho
    have hu : ∀ᶠ x in 𝓝 t, 0 < linRealU v x := by
      have hC : Continuous (linRealU v) := by unfold linRealU linRealV linQ; fun_prop
      exact hC.continuousAt (lt_mem_nhds (eqU t ▸ hp))
    refine finish _ (hasDerivAt_linearWeightedNestedPrimitive_real hB hf (hQ hA) hp) ?_
    filter_upwards [hsource, hu] with x hx hxu
    simpa only [eqR] using lin_real_chart_read .ordinary r v x hh hB hD hx.1 hx.2 hxu
  · obtain ⟨hsg, ha⟩ := hguards
    have hA : A ≠ 0 := left_ne_zero_of_mul hsg.ne
    have hK (x : ℝ) (hx : 0 ≤ Q x ∧ 0 ≤ U x) : 0 < K x / (B - E ^ 2) :=
      lin_real_regular_k_pos hD hsg ha (hs x) hx.2 (hV x hx.1)
    have hR (x : ℝ) (hx : 0 ≤ U x) : R x ^ 2 = U x := Real.sq_sqrt hx
    have hProd (x : ℝ) (hx : 0 ≤ Q x ∧ 0 ≤ U x) : R x ^ 2 * K x = (B - E ^ 2) * x ^ 2 := by
      rw [hR x hx.2]; unfold U K; linear_combination hV x hx.1
    have hP := hasDerivAt_linearWeightedRegularPrimitive hD ha (R := R) (K := K) (t := z)
      (by unfold K V Q; fun_prop) (hn.mono fun x hx => ⟨Real.sqrt_nonneg _, hK x hx, hProd x hx, by
        rw [hR x hx.2]; unfold K U; ring⟩) fun hzt => by
        have hu : 0 < U z := lt_of_le_of_ne hn.self_of_nhds.2 (Ne.symm fun hu => by
          have h := hProd z hn.self_of_nhds
          rw [hR z hn.self_of_nhds.2, hu, zero_mul] at h
          exact (mul_ne_zero hD (pow_ne_zero 2 hzt)) h.symm)
        exact hasDerivAt_linearWeightedNestedPrimitive_real hB hf (hQ hA) hu
    refine finish _ hP ?_
    filter_upwards [hsource] with x hx
    have hv : 0 ≤ Q (linZ v x) ∧ 0 ≤ U (linZ v x) := by rwa [← eqQ, ← eqU]
    have hk := hK _ hv
    have hkk : K (linZ v x) ≠ 0 := fun e => by simp [e] at hk
    have hT : 0 ≤ (-2 * A) / K (linZ v x) := by
      have h : (-2 * A) / K (linZ v x) = ((-2 * A) / (B - E ^ 2)) / (K (linZ v x) / (B - E ^ 2)) := by field_simp
      rw [h]; positivity
    simpa only [eqR, eqK] using lin_real_chart_read .regular r v x hh hB hD hx.1 hx.2
      (show _ ∧ _ by rw [eqK]; exact ⟨hkk, hT⟩)
  · have hA : A = 0 := hguards
    have he (x : ℝ) : Q x = (B / f ^ 2) * x ^ 2 := by unfold Q; rw [hA]; ring
    have hc : 0 ≤ B / f ^ 2 := by
      by_contra! hneg
      have hzero : ∀ᶠ x in 𝓝 z, x = 0 := hn.mono fun x hx => by
        by_contra hnx
        rw [he] at hx
        exact (not_lt_of_ge hx.1) (mul_neg_of_neg_of_pos hneg (sq_pos_of_ne_zero hnx))
      have H := (hasDerivAt_id' z).unique ((hasDerivAt_const z (0 : ℝ)).congr_of_eventuallyEq hzero)
      exact one_ne_zero H
    have hRR (x : ℝ) : R x = Real.sqrt (E * x + f * Real.sqrt ((B / f ^ 2) * x ^ 2)) := by
      unfold R U V; rw [he, hA, zero_add]
    refine finish (fun x => (2 / 5 : ℝ) * x ^ 2 * R x) ?_ ?_
    · simp only [hRR]; exact hasDerivAt_linear_weighted_zero_primitive hc
    · filter_upwards [hsource] with x hx
      simpa only [eqR] using lin_real_chart_read .zero r v x hh hB hD hx.1 hx.2 trivial

private def linChartSample (chart : RealLinearChart) (s : String) : ℝ :=
  match chart with
  | .ordinary => nestedLinearSample s
  | .regular => if s = "b" ∨ s = "c" then 2 else if s = "d" then 0 else 1
  | .zero => if s = "a" ∨ s = "c" then 3 else if s = "b" then 6 else 1

private theorem lin_real_applies (useCopy : Bool) (chart : Option RealLinearChart) :
    let r := (chart.elim nestedLinearSquare (fun c r => nestedLinearReal r c)) (if useCopy then copyRule else original)
    ∃ v : String → ℝ, (∀ c ∈ r.conditions, ConditionHoldsWithPowers .real PowerExtension.real v c) ∧
      ∀ᶠ x in 𝓝 (0 : ℝ), DefinedWithPowers .real PowerExtension.real (Function.update v "x" x) r.body := by
  let v : String → ℝ := chart.elim linSquareSample linChartSample
  refine ⟨v, ?_, ?_⟩
  · cases chart with
    | none => exact (lin_real_square_conds useCopy v).2 (by norm_num [v, linSquareSample, linB])
    | some c =>
      have hh : v "h" ≠ 0 := by cases c <;> norm_num [v, linChartSample, nestedLinearSample]
      have hd : linB v ≠ v "e" ^ 2 := by cases c <;> norm_num [v, linChartSample, nestedLinearSample, linB]
      apply (lin_real_chart_conditions _ c v hh hd).2
      refine ⟨(lin_real_ordinary_conds useCopy v).2 ?_, ?_⟩
      · cases c <;> norm_num [v, linChartSample, nestedLinearSample, linB]
      · cases c <;> norm_num [LinRealGuards, v, linChartSample, nestedLinearSample, linA, linB]
  · have hQ : Continuous (linQ v) := by unfold linQ; fun_prop
    have hU : Continuous (linRealU v) := by unfold linRealU linRealV linQ; fun_prop
    have hQt : 0 < linQ v 0 := by
      cases chart with
      | none => norm_num [v, linQ, linSquareSample]
      | some c => cases c <;> norm_num [v, linQ, linChartSample, nestedLinearSample]
    have hUt : 0 < linRealU v 0 := by
      unfold linRealU linRealV
      have hS := Real.sqrt_pos.2 hQt
      cases chart with
      | none => norm_num [v, linSquareSample]; positivity
      | some c =>
        cases c
        · norm_num [v, linChartSample, nestedLinearSample]; positivity
        · have h : 0 < Real.sqrt (linQ v 0) := hS
          simpa [v, linChartSample] using h
        · norm_num [v, linChartSample]; positivity
    have hb : ∀ᶠ x in 𝓝 (0 : ℝ), DefinedWithPowers .real PowerExtension.real (Function.update v "x" x) (copyRule).body := by
      filter_upwards [hQ.continuousAt (lt_mem_nhds hQt), hU.continuousAt (lt_mem_nhds hUt)] with x hx hy
      exact (lin_read_real v x).1.mpr ⟨hx.le, hy.le⟩
    cases chart with
    | none => cases useCopy <;> exact hb
    | some c => cases c <;> cases useCopy <;> exact hb

theorem rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedFormCenteredPerfectSquare_holds_real :
    rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedFormCenteredPerfectSquare.HoldsForAllExponents .real :=
  lin_square_holds_real false

theorem rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedFormCenteredPerfectSquare_applies_real :
    let r := rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedFormCenteredPerfectSquare
    ∃ v : String → ℝ, (∀ c ∈ r.conditions, ConditionHoldsWithPowers .real PowerExtension.real v c) ∧
      ∀ᶠ x in 𝓝 (0 : ℝ), DefinedWithPowers .real PowerExtension.real (Function.update v "x" x) r.body :=
  lin_real_applies false none

def rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedFormCenteredRealNonzeroRoot : CalculusRule :=
  nestedLinearReal original .ordinary

theorem rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedFormCenteredRealNonzeroRoot_holds_real :
    rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedFormCenteredRealNonzeroRoot.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  lin_real_chart_holds .ordinary false

theorem rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedFormCenteredRealNonzeroRoot_applies_real :
    let r := rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedFormCenteredRealNonzeroRoot
    ∃ v : String → ℝ, (∀ c ∈ r.conditions, ConditionHoldsWithPowers .real PowerExtension.real v c) ∧
      ∀ᶠ x in 𝓝 (0 : ℝ), DefinedWithPowers .real PowerExtension.real (Function.update v "x" x) r.body :=
  lin_real_applies false (some .ordinary)

def rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedFormCenteredRealRegular : CalculusRule :=
  nestedLinearReal original .regular

theorem rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedFormCenteredRealRegular_holds_real :
    rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedFormCenteredRealRegular.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  lin_real_chart_holds .regular false

theorem rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedFormCenteredRealRegular_applies_real :
    let r := rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedFormCenteredRealRegular
    ∃ v : String → ℝ, (∀ c ∈ r.conditions, ConditionHoldsWithPowers .real PowerExtension.real v c) ∧
      ∀ᶠ x in 𝓝 (0 : ℝ), DefinedWithPowers .real PowerExtension.real (Function.update v "x" x) r.body :=
  lin_real_applies false (some .regular)

def rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedFormCenteredRealZeroConstant : CalculusRule :=
  nestedLinearReal original .zero

theorem rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedFormCenteredRealZeroConstant_holds_real :
    rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedFormCenteredRealZeroConstant.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  lin_real_chart_holds .zero false

theorem rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedFormCenteredRealZeroConstant_applies_real :
    let r := rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedFormCenteredRealZeroConstant
    ∃ v : String → ℝ, (∀ c ∈ r.conditions, ConditionHoldsWithPowers .real PowerExtension.real v c) ∧
      ∀ᶠ x in 𝓝 (0 : ℝ), DefinedWithPowers .real PowerExtension.real (Function.update v "x" x) r.body :=
  lin_real_applies false (some .zero)

theorem rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedFormCopyFrom01_03_03CenteredPerfectSquare_holds_real :
    rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedFormCopyFrom01_03_03CenteredPerfectSquare.HoldsForAllExponents .real :=
  lin_square_holds_real true

theorem rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedFormCopyFrom01_03_03CenteredPerfectSquare_applies_real :
    let r := rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedFormCopyFrom01_03_03CenteredPerfectSquare
    ∃ v : String → ℝ, (∀ c ∈ r.conditions, ConditionHoldsWithPowers .real PowerExtension.real v c) ∧
      ∀ᶠ x in 𝓝 (0 : ℝ), DefinedWithPowers .real PowerExtension.real (Function.update v "x" x) r.body :=
  lin_real_applies true none

def rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedFormCopyFrom01_03_03CenteredRealNonzeroRoot : CalculusRule :=
  nestedLinearReal copyRule .ordinary

theorem rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedFormCopyFrom01_03_03CenteredRealNonzeroRoot_holds_real :
    rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedFormCopyFrom01_03_03CenteredRealNonzeroRoot.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  lin_real_chart_holds .ordinary true

theorem rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedFormCopyFrom01_03_03CenteredRealNonzeroRoot_applies_real :
    let r := rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedFormCopyFrom01_03_03CenteredRealNonzeroRoot
    ∃ v : String → ℝ, (∀ c ∈ r.conditions, ConditionHoldsWithPowers .real PowerExtension.real v c) ∧
      ∀ᶠ x in 𝓝 (0 : ℝ), DefinedWithPowers .real PowerExtension.real (Function.update v "x" x) r.body :=
  lin_real_applies true (some .ordinary)

def rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedFormCopyFrom01_03_03CenteredRealRegular : CalculusRule :=
  nestedLinearReal copyRule .regular

theorem rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedFormCopyFrom01_03_03CenteredRealRegular_holds_real :
    rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedFormCopyFrom01_03_03CenteredRealRegular.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  lin_real_chart_holds .regular true

theorem rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedFormCopyFrom01_03_03CenteredRealRegular_applies_real :
    let r := rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedFormCopyFrom01_03_03CenteredRealRegular
    ∃ v : String → ℝ, (∀ c ∈ r.conditions, ConditionHoldsWithPowers .real PowerExtension.real v c) ∧
      ∀ᶠ x in 𝓝 (0 : ℝ), DefinedWithPowers .real PowerExtension.real (Function.update v "x" x) r.body :=
  lin_real_applies true (some .regular)

def rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedFormCopyFrom01_03_03CenteredRealZeroConstant : CalculusRule :=
  nestedLinearReal copyRule .zero

theorem rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedFormCopyFrom01_03_03CenteredRealZeroConstant_holds_real :
    rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedFormCopyFrom01_03_03CenteredRealZeroConstant.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  lin_real_chart_holds .zero true

theorem rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedFormCopyFrom01_03_03CenteredRealZeroConstant_applies_real :
    let r := rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedFormCopyFrom01_03_03CenteredRealZeroConstant
    ∃ v : String → ℝ, (∀ c ∈ r.conditions, ConditionHoldsWithPowers .real PowerExtension.real v c) ∧
      ∀ᶠ x in 𝓝 (0 : ℝ), DefinedWithPowers .real PowerExtension.real (Function.update v "x" x) r.body :=
  lin_real_applies true (some .zero)

end OSR.Rubi
