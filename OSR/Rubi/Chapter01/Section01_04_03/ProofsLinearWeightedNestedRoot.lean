module

public import OSR.Rubi.Chapter01.Section01_04_03.ProofsRules001To027ByExpansion
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.TypeStar
import OSR.FractionalPower.WithExt
import OSR.Semantics
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.LinearWeightedNestedRoot
import OSR.Toolkit.NestedQuadraticRootsComplex
import OSR.Toolkit.Trigonometric

@[expose] public section
noncomputable section

/-! # The linear-weighted nested root of §1.4.3 #12 and §1.3.3 #7 -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

local notation "original" => rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedForm
local notation "copyRule" => rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedFormCopyFrom01_03_03

private def nestedLinearSample {K : Type*} [Field K] (s : String) : K :=
  if s = "a" then 8 else if s = "b" then 10 else if s = "c" then 3 else
    if s = "d" then 3 else if s = "e" then 2 else 1

private theorem linear_nested_not_holds_real (useCopy : Bool) :
    ¬ (if useCopy then copyRule else original).HoldsForAllExponents .real := by
  let v : String → ℝ := nestedLinearSample
  suffices ¬ AntiderivativeHoldsForAllExponents .real PowerExtension.real "x"
      (if useCopy then copyRule else original).conditions (copyRule).body (copyRule).result by
    cases useCopy <;> exact this
  apply not_antiderivativeHoldsForAllExponents_of_result_not_defined v (-1)
  · cases useCopy <;> norm_num [rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedForm,
      rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedFormCopyFrom01_03_03,
      ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.real,
      PowerExtension.real, intValue_real_two, Real.rpow_two, v, nestedLinearSample]
  · have hQ : Continuous (fun x : ℝ => 8 + 10 * x + 3 * x ^ 2) := by fun_prop
    have hU : Continuous (fun x : ℝ => 3 + 2 * x + Real.sqrt (8 + 10 * x + 3 * x ^ 2)) := by fun_prop
    have hq : ∀ᶠ x in 𝓝 (-1 : ℝ), 0 < 8 + 10 * x + 3 * x ^ 2 :=
      hQ.continuousAt (lt_mem_nhds (by norm_num))
    have hu : ∀ᶠ x in 𝓝 (-1 : ℝ), 0 < 3 + 2 * x + Real.sqrt (8 + 10 * x + 3 * x ^ 2) :=
      hU.continuousAt (lt_mem_nhds (by norm_num))
    filter_upwards [hq, hu] with x hx hy
    norm_num [rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedFormCopyFrom01_03_03,
      DefinedWithPowers, evalWithPowers, FieldInterpretation.real, PowerExtension.real, intValue_real_two,
      Real.rpow_two, v, nestedLinearSample, hx.le, hy.le]
  · intro H
    have hz := H.1.2.2
    norm_num [evalWithPowers, FieldInterpretation.real, PowerExtension.real, Function.update,
      v, nestedLinearSample] at hz

/-- The printed denominator is zero at `x = -1` with both radicands strictly positive. -/
theorem rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedForm_not_holds_real :
    ¬ (original).HoldsForAllExponents .real := linear_nested_not_holds_real false
/-- The copied formula has the same zero denominator at `x = -1`, with radicands 1 and 2. -/
theorem rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedFormCopyFrom01_03_03_not_holds_real :
    ¬ (copyRule).HoldsForAllExponents .real := linear_nested_not_holds_real true

private theorem linear_nested_not_holds_complex (useCopy : Bool) :
    ¬ (if useCopy then copyRule else original).HoldsForAllExponents .complex := by
  let v : String → ℂ := nestedLinearSample
  suffices ¬ AntiderivativeHoldsForAllExponents .complex PowerExtension.complex "x"
      (if useCopy then copyRule else original).conditions (copyRule).body (copyRule).result by
    cases useCopy <;> exact this
  apply not_antiderivativeHoldsForAllExponents_of_result_not_defined v (-1)
  · cases useCopy <;> norm_num [rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedForm,
      rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedFormCopyFrom01_03_03,
      ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.complex,
      PowerExtension.complex, intValue_complex_two, Complex.cpow_ofNat, v, nestedLinearSample]
  · let Q := fun x : ℂ => 8 + 10 * x + 3 * x ^ 2
    let U := fun x : ℂ => 3 + 2 * x + ComplexFunctions.sqrt (Q x)
    have hQ : Continuous Q := by dsimp [Q]; fun_prop
    have hQt : Q (-1) = 1 := by norm_num [Q]
    have hP : Q (-1) ∈ Complex.slitPlane := by rw [hQt]; exact Complex.one_mem_slitPlane
    have hS := (complex_root_sq_eq_and_hasDerivAt (Q (-1)) ⟨intValue_complex_two, .inl hP⟩
      ((complex_sqrt_eq_zero _).not.mpr (Complex.slitPlane_ne_zero hP))).2.continuousAt.comp hQ.continuousAt
    have hU : ContinuousAt U (-1) := (by fun_prop : ContinuousAt (fun x : ℂ => 3 + 2 * x) (-1)).add hS
    have hUt : U (-1) = 2 := by norm_num [U, hQt, complex_sqrt_one]
    have hD : U (-1) ∈ Complex.slitPlane := by rw [hUt]; exact .inl (by norm_num)
    filter_upwards [hQ.continuousAt (Complex.isOpen_slitPlane.mem_nhds hP),
      hU (Complex.isOpen_slitPlane.mem_nhds hD)] with x hx hy
    change 8 + 10 * x + 3 * x ^ 2 ∈ Complex.slitPlane at hx
    change 3 + 2 * x + ComplexFunctions.sqrt (8 + 10 * x + 3 * x ^ 2) ∈ Complex.slitPlane at hy
    norm_num [rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedFormCopyFrom01_03_03,
      DefinedWithPowers, evalWithPowers, FieldInterpretation.complex, PowerExtension.complex, intValue_complex_two,
      Complex.cpow_ofNat, v, nestedLinearSample, hx, hy]
  · intro H
    have hz := H.1.2.2
    norm_num [evalWithPowers, FieldInterpretation.complex, PowerExtension.complex, Function.update,
      v, nestedLinearSample] at hz

/-- The same sample gives two slit-plane radicands and a zero denominator over ℂ. -/
theorem rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedForm_not_holds_complex :
    ¬ (original).HoldsForAllExponents .complex := linear_nested_not_holds_complex false
/-- The copied formula also divides by zero at this complex source point, off both radicand cuts. -/
theorem rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedFormCopyFrom01_03_03_not_holds_complex :
    ¬ (copyRule).HoldsForAllExponents .complex := linear_nested_not_holds_complex true

section Centering

def linAExpr : Expr := Expr.app2 .add (.var "d") (.app2 .mul (.int (-1)) (.app2 .div (.app2 .mul (.var "e") (.var "g")) (.var "h")))
def linBExpr : Expr := Expr.app2 .mul (.pow (.var "f") (.int 2)) (.var "c")

def nestedLinearResult : Expr :=
  let M := Expr.app2 .mul; let P := Expr.app2 .add; let J := Expr.app2 .div
  let S := fun u => Expr.pow u (.int 2)
  let E := Expr.var "e"
  let z := P (.var "x") (J (.var "g") (.var "h"))
  let R := Expr.app2 .root (P (P (.var "d") (M E (.var "x"))) (M (.var "f")
    (.app2 .root (P (P (.var "a") (M (.var "b") (.var "x"))) (M (.var "c") (S (.var "x")))) (.int 2)))) (.int 2)
  let W := P (P (M (M (.int 3) (S linBExpr)) (S z)) (M (M (M linAExpr linBExpr) E) z))
    (M (M (.int 2) (S linAExpr)) (P linBExpr (M (.int (-2)) (S E))))
  let Y := M (M (M (P linBExpr (M (.int (-1)) (S E))) linAExpr) z)
    (P (M linBExpr z) (M (M (.int (-4)) linAExpr) E))
  M (.var "h") (M (J (.int 2) (M (.int 15) (S linBExpr))) (P (M R W) (J Y R)))

def nestedLinearOrdinary (r : CalculusRule) : CalculusRule :=
  { r with id := r.id ++ "CenteredNondegenerate"
           conditions := r.conditions ++ [.ne linBExpr (.pow (.var "e") (.int 2))]
           result := nestedLinearResult }

def nestedLinearSquareResult : Expr :=
  let M := Expr.app2 .mul; let P := Expr.app2 .add; let J := Expr.app2 .div
  let S := fun u => Expr.pow u (.int 2)
  let E := Expr.var "e"
  let R := Expr.app2 .root (P (P (.var "d") (M E (.var "x"))) (M (.var "f")
    (.app2 .root (P (P (.var "a") (M (.var "b") (.var "x"))) (M (.var "c") (S (.var "x")))) (.int 2)))) (.int 2)
  M (.var "h") (J (M (.pow R (.int 3)) (P (M (.int 3) (S R)) (M (.int (-10)) linAExpr)))
    (M (.int 30) (S E)))

def nestedLinearSquare (r : CalculusRule) : CalculusRule :=
  { r with id := r.id ++ "CenteredPerfectSquare"
           conditions := r.conditions ++ [.eq linBExpr (.pow (.var "e") (.int 2))]
           result := nestedLinearSquareResult }

private def linA {K : Type*} [Field K] (v : String → K) : K := v "d" - v "e" * v "g" / v "h"
private def linB {K : Type*} [Field K] (v : String → K) : K := v "f" ^ 2 * v "c"
private def linZ {K : Type*} [Field K] (v : String → K) (x : K) : K := x + v "g" / v "h"
private def linQ {K : Type*} [Field K] (v : String → K) (x : K) : K := v "a" + v "b" * x + v "c" * x ^ 2

private theorem lin_square {K : Type*} [Field K] {v : String → K} (hh : v "h" ≠ 0)
    (hm : (v "e" * v "g" - v "d" * v "h") ^ 2 = v "f" ^ 2 *
      (v "c" * v "g" ^ 2 - v "b" * v "g" * v "h" + v "a" * v "h" ^ 2))
    (hm' : 2 * v "e" * (v "e" * v "g" - v "d" * v "h") = v "f" ^ 2 *
      (2 * v "c" * v "g" - v "b" * v "h")) (x : K) :
    v "f" ^ 2 * linQ v x = linA v ^ 2 + 2 * linA v * v "e" * linZ v x + linB v * linZ v x ^ 2 := by
  unfold linQ linA linZ linB
  field_simp
  linear_combination -hm + (v "h" * x + v "g") * hm'

private abbrev linV (v : String → ℂ) (x : ℂ) := v "f" * ComplexFunctions.sqrt (linQ v x)
private abbrev linU (v : String → ℂ) (x : ℂ) := v "d" + v "e" * x + linV v x
private abbrev linR (v : String → ℂ) (x : ℂ) := ComplexFunctions.sqrt (linU v x)

private theorem lin_read_complex (v : String → ℂ) (x : ℂ) :
    (DefinedWithPowers .complex PowerExtension.complex (Function.update v "x" x) (copyRule).body ↔
      (linQ v x ∈ Complex.slitPlane ∨ linQ v x = 0) ∧ (linU v x ∈ Complex.slitPlane ∨ linU v x = 0)) ∧
    evalWithPowers .complex PowerExtension.complex (Function.update v "x" x) (copyRule).body =
      (v "g" + v "h" * x) * linR v x := by
  norm_num [rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedFormCopyFrom01_03_03,
    DefinedWithPowers, evalWithPowers, FieldInterpretation.complex, PowerExtension.complex,
    Complex.cpow_ofNat, intValue_complex_two, linQ, linU, linV, linR]

private theorem lin_ordinary_read_complex (v : String → ℂ) (x : ℂ) (hh : v "h" ≠ 0)
    (hB : linB v ≠ 0) (hQ : linQ v x ∈ Complex.slitPlane) (hU : linU v x ∈ Complex.slitPlane) :
    DefinedWithPowers .complex PowerExtension.complex (Function.update v "x" x) nestedLinearResult ∧
    evalWithPowers .complex PowerExtension.complex (Function.update v "x" x) nestedLinearResult =
      v "h" * linearWeightedNestedPrimitive (linA v) (v "e") (linB v) (linZ v x) (linR v x) := by
  have hr := (complex_sqrt_eq_zero _).not.mpr (Complex.slitPlane_ne_zero hU)
  simp only [linQ, linU, linV] at hQ hU hr
  unfold linB at hB
  norm_num [nestedLinearResult, linAExpr, linBExpr, linR, linU, linV, DefinedWithPowers, evalWithPowers, FieldInterpretation.complex,
    PowerExtension.complex, Complex.cpow_ofNat, intValue_complex_two, linA, linB, linZ, linQ, hh,
    hQ, hU, hr, hB, linearWeightedNestedPrimitive, centeredW, centeredY, ← sub_eq_add_neg, mul_assoc]

private theorem lin_hasDerivAt_q (v : String → ℂ) (x : ℂ) :
    HasDerivAt (linQ v) (v "b" + 2 * v "c" * x) x := by
  unfold linQ
  convert (((hasDerivAt_id x).const_mul (v "b")).const_add (v "a")).add
    (((hasDerivAt_id x).pow 2).const_mul (v "c")) using 1
  · funext z; simp
  · simp; ring

private theorem lin_q_slit {v : String → ℂ} {t : ℂ} (hc : v "c" ≠ 0)
    (hn : ∀ᶠ x in 𝓝 t, linQ v x ∈ Complex.slitPlane ∨ linQ v x = 0) :
    linQ v t ∈ Complex.slitPlane := by
  refine slitPlane_of_eventually_slitPlane_or_zero
    (.of_forall fun x => (lin_hasDerivAt_q v x).differentiableAt) (fun h => ?_) hn
  have hz : ∀ᶠ x in 𝓝 t, v "b" + 2 * v "c" * x = 0 := (eventually_eventually_nhds.2 h).mono
    fun x hx => (lin_hasDerivAt_q v x).unique ((hasDerivAt_const x (linQ v t)).congr_of_eventuallyEq hx)
  have hd := (((hasDerivAt_id t).const_mul (2 * v "c")).const_add (v "b"))
  have he := hd.unique ((hasDerivAt_const t (0 : ℂ)).congr_of_eventuallyEq hz)
  exact (mul_ne_zero two_ne_zero hc) (by simpa using he)

private theorem lin_deriv_v {v : String → ℂ} {x : ℂ} (hf : v "f" ≠ 0)
    (hq : linQ v x ∈ Complex.slitPlane) :
    HasDerivAt (linV v) (v "f" ^ 2 * (v "b" + 2 * v "c" * x) / (2 * linV v x)) x := by
  have hS := (complex_sqrt_eq_zero _).not.mpr (Complex.slitPlane_ne_zero hq)
  have hd := (complex_root_sq_eq_and_hasDerivAt _ ⟨intValue_complex_two, .inl hq⟩ hS).2
  refine ((hd.comp x (lin_hasDerivAt_q v x)).const_mul (v "f")).congr_deriv ?_
  change v "f" * ((2 * ComplexFunctions.sqrt (linQ v x))⁻¹ * (v "b" + 2 * v "c" * x)) = _
  unfold linV
  field_simp

private theorem lin_u_slit {v : String → ℂ} {t : ℂ} (hf : v "f" ≠ 0)
    (hd : linB v ≠ v "e" ^ 2)
    (hsq : ∀ x, linV v x ^ 2 = linA v ^ 2 + 2 * linA v * v "e" * linZ v x + linB v * linZ v x ^ 2)
    (hQ : ∀ᶠ x in 𝓝 t, linQ v x ∈ Complex.slitPlane)
    (hU : ∀ᶠ x in 𝓝 t, linU v x ∈ Complex.slitPlane ∨ linU v x = 0) :
    linU v t ∈ Complex.slitPlane := by
  have hL : ∀ x : ℂ, v "d" + v "e" * x = linA v + v "e" * linZ v x := by
    intro x; unfold linA linZ; ring
  by_contra H
  have h0 : linU v t = 0 := hU.self_of_nhds.resolve_left H
  have hloc : ∀ᶠ x in 𝓝 t, linU v x = linU v t := by
    by_contra hn
    apply H
    refine slitPlane_of_eventually_slitPlane_or_zero (hQ.mono fun x hx => ?_) hn hU
    have hD := (((hasDerivAt_id x).const_mul (v "e")).const_add (v "d")).add (lin_deriv_v hf hx)
    exact hD.differentiableAt
  have hz : ∀ᶠ x in 𝓝 t, linZ v x = 0 := hloc.mono fun x hx => by
    rw [h0] at hx
    have hV : linV v x = -(linA v + v "e" * linZ v x) := by
      change v "d" + v "e" * x + linV v x = 0 at hx
      rw [hL] at hx
      linear_combination hx
    have he := hsq x
    rw [hV, neg_sq] at he
    have he' : (linB v - v "e" ^ 2) * linZ v x ^ 2 = 0 := by linear_combination -he
    exact not_imp_not.mp (pow_ne_zero 2) ((mul_eq_zero.mp he').resolve_left (sub_ne_zero.mpr hd))
  have he := ((hasDerivAt_id t).add_const (v "g" / v "h")).unique
    ((hasDerivAt_const t (0 : ℂ)).congr_of_eventuallyEq hz)
  exact one_ne_zero he

private theorem lin_complex_conds (useCopy : Bool) (v : String → ℂ) :
    (∀ c ∈ (nestedLinearOrdinary (if useCopy then copyRule else original)).conditions,
      ConditionHoldsWithPowers .complex PowerExtension.complex v c) ↔
      (v "e" * v "g" - v "d" * v "h") ^ 2 = v "f" ^ 2 *
        (v "c" * v "g" ^ 2 - v "b" * v "g" * v "h" + v "a" * v "h" ^ 2) ∧
      2 * v "e" * (v "e" * v "g" - v "d" * v "h") = v "f" ^ 2 *
        (2 * v "c" * v "g" - v "b" * v "h") ∧
      v "h" ≠ 0 ∧ v "e" ≠ 0 ∧ v "f" ≠ 0 ∧ v "b" ≠ 0 ∧ v "c" ≠ 0 ∧ linB v ≠ v "e" ^ 2 := by
  have h2 (u : ℂ) : ∃ n : ℤ, (2 : ℂ) = n ∧ (n < 0 → u ≠ 0) := ⟨2, by norm_num, by norm_num⟩
  cases useCopy <;> simp [nestedLinearOrdinary, linBExpr,
    rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedForm,
    rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedFormCopyFrom01_03_03,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.complex,
    PowerExtension.complex, Complex.cpow_ofNat, intValue_complex_two, linB,
    sub_zero, sub_eq_zero, ← sub_eq_add_neg, h2]
  all_goals
    have he : 2 * v "e" ^ 2 * v "g" - 2 * v "d" * v "e" * v "h" =
        2 * v "e" * (v "e" * v "g" - v "d" * v "h") := by ring
    rw [he]
    tauto

private theorem lin_complex_square_conds (useCopy : Bool) (v : String → ℂ) :
    (∀ c ∈ (nestedLinearSquare (if useCopy then copyRule else original)).conditions,
      ConditionHoldsWithPowers .complex PowerExtension.complex v c) ↔
      (v "e" * v "g" - v "d" * v "h") ^ 2 = v "f" ^ 2 *
        (v "c" * v "g" ^ 2 - v "b" * v "g" * v "h" + v "a" * v "h" ^ 2) ∧
      2 * v "e" * (v "e" * v "g" - v "d" * v "h") = v "f" ^ 2 *
        (2 * v "c" * v "g" - v "b" * v "h") ∧
      v "h" ≠ 0 ∧ v "e" ≠ 0 ∧ v "f" ≠ 0 ∧ v "b" ≠ 0 ∧ v "c" ≠ 0 ∧ linB v = v "e" ^ 2 := by
  have h2 (u : ℂ) : ∃ n : ℤ, (2 : ℂ) = n ∧ (n < 0 → u ≠ 0) := ⟨2, by norm_num, by norm_num⟩
  cases useCopy <;> simp [nestedLinearSquare, linBExpr,
    rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedForm,
    rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedFormCopyFrom01_03_03,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.complex,
    PowerExtension.complex, Complex.cpow_ofNat, intValue_complex_two, linB,
    sub_zero, sub_eq_zero, ← sub_eq_add_neg, h2]
  all_goals
    have he : 2 * v "e" ^ 2 * v "g" - 2 * v "d" * v "e" * v "h" =
        2 * v "e" * (v "e" * v "g" - v "d" * v "h") := by ring
    rw [he]
    tauto

private theorem lin_ordinary_holds_complex (useCopy : Bool) :
    (nestedLinearOrdinary (if useCopy then copyRule else original)).HoldsForAllExponents .complex := by
  suffices AntiderivativeHoldsForAllExponents .complex PowerExtension.complex "x"
      (nestedLinearOrdinary (if useCopy then copyRule else original)).conditions (copyRule).body nestedLinearResult by
    cases useCopy <;> exact this
  intro v hc t ht
  obtain ⟨hm, hm', hh, _, hf, _, hc, hd⟩ := (lin_complex_conds useCopy v).mp hc
  have hB : linB v ≠ 0 := mul_ne_zero (pow_ne_zero _ hf) hc
  have hs (x : ℂ) : linV v x ^ 2 = linA v ^ 2 + 2 * linA v * v "e" * linZ v x + linB v * linZ v x ^ 2 := by
    rw [show linV v x ^ 2 = v "f" ^ 2 * linQ v x by
      unfold linV; rw [mul_pow, Registry.complex_sqrt_sq]]
    exact lin_square hh hm hm' x
  have hsource := ht.mono fun x hx => (lin_read_complex v x).1.mp hx
  have hQ := (eventually_eventually_nhds.2 (hsource.mono fun _ hx => hx.1)).mono fun _ hx => lin_q_slit hc hx
  have hU := ((eventually_eventually_nhds.2 hQ).and (eventually_eventually_nhds.2 (hsource.mono fun _ hx => hx.2))).mono
    fun _ hx => lin_u_slit hf hd hs hx.1 hx.2
  have hread := (hQ.and hU).mono fun x hx => lin_ordinary_read_complex v x hh hB hx.1 hx.2
  refine ⟨hread.mono fun _ hx => hx.1, ?_⟩
  have hdV := lin_deriv_v hf hQ.self_of_nhds
  have hv' : v "f" ^ 2 * (v "b" + 2 * v "c" * t) / (2 * linV v t) =
      (linA v * v "e" + linB v * linZ v t) / linV v t := by
    rw [div_eq_div_iff (mul_ne_zero two_ne_zero (mul_ne_zero hf
      ((complex_sqrt_eq_zero _).not.mpr (Complex.slitPlane_ne_zero hQ.self_of_nhds))))
      (mul_ne_zero hf ((complex_sqrt_eq_zero _).not.mpr (Complex.slitPlane_ne_zero hQ.self_of_nhds)))]
    apply mul_right_cancel₀ (mul_ne_zero hf ((complex_sqrt_eq_zero _).not.mpr (Complex.slitPlane_ne_zero hQ.self_of_nhds)))
    unfold linA linB linZ
    field_simp
    linear_combination ComplexFunctions.sqrt (linQ v t) ^ 2 * hm'
  rw [hv'] at hdV
  have hU' := (((hasDerivAt_id t).const_mul (v "e")).const_add (v "d")).add hdV
  have hNz := (complex_sqrt_eq_zero _).not.mpr (Complex.slitPlane_ne_zero hU.self_of_nhds)
  have hroot := (complex_root_sq_eq_and_hasDerivAt _ ⟨intValue_complex_two, .inl hU.self_of_nhds⟩ hNz).2
  let R := fun z => linR v (z - v "g" / v "h")
  have htrans : linZ v t - v "g" / v "h" = t := add_sub_cancel_right ..
  have hre : R (linZ v t) = linR v t := congrArg (linR v) htrans
  have hr0 : R (linZ v t) ^ 2 = linA v + v "e" * linZ v t + linV v t := by
    rw [hre]
    change ComplexFunctions.sqrt (linU v t) ^ 2 = _
    rw [Registry.complex_sqrt_sq]
    unfold linU linA linZ
    ring
  have hr' : HasDerivAt R ((v "e" + (linA v * v "e" + linB v * linZ v t) / linV v t) / (2 * R (linZ v t))) (linZ v t) := by
    rw [hre]
    have hh' := (hasDerivAt_id (linZ v t)).sub_const (v "g" / v "h")
    have hroot' := hroot.comp t hU'
    rw [← htrans] at hroot'
    refine (hroot'.comp (linZ v t) hh').congr_deriv ?_
    rw [htrans]

    change (2 * linR v t)⁻¹ * (v "e" * 1 + _) * 1 = _
    simp only [mul_one, div_eq_mul_inv, mul_comm ((2 * linR v t)⁻¹)]
  have hVV : linV v t ≠ 0 := mul_ne_zero hf ((complex_sqrt_eq_zero _).not.mpr (Complex.slitPlane_ne_zero hQ.self_of_nhds))
  have hF := hasDerivAt_linearWeightedNestedPrimitive hB hVV (hre ▸ hNz) (hs t) hr0 hr'
  have hF' := (hF.comp t ((hasDerivAt_id t).add_const (v "g" / v "h"))).const_mul (v "h")
  rw [(lin_read_complex v t).2]
  refine (hF'.congr_deriv ?_).congr_of_eventuallyEq ?_
  · rw [hre, mul_one]
    unfold linZ
    field_simp
    ring
  · filter_upwards [hread] with x hx
    change _ = v "h" * linearWeightedNestedPrimitive (linA v) (v "e") (linB v) (linZ v x) (R (linZ v x))
    rw [show R (linZ v x) = linR v x by unfold R linZ; rw [add_sub_cancel_right]]
    exact hx.2

private theorem lin_square_read_complex (v : String → ℂ) (x : ℂ) (hh : v "h" ≠ 0) (he : v "e" ≠ 0)
    (hQ : linQ v x ∈ Complex.slitPlane ∨ linQ v x = 0)
    (hU : linU v x ∈ Complex.slitPlane ∨ linU v x = 0) :
    DefinedWithPowers .complex PowerExtension.complex (Function.update v "x" x) nestedLinearSquareResult ∧
    evalWithPowers .complex PowerExtension.complex (Function.update v "x" x) nestedLinearSquareResult =
      v "h" * linearWeightedSquarePrimitive (linA v) (v "e") (linR v x) := by
  simp only [linQ, linU, linV] at hQ hU
  norm_num [nestedLinearSquareResult, linAExpr, linR, linU, linV, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.complex, PowerExtension.complex, Complex.cpow_ofNat, intValue_complex_two, linA, linQ,
    hh, he, hQ, hU, linearWeightedSquarePrimitive, ← sub_eq_add_neg, mul_assoc]

private theorem lin_square_holds_complex (useCopy : Bool) :
    (nestedLinearSquare (if useCopy then copyRule else original)).HoldsForAllExponents .complex := by
  suffices AntiderivativeHoldsForAllExponents .complex PowerExtension.complex "x"
      (nestedLinearSquare (if useCopy then copyRule else original)).conditions (copyRule).body nestedLinearSquareResult by
    cases useCopy <;> exact this
  intro v hc t ht
  obtain ⟨hm, hm', hh, he, hf, _, hc, hd⟩ := (lin_complex_square_conds useCopy v).mp hc
  have hL (x : ℂ) : v "d" + v "e" * x = linA v + v "e" * linZ v x := by
    unfold linA linZ
    ring
  have hs (x : ℂ) : linV v x ^ 2 = (v "d" + v "e" * x) ^ 2 := by
    rw [hL, show linV v x ^ 2 = v "f" ^ 2 * linQ v x by unfold linV; rw [mul_pow, Registry.complex_sqrt_sq],
      lin_square hh hm hm' x, hd]
    ring
  have hsource := ht.mono fun x hx => (lin_read_complex v x).1.mp hx
  have hQ := (eventually_eventually_nhds.2 (hsource.mono fun _ hx => hx.1)).mono fun _ hx => lin_q_slit hc hx
  have hread := hsource.mono fun x hx => lin_square_read_complex v x hh he hx.1 hx.2
  have hUn : ∀ᶠ x in 𝓝 t, linU v x ∈ Complex.slitPlane ∨ linU v x = 0 := hsource.mono fun _ hx => hx.2
  refine ⟨hread.mono fun _ hx => hx.1, ?_⟩
  by_cases htU : linU v t = 0
  · have hU : ∀ᶠ x in 𝓝 t, linU v x = linU v t := by
      by_contra hnot
      refine Complex.slitPlane_ne_zero (slitPlane_of_eventually_slitPlane_or_zero ?_ hnot hUn) htU
      exact hQ.mono fun x hx => ((((hasDerivAt_id x).const_mul (v "e")).const_add (v "d")).add
        (lin_deriv_v hf hx)).differentiableAt
    have hR : ∀ᶠ x in 𝓝 t, linR v x = 0 := hU.mono fun x hx => (complex_sqrt_eq_zero _).2 (hx.trans htU)
    have K : (v "g" + v "h" * t) * linR v t = 0 := by rw [hR.self_of_nhds, mul_zero]
    rw [(lin_read_complex v t).2, K]
    refine (hasDerivAt_const t (0 : ℂ)).congr_of_eventuallyEq ?_
    filter_upwards [hread, hR] with x hx hr
    rw [hx.2, hr]
    simp [linearWeightedSquarePrimitive]
  · have htS := hUn.self_of_nhds.resolve_right htU
    have hUD := (((hasDerivAt_id t).const_mul (v "e")).const_add (v "d")).add (lin_deriv_v hf hQ.self_of_nhds)
    have hV : linV v =ᶠ[𝓝 t] fun x => v "d" + v "e" * x := by
      filter_upwards [hUD.continuousAt.eventually_ne htU] with x hx
      refine (sq_eq_sq_iff_eq_or_eq_neg.1 (hs x)).resolve_right fun h => hx ?_
      change v "d" + v "e" * x + linV v x = 0
      rw [h, add_neg_cancel]
    have hE : HasDerivAt (linU v) (2 * v "e") t := by
      have hD := (((hasDerivAt_id t).const_mul (v "e")).const_add (v "d")).const_mul 2
      refine (hD.congr_deriv (by simp)).congr_of_eventuallyEq ?_
      exact hV.mono fun x hx => by change _ + linV v x = _; rw [hx]; simp only [id_eq]; ring
    have hR0 : linR v t ≠ 0 := (complex_sqrt_eq_zero _).not.mpr htU
    have hR := (complex_root_sq_eq_and_hasDerivAt _ ⟨intValue_complex_two, .inl htS⟩ hR0).2
    have hR' : HasDerivAt (linR v) (v "e" / linR v t) t := by
      refine (hR.comp t hE).congr_deriv ?_
      change (2 * linR v t)⁻¹ * (2 * v "e") = _
      field_simp
    have hR2 : linR v t ^ 2 = 2 * (linA v + v "e" * linZ v t) := by
      change ComplexFunctions.sqrt (linU v t) ^ 2 = _
      rw [Registry.complex_sqrt_sq]
      change v "d" + v "e" * t + linV v t = _
      have hVt : linV v t = v "d" + v "e" * t := hV.self_of_nhds
      rw [hVt]
      linear_combination 2 * hL t
    have hF := (hasDerivAt_linearWeightedSquarePrimitive he hR0 hR2 hR').const_mul (v "h")
    rw [(lin_read_complex v t).2]
    refine (hF.congr_deriv ?_).congr_of_eventuallyEq (hread.mono fun _ hx => hx.2)
    unfold linZ
    field_simp; ring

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
    (nestedLinearSquare (if useCopy then copyRule else original)).HoldsForAllExponents .real := by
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
    (nestedLinearReal (if useCopy then copyRule else original) chart).HoldsForAllExponents .real := by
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

private def linSquareSample {F : Type*} [Field F] (s : String) : F :=
  if s = "a" then 9 else if s = "b" then 12 else if s = "c" then 4 else
    if s = "d" then 3 else if s = "e" then 2 else 1

private def linChartSample (chart : RealLinearChart) (s : String) : ℝ :=
  match chart with
  | .ordinary => nestedLinearSample s
  | .regular => if s = "b" ∨ s = "c" then 2 else if s = "d" then 0 else 1
  | .zero => if s = "a" ∨ s = "c" then 3 else if s = "b" then 6 else 1

private theorem lin_complex_applies (useCopy square : Bool) :
    let r := (if square then nestedLinearSquare else nestedLinearOrdinary) (if useCopy then copyRule else original)
    ∃ v : String → ℂ, (∀ c ∈ r.conditions, ConditionHoldsWithPowers .complex PowerExtension.complex v c) ∧
      ∀ᶠ x in 𝓝 (-1 : ℂ), DefinedWithPowers .complex PowerExtension.complex (Function.update v "x" x) r.body := by
  let v : String → ℂ := if square then linSquareSample else nestedLinearSample
  refine ⟨v, ?_, ?_⟩
  · cases square
    · exact (lin_complex_conds useCopy v).2 (by norm_num [v, nestedLinearSample, linB])
    · exact (lin_complex_square_conds useCopy v).2 (by norm_num [v, linSquareSample, linB])
  · have hQ : Continuous (linQ v) := by unfold linQ; fun_prop
    have hQt : linQ v (-1) = 1 := by cases square <;> norm_num [v, linQ, nestedLinearSample, linSquareSample]
    have hP : linQ v (-1) ∈ Complex.slitPlane := by rw [hQt]; exact Complex.one_mem_slitPlane
    have hS := (complex_root_sq_eq_and_hasDerivAt (linQ v (-1)) ⟨intValue_complex_two, .inl hP⟩
      ((complex_sqrt_eq_zero _).not.mpr (Complex.slitPlane_ne_zero hP))).2.continuousAt.comp hQ.continuousAt
    have hU : ContinuousAt (linU v) (-1) := (by fun_prop : ContinuousAt (fun x : ℂ => v "d" + v "e" * x) (-1)).add
      (hS.const_mul (v "f"))
    have hUt : linU v (-1) = 2 := by
      change v "d" + v "e" * (-1) + v "f" * ComplexFunctions.sqrt (linQ v (-1)) = _
      rw [hQt, complex_sqrt_one]
      cases square <;> norm_num [v, nestedLinearSample, linSquareSample]
    have hD : linU v (-1) ∈ Complex.slitPlane := by rw [hUt]; exact .inl (by norm_num)
    have hb : ∀ᶠ x in 𝓝 (-1 : ℂ), DefinedWithPowers .complex PowerExtension.complex (Function.update v "x" x) (copyRule).body := by
      filter_upwards [hQ.continuousAt (Complex.isOpen_slitPlane.mem_nhds hP), hU (Complex.isOpen_slitPlane.mem_nhds hD)] with x hx hy
      exact (lin_read_complex v x).1.mpr ⟨.inl hx, .inl hy⟩
    cases square <;> cases useCopy <;> exact hb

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

def rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedFormCenteredNondegenerate : CalculusRule :=
  nestedLinearOrdinary original

theorem rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedFormCenteredNondegenerate_holds_complex :
    rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedFormCenteredNondegenerate.HoldsForAllExponents .complex :=
  lin_ordinary_holds_complex false

theorem rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedFormCenteredNondegenerate_applies_complex :
    let r := rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedFormCenteredNondegenerate
    ∃ v : String → ℂ, (∀ c ∈ r.conditions, ConditionHoldsWithPowers .complex PowerExtension.complex v c) ∧
      ∀ᶠ x in 𝓝 (-1 : ℂ), DefinedWithPowers .complex PowerExtension.complex (Function.update v "x" x) r.body :=
  lin_complex_applies false false

def rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedFormCenteredPerfectSquare : CalculusRule :=
  nestedLinearSquare original

theorem rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedFormCenteredPerfectSquare_holds_real :
    rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedFormCenteredPerfectSquare.HoldsForAllExponents .real :=
  lin_square_holds_real false

theorem rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedFormCenteredPerfectSquare_applies_real :
    let r := rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedFormCenteredPerfectSquare
    ∃ v : String → ℝ, (∀ c ∈ r.conditions, ConditionHoldsWithPowers .real PowerExtension.real v c) ∧
      ∀ᶠ x in 𝓝 (0 : ℝ), DefinedWithPowers .real PowerExtension.real (Function.update v "x" x) r.body :=
  lin_real_applies false none

theorem rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedFormCenteredPerfectSquare_holds_complex :
    rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedFormCenteredPerfectSquare.HoldsForAllExponents .complex :=
  lin_square_holds_complex false

theorem rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedFormCenteredPerfectSquare_applies_complex :
    let r := rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedFormCenteredPerfectSquare
    ∃ v : String → ℂ, (∀ c ∈ r.conditions, ConditionHoldsWithPowers .complex PowerExtension.complex v c) ∧
      ∀ᶠ x in 𝓝 (-1 : ℂ), DefinedWithPowers .complex PowerExtension.complex (Function.update v "x" x) r.body :=
  lin_complex_applies false true

def rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedFormCenteredRealNonzeroRoot : CalculusRule :=
  nestedLinearReal original .ordinary

theorem rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedFormCenteredRealNonzeroRoot_holds_real :
    rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedFormCenteredRealNonzeroRoot.HoldsForAllExponents .real :=
  lin_real_chart_holds .ordinary false

theorem rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedFormCenteredRealNonzeroRoot_applies_real :
    let r := rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedFormCenteredRealNonzeroRoot
    ∃ v : String → ℝ, (∀ c ∈ r.conditions, ConditionHoldsWithPowers .real PowerExtension.real v c) ∧
      ∀ᶠ x in 𝓝 (0 : ℝ), DefinedWithPowers .real PowerExtension.real (Function.update v "x" x) r.body :=
  lin_real_applies false (some .ordinary)

def rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedFormCenteredRealRegular : CalculusRule :=
  nestedLinearReal original .regular

theorem rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedFormCenteredRealRegular_holds_real :
    rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedFormCenteredRealRegular.HoldsForAllExponents .real :=
  lin_real_chart_holds .regular false

theorem rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedFormCenteredRealRegular_applies_real :
    let r := rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedFormCenteredRealRegular
    ∃ v : String → ℝ, (∀ c ∈ r.conditions, ConditionHoldsWithPowers .real PowerExtension.real v c) ∧
      ∀ᶠ x in 𝓝 (0 : ℝ), DefinedWithPowers .real PowerExtension.real (Function.update v "x" x) r.body :=
  lin_real_applies false (some .regular)

def rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedFormCenteredRealZeroConstant : CalculusRule :=
  nestedLinearReal original .zero

theorem rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedFormCenteredRealZeroConstant_holds_real :
    rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedFormCenteredRealZeroConstant.HoldsForAllExponents .real :=
  lin_real_chart_holds .zero false

theorem rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedFormCenteredRealZeroConstant_applies_real :
    let r := rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedFormCenteredRealZeroConstant
    ∃ v : String → ℝ, (∀ c ∈ r.conditions, ConditionHoldsWithPowers .real PowerExtension.real v c) ∧
      ∀ᶠ x in 𝓝 (0 : ℝ), DefinedWithPowers .real PowerExtension.real (Function.update v "x" x) r.body :=
  lin_real_applies false (some .zero)

def rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedFormCopyFrom01_03_03CenteredNondegenerate : CalculusRule :=
  nestedLinearOrdinary copyRule

theorem rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedFormCopyFrom01_03_03CenteredNondegenerate_holds_complex :
    rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedFormCopyFrom01_03_03CenteredNondegenerate.HoldsForAllExponents .complex :=
  lin_ordinary_holds_complex true

theorem rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedFormCopyFrom01_03_03CenteredNondegenerate_applies_complex :
    let r := rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedFormCopyFrom01_03_03CenteredNondegenerate
    ∃ v : String → ℂ, (∀ c ∈ r.conditions, ConditionHoldsWithPowers .complex PowerExtension.complex v c) ∧
      ∀ᶠ x in 𝓝 (-1 : ℂ), DefinedWithPowers .complex PowerExtension.complex (Function.update v "x" x) r.body :=
  lin_complex_applies true false

def rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedFormCopyFrom01_03_03CenteredPerfectSquare : CalculusRule :=
  nestedLinearSquare copyRule

theorem rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedFormCopyFrom01_03_03CenteredPerfectSquare_holds_real :
    rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedFormCopyFrom01_03_03CenteredPerfectSquare.HoldsForAllExponents .real :=
  lin_square_holds_real true

theorem rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedFormCopyFrom01_03_03CenteredPerfectSquare_applies_real :
    let r := rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedFormCopyFrom01_03_03CenteredPerfectSquare
    ∃ v : String → ℝ, (∀ c ∈ r.conditions, ConditionHoldsWithPowers .real PowerExtension.real v c) ∧
      ∀ᶠ x in 𝓝 (0 : ℝ), DefinedWithPowers .real PowerExtension.real (Function.update v "x" x) r.body :=
  lin_real_applies true none

theorem rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedFormCopyFrom01_03_03CenteredPerfectSquare_holds_complex :
    rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedFormCopyFrom01_03_03CenteredPerfectSquare.HoldsForAllExponents .complex :=
  lin_square_holds_complex true

theorem rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedFormCopyFrom01_03_03CenteredPerfectSquare_applies_complex :
    let r := rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedFormCopyFrom01_03_03CenteredPerfectSquare
    ∃ v : String → ℂ, (∀ c ∈ r.conditions, ConditionHoldsWithPowers .complex PowerExtension.complex v c) ∧
      ∀ᶠ x in 𝓝 (-1 : ℂ), DefinedWithPowers .complex PowerExtension.complex (Function.update v "x" x) r.body :=
  lin_complex_applies true true

def rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedFormCopyFrom01_03_03CenteredRealNonzeroRoot : CalculusRule :=
  nestedLinearReal copyRule .ordinary

theorem rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedFormCopyFrom01_03_03CenteredRealNonzeroRoot_holds_real :
    rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedFormCopyFrom01_03_03CenteredRealNonzeroRoot.HoldsForAllExponents .real :=
  lin_real_chart_holds .ordinary true

theorem rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedFormCopyFrom01_03_03CenteredRealNonzeroRoot_applies_real :
    let r := rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedFormCopyFrom01_03_03CenteredRealNonzeroRoot
    ∃ v : String → ℝ, (∀ c ∈ r.conditions, ConditionHoldsWithPowers .real PowerExtension.real v c) ∧
      ∀ᶠ x in 𝓝 (0 : ℝ), DefinedWithPowers .real PowerExtension.real (Function.update v "x" x) r.body :=
  lin_real_applies true (some .ordinary)

def rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedFormCopyFrom01_03_03CenteredRealRegular : CalculusRule :=
  nestedLinearReal copyRule .regular

theorem rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedFormCopyFrom01_03_03CenteredRealRegular_holds_real :
    rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedFormCopyFrom01_03_03CenteredRealRegular.HoldsForAllExponents .real :=
  lin_real_chart_holds .regular true

theorem rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedFormCopyFrom01_03_03CenteredRealRegular_applies_real :
    let r := rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedFormCopyFrom01_03_03CenteredRealRegular
    ∃ v : String → ℝ, (∀ c ∈ r.conditions, ConditionHoldsWithPowers .real PowerExtension.real v c) ∧
      ∀ᶠ x in 𝓝 (0 : ℝ), DefinedWithPowers .real PowerExtension.real (Function.update v "x" x) r.body :=
  lin_real_applies true (some .regular)

def rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedFormCopyFrom01_03_03CenteredRealZeroConstant : CalculusRule :=
  nestedLinearReal copyRule .zero

theorem rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedFormCopyFrom01_03_03CenteredRealZeroConstant_holds_real :
    rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedFormCopyFrom01_03_03CenteredRealZeroConstant.HoldsForAllExponents .real :=
  lin_real_chart_holds .zero true

theorem rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedFormCopyFrom01_03_03CenteredRealZeroConstant_applies_real :
    let r := rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedFormCopyFrom01_03_03CenteredRealZeroConstant
    ∃ v : String → ℝ, (∀ c ∈ r.conditions, ConditionHoldsWithPowers .real PowerExtension.real v c) ∧
      ∀ᶠ x in 𝓝 (0 : ℝ), DefinedWithPowers .real PowerExtension.real (Function.update v "x" x) r.body :=
  lin_real_applies true (some .zero)

end Centering

end OSR.Rubi
