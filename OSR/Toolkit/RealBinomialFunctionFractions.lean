module

public import OSR.Heads.Sum
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.RealPowers
import OSR.Toolkit.BinomialFractionSums
import OSR.Toolkit.RealRootOfUnitySums

@[expose] public section
noncomputable section

/-! # Real partial fractions in an arbitrary function -/

namespace OSR.Toolkit.RealBinomialFunctionFractions
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Heads

def mul := Expr.app2 .mul
def add := Expr.app2 .add
def sub := Expr.app2 .sub
def inv (w : Expr) := w.pow (.int (-1))
def sq (w : Expr) := w.pow (.int 2)
def a := Expr.var "a"
def b := Expr.var "b"
def n := Expr.var "n"
def v : Expr := .fn "v" (.args [.var "x"])
def count (even : Bool) := if even then mul n (inv (.int 2)) else n
def ratio := mul b (inv a)
def magnitude := Expr.app1 .abs ratio
def shift := mul (add (.int 1) (mul ratio (inv magnitude))) (inv (.int 2))
def angle (even : Bool) := mul (mul (sub (mul (.int 2) (.var "k")) shift) (.const .pi)) (inv (count even))
def scale : Expr := .fn "r" (.args [a, b, n])
def normalized (even : Bool) := mul (if even then sq v else v) scale
def term (even : Bool) :=
  let y := normalized even
  let θ := angle even
  let u := sub (.int 1) (mul y (.app1 .cos θ))
  mul u (inv (add (sq u) (sq (mul y (.app1 .sin θ)))))

def chart (r : CalculusRule) (even : Bool) : CalculusRule :=
  { r with
    shape := .antiderivRec
    result := mul (inv (mul a (count even))) (.var "I1")
    integrals := [("I1", .bind ⟨"arith1", "sum"⟩ "k" (.args [term even]) (.args [.int 1, count even]))]
    offCutComplex := []
    description := "Real partial fractions of the binomial in an arbitrary function, using rationalized conjugates"
    conditions := [.int (count even), .gt (sub (count even) shift) (.int 1), .ne a (.int 0), .ne b (.int 0), .eq (.pow scale (count even)) magnitude] }

private theorem negative_one (u : ℝ) : RealPowerIsDefined u (-1) ↔ u ≠ 0 :=
  ⟨RealPowerIsDefined.ne_zero, fun h => Or.inr ⟨h, -1, by norm_num⟩⟩

open Lean.Parser.Tactic in
macro "read_binomial_function" loc:(location)? : tactic =>
  `(tactic| simp [chart, term, angle, normalized, shift, magnitude, ratio, scale, count, a, b, n, v,
    RealBinomialFunctionFractions.mul, add, sub, inv, sq, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, eval, Defined, DefinedArguments, evalArguments, ConditionHoldsWithPowers, DefinedWithPowers,
    DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, evalBodies, DefinedSomewhere, DefinedSomewhereWithPowers, assignmentWithIntegralValues,
    assignmentWithIntegrals, assignmentWithConstantIntegralValues, Function.update, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real,
    pow_defined_iff_real, realWithHeads_pow, Real.rpow_neg_one, Real.rpow_two, intValue_real_two,
    intValue_real_neg_one, negative_one, intValue?_eq_some_iff, -abs_mul, -abs_inv, -mul_inv_rev, -mul_eq_zero] $[$loc]?)

set_option hygiene false in
macro "finish_binomial_function" "(" grouped:term ")" : tactic => `(tactic| (
  read_binomial_function at hc hF ⊢
  let m := if $grouped then env "n" * (2 : ℝ)⁻¹ else env "n"
  have hi : (∃ j : ℤ, m = j) := hc.1
  have hcut : 1 < m - (1+env "b"*(env "a")⁻¹*|env "b"*(env "a")⁻¹|⁻¹)*2⁻¹ := hc.2.1.2
  obtain ⟨_, _, ha, hb, ⟨hrd, _⟩, _, hr⟩ := hc
  have hshift : 0 ≤ (1+env "b"*(env "a")⁻¹*|env "b"*(env "a")⁻¹|⁻¹)*2⁻¹ := by
    let q := env "b"*(env "a")⁻¹
    change 0 ≤ (1+q*|q|⁻¹)*2⁻¹
    have hq : q ≠ 0 := mul_ne_zero hb (inv_ne_zero ha)
    rcases hq.lt_or_gt with hn | hp
    · rw [abs_of_neg hn, inv_neg, mul_neg, mul_inv_cancel₀ hq]
      norm_num
    · rw [abs_of_pos hp, mul_inv_cancel₀ hq]
      norm_num
  have hm : 1 < m := by linarith
  obtain ⟨j,hj⟩ := hi
  have hj0 : 0 ≤ j := by
    rw [hj] at hm
    exact_mod_cast (by linarith : (0 : ℝ) ≤ (j : ℝ))
  obtain ⟨N,rfl⟩ := Int.eq_ofNat_of_zero_le hj0
  have hN : m = (N : ℝ) := by simpa using hj
  have hN0 : N ≠ 0 := by
    intro h
    have hz : m = 0 := by simp [hN,h]
    linarith
  have hm0 : m ≠ 0 := by linarith
  let R := E.fn "r" [env "a", env "b", env "n"]
  let V := if $grouped then (E.fn "v" [t])^2 else E.fn "v" [t]
  have hVp : (E.fn "v" [t]) ^ env "n" = V ^ N := by
    first
    | rw [show env "n" = (N : ℝ) from hN, Real.rpow_natCast]; rfl
    | have h' : env "n" = (↑(2*N) : ℝ) := by
        simp only [m, ite_true] at hN
        push_cast
        linear_combination 2 * hN
      rw [h', Real.rpow_natCast, pow_mul]
      rfl
  have hR : R^N = |env "b"*(env "a")⁻¹| := by
    rw [← Real.rpow_natCast, ← hN]
    exact hr
  have hH := real_binomial_root_sum (a := env "a") (b := env "b") (v := V) hN0 ha hb (hVp ▸ hF.2) hR
  let Y := V*R
  let theta (k : ℝ) := (2*k-(1+env "b"*(env "a")⁻¹*|env "b"*(env "a")⁻¹|⁻¹)*2⁻¹)*Real.pi*m⁻¹
  let C (k : ℝ) := (1-Y*Real.cos (theta k))*(rootSumDen Y (theta k))⁻¹
  let D (k : ℝ) := ((E.fnDefined "v" [t] ∧ E.fnDefined "r" [env "a",env "b",env "n"]) ∧
    (env "a" ≠ 0 ∧ env "b"*(env "a")⁻¹ ≠ 0) ∧ m ≠ 0) ∧ rootSumDen Y (theta k) ≠ 0
  have hRatio := mul_ne_zero hb (inv_ne_zero ha)
  have hD (k : ℕ) : D ((k : ℝ)+1) := by
    refine ⟨⟨⟨hF.1.1,hrd⟩,⟨ha,hRatio⟩,hm0⟩,?_⟩
    simpa only [theta,Y,hN] using hH.1 k
  have hsum := finiteSum_from_one_eq_sum_range hS (g := ⟨C,D⟩) N hN
    (c := fun k => C ((k : ℝ)+1)) (fun k => ⟨hD k,rfl⟩)
  refine ⟨⟨⟨(hD 0).1, ⟨1, ?_⟩⟩, hsum.1.2⟩, fun w hw => ⟨mul_ne_zero ha hm0, ?_⟩⟩
  · change rootSumDen Y (theta 1) ≠ 0
    simpa only [Nat.cast_zero, zero_add] using (hD 0).2
  · change w "I1" = E.bind finiteSum.sym [C] [1,m] at hw
    change (env "a" * m)⁻¹ * w "I1" = _
    rw [hw,hsum.2,hVp]
    simpa only [C,Y,theta,hN] using hH.2
  ))

theorem holds (E : HeadInterpretation ℝ) (r : CalculusRule) (even : Bool)
    (hS : E.GivesMeaning finiteSum.sym finiteSumMeaning)
    (hx : r.x = "x")
    (hbody : r.body = mul (.int 1) (inv (add a (mul b (.pow v n))))) :
    (chart r even).HoldsForIntegrandWithPowers (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) (chart r even).body := by
  simp only [CalculusRule.HoldsForIntegrandWithPowers, chart, hx]
  refine reductionHoldsForAllExponents_of_linear ?_ ?_
  · cases even <;> decide
  cases even <;> intro env hc t hF
  · simp only [chart, hbody, hx] at hc hF ⊢
    finish_binomial_function (false)
  · simp only [chart, hbody, hx] at hc hF ⊢
    finish_binomial_function (true)

end OSR.Toolkit.RealBinomialFunctionFractions
