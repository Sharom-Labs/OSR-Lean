module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_07_09.StatedRules003To104
public import OSR.Toolkit.IntegerLiterals

@[expose] public section
noncomputable section

/-! # Real product-to-sum rules for trigonometric quotients -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

namespace RealSineCosineQuotientProducts

def add := Expr.app2 .add
def mul := Expr.app2 .mul
def sub := Expr.app2 .sub
def div := Expr.app2 .div
def u := add (.var "a") (mul (.var "b") (.var "x"))
def v := add (.var "c") (mul (.var "d") (.var "x"))
def chart (r : CalculusRule) (sine cot : Bool) : CalculusRule :=
  let N := Expr.app1 (if sine == cot then .sin else .cos)
  let D := Expr.app1 (if cot then .sin else .cos) v
  let i := Expr.var "I1"
  let j := Expr.var "I2"
  let G := if sine then (if cot then add i j else sub j i) else (if cot then add j i else sub i j)
  { r with
    body := mul (.app1 (if sine then .sin else .cos) u) (.app1 (if cot then .cot else .tan) v)
    result := div G (.int 2)
    integrals := [("I1", div (N (add u v)) D), ("I2", div (N (sub u v)) D)]
    description := "Use real product-to-sum to combine the phases in the quotient numerator"
    conditions := [] }

open Lean.Parser.Tactic in
macro "read_real_trig_product" loc:(location)? : tactic =>
  `(tactic| simp [chart, u, v, RealSineCosineQuotientProducts.add, RealSineCosineQuotientProducts.mul,
    RealSineCosineQuotientProducts.sub, RealSineCosineQuotientProducts.div, assignmentWithIntegralValues,
    DefinedWithPowers, evalWithPowers, Function.update, FieldInterpretation.real,
    FieldInterpretation.withHeadInterpretation, intValue_real_two] $[$loc]?)

private theorem holds (E : HeadInterpretation ℝ) (r : CalculusRule) (sine cot : Bool)
    (hs : r.shape = .antiderivRec) (hx : r.x = "x") :
    (chart r sine cot).HoldsForIntegrandWithPowers (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) (chart r sine cot).body := by
  simp only [CalculusRule.HoldsForIntegrandWithPowers, chart, hs, hx]
  cases sine <;> cases cot <;> intro env _ x hF
  all_goals
    read_real_trig_product at hF ⊢
    refine ⟨hF, fun Φ hI hJ => ?_⟩
    first
    | refine ((hI.fun_sub hJ).div_const 2).congr_deriv ?_
      simp only [Real.sin_add, Real.sin_sub, Real.tan_eq_sin_div_cos]
      ring
    | refine ((hJ.fun_add hI).div_const 2).congr_deriv ?_
      simp only [Real.cos_add, Real.cos_sub, Real.cot_eq_cos_div_sin]
      ring
    | refine ((hJ.fun_sub hI).div_const 2).congr_deriv ?_
      simp only [Real.cos_add, Real.cos_sub, Real.tan_eq_sin_div_cos]
      ring
    | refine ((hI.fun_add hJ).div_const 2).congr_deriv ?_
      simp only [Real.sin_add, Real.sin_sub, Real.cot_eq_cos_div_sin]
      ring

end RealSineCosineQuotientProducts

/-- Combine the real numerator phases by product-to-sum. -/
def rubi04_07_09Rule043SinTimesTanRewritingRealProductToSum : CalculusRule :=
  { RealSineCosineQuotientProducts.chart rubi04_07_09Rule043SinTimesTanRewriting true false with id := "integration.rubi04_07_09Rule043SinTimesTanRewritingRealProductToSum" }

def rubi04_07_09Rule043SinTimesTanRewritingRealProductToSum.heads : List HeadSemantics := []

theorem rubi04_07_09Rule043SinTimesTanRewritingRealProductToSum_holds_real :
    rubi04_07_09Rule043SinTimesTanRewritingRealProductToSum.HoldsForAllExponentsWithHeads rubi04_07_09Rule043SinTimesTanRewritingRealProductToSum.heads .real :=
  ⟨by simp [rubi04_07_09Rule043SinTimesTanRewritingRealProductToSum.heads, AllHeadsHaveMeaning],
    fun E _ => RealSineCosineQuotientProducts.holds E rubi04_07_09Rule043SinTimesTanRewriting true false rfl rfl⟩

private theorem sin_tan_quotient_instance :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env : String → ℝ := fun v => if v = "a" ∨ v = "c" then Real.pi / 4 else if v = "d" then 2 else if v = "x" then 0 else 1
    DefinedWithPowers I P env rubi04_07_09Rule043SinTimesTanRewritingRealProductToSum.body := by
  simp only [rubi04_07_09Rule043SinTimesTanRewritingRealProductToSum]
  read_real_trig_product

/-- Combine the real numerator phases by product-to-sum. -/
def rubi04_07_09Rule044CosTimesCotRewritingRealProductToSum : CalculusRule :=
  { RealSineCosineQuotientProducts.chart rubi04_07_09Rule044CosTimesCotRewriting false true with id := "integration.rubi04_07_09Rule044CosTimesCotRewritingRealProductToSum" }

def rubi04_07_09Rule044CosTimesCotRewritingRealProductToSum.heads : List HeadSemantics := []

theorem rubi04_07_09Rule044CosTimesCotRewritingRealProductToSum_holds_real :
    rubi04_07_09Rule044CosTimesCotRewritingRealProductToSum.HoldsForAllExponentsWithHeads rubi04_07_09Rule044CosTimesCotRewritingRealProductToSum.heads .real :=
  ⟨by simp [rubi04_07_09Rule044CosTimesCotRewritingRealProductToSum.heads, AllHeadsHaveMeaning],
    fun E _ => RealSineCosineQuotientProducts.holds E rubi04_07_09Rule044CosTimesCotRewriting false true rfl rfl⟩

private theorem cos_cot_quotient_instance :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env : String → ℝ := fun v => if v = "a" ∨ v = "c" then Real.pi / 4 else if v = "d" then 2 else if v = "x" then 0 else 1
    DefinedWithPowers I P env rubi04_07_09Rule044CosTimesCotRewritingRealProductToSum.body := by
  simp only [rubi04_07_09Rule044CosTimesCotRewritingRealProductToSum]
  read_real_trig_product

/-- Combine the real numerator phases by product-to-sum. -/
def rubi04_07_09Rule045SinTimesCotRewritingRealProductToSum : CalculusRule :=
  { RealSineCosineQuotientProducts.chart rubi04_07_09Rule045SinTimesCotRewriting true true with id := "integration.rubi04_07_09Rule045SinTimesCotRewritingRealProductToSum" }

def rubi04_07_09Rule045SinTimesCotRewritingRealProductToSum.heads : List HeadSemantics := []

theorem rubi04_07_09Rule045SinTimesCotRewritingRealProductToSum_holds_real :
    rubi04_07_09Rule045SinTimesCotRewritingRealProductToSum.HoldsForAllExponentsWithHeads rubi04_07_09Rule045SinTimesCotRewritingRealProductToSum.heads .real :=
  ⟨by simp [rubi04_07_09Rule045SinTimesCotRewritingRealProductToSum.heads, AllHeadsHaveMeaning],
    fun E _ => RealSineCosineQuotientProducts.holds E rubi04_07_09Rule045SinTimesCotRewriting true true rfl rfl⟩

private theorem sin_cot_quotient_instance :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env : String → ℝ := fun v => if v = "a" ∨ v = "c" then Real.pi / 4 else if v = "d" then 2 else if v = "x" then 0 else 1
    DefinedWithPowers I P env rubi04_07_09Rule045SinTimesCotRewritingRealProductToSum.body := by
  simp only [rubi04_07_09Rule045SinTimesCotRewritingRealProductToSum]
  read_real_trig_product

/-- Combine the real numerator phases by product-to-sum. -/
def rubi04_07_09Rule046CosTimesTanRewritingRealProductToSum : CalculusRule :=
  { RealSineCosineQuotientProducts.chart rubi04_07_09Rule046CosTimesTanRewriting false false with id := "integration.rubi04_07_09Rule046CosTimesTanRewritingRealProductToSum" }

def rubi04_07_09Rule046CosTimesTanRewritingRealProductToSum.heads : List HeadSemantics := []

theorem rubi04_07_09Rule046CosTimesTanRewritingRealProductToSum_holds_real :
    rubi04_07_09Rule046CosTimesTanRewritingRealProductToSum.HoldsForAllExponentsWithHeads rubi04_07_09Rule046CosTimesTanRewritingRealProductToSum.heads .real :=
  ⟨by simp [rubi04_07_09Rule046CosTimesTanRewritingRealProductToSum.heads, AllHeadsHaveMeaning],
    fun E _ => RealSineCosineQuotientProducts.holds E rubi04_07_09Rule046CosTimesTanRewriting false false rfl rfl⟩

private theorem cos_tan_quotient_instance :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env : String → ℝ := fun v => if v = "a" ∨ v = "c" then Real.pi / 4 else if v = "d" then 2 else if v = "x" then 0 else 1
    DefinedWithPowers I P env rubi04_07_09Rule046CosTimesTanRewritingRealProductToSum.body := by
  simp only [rubi04_07_09Rule046CosTimesTanRewritingRealProductToSum]
  read_real_trig_product

end OSR.Rubi
