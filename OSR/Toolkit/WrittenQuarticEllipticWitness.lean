module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.RealCounterexample
public import OSR.Toolkit.ComplexSquareRoots
public import OSR.Toolkit.UndefinedWrittenResult
import OSR.FractionalPower.PrincipalValues.VaryingCuts

@[expose] public section

/-! # Regular quartic sources for written elliptic charts

The source only sees the quartic. A root in its written elliptic answer
can also depend on a normalized factor or a quotient by the intercept.
-/

namespace OSR.Toolkit.WrittenQuarticEllipticWitness

open OSR.Calculus OSR.FractionalPower Filter Topology
open OSR.FractionalPower.RealCounterexample

abbrev v := Expr.var
abbrev z := Expr.int
abbrev add := Expr.app2 .add
abbrev mul := Expr.app2 .mul
abbrev inv := fun u => Expr.pow u (z (-1))
abbrev square := fun u => Expr.pow u (z 2)
abbrev root := fun u => Expr.app2 .root u (z 2)
abbrev a := v "a"
abbrev b := v "b"
abbrev c := v "c"
abbrev d := v "d"
abbrev e := v "e"
abbrev delta := add (square b) (mul (mul (mul (z (-1)) (z 4)) a) c)
abbrev q := root delta
abbrev minusRoot := add b (mul (z (-1)) q)
abbrev rootRatio := mul minusRoot (inv a)
abbrev foldedScale := Expr.pow (mul c (inv a)) (inv (z 4))
abbrev weightedBalance := add (mul (mul (z 2) c) d) (mul (mul (z (-1)) e) minusRoot)

abbrev tangentTests : List Condition := [.gt delta (z 0), .gt rootRatio (z 0)]
abbrev oppositeTests (weighted : Bool) : List Condition := [.gt delta (z 0), .gt (z 0) rootRatio] ++
  (if weighted then [.eq weightedBalance (z 0)] else [])
abbrev foldedTests (weighted : Bool) : List Condition := [.ne delta (z 0), .gt (mul c (inv a)) (z 0)] ++
  (if weighted then [.eq (add e (mul d (square foldedScale))) (z 0)] else [])

abbrev slopeBalance := add (mul c d) (mul (mul (z (-1)) b) e)
abbrev quarticBalance := add (mul c (square d)) (mul (mul (z (-1)) a) (square e))
abbrev resultantExpr := add (add (mul c (square d)) (mul (mul (mul (z (-1)) b) d) e)) (mul a (square e))

abbrev stationaryTests : List Condition := [.eq slopeBalance (z 0), .gt a (z 0), .gt d (z 0)]
abbrev ratioTests : List Condition := [.ne delta (z 0), .ne resultantExpr (z 0),
  .eq quarticBalance (z 0), .gt (mul e (inv d)) (z 0)]

def zeroSlopeEnv {K : Type} [Ring K] (s : String) : K :=
  if s = "c" ∨ s = "e" then 0 else 1

def zeroEndsEnv {K : Type} [Ring K] (s : String) : K :=
  if s = "a" ∨ s = "c" then 0 else 1

def tangentEnv {K : Type} [Ring K] (s : String) : K :=
  if s = "a" then -1 else if s = "b" then 0 else 1

def oppositeEnv {K : Type} [Ring K] (s : String) : K :=
  if s = "a" ∨ s = "d" then -1 else if s = "c" then -2 else if s = "b" then 3 else 2

def foldedEnv {K : Type} [Ring K] (s : String) : K :=
  if s = "a" ∨ s = "c" ∨ s = "e" then -1 else if s = "b" then 3 else 1

theorem real_positive_near (a b c t : ℝ) (h : 0 < a + b*t^2+c*t^4) :
    ∀ᶠ u in 𝓝 t, 0 < a+b*u^2+c*u^4 := by
  have hc : ContinuousAt (fun u => a+b*u^2+c*u^4) t := by fun_prop
  exact hc.eventually (lt_mem_nhds h)

theorem complex_slit_near (a b c t : ℂ) (h : 0 < (a + b*t^2+c*t^4).re) :
    ∀ᶠ u in 𝓝 t, a+b*u^2+c*u^4 ∈ Complex.slitPlane := by
  have hc : ContinuousAt (fun u => a+b*u^2+c*u^4) t := by fun_prop
  exact hc.eventually (Complex.isOpen_slitPlane.mem_nhds (.inl h))

theorem complex_sqrt_ne_zero (E : HeadInterpretation ℂ) {u : ℂ} (hu : u ∈ Complex.slitPlane) :
    (FieldInterpretation.complex.withHeadInterpretation E).root u 2 ≠ 0 := by
  intro hz
  have hs := complex_root_sq E u
  exact Complex.slitPlane_ne_zero hu (by simpa [hz] using hs.symm)

scoped macro "read_written_quartic_real" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| real_defined [$ts,*, tangentTests, oppositeTests, foldedTests, weightedBalance, foldedScale,
    stationaryTests, ratioTests, slopeBalance, quarticBalance, resultantExpr, zeroSlopeEnv, zeroEndsEnv,
    rootRatio, minusRoot, delta, q, a, b, c, d, e, v, z, mul, add, inv, square, root, tangentEnv, oppositeEnv, foldedEnv,
    FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, intValue?_eq_some_iff,
    FieldInterpretation.real, PowerExtension.real, Real.rpow_natCast, Real.rpow_neg_one, Real.sqrt_one,
    Real.sqrt_eq_zero_of_nonpos, Real.sqrt_pos])

scoped macro "read_written_quartic_complex" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| norm_num [$ts,*, tangentTests, oppositeTests, foldedTests, weightedBalance, foldedScale,
    stationaryTests, ratioTests, slopeBalance, quarticBalance, resultantExpr, zeroSlopeEnv, zeroEndsEnv,
    rootRatio, minusRoot, delta, q, a, b, c, d, e, v, z, mul, add, inv, square, root, oppositeEnv,
    HasValueOffCuts, ConditionHoldsWithPrincipalValues, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
    PowerExtension.complexWithHeads, PowerExtension.complex, PrincipalDomain.complex, evalWithPowers,
    Expr.variesWith, Expr.varList, intValue?_eq_some_iff, Function.update, Complex.cpow_natCast,
    Complex.cpow_neg_one, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, complex_sqrt_one])

end OSR.Toolkit.WrittenQuarticEllipticWitness
