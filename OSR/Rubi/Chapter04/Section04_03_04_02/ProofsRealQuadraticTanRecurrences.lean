module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.HeadSemantics
public import OSR.Rubi.Chapter04.Section04_03_04_02.StatedRules001To023
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.RealPowers
import OSR.Toolkit.ReductionFormula
import OSR.Toolkit.Trigonometric

@[expose] public section
noncomputable section

/-! # Real two-power tangent recurrences with quadratic weights -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

namespace RealQuadraticTan

def add := Expr.app2 .add
def mul := Expr.app2 .mul
def neg := Expr.app1 .neg
def inv (u : Expr) := Expr.pow u (.int (-1))
def sq (u : Expr) := Expr.pow u (.int 2)
def a := Expr.var "a"
def b := Expr.var "b"
def c := Expr.var "c"
def d := Expr.var "d"
def f := Expr.var "f"
def m := Expr.var "m"
def n := Expr.var "n"
def tangent := Expr.app1 .tan (add (.var "e") (mul f (.var "x")))
def base := add a (mul b tangent)
def factor := add c (mul d tangent)
def cross := add (mul b c) (neg (mul a d))
def delta := add (sq a) (sq b)
def otherDelta := add (sq c) (sq d)
def quad := add (.int 1) (sq tangent)
def shift (e : Expr) (k : ℤ) := if k = 0 then e else add e (.int k)
def powers (i j : ℤ) := mul (.pow base (shift m i)) (.pow factor (shift n j))

def nPlusOne := shift n 1
def sumPlusOne := add m nPlusOne

def offset := Expr.var "A"
def curvature := Expr.var "C"
def slope (full : Bool) := if full then Expr.var "B" else .int 0

def term (u v w : Expr) := mul (mul u v) w
def poly (constant linear : Expr) := add constant (mul linear tangent)
def weight (full : Bool) := add (poly offset (slope full)) (mul curvature (sq tangent))

inductive Family where
  | raiseBoth | raiseSecond | raiseBalanced

def fromParts (r : CalculusRule) (full : Bool) (guards : List Expr) (denom lead first : Expr)
    (direct : Expr) (terms : Expr × Expr) : CalculusRule :=
  { r with
    shape := .antiderivRec
    x := "x"
    body := mul (powers 0 0) (weight full)
    conditions := (f :: guards).map (fun v => .ne v (.int 0))
    result := mul (inv denom)
      (add (add (mul (mul lead (inv f)) direct) (mul first (.var "I1"))) (mul delta (.var "I2")))
    integrals := [("I1", terms.1), ("I2", terms.2)]
    excluded := [], offCutReal := [], offCutComplex := []
    description := "Real quadratic-weight tangent recurrence retaining the quadratic remainder" }

def chart (r : CalculusRule) (full : Bool) : Family → CalculusRule
  | .raiseBoth =>
      let B := slope full
      let AC := add offset curvature
      let diff := add curvature (neg offset)
      let p := poly (add (mul b (add (term c AC m) (neg (term B d nPlusOne))))
          (mul a (add (term B c m) (add (term curvature d nPlusOne)
            (neg (term offset d (add (mul (.int 2) m) nPlusOne)))))))
        (add (term (mul b curvature) d (add m (neg nPlusOne))) (add (term (mul offset b) d sumPlusOne)
          (mul a (add (term (mul (.int 2) c) curvature m) (neg (term B d sumPlusOne))))))
      let q := add (term (term a d nPlusOne) tangent (poly B diff))
        (add (neg (mul (term a m factor) (poly B (mul (.int 2) curvature))))
          (term b (sq tangent) (add (term d nPlusOne (poly B diff)) (neg (term AC m factor)))))
      let lead := add (mul a (add offset (neg curvature))) (mul b B)
      fromParts r full [a, m, cross] (term (mul (.int 2) a) m cross) (mul a lead) (.int 1)
        (powers 0 1) (mul (powers 1 0) p, mul (powers (-1) 0) q)
  | .raiseSecond =>
      let B := slope full
      let R := add (mul (sq c) curvature) (add (neg (term B c d)) (mul offset (sq d)))
      let p := poly (add (term b R m) (neg (term (mul a d) nPlusOne
          (add (mul c (add offset (neg curvature))) (mul B d)))))
        (neg (mul a (add (term d (add (mul B c) (neg (mul offset d))) sumPlusOne)
          (neg (mul curvature (add (mul (sq c) m) (neg (mul (sq d) nPlusOne))))))))
      fromParts r full [a, d, nPlusOne] (term (mul a d) nPlusOne otherDelta) (mul a R) (.int (-1))
        (powers 0 1) (mul (powers 0 1) p, mul (powers (-1) 0) (mul (term m R factor) tangent))
  | .raiseBalanced =>
      let p := poly (add (term (mul offset b) d sumPlusOne)
          (mul curvature (add (term a c m) (neg (term b d nPlusOne)))))
        (add (term (mul b (slope full)) d sumPlusOne) (neg (term curvature m cross)))
      fromParts r full [b, d, sumPlusOne] (term b d sumPlusOne) (mul b curvature) (.int 1)
        (powers 0 1) (mul (powers 0 0) p, mul (powers (-1) 1) (neg (mul curvature m)))

end RealQuadraticTan

open RealQuadraticTan

open Lean.Parser.Tactic in
local macro "read_quadratic_weight" loc:(location)? : tactic =>
  `(tactic| simp [chart, fromParts, tangent, base, factor, powers, shift, cross, sumPlusOne, nPlusOne,
    term, poly, weight, offset, curvature, RealQuadraticTan.slope,
    RealQuadraticTan.delta, otherDelta, RealQuadraticTan.add, RealQuadraticTan.mul,
    RealQuadraticTan.neg, RealQuadraticTan.inv, RealQuadraticTan.sq,
    RealQuadraticTan.a, RealQuadraticTan.b, RealQuadraticTan.c, RealQuadraticTan.d,
    RealQuadraticTan.f, RealQuadraticTan.m, RealQuadraticTan.n, ConditionHoldsWithPowers,
    assignmentWithIntegralValues, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined,
    IsDifferentiableTerm, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
    Function.update, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, pow_defined_iff_real,
    realWithHeads_pow, Real.rpow_two, Real.rpow_neg_one, intValue_real_two, intValue_real_neg_one] $[$loc]?)

private theorem product_deriv {a b c d e f p q t : ℝ}
    (hc : Real.cos (e + f * t) ≠ 0)
    (hu : RealPowerIsDefined (a + b * Real.tan (e + f * t)) p)
    (hv : RealPowerIsDefined (c + d * Real.tan (e + f * t)) q) :
    let T := Real.tan (e + f * t)
    let u := a + b * T
    let v := c + d * T
    HasDerivAt (fun x => (a + b * Real.tan (e + f * x)) ^ p * (c + d * Real.tan (e + f * x)) ^ q)
      (u ^ p * v ^ q * (f * (1 + T ^ 2)) * (p * b * u⁻¹ + q * d * v⁻¹)) t := by
  dsimp only
  have hT := hasDerivAt_real_fieldInterpretation_tan_linear e f t hc
  have hU := (hT.const_mul b).const_add a
  have hV := (hT.const_mul d).const_add c
  have hP := PowerDerivativeLaws.real.hasDerivAt_comp_div (f := fun x => a + b * Real.tan (e + f * x)) hu hU
  have hQ := PowerDerivativeLaws.real.hasDerivAt_comp_div (f := fun x => c + d * Real.tan (e + f * x)) hv hV
  refine (hP.fun_mul hQ).congr_deriv ?_
  simp only [PowerExtension.real, FieldInterpretation.real]
  ring

private theorem defined_shift {u p : ℝ} (h : RealPowerIsDefined u p) (k : ℤ) :
    RealPowerIsDefined u (p + k) := PowerDerivativeLaws.real.defined_add_int k h

private theorem power_shift {u p : ℝ} (h : u ≠ 0) (k : ℤ) :
    u ^ (p + (k : ℝ)) = u ^ p * u ^ k := PowerDerivativeLaws.real.pow_add_int u p k h

private theorem chart_holds (E : HeadInterpretation ℝ) (r : CalculusRule) (full : Bool) (kind : Family) :
    (chart r full kind).HoldsForIntegrandWithPowers (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) (chart r full kind).body := by
  cases kind <;> cases full <;> (intro env hc x hF; read_quadratic_weight at hc hF ⊢)
  all_goals
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f,
      env "m" = m, env "n" = n, env "A" = A, env "B" = B, env "C" = C at *
    have hcos := hF.1.1.1
    have hu := hF.1.1.2
    have hv := hF.1.2.2
    have huUp := hu.mono fun _ h => by simpa using defined_shift h 1
    have huDown := hu.mono fun _ h => by simpa using defined_shift h (-1)
    have hvUp := hv.mono fun _ h => by simpa using defined_shift h 1
    have hu0 := hu.self_of_nhds.ne_zero
    have hv0 := hv.self_of_nhds.ne_zero
    have hC : c ^ 2 + d ^ 2 ≠ 0 := by
      intro hzero
      have hc0 : c = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg d])
      have hd0 : d = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg c])
      exact hv0 (by simp [hc0, hd0])
    obtain ⟨hf, h1, h2, h3⟩ := hc
    refine ⟨by simp [hcos, hu, hv, huUp, huDown, hvUp], fun Φ hI hJ => ⟨?_, ?_⟩⟩
    · simp [hf, h1, h2, h3, hC, hcos, hu, hvUp]
    have hp := product_deriv hcos.self_of_nhds hu.self_of_nhds hvUp.self_of_nhds
    try simp only [← neg_mul]
    first
    | refine ((((hp.const_mul _).fun_add hI).fun_add (hJ.const_mul _)).const_mul _).congr_deriv ?_
    | refine ((((hp.const_mul _).fun_add hI.fun_neg).fun_add (hJ.const_mul _)).const_mul _).congr_deriv ?_
    have huUp' := power_shift (p := m) hu0 1
    have huDown' := power_shift (p := m) hu0 (-1)
    have hvUp' := power_shift (p := n) hv0 1
    simp only [Int.cast_one, Int.cast_neg, zpow_one, zpow_neg] at huUp' huDown' hvUp'
    simp only [huUp', huDown', hvUp']
    generalize Real.tan (e + f * x) = t at hu0 hv0 ⊢
    generalize (a + b * t) ^ m = u
    generalize (c + d * t) ^ n = v
    generalize hBase : a + b * t = baseAt at hu0 ⊢
    generalize hFactor : c + d * t = factorAt at hv0 ⊢
  case raiseBoth.false | raiseBoth.true =>
    simp only [← neg_mul] at h3
    generalize hCross : b * c + -a * d = crossAt at h3 ⊢
    field_simp [hf, h1, h2, h3, hu0, hv0]
    simp only [← hBase, ← hFactor, ← hCross]
    ring
  case raiseSecond.false | raiseSecond.true =>
    generalize hDelta : c ^ 2 + d ^ 2 = deltaAt at hC ⊢
    generalize hNext : n + 1 = nextAt at h3 ⊢
    field_simp [hf, h1, h2, h3, hC, hu0, hv0]
    simp only [← hBase, ← hFactor, ← hDelta, ← hNext]
    ring
  case raiseBalanced.false | raiseBalanced.true =>
    generalize hNext : m + (n + 1) = nextAt at h3 ⊢
    field_simp [hf, h1, h2, h3, hu0, hv0]
    simp only [← hBase, ← hFactor, ← hNext]
    ring

/-- Keep the real remainder proportional to `a² + b²`. -/
def rubi04_03_04_02Rule008TwoPowersOfLinearInTanTimesQuadraticInTanReductionRealRemainder : CalculusRule :=
  { chart rubi04_03_04_02Rule008TwoPowersOfLinearInTanTimesQuadraticInTanReduction true .raiseBoth with
    id := "integration.rubi04_03_04_02Rule008TwoPowersOfLinearInTanTimesQuadraticInTanReductionRealRemainder" }

def rubi04_03_04_02Rule008TwoPowersOfLinearInTanTimesQuadraticInTanReductionRealRemainder.heads : List HeadSemantics := []

theorem rubi04_03_04_02Rule008TwoPowersOfLinearInTanTimesQuadraticInTanReductionRealRemainder_holds_real :
    rubi04_03_04_02Rule008TwoPowersOfLinearInTanTimesQuadraticInTanReductionRealRemainder.HoldsForAllExponentsWithHeads rubi04_03_04_02Rule008TwoPowersOfLinearInTanTimesQuadraticInTanReductionRealRemainder.heads .real := .of_off_all_cuts_real <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_03_04_02Rule008TwoPowersOfLinearInTanTimesQuadraticInTanReductionRealRemainder.heads], fun E _ => ?_⟩
  exact chart_holds E rubi04_03_04_02Rule008TwoPowersOfLinearInTanTimesQuadraticInTanReduction true .raiseBoth

private theorem quadratic_weight_instance_8 :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let r := rubi04_03_04_02Rule008TwoPowersOfLinearInTanTimesQuadraticInTanReductionRealRemainder
    let s : String → ℝ := fun s => if s = "e" then -1 else if s = "m" then -2 else
      if s = "n" then 2 else if s = "A" ∨ s = "c" then 2 else if s = "d" ∨ s = "C" then 3 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P s c) ∧ DefinedWithPowers I P s r.body := by
  simp only [rubi04_03_04_02Rule008TwoPowersOfLinearInTanTimesQuadraticInTanReductionRealRemainder]
  read_quadratic_weight
  norm_num [RealPowerIsDefined]

/-- Keep the real remainder proportional to `a² + b²`. -/
def rubi04_03_04_02Rule009TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReductionRealRemainder : CalculusRule :=
  { chart rubi04_03_04_02Rule009TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReduction false .raiseBoth with
    id := "integration.rubi04_03_04_02Rule009TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReductionRealRemainder" }

def rubi04_03_04_02Rule009TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReductionRealRemainder.heads : List HeadSemantics := []

theorem rubi04_03_04_02Rule009TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReductionRealRemainder_holds_real :
    rubi04_03_04_02Rule009TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReductionRealRemainder.HoldsForAllExponentsWithHeads rubi04_03_04_02Rule009TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReductionRealRemainder.heads .real := .of_off_all_cuts_real <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_03_04_02Rule009TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReductionRealRemainder.heads], fun E _ => ?_⟩
  exact chart_holds E rubi04_03_04_02Rule009TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReduction false .raiseBoth

private theorem quadratic_weight_instance_9 :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let r := rubi04_03_04_02Rule009TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReductionRealRemainder
    let s : String → ℝ := fun s => if s = "e" then -1 else if s = "m" then -2 else
      if s = "n" then 2 else if s = "A" ∨ s = "c" then 2 else if s = "d" ∨ s = "C" then 3 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P s c) ∧ DefinedWithPowers I P s r.body := by
  simp only [rubi04_03_04_02Rule009TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReductionRealRemainder]
  read_quadratic_weight
  norm_num [RealPowerIsDefined]

/-- Keep the real remainder proportional to `a² + b²`. -/
def rubi04_03_04_02Rule010TwoPowersOfLinearInTanTimesQuadraticInTanReductionRealRemainder : CalculusRule :=
  { chart rubi04_03_04_02Rule010TwoPowersOfLinearInTanTimesQuadraticInTanReduction true .raiseSecond with
    id := "integration.rubi04_03_04_02Rule010TwoPowersOfLinearInTanTimesQuadraticInTanReductionRealRemainder" }

def rubi04_03_04_02Rule010TwoPowersOfLinearInTanTimesQuadraticInTanReductionRealRemainder.heads : List HeadSemantics := []

theorem rubi04_03_04_02Rule010TwoPowersOfLinearInTanTimesQuadraticInTanReductionRealRemainder_holds_real :
    rubi04_03_04_02Rule010TwoPowersOfLinearInTanTimesQuadraticInTanReductionRealRemainder.HoldsForAllExponentsWithHeads rubi04_03_04_02Rule010TwoPowersOfLinearInTanTimesQuadraticInTanReductionRealRemainder.heads .real := .of_off_all_cuts_real <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_03_04_02Rule010TwoPowersOfLinearInTanTimesQuadraticInTanReductionRealRemainder.heads], fun E _ => ?_⟩
  exact chart_holds E rubi04_03_04_02Rule010TwoPowersOfLinearInTanTimesQuadraticInTanReduction true .raiseSecond

private theorem quadratic_weight_instance_10 :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let r := rubi04_03_04_02Rule010TwoPowersOfLinearInTanTimesQuadraticInTanReductionRealRemainder
    let s : String → ℝ := fun s => if s = "e" then -1 else if s = "m" then 2 else
      if s = "n" then -2 else if s = "A" ∨ s = "c" then 2 else if s = "d" ∨ s = "C" then 3 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P s c) ∧ DefinedWithPowers I P s r.body := by
  simp only [rubi04_03_04_02Rule010TwoPowersOfLinearInTanTimesQuadraticInTanReductionRealRemainder]
  read_quadratic_weight
  norm_num [RealPowerIsDefined]

/-- Keep the real remainder proportional to `a² + b²`. -/
def rubi04_03_04_02Rule011TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReductionRealRemainder : CalculusRule :=
  { chart rubi04_03_04_02Rule011TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReduction false .raiseSecond with
    id := "integration.rubi04_03_04_02Rule011TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReductionRealRemainder" }

def rubi04_03_04_02Rule011TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReductionRealRemainder.heads : List HeadSemantics := []

theorem rubi04_03_04_02Rule011TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReductionRealRemainder_holds_real :
    rubi04_03_04_02Rule011TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReductionRealRemainder.HoldsForAllExponentsWithHeads rubi04_03_04_02Rule011TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReductionRealRemainder.heads .real := .of_off_all_cuts_real <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_03_04_02Rule011TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReductionRealRemainder.heads], fun E _ => ?_⟩
  exact chart_holds E rubi04_03_04_02Rule011TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReduction false .raiseSecond

private theorem quadratic_weight_instance_11 :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let r := rubi04_03_04_02Rule011TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReductionRealRemainder
    let s : String → ℝ := fun s => if s = "e" then -1 else if s = "m" then 2 else
      if s = "n" then -2 else if s = "A" ∨ s = "c" then 2 else if s = "d" ∨ s = "C" then 3 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P s c) ∧ DefinedWithPowers I P s r.body := by
  simp only [rubi04_03_04_02Rule011TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReductionRealRemainder]
  read_quadratic_weight
  norm_num [RealPowerIsDefined]

/-- Keep the real remainder proportional to `a² + b²`. -/
def rubi04_03_04_02Rule012TwoPowersOfLinearInTanTimesQuadraticInTanReductionRealRemainder : CalculusRule :=
  { chart rubi04_03_04_02Rule012TwoPowersOfLinearInTanTimesQuadraticInTanReduction true .raiseBalanced with
    id := "integration.rubi04_03_04_02Rule012TwoPowersOfLinearInTanTimesQuadraticInTanReductionRealRemainder" }

def rubi04_03_04_02Rule012TwoPowersOfLinearInTanTimesQuadraticInTanReductionRealRemainder.heads : List HeadSemantics := []

theorem rubi04_03_04_02Rule012TwoPowersOfLinearInTanTimesQuadraticInTanReductionRealRemainder_holds_real :
    rubi04_03_04_02Rule012TwoPowersOfLinearInTanTimesQuadraticInTanReductionRealRemainder.HoldsForAllExponentsWithHeads rubi04_03_04_02Rule012TwoPowersOfLinearInTanTimesQuadraticInTanReductionRealRemainder.heads .real := .of_off_all_cuts_real <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_03_04_02Rule012TwoPowersOfLinearInTanTimesQuadraticInTanReductionRealRemainder.heads], fun E _ => ?_⟩
  exact chart_holds E rubi04_03_04_02Rule012TwoPowersOfLinearInTanTimesQuadraticInTanReduction true .raiseBalanced

private theorem quadratic_weight_instance_12 :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let r := rubi04_03_04_02Rule012TwoPowersOfLinearInTanTimesQuadraticInTanReductionRealRemainder
    let s : String → ℝ := fun s => if s = "e" then -1 else if s = "m" then 2 else
      if s = "n" then 2 else if s = "A" ∨ s = "c" then 2 else if s = "d" ∨ s = "C" then 3 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P s c) ∧ DefinedWithPowers I P s r.body := by
  simp only [rubi04_03_04_02Rule012TwoPowersOfLinearInTanTimesQuadraticInTanReductionRealRemainder]
  read_quadratic_weight
  norm_num [RealPowerIsDefined]

/-- Keep the real remainder proportional to `a² + b²`. -/
def rubi04_03_04_02Rule013TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReductionRealRemainder : CalculusRule :=
  { chart rubi04_03_04_02Rule013TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReduction false .raiseBalanced with
    id := "integration.rubi04_03_04_02Rule013TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReductionRealRemainder" }

def rubi04_03_04_02Rule013TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReductionRealRemainder.heads : List HeadSemantics := []

theorem rubi04_03_04_02Rule013TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReductionRealRemainder_holds_real :
    rubi04_03_04_02Rule013TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReductionRealRemainder.HoldsForAllExponentsWithHeads rubi04_03_04_02Rule013TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReductionRealRemainder.heads .real := .of_off_all_cuts_real <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_03_04_02Rule013TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReductionRealRemainder.heads], fun E _ => ?_⟩
  exact chart_holds E rubi04_03_04_02Rule013TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReduction false .raiseBalanced

private theorem quadratic_weight_instance_13 :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let r := rubi04_03_04_02Rule013TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReductionRealRemainder
    let s : String → ℝ := fun s => if s = "e" then -1 else if s = "m" then 2 else
      if s = "n" then 2 else if s = "A" ∨ s = "c" then 2 else if s = "d" ∨ s = "C" then 3 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P s c) ∧ DefinedWithPowers I P s r.body := by
  simp only [rubi04_03_04_02Rule013TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReductionRealRemainder]
  read_quadratic_weight
  norm_num [RealPowerIsDefined]

end OSR.Rubi
