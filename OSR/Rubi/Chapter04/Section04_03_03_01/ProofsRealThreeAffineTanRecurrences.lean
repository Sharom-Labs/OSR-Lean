module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.HeadSemantics
public import OSR.Rubi.Chapter04.Section04_03_03_01.StatedRules001To031
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.RealPowers
import OSR.Toolkit.ReductionFormula
import OSR.Toolkit.Trigonometric

@[expose] public section
noncomputable section

/-! # Real tangent recurrences with an additional affine factor -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

namespace RealThreeAffineTan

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

def sum := add m n
def sumPlusOne := shift sum 1
def mMinusOne := shift m (-1)
def nPlusOne := shift n 1
def offset := Expr.var "A"
def weightSlope := Expr.var "B"

def term (u v w : Expr) := mul (mul u v) w
def poly (constant linear : Expr) := add constant (mul linear tangent)
def weight := poly offset weightSlope
def sumMixed := add (mul b c) (mul a d)
def weightCross := add (mul offset b) (neg (mul a weightSlope))
def reverseCross := add (mul offset d) (neg (mul weightSlope c))


inductive Family where
  | lower | lowerBalanced | raise | raiseBoth | lowerSecond | raiseSecond

def fromParts (r : CalculusRule) (guards : List Expr) (denom lead first residual : Expr)
    (direct : Expr) (terms : Expr × Expr) : CalculusRule :=
  { r with
    shape := .antiderivRec
    x := "x"
    body := mul (powers 0 0) weight
    conditions := (f :: guards).map (fun v => .ne v (.int 0))
    result := mul (inv denom)
      (add (add (mul (mul lead (inv f)) direct) (mul first (.var "I1"))) (mul residual (.var "I2")))
    integrals := [("I1", terms.1), ("I2", terms.2)]
    excluded := [], offCutReal := [], offCutComplex := []
    description := "Real two-power tangent recurrence retaining the quadratic remainder" }

def chart (r : CalculusRule) : Family → CalculusRule
  | .lower =>
      let p := poly (add (term (mul offset b) d (add (add m (neg n)) (.int (-2))))
          (neg (mul weightSlope (add (term b c mMinusOne) (term a d nPlusOne)))))
        (add (term (mul a offset) d sum) (neg (mul weightSlope (add (term a c mMinusOne) (term b d nPlusOne)))))
      let q₁ := mul (mul a offset) (poly (term c d sum) (mul (sq d) mMinusOne))
      let q₂ := mul (mul a weightSlope) (poly (neg (mul (sq c) mMinusOne))
        (term c d (add (add n (neg m)) (.int 2))))
      let q₃ := mul (mul (term b c d) nPlusOne) (mul tangent weight)
      fromParts r [d, sumMixed, nPlusOne] (term d sumMixed nPlusOne) (mul (sq a) reverseCross) (neg a) delta
        (powers (-1) 1) (mul (powers (-1) 1) p, mul (powers (-2) 0) (mul tangent (add (add q₁ q₂) q₃)))
  | .lowerBalanced =>
      let p := poly (add (term (mul a offset) d sum)
          (mul weightSlope (add (term a c mMinusOne) (neg (term b d nPlusOne)))))
        (add (neg (term weightSlope cross mMinusOne)) (term d (add (mul offset b) (mul a weightSlope)) sum))
      fromParts r [d, sum] (mul d sum) (mul b weightSlope) (.int 1) (neg (term delta weightSlope mMinusOne))
        (powers (-1) 1) (mul (powers (-1) 0) p, powers (-2) 1)
  | .raise =>
      let p := poly (add (mul offset (add (term a c m) (term b d n)))
          (neg (mul weightSlope (add (term b c m) (term a d n)))))
        (neg (mul d (add (term b weightSlope (add m (neg n))) (neg (term a offset sum)))))
      let q := add (mul (mul m factor) (poly (mul a offset) (mul weightSlope (poly (mul (.int 2) a) b))))
        (neg (term (term d n tangent) base weight))
      fromParts r [a, m] (term (.int 2) (sq a) m) (neg (mul a weightCross)) (.int 1) delta
        (powers 0 0) (mul (powers 1 (-1)) p, mul (powers (-1) (-1)) q)
  | .raiseBoth =>
      let p := poly (add (mul offset (add (term b c m) (neg (term a d (add (mul (.int 2) m) nPlusOne)))))
          (mul weightSlope (add (term a c m) (neg (term b d nPlusOne)))))
        (term d weightCross sumPlusOne)
      let q := add (neg (mul (mul m factor) (poly (mul a weightSlope) (term offset b tangent))))
        (term (term d nPlusOne tangent) (poly weightSlope (neg offset)) base)
      fromParts r [a, m, cross] (mul (term (.int 2) a m) cross)
        (mul a (add (mul a offset) (mul b weightSlope))) (.int 1) delta
        (powers 0 1) (mul (powers 1 0) p, mul (powers (-1) 0) q)
  | .lowerSecond =>
      let p := poly (add (term (mul a offset) c sum)
          (neg (mul weightSlope (add (term b c m) (term a d n)))))
        (add (term (mul a offset) d sum) (neg (mul weightSlope (add (term b d m) (neg (term a c n))))))
      fromParts r [a, sum] (mul a sum) (mul a weightSlope) (.int 1) (term delta weightSlope m)
        (powers 0 0) (mul (powers 0 (-1)) p, mul (powers (-1) 0) tangent)
  | .raiseSecond =>
      let p := poly (add (mul offset (add (term b d m) (neg (term a c nPlusOne))))
          (neg (mul weightSlope (add (term b c m) (term a d nPlusOne)))))
        (term a reverseCross sumPlusOne)
      fromParts r [a, nPlusOne] (term a otherDelta nPlusOne) (mul a reverseCross) (.int (-1)) (term delta reverseCross m)
        (powers 0 1) (mul (powers 0 1) p, mul (powers (-1) 1) tangent)

end RealThreeAffineTan

open RealThreeAffineTan

open Lean.Parser.Tactic in
local macro "read_affine_product" loc:(location)? : tactic =>
  `(tactic| simp [chart, fromParts, tangent, base, factor, powers, shift, cross, quad, sum, sumPlusOne, mMinusOne, nPlusOne, term, poly, weight, offset, weightSlope, sumMixed, weightCross, reverseCross,
    RealThreeAffineTan.delta, otherDelta, RealThreeAffineTan.add, RealThreeAffineTan.mul,
    RealThreeAffineTan.neg, RealThreeAffineTan.inv, RealThreeAffineTan.sq,
    RealThreeAffineTan.a, RealThreeAffineTan.b, RealThreeAffineTan.c, RealThreeAffineTan.d,
    RealThreeAffineTan.f, RealThreeAffineTan.m, RealThreeAffineTan.n, ConditionHoldsWithPowers,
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

private theorem chart_holds (E : HeadInterpretation ℝ) (r : CalculusRule) (kind : Family) :
    (chart r kind).HoldsForIntegrandWithPowers (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) (chart r kind).body := by
  cases kind <;> (intro env hc x hF; read_affine_product at hc hF ⊢)
  all_goals
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f,
      env "m" = m, env "n" = n, env "A" = A, env "B" = B at *
    have hcos := hF.1.1.1
    have hu := hF.1.1.2
    have hv := hF.1.2.2
    have huUp := hu.mono fun _ h => by simpa using defined_shift h 1
    have huDown := hu.mono fun _ h => by simpa using defined_shift h (-1)
    have huDown₂ := hu.mono fun _ h => by simpa using defined_shift h (-2)
    have hvUp := hv.mono fun _ h => by simpa using defined_shift h 1
    have hvDown := hv.mono fun _ h => by simpa using defined_shift h (-1)
    have hu0 := hu.self_of_nhds.ne_zero
    have hv0 := hv.self_of_nhds.ne_zero
    have hC : c ^ 2 + d ^ 2 ≠ 0 := by
      intro hzero
      have hc0 : c = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg d])
      have hd0 : d = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg c])
      exact hv0 (by simp [hc0, hd0])
    refine ⟨by simp [hcos, hu, hv, huUp, huDown, huDown₂, hvUp, hvDown],
      fun Φ h1 h2 => ⟨?_, ?_⟩⟩
    · rcases hc with ⟨hf, h, hrest⟩
      first
      | rcases hrest with ⟨h₂, h₃⟩
        simp [hf, h, h₂, h₃, hcos, hu, huDown, hvUp]
      | simp [hf, h, hrest, hC, hcos, hu, huDown, hv, hvUp, hvDown]
  case' lower.refine_2 | lowerBalanced.refine_2 =>
    have hp := product_deriv hcos.self_of_nhds huDown.self_of_nhds hvUp.self_of_nhds
  case' raise.refine_2 | lowerSecond.refine_2 =>
    have hp := product_deriv hcos.self_of_nhds hu.self_of_nhds hv.self_of_nhds
  case' raiseBoth.refine_2 | raiseSecond.refine_2 =>
    have hp := product_deriv hcos.self_of_nhds hu.self_of_nhds hvUp.self_of_nhds
  all_goals
    try simp only [← neg_mul]
    first
    | refine ((((hp.const_mul _).fun_add (h1.const_mul _)).fun_add (h2.const_mul _)).const_mul _).congr_deriv ?_
    | refine ((((hp.const_mul _).fun_add h1).fun_add (h2.const_mul _)).const_mul _).congr_deriv ?_
    | refine ((((hp.const_mul _).fun_add h1.fun_neg).fun_add (h2.const_mul _)).const_mul _).congr_deriv ?_
    have huUp' := power_shift (p := m) hu0 1
    have huDown' := power_shift (p := m) hu0 (-1)
    have huDown₂' := power_shift (p := m) hu0 (-2)
    have hvUp' := power_shift (p := n) hv0 1
    have hvDown' := power_shift (p := n) hv0 (-1)
    simp only [Int.cast_one, Int.cast_neg, Int.cast_ofNat, zpow_one, zpow_neg, zpow_ofNat, pow_one] at huUp' huDown' huDown₂' hvUp' hvDown'
    simp only [huUp', huDown', huDown₂', hvUp', hvDown']
    generalize Real.tan (e + f * x) = t at hu0 hv0 ⊢
    generalize (a + b * t) ^ m = u
    generalize (c + d * t) ^ n = v
    generalize hBase : a + b * t = baseAt at hu0 ⊢
    generalize hFactor : c + d * t = factorAt at hv0 ⊢
  case lower.refine_2 =>
    obtain ⟨hf, hd, hH, hn⟩ := hc
    generalize hMixed : b * c + a * d = mixedAt at hH ⊢
    generalize hNext : n + 1 = nAt at hn ⊢
    field_simp [hf, hd, hH, hn, hu0, hv0]
    simp only [← hBase, ← hFactor, ← hMixed, ← hNext]
    ring
  case lowerBalanced.refine_2 =>
    obtain ⟨hf, hd, hJ⟩ := hc
    generalize hSum : m + n = sumAt at hJ ⊢
    field_simp [hf, hd, hJ, hu0, hv0]
    simp only [← hBase, ← hFactor, ← hSum]
    ring
  case raise.refine_2 =>
    obtain ⟨hf, ha, hm⟩ := hc
    field_simp [hf, ha, hm, hu0, hv0]
    simp only [← hBase, ← hFactor]
    ring
  case raiseBoth.refine_2 =>
    obtain ⟨hf, ha, hm, hD⟩ := hc
    simp only [← neg_mul] at hD
    generalize hCross : b * c + -a * d = crossAt at hD ⊢
    field_simp [hf, ha, hm, hD, hu0, hv0]
    simp only [← hBase, ← hFactor, ← hCross]
    ring
  case lowerSecond.refine_2 =>
    obtain ⟨hf, ha, hJ⟩ := hc
    generalize hSum : m + n = sumAt at hJ ⊢
    field_simp [hf, ha, hJ, hu0, hv0]
    simp only [← hBase, ← hFactor, ← hSum]
    ring
  case raiseSecond.refine_2 =>
    obtain ⟨hf, ha, hn⟩ := hc
    generalize hNext : n + 1 = nAt at hn ⊢
    generalize hDelta : c ^ 2 + d ^ 2 = deltaAt at hC ⊢
    field_simp [hf, ha, hn, hC, hu0, hv0]
    simp only [← hBase, ← hFactor, ← hNext, ← hDelta]
    ring

/-- Keep the real remainder proportional to `a² + b²`. -/
def rubi04_03_03_01Rule006TwoPowersOfLinearInTanTimesLinearInTanReductionRealRemainder : CalculusRule :=
  { chart rubi04_03_03_01Rule006TwoPowersOfLinearInTanTimesLinearInTanReduction .lower with
    id := "integration.rubi04_03_03_01Rule006TwoPowersOfLinearInTanTimesLinearInTanReductionRealRemainder" }

def rubi04_03_03_01Rule006TwoPowersOfLinearInTanTimesLinearInTanReductionRealRemainder.heads : List HeadSemantics := []

theorem rubi04_03_03_01Rule006TwoPowersOfLinearInTanTimesLinearInTanReductionRealRemainder_holds_real :
    rubi04_03_03_01Rule006TwoPowersOfLinearInTanTimesLinearInTanReductionRealRemainder.HoldsForAllExponentsWithHeads
      rubi04_03_03_01Rule006TwoPowersOfLinearInTanTimesLinearInTanReductionRealRemainder.heads .real := .of_off_all_cuts_real <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_03_03_01Rule006TwoPowersOfLinearInTanTimesLinearInTanReductionRealRemainder.heads], fun E _ => ?_⟩
  exact chart_holds E rubi04_03_03_01Rule006TwoPowersOfLinearInTanTimesLinearInTanReduction .lower

private theorem three_affine_instance_6 :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let r := rubi04_03_03_01Rule006TwoPowersOfLinearInTanTimesLinearInTanReductionRealRemainder
    let s : String → ℝ := fun s => if s = "e" then -1 else if s = "m" then 2 else
      if s = "n" then -2 else if s = "c" ∨ s = "A" then 2 else if s = "d" then 3 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P s c) ∧ DefinedWithPowers I P s r.body := by
  simp only [rubi04_03_03_01Rule006TwoPowersOfLinearInTanTimesLinearInTanReductionRealRemainder]
  read_affine_product
  norm_num [RealPowerIsDefined]

/-- Keep the real remainder proportional to `a² + b²`. -/
def rubi04_03_03_01Rule007TwoPowersOfLinearInTanTimesLinearInTanReductionRealRemainder : CalculusRule :=
  { chart rubi04_03_03_01Rule007TwoPowersOfLinearInTanTimesLinearInTanReduction .lowerBalanced with
    id := "integration.rubi04_03_03_01Rule007TwoPowersOfLinearInTanTimesLinearInTanReductionRealRemainder" }

def rubi04_03_03_01Rule007TwoPowersOfLinearInTanTimesLinearInTanReductionRealRemainder.heads : List HeadSemantics := []

theorem rubi04_03_03_01Rule007TwoPowersOfLinearInTanTimesLinearInTanReductionRealRemainder_holds_real :
    rubi04_03_03_01Rule007TwoPowersOfLinearInTanTimesLinearInTanReductionRealRemainder.HoldsForAllExponentsWithHeads
      rubi04_03_03_01Rule007TwoPowersOfLinearInTanTimesLinearInTanReductionRealRemainder.heads .real := .of_off_all_cuts_real <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_03_03_01Rule007TwoPowersOfLinearInTanTimesLinearInTanReductionRealRemainder.heads], fun E _ => ?_⟩
  exact chart_holds E rubi04_03_03_01Rule007TwoPowersOfLinearInTanTimesLinearInTanReduction .lowerBalanced

private theorem three_affine_instance_7 :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let r := rubi04_03_03_01Rule007TwoPowersOfLinearInTanTimesLinearInTanReductionRealRemainder
    let s : String → ℝ := fun s => if s = "e" then -1 else if s = "m" then 3 else
      if s = "n" then 2 else if s = "c" ∨ s = "A" then 2 else if s = "d" then 3 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P s c) ∧ DefinedWithPowers I P s r.body := by
  simp only [rubi04_03_03_01Rule007TwoPowersOfLinearInTanTimesLinearInTanReductionRealRemainder]
  read_affine_product
  norm_num [RealPowerIsDefined]

/-- Keep the real remainder proportional to `a² + b²`. -/
def rubi04_03_03_01Rule008TwoPowersOfLinearInTanTimesLinearInTanReductionRealRemainder : CalculusRule :=
  { chart rubi04_03_03_01Rule008TwoPowersOfLinearInTanTimesLinearInTanReduction .raise with
    id := "integration.rubi04_03_03_01Rule008TwoPowersOfLinearInTanTimesLinearInTanReductionRealRemainder" }

def rubi04_03_03_01Rule008TwoPowersOfLinearInTanTimesLinearInTanReductionRealRemainder.heads : List HeadSemantics := []

theorem rubi04_03_03_01Rule008TwoPowersOfLinearInTanTimesLinearInTanReductionRealRemainder_holds_real :
    rubi04_03_03_01Rule008TwoPowersOfLinearInTanTimesLinearInTanReductionRealRemainder.HoldsForAllExponentsWithHeads
      rubi04_03_03_01Rule008TwoPowersOfLinearInTanTimesLinearInTanReductionRealRemainder.heads .real := .of_off_all_cuts_real <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_03_03_01Rule008TwoPowersOfLinearInTanTimesLinearInTanReductionRealRemainder.heads], fun E _ => ?_⟩
  exact chart_holds E rubi04_03_03_01Rule008TwoPowersOfLinearInTanTimesLinearInTanReduction .raise

private theorem three_affine_instance_8 :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let r := rubi04_03_03_01Rule008TwoPowersOfLinearInTanTimesLinearInTanReductionRealRemainder
    let s : String → ℝ := fun s => if s = "e" then -1 else if s = "m" then -2 else
      if s = "n" then 2 else if s = "c" ∨ s = "A" then 2 else if s = "d" then 3 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P s c) ∧ DefinedWithPowers I P s r.body := by
  simp only [rubi04_03_03_01Rule008TwoPowersOfLinearInTanTimesLinearInTanReductionRealRemainder]
  read_affine_product
  norm_num [RealPowerIsDefined]

/-- Keep the real remainder proportional to `a² + b²`. -/
def rubi04_03_03_01Rule009TwoPowersOfLinearInTanTimesLinearInTanReductionRealRemainder : CalculusRule :=
  { chart rubi04_03_03_01Rule009TwoPowersOfLinearInTanTimesLinearInTanReduction .raiseBoth with
    id := "integration.rubi04_03_03_01Rule009TwoPowersOfLinearInTanTimesLinearInTanReductionRealRemainder" }

def rubi04_03_03_01Rule009TwoPowersOfLinearInTanTimesLinearInTanReductionRealRemainder.heads : List HeadSemantics := []

theorem rubi04_03_03_01Rule009TwoPowersOfLinearInTanTimesLinearInTanReductionRealRemainder_holds_real :
    rubi04_03_03_01Rule009TwoPowersOfLinearInTanTimesLinearInTanReductionRealRemainder.HoldsForAllExponentsWithHeads
      rubi04_03_03_01Rule009TwoPowersOfLinearInTanTimesLinearInTanReductionRealRemainder.heads .real := .of_off_all_cuts_real <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_03_03_01Rule009TwoPowersOfLinearInTanTimesLinearInTanReductionRealRemainder.heads], fun E _ => ?_⟩
  exact chart_holds E rubi04_03_03_01Rule009TwoPowersOfLinearInTanTimesLinearInTanReduction .raiseBoth

private theorem three_affine_instance_9 :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let r := rubi04_03_03_01Rule009TwoPowersOfLinearInTanTimesLinearInTanReductionRealRemainder
    let s : String → ℝ := fun s => if s = "e" then -1 else if s = "m" then -2 else
      if s = "n" then -1 else if s = "c" ∨ s = "A" then 2 else if s = "d" then 3 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P s c) ∧ DefinedWithPowers I P s r.body := by
  simp only [rubi04_03_03_01Rule009TwoPowersOfLinearInTanTimesLinearInTanReductionRealRemainder]
  read_affine_product
  norm_num [RealPowerIsDefined]

/-- Keep the real remainder proportional to `a² + b²`. -/
def rubi04_03_03_01Rule010TwoPowersOfLinearInTanTimesLinearInTanReductionRealRemainder : CalculusRule :=
  { chart rubi04_03_03_01Rule010TwoPowersOfLinearInTanTimesLinearInTanReduction .lowerSecond with
    id := "integration.rubi04_03_03_01Rule010TwoPowersOfLinearInTanTimesLinearInTanReductionRealRemainder" }

def rubi04_03_03_01Rule010TwoPowersOfLinearInTanTimesLinearInTanReductionRealRemainder.heads : List HeadSemantics := []

theorem rubi04_03_03_01Rule010TwoPowersOfLinearInTanTimesLinearInTanReductionRealRemainder_holds_real :
    rubi04_03_03_01Rule010TwoPowersOfLinearInTanTimesLinearInTanReductionRealRemainder.HoldsForAllExponentsWithHeads
      rubi04_03_03_01Rule010TwoPowersOfLinearInTanTimesLinearInTanReductionRealRemainder.heads .real := .of_off_all_cuts_real <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_03_03_01Rule010TwoPowersOfLinearInTanTimesLinearInTanReductionRealRemainder.heads], fun E _ => ?_⟩
  exact chart_holds E rubi04_03_03_01Rule010TwoPowersOfLinearInTanTimesLinearInTanReduction .lowerSecond

private theorem three_affine_instance_10 :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let r := rubi04_03_03_01Rule010TwoPowersOfLinearInTanTimesLinearInTanReductionRealRemainder
    let s : String → ℝ := fun s => if s = "e" then -1 else if s = "m" then 2 else
      if s = "n" then 2 else if s = "c" ∨ s = "A" then 2 else if s = "d" then 3 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P s c) ∧ DefinedWithPowers I P s r.body := by
  simp only [rubi04_03_03_01Rule010TwoPowersOfLinearInTanTimesLinearInTanReductionRealRemainder]
  read_affine_product
  norm_num [RealPowerIsDefined]

/-- Keep the real remainder proportional to `a² + b²`. -/
def rubi04_03_03_01Rule011TwoPowersOfLinearInTanTimesLinearInTanReductionRealRemainder : CalculusRule :=
  { chart rubi04_03_03_01Rule011TwoPowersOfLinearInTanTimesLinearInTanReduction .raiseSecond with
    id := "integration.rubi04_03_03_01Rule011TwoPowersOfLinearInTanTimesLinearInTanReductionRealRemainder" }

def rubi04_03_03_01Rule011TwoPowersOfLinearInTanTimesLinearInTanReductionRealRemainder.heads : List HeadSemantics := []

theorem rubi04_03_03_01Rule011TwoPowersOfLinearInTanTimesLinearInTanReductionRealRemainder_holds_real :
    rubi04_03_03_01Rule011TwoPowersOfLinearInTanTimesLinearInTanReductionRealRemainder.HoldsForAllExponentsWithHeads
      rubi04_03_03_01Rule011TwoPowersOfLinearInTanTimesLinearInTanReductionRealRemainder.heads .real := .of_off_all_cuts_real <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_03_03_01Rule011TwoPowersOfLinearInTanTimesLinearInTanReductionRealRemainder.heads], fun E _ => ?_⟩
  exact chart_holds E rubi04_03_03_01Rule011TwoPowersOfLinearInTanTimesLinearInTanReduction .raiseSecond

private theorem three_affine_instance_11 :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let r := rubi04_03_03_01Rule011TwoPowersOfLinearInTanTimesLinearInTanReductionRealRemainder
    let s : String → ℝ := fun s => if s = "e" then -1 else if s = "m" then 2 else
      if s = "n" then -2 else if s = "c" ∨ s = "A" then 2 else if s = "d" then 3 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P s c) ∧ DefinedWithPowers I P s r.body := by
  simp only [rubi04_03_03_01Rule011TwoPowersOfLinearInTanTimesLinearInTanReductionRealRemainder]
  read_affine_product
  norm_num [RealPowerIsDefined]

end OSR.Rubi
