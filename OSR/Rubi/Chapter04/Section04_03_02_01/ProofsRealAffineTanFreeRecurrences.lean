module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.HeadSemantics
public import OSR.Rubi.Chapter04.Section04_03_02_01.StatedRules022To042WithTwoPowersOfLinearInTan
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.RealPowers
import OSR.Toolkit.ReductionFormula
import OSR.Toolkit.Trigonometric

@[expose] public section
noncomputable section

/-! # Real two-power tangent recurrences with independent exponents -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

namespace RealAffineTanFree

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
def sumMinusOne := shift sum (-1)
def sumPlusOne := shift sum 1
def mMinusTwo := shift m (-2)
def nPlusOne := shift n 1
def mixed := add (mul b c) (mul a d)
def half := mul (.int 1) (inv (.int 2))
def halfPowers (i j : ℤ) := mul (.pow base (shift m i)) (.pow factor (shift half j))

def term (u v w : Expr) := mul (mul u v) w
def poly (constant linear : Expr) := add constant (mul linear tangent)

inductive Family where
  | lowerMixed | raiseRadical | lowerFirst | lowerSecondViaFirst | raiseFirst | lowerSecond | raiseSecond

def fromParts (r : CalculusRule) (guards : List Expr) (denom lead first residual : Expr)
    (direct : Expr) (terms : Expr × Expr) : CalculusRule :=
  { r with
    shape := .antiderivRec
    x := "x"
    body := powers 0 0
    conditions := (f :: guards).map (fun v => .ne v (.int 0))
    result := mul (inv denom)
      (add (add (mul (mul lead (inv f)) direct) (mul first (.var "I1"))) (mul residual (.var "I2")))
    integrals := [("I1", terms.1), ("I2", terms.2)]
    excluded := [], offCutReal := [], offCutComplex := []
    description := "Real two-power tangent recurrence retaining the quadratic remainder" }

def chart (r : CalculusRule) : Family → CalculusRule
  | .lowerMixed =>
      let p := poly (mul b (add (term b c mMinusTwo) (neg (term a d (add (add m (mul (.int (-2)) n)) (.int (-4)))))))
        (add (term (mul a b) c mMinusTwo) (add (term (sq b) d nPlusOne) (neg (term (sq a) d sumMinusOne))))
      let q₁ := mul (sq a) (poly (term c d sumMinusOne) (term (sq d) mMinusTwo (.int 1)))
      let q₂ := term (sq b) (term c d nPlusOne) (sq tangent)
      let q₃ := mul (mul a b) (poly (neg (mul (sq c) mMinusTwo))
        (term c d (add (add (neg m) (mul (.int 2) n)) (.int 4))))
      fromParts r [d, mixed, nPlusOne] (term d mixed nPlusOne) (neg (mul (sq a) cross)) a delta
        (powers (-2) 1) (mul (powers (-2) 1) p, mul (powers (-3) 0) (mul tangent (add (add q₁ q₂) q₃)))
  | .raiseRadical =>
      let p := poly (add (term (mul (.int 2) a) c m) (mul b d))
        (term a d (add (mul (.int 2) m) (.int 1)))
      let q := add (poly (term (mul (.int 2) a) c m) (term a d (add (mul (.int 2) m) (.int (-1)))))
        (neg (term b d (sq tangent)))
      { fromParts r [a, m] (term (.int 4) (sq a) m) (neg (term (.int 2) a b)) (.int 1) delta
          (halfPowers 0 0) (mul (halfPowers 1 (-1)) p, mul (halfPowers (-1) (-1)) q) with
        body := halfPowers 0 0 }
  | .lowerFirst =>
      let p := poly (add (term b c mMinusTwo) (term a d (add m (mul (.int 2) n))))
        (add (term a c mMinusTwo) (term b d (add (add (mul (.int 3) m) (mul (.int 2) n)) (.int (-4)))))
      let q := add (poly (term a d nPlusOne) (add (term a c mMinusTwo) (term b d sumMinusOne)))
        (mul (term b c mMinusTwo) quad)
      fromParts r [d, sumMinusOne] (mul d sumMinusOne) (sq b) a (neg delta)
        (powers (-2) 1) (mul (powers (-2) 0) p, mul (powers (-3) 0) q)
  | .lowerSecondViaFirst =>
      let diff := add (add m (neg n)) (.int 1)
      let p := poly (add (mul c (add (term a c m) (term b d (shift n (-1)))))
        (neg (mul d (add (term b c m) (term a d (shift n (-1)))))))
        (neg (mul d (add (term b d diff) (neg (term a c sumMinusOne)))))
      let q := add (poly (term a c m) (term a d (add (mul (.int 2) m) (neg (shift n (-1))))))
        (mul (term b d diff) (sq tangent))
      fromParts r [a, m] (mul (mul (.int 2) (sq a)) m) (neg (mul a cross)) (.int 1) delta
        (powers 0 (-1)) (mul (powers 1 (-2)) p, mul (powers (-1) (-1)) q)
  | .raiseFirst =>
      let p := poly (add (term b c m) (neg (term a d (add (mul (.int 2) m) nPlusOne)))) (term b d sumPlusOne)
      let q := mul (poly (add (term a d nPlusOne) (term b c m)) (term b d sumPlusOne)) (sq tangent)
      fromParts r [a, m, cross] (mul (term (.int 2) a m) cross) (sq a) (.int 1) (neg delta)
        (powers 0 1) (mul (powers 1 0) p, mul (powers (-1) 0) q)
  | .lowerSecond =>
      let p := poly (add (mul d (add (term b c m) (term a d (shift n (-1)))))
        (neg (term a (sq c) sumMinusOne)))
        (mul d (add (term b d m) (neg (term a c (add m (mul (.int 2) (shift n (-1))))))))
      fromParts r [a, sumMinusOne] (mul a sumMinusOne) (mul a d) (.int (-1)) (term d m delta)
        (powers 0 (-1)) (mul (powers 0 (-2)) p, mul (powers (-1) (-1)) tangent)
  | .raiseSecond =>
      let p := poly (add (term b d m) (neg (term a c nPlusOne))) (term a d sumPlusOne)
      fromParts r [a, nPlusOne] (term a otherDelta nPlusOne) (mul a d) (.int (-1)) (term d m delta)
        (powers 0 1) (mul (powers 0 1) p, mul (powers (-1) 1) tangent)

end RealAffineTanFree

open RealAffineTanFree

private theorem int_value_inv_two : intValue? ((2 : ℝ)⁻¹) = none := by
  simpa only [one_div] using intValue_real_half_eq_none

private theorem int_value_inv_two_sub_one : intValue? ((2 : ℝ)⁻¹ + -1) = none := by
  convert intValue_real_neg_half_eq_none using 1 <;> norm_num

open Lean.Parser.Tactic in
local macro "read_affine_product" loc:(location)? : tactic =>
  `(tactic| simp [chart, fromParts, tangent, base, factor, powers, halfPowers, half, shift, cross, mixed, quad, sum, sumMinusOne, sumPlusOne, mMinusTwo, nPlusOne, term, poly,
    RealAffineTanFree.delta, otherDelta, RealAffineTanFree.add, RealAffineTanFree.mul,
    RealAffineTanFree.neg, RealAffineTanFree.inv, RealAffineTanFree.sq,
    RealAffineTanFree.a, RealAffineTanFree.b, RealAffineTanFree.c, RealAffineTanFree.d,
    RealAffineTanFree.f, RealAffineTanFree.m, RealAffineTanFree.n, ConditionHoldsWithPowers,
    assignmentWithIntegralValues, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined,
    IsDifferentiableTerm, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
    Function.update, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, pow_defined_iff_real,
    realWithHeads_pow, Real.rpow_two, Real.rpow_neg_one, intValue_real_two, intValue_real_neg_one, int_value_inv_two, int_value_inv_two_sub_one] $[$loc]?)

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
      env "m" = m, env "n" = n at *
    have hcos := hF.1.1
    have hu := hF.1.2
    have hv := hF.2.2
    have huUp := hu.mono fun _ h => by simpa using defined_shift h 1
    have huDown := hu.mono fun _ h => by simpa using defined_shift h (-1)
    have huDown₂ := hu.mono fun _ h => by simpa using defined_shift h (-2)
    have huDown₃ := hu.mono fun _ h => by simpa using defined_shift h (-3)
    have hvUp := hv.mono fun _ h => by simpa using defined_shift h 1
    have hvDown := hv.mono fun _ h => by simpa using defined_shift h (-1)
    have hvDown₂ := hv.mono fun _ h => by simpa using defined_shift h (-2)
    have hu0 := hu.self_of_nhds.ne_zero
    have hv0 := hv.self_of_nhds.ne_zero
    have hC : c ^ 2 + d ^ 2 ≠ 0 := by
      intro hzero
      have hc0 : c = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg d])
      have hd0 : d = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg c])
      exact hv0 (by simp [hc0, hd0])
    refine ⟨by simp [hcos, hu, hv, huUp, huDown, huDown₂, huDown₃, hvUp, hvDown, hvDown₂],
      fun Φ h1 h2 => ⟨?_, ?_⟩⟩
    · rcases hc with ⟨hf, h, hrest⟩
      first
      | rcases hrest with ⟨h₂, h₃⟩
        simp [hf, h, h₂, h₃, hcos, hu, huDown₂, hvUp]
      | simp [hf, h, hrest, hC, hcos, hu, hv, huDown₂, hvUp, hvDown]
  case' lowerMixed.refine_2 | lowerFirst.refine_2 =>
    have hp := product_deriv hcos.self_of_nhds huDown₂.self_of_nhds hvUp.self_of_nhds
  case' raiseRadical.refine_2 =>
    have hp := product_deriv hcos.self_of_nhds hu.self_of_nhds hv.self_of_nhds
  case' lowerSecondViaFirst.refine_2 | lowerSecond.refine_2 =>
    have hp := product_deriv hcos.self_of_nhds hu.self_of_nhds hvDown.self_of_nhds
  case' raiseFirst.refine_2 | raiseSecond.refine_2 =>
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
    have huDown₃' := power_shift (p := m) hu0 (-3)
    have hvUp' := power_shift (p := n) hv0 1
    have hvDown' := power_shift (p := n) hv0 (-1)
    have hvDown₂' := power_shift (p := n) hv0 (-2)
    simp only [Int.cast_one, Int.cast_neg, Int.cast_ofNat, zpow_one, zpow_neg, zpow_ofNat, pow_one] at huUp' huDown' huDown₂' huDown₃' hvUp' hvDown' hvDown₂'
    simp only [huUp', huDown', huDown₂', huDown₃', hvUp', hvDown', hvDown₂']
    generalize Real.tan (e + f * x) = t at hu0 hv0 ⊢
    generalize (a + b * t) ^ m = u
    generalize (c + d * t) ^ n = v
    try
      have hvHalfDown := power_shift (p := (2 : ℝ)⁻¹) hv0 (-1)
      simp only [Int.cast_one, Int.cast_neg, zpow_neg, zpow_one] at hvHalfDown
      simp only [hvHalfDown]
      generalize (c + d * t) ^ ((2 : ℝ)⁻¹) = w
    generalize hBase : a + b * t = baseAt at hu0 ⊢
    generalize hFactor : c + d * t = factorAt at hv0 ⊢
  case lowerMixed.refine_2 =>
    obtain ⟨hf, hd, hH, hn⟩ := hc
    generalize hMixed : b * c + a * d = mixedAt at hH ⊢
    generalize hNext : n + 1 = nAt at hn ⊢
    field_simp [hf, hd, hH, hn, hu0, hv0]
    simp only [← hBase, ← hFactor, ← hMixed, ← hNext]
    ring
  case raiseRadical.refine_2 =>
    obtain ⟨hf, ha, hm⟩ := hc
    field_simp [hf, ha, hm, hu0, hv0]
    simp only [← hBase, ← hFactor]
    ring
  case lowerFirst.refine_2 =>
    obtain ⟨hf, hd, hJ⟩ := hc
    generalize hSum : m + n + -1 = sumAt at hJ ⊢
    field_simp [hf, hd, hJ, hu0, hv0]
    simp only [← hBase, ← hFactor, ← hSum]
    ring
  case lowerSecondViaFirst.refine_2 =>
    obtain ⟨hf, ha, hm⟩ := hc
    field_simp [hf, ha, hm, hu0, hv0]
    simp only [← hBase, ← hFactor]
    ring
  case raiseFirst.refine_2 =>
    obtain ⟨hf, ha, hm, hD⟩ := hc
    simp only [← neg_mul] at hD
    generalize hCross : b * c + -a * d = crossAt at hD ⊢
    field_simp [hf, ha, hm, hD, hu0, hv0]
    simp only [← hBase, ← hFactor, ← hCross]
    ring
  case lowerSecond.refine_2 =>
    obtain ⟨hf, ha, hJ⟩ := hc
    generalize hSum : m + n + -1 = sumAt at hJ ⊢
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
def rubi04_03_02_01Rule037TwoPowersOfLinearInTanReductionRealRemainder : CalculusRule :=
  { chart rubi04_03_02_01Rule037TwoPowersOfLinearInTanReduction .lowerFirst with
    id := "integration.rubi04_03_02_01Rule037TwoPowersOfLinearInTanReductionRealRemainder" }

def rubi04_03_02_01Rule037TwoPowersOfLinearInTanReductionRealRemainder.heads : List HeadSemantics := []

theorem rubi04_03_02_01Rule037TwoPowersOfLinearInTanReductionRealRemainder_holds_real :
    rubi04_03_02_01Rule037TwoPowersOfLinearInTanReductionRealRemainder.HoldsForAllExponentsWithHeads
      rubi04_03_02_01Rule037TwoPowersOfLinearInTanReductionRealRemainder.heads .real := .of_off_all_cuts_real <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_03_02_01Rule037TwoPowersOfLinearInTanReductionRealRemainder.heads], fun E _ => ?_⟩
  exact chart_holds E rubi04_03_02_01Rule037TwoPowersOfLinearInTanReduction .lowerFirst

private theorem affine_free_instance_37 :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let r := rubi04_03_02_01Rule037TwoPowersOfLinearInTanReductionRealRemainder
    let s : String → ℝ := fun s => if s = "e" then -1 else if s = "m" then 3 else
      if s = "n" then 2 else if s = "c" then 2 else if s = "d" then 3 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P s c) ∧ DefinedWithPowers I P s r.body := by
  simp only [rubi04_03_02_01Rule037TwoPowersOfLinearInTanReductionRealRemainder]
  read_affine_product
  norm_num [RealPowerIsDefined]

/-- Keep the real remainder proportional to `a² + b²`. -/
def rubi04_03_02_01Rule039TwoPowersOfLinearInTanReductionRealRemainder : CalculusRule :=
  { chart rubi04_03_02_01Rule039TwoPowersOfLinearInTanReduction .lowerSecondViaFirst with
    id := "integration.rubi04_03_02_01Rule039TwoPowersOfLinearInTanReductionRealRemainder" }

def rubi04_03_02_01Rule039TwoPowersOfLinearInTanReductionRealRemainder.heads : List HeadSemantics := []

theorem rubi04_03_02_01Rule039TwoPowersOfLinearInTanReductionRealRemainder_holds_real :
    rubi04_03_02_01Rule039TwoPowersOfLinearInTanReductionRealRemainder.HoldsForAllExponentsWithHeads
      rubi04_03_02_01Rule039TwoPowersOfLinearInTanReductionRealRemainder.heads .real := .of_off_all_cuts_real <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_03_02_01Rule039TwoPowersOfLinearInTanReductionRealRemainder.heads], fun E _ => ?_⟩
  exact chart_holds E rubi04_03_02_01Rule039TwoPowersOfLinearInTanReduction .lowerSecondViaFirst

private theorem affine_free_instance_39 :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let r := rubi04_03_02_01Rule039TwoPowersOfLinearInTanReductionRealRemainder
    let s : String → ℝ := fun s => if s = "e" then -1 else if s = "m" then -2 else
      if s = "n" then 2 else if s = "c" then 2 else if s = "d" then 3 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P s c) ∧ DefinedWithPowers I P s r.body := by
  simp only [rubi04_03_02_01Rule039TwoPowersOfLinearInTanReductionRealRemainder]
  read_affine_product
  norm_num [RealPowerIsDefined]

/-- Keep the real remainder proportional to `a² + b²`. -/
def rubi04_03_02_01Rule040TwoPowersOfLinearInTanReductionRealRemainder : CalculusRule :=
  { chart rubi04_03_02_01Rule040TwoPowersOfLinearInTanReduction .raiseFirst with
    id := "integration.rubi04_03_02_01Rule040TwoPowersOfLinearInTanReductionRealRemainder" }

def rubi04_03_02_01Rule040TwoPowersOfLinearInTanReductionRealRemainder.heads : List HeadSemantics := []

theorem rubi04_03_02_01Rule040TwoPowersOfLinearInTanReductionRealRemainder_holds_real :
    rubi04_03_02_01Rule040TwoPowersOfLinearInTanReductionRealRemainder.HoldsForAllExponentsWithHeads
      rubi04_03_02_01Rule040TwoPowersOfLinearInTanReductionRealRemainder.heads .real := .of_off_all_cuts_real <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_03_02_01Rule040TwoPowersOfLinearInTanReductionRealRemainder.heads], fun E _ => ?_⟩
  exact chart_holds E rubi04_03_02_01Rule040TwoPowersOfLinearInTanReduction .raiseFirst

private theorem affine_free_instance_40 :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let r := rubi04_03_02_01Rule040TwoPowersOfLinearInTanReductionRealRemainder
    let s : String → ℝ := fun s => if s = "e" then -1 else if s = "m" then -2 else
      if s = "n" then 1 else if s = "c" then 2 else if s = "d" then 3 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P s c) ∧ DefinedWithPowers I P s r.body := by
  simp only [rubi04_03_02_01Rule040TwoPowersOfLinearInTanReductionRealRemainder]
  read_affine_product
  norm_num [RealPowerIsDefined]

/-- Keep the real remainder proportional to `a² + b²`. -/
def rubi04_03_02_01Rule041TwoPowersOfLinearInTanReductionRealRemainder : CalculusRule :=
  { chart rubi04_03_02_01Rule041TwoPowersOfLinearInTanReduction .lowerSecond with
    id := "integration.rubi04_03_02_01Rule041TwoPowersOfLinearInTanReductionRealRemainder" }

def rubi04_03_02_01Rule041TwoPowersOfLinearInTanReductionRealRemainder.heads : List HeadSemantics := []

theorem rubi04_03_02_01Rule041TwoPowersOfLinearInTanReductionRealRemainder_holds_real :
    rubi04_03_02_01Rule041TwoPowersOfLinearInTanReductionRealRemainder.HoldsForAllExponentsWithHeads
      rubi04_03_02_01Rule041TwoPowersOfLinearInTanReductionRealRemainder.heads .real := .of_off_all_cuts_real <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_03_02_01Rule041TwoPowersOfLinearInTanReductionRealRemainder.heads], fun E _ => ?_⟩
  exact chart_holds E rubi04_03_02_01Rule041TwoPowersOfLinearInTanReduction .lowerSecond

private theorem affine_free_instance_41 :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let r := rubi04_03_02_01Rule041TwoPowersOfLinearInTanReductionRealRemainder
    let s : String → ℝ := fun s => if s = "e" then -1 else if s = "m" then 2 else
      if s = "n" then 2 else if s = "c" then 2 else if s = "d" then 3 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P s c) ∧ DefinedWithPowers I P s r.body := by
  simp only [rubi04_03_02_01Rule041TwoPowersOfLinearInTanReductionRealRemainder]
  read_affine_product
  norm_num [RealPowerIsDefined]

/-- Keep the real remainder proportional to `a² + b²`. -/
def rubi04_03_02_01Rule042TwoPowersOfLinearInTanReductionRealRemainder : CalculusRule :=
  { chart rubi04_03_02_01Rule042TwoPowersOfLinearInTanReduction .raiseSecond with
    id := "integration.rubi04_03_02_01Rule042TwoPowersOfLinearInTanReductionRealRemainder" }

def rubi04_03_02_01Rule042TwoPowersOfLinearInTanReductionRealRemainder.heads : List HeadSemantics := []

theorem rubi04_03_02_01Rule042TwoPowersOfLinearInTanReductionRealRemainder_holds_real :
    rubi04_03_02_01Rule042TwoPowersOfLinearInTanReductionRealRemainder.HoldsForAllExponentsWithHeads
      rubi04_03_02_01Rule042TwoPowersOfLinearInTanReductionRealRemainder.heads .real := .of_off_all_cuts_real <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_03_02_01Rule042TwoPowersOfLinearInTanReductionRealRemainder.heads], fun E _ => ?_⟩
  exact chart_holds E rubi04_03_02_01Rule042TwoPowersOfLinearInTanReduction .raiseSecond

private theorem affine_free_instance_42 :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let r := rubi04_03_02_01Rule042TwoPowersOfLinearInTanReductionRealRemainder
    let s : String → ℝ := fun s => if s = "e" then -1 else if s = "m" then 2 else
      if s = "n" then -2 else if s = "c" then 2 else if s = "d" then 3 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P s c) ∧ DefinedWithPowers I P s r.body := by
  simp only [rubi04_03_02_01Rule042TwoPowersOfLinearInTanReductionRealRemainder]
  read_affine_product
  norm_num [RealPowerIsDefined]

/-- Keep the real remainder proportional to `a² + b²`. -/
def rubi04_03_02_01Rule034TwoPowersOfLinearInTanReductionRealRemainder : CalculusRule :=
  { chart rubi04_03_02_01Rule034TwoPowersOfLinearInTanReduction .lowerMixed with
    id := "integration.rubi04_03_02_01Rule034TwoPowersOfLinearInTanReductionRealRemainder" }

def rubi04_03_02_01Rule034TwoPowersOfLinearInTanReductionRealRemainder.heads : List HeadSemantics := []

theorem rubi04_03_02_01Rule034TwoPowersOfLinearInTanReductionRealRemainder_holds_real :
    rubi04_03_02_01Rule034TwoPowersOfLinearInTanReductionRealRemainder.HoldsForAllExponentsWithHeads rubi04_03_02_01Rule034TwoPowersOfLinearInTanReductionRealRemainder.heads .real := .of_off_all_cuts_real <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_03_02_01Rule034TwoPowersOfLinearInTanReductionRealRemainder.heads], fun E _ => ?_⟩
  exact chart_holds E rubi04_03_02_01Rule034TwoPowersOfLinearInTanReduction .lowerMixed

private theorem tan_recurrence_instance_34 :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let r := rubi04_03_02_01Rule034TwoPowersOfLinearInTanReductionRealRemainder
    let s : String → ℝ := fun s => if s = "e" then -1 else if s = "m" then 2 else
      if s = "n" then -2 else if s = "c" then 2 else if s = "d" then 3 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P s c) ∧ DefinedWithPowers I P s r.body := by
  simp only [rubi04_03_02_01Rule034TwoPowersOfLinearInTanReductionRealRemainder]
  read_affine_product
  norm_num [RealPowerIsDefined]

/-- Keep the real remainder proportional to `a² + b²`. -/
def rubi04_03_02_01Rule038PowerOfLinearInTanTimesSqrtOfLinearInTanReductionRealRemainder : CalculusRule :=
  { chart rubi04_03_02_01Rule038PowerOfLinearInTanTimesSqrtOfLinearInTanReduction .raiseRadical with
    id := "integration.rubi04_03_02_01Rule038PowerOfLinearInTanTimesSqrtOfLinearInTanReductionRealRemainder" }

def rubi04_03_02_01Rule038PowerOfLinearInTanTimesSqrtOfLinearInTanReductionRealRemainder.heads : List HeadSemantics := []

theorem rubi04_03_02_01Rule038PowerOfLinearInTanTimesSqrtOfLinearInTanReductionRealRemainder_holds_real :
    rubi04_03_02_01Rule038PowerOfLinearInTanTimesSqrtOfLinearInTanReductionRealRemainder.HoldsForAllExponentsWithHeads rubi04_03_02_01Rule038PowerOfLinearInTanTimesSqrtOfLinearInTanReductionRealRemainder.heads .real := .of_off_all_cuts_real <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_03_02_01Rule038PowerOfLinearInTanTimesSqrtOfLinearInTanReductionRealRemainder.heads], fun E _ => ?_⟩
  exact chart_holds E rubi04_03_02_01Rule038PowerOfLinearInTanTimesSqrtOfLinearInTanReduction .raiseRadical

private theorem tan_recurrence_instance_38 :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let r := rubi04_03_02_01Rule038PowerOfLinearInTanTimesSqrtOfLinearInTanReductionRealRemainder
    let s : String → ℝ := fun s => if s = "e" then -1 else if s = "m" then -2 else
      if s = "n" then -2 else if s = "c" then 2 else if s = "d" then 3 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P s c) ∧ DefinedWithPowers I P s r.body := by
  simp only [rubi04_03_02_01Rule038PowerOfLinearInTanTimesSqrtOfLinearInTanReductionRealRemainder]
  read_affine_product
  norm_num [RealPowerIsDefined]

end OSR.Rubi
