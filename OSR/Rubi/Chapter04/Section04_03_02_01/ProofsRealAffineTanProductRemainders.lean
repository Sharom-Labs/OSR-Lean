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

/-! # Real two-power affine tangent recurrences -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

namespace RealAffineTanProduct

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
def mixed := add (mul a c) (neg (mul b d))
def delta := add (sq a) (sq b)
def otherDelta := add (sq c) (sq d)
def quad := add (.int 1) (sq tangent)
def shift (e : Expr) (k : ℤ) := if k = 0 then e else add e (.int k)
def powers (i j : ℤ) := mul (.pow base (shift m i)) (.pow factor (shift n j))

inductive Family where
  | lower | raise | shiftFirst | shiftSecond

def fromParts (r : CalculusRule) (eqn : Expr) (guards : List Expr)
    (lead first residual : Expr) (direct : Expr) (remainder : Expr × Expr) : CalculusRule :=
  { r with
    shape := .antiderivRec
    x := "x"
    body := powers 0 0
    conditions := .eq eqn (.int 0) :: (f :: guards).map (fun v => .ne v (.int 0))
    result := add (add (mul lead direct) (mul first (.var "I1"))) (mul residual (.var "I2"))
    integrals := [("I1", remainder.1), ("I2", remainder.2)]
    excluded := [], offCutReal := [], offCutComplex := []
    description := "Affine tangent recurrence with the non-isotropic remainder" }

def chart (r : CalculusRule) : Family → CalculusRule
  | .lower => fromParts r (add m n) [shift m (-1), mixed]
      (mul (mul a b) (inv (mul (mul f (shift m (-1))) mixed)))
      (mul (mul (.int 2) (sq a)) (inv mixed)) (neg (mul delta (inv mixed)))
      (powers (-1) 1) (powers (-1) 1,
        mul (powers (-2) 0) (add (add (mul a c) (mul (mul (mul (.int 2) a) d) tangent)) (mul (mul b d) (sq tangent))))
  | .raise => fromParts r (add m n) [b, m]
      (mul a (inv (mul (mul (mul (.int 2) b) f) m)))
      (neg (mul mixed (inv (mul (.int 2) (sq b))))) (mul delta (inv (mul (.int 2) (sq b))))
      (powers 0 0) (powers 1 (-1),
        mul (powers (-1) (-1)) (add (add (mul a c) (mul (mul (mul (.int 2) b) c) tangent)) (mul (mul b d) (sq tangent))))
  | .shiftFirst => fromParts r (shift (add m n) 1) [a, m, cross]
      (mul a (inv (mul (mul (mul (.int 2) f) m) cross)))
      (inv (mul (.int 2) a)) (neg (mul delta (inv (mul (.int 2) a))))
      (powers 0 1) (powers 1 0,
        mul (powers (-1) 0) (sq tangent))
  | .shiftSecond => fromParts r (shift (add m n) 1) [m, mixed]
      (neg (mul d (inv (mul (mul f m) otherDelta))))
      (mul a (inv mixed)) (neg (mul (mul d delta) (inv (mul otherDelta mixed))))
      (powers 0 1) (powers 0 1,
        mul (powers (-1) 0) (add (mul (mul c d) quad) (mul otherDelta tangent)))

end RealAffineTanProduct

open RealAffineTanProduct

open Lean.Parser.Tactic in
local macro "read_affine_product" loc:(location)? : tactic =>
  `(tactic| simp [chart, fromParts, tangent, base, factor, powers, shift, cross, mixed, quad,
    RealAffineTanProduct.delta, otherDelta, RealAffineTanProduct.add, RealAffineTanProduct.mul,
    RealAffineTanProduct.neg, RealAffineTanProduct.inv, RealAffineTanProduct.sq,
    RealAffineTanProduct.a, RealAffineTanProduct.b, RealAffineTanProduct.c, RealAffineTanProduct.d,
    RealAffineTanProduct.f, RealAffineTanProduct.m, RealAffineTanProduct.n, ConditionHoldsWithPowers,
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

private theorem other_ne_zero {a b c d : ℝ} (h : a * c + -(b * d) ≠ 0) : c ^ 2 + d ^ 2 ≠ 0 := by
  intro hzero
  have hc : c = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg d])
  have hd : d = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg c])
  exact h (by simp [hc, hd])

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
    have hvUp := hv.mono fun _ h => by simpa using defined_shift h 1
    have hvDown := hv.mono fun _ h => by simpa using defined_shift h (-1)
    have hu0 := hu.self_of_nhds.ne_zero
    have hv0 := hv.self_of_nhds.ne_zero
    refine ⟨by simp [hcos, hu, hv, huUp, huDown, huDown₂, hvUp, hvDown], fun Φ h1 h2 => ⟨?_, ?_⟩⟩
    · first
      | rcases hc with ⟨_, hf, hm, hH⟩
        simp [hf, hm, hH, hcos, huDown, hvUp]; done
      | rcases hc with ⟨_, hf, hb, hm⟩
        simp [hf, hb, hm, hcos, hu, hv]; done
      | rcases hc with ⟨_, hf, ha, hm, hD⟩
        simp [hf, ha, hm, hD, hcos, hu, hvUp]
      | rcases hc with ⟨_, hf, hm, hH⟩
        simp [hf, hm, hH, other_ne_zero hH, hcos, hu, hvUp]
  case' lower.refine_2 =>
    have hp := product_deriv hcos.self_of_nhds huDown.self_of_nhds hvUp.self_of_nhds
  case' raise.refine_2 =>
    have hp := product_deriv hcos.self_of_nhds hu.self_of_nhds hv.self_of_nhds
  case' shiftFirst.refine_2 | shiftSecond.refine_2 =>
    have hp := product_deriv hcos.self_of_nhds hu.self_of_nhds hvUp.self_of_nhds
  all_goals
    simp only [← neg_mul]
    refine (((hp.const_mul _).fun_add (h1.const_mul _)).fun_add (h2.const_mul _)).congr_deriv ?_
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
    first | rw [show n = -m by linarith [hc.1]] | rw [show n = -m - 1 by linarith [hc.1]]
    try simp only [← neg_mul] at hc
    generalize hBase : a + b * t = baseAt at hu0 ⊢
    generalize hFactor : c + d * t = factorAt at hv0 ⊢
  case lower.refine_2 =>
    obtain ⟨_, hf, hm, hH⟩ := hc
    generalize hMixed : a * c + -b * d = mixedAt at hH ⊢
    field_simp [hf, hm, hH, hu0, hv0]
    simp only [← hBase, ← hFactor, ← hMixed]
    ring
  case raise.refine_2 =>
    obtain ⟨_, hf, hb, hm⟩ := hc
    field_simp [hf, hb, hm, hu0, hv0]
    simp only [← hBase, ← hFactor]
    ring
  case shiftFirst.refine_2 =>
    obtain ⟨_, hf, ha, hm, hD⟩ := hc
    generalize hCross : b * c + -a * d = crossAt at hD ⊢
    field_simp [hf, ha, hm, hD, hu0, hv0]
    simp only [← hBase, ← hFactor, ← hCross]
    ring
  case shiftSecond.refine_2 =>
    obtain ⟨_, hf, hm, hH⟩ := hc
    have hC := other_ne_zero (by simpa only [neg_mul] using hH)
    generalize hMixed : a * c + -b * d = mixedAt at hH ⊢
    generalize hDelta : c ^ 2 + d ^ 2 = deltaAt at hC ⊢
    field_simp [hf, hm, hH, hC, hu0, hv0]
    simp only [← hBase, ← hFactor, ← hMixed, ← hDelta]
    ring

/-- Keep the real remainder proportional to `a² + b²`. -/
def rubi04_03_02_01Rule026TwoPowersOfLinearInTanReductionRealRemainder : CalculusRule :=
  { chart rubi04_03_02_01Rule026TwoPowersOfLinearInTanReduction .lower with
    id := "integration.rubi04_03_02_01Rule026TwoPowersOfLinearInTanReductionRealRemainder" }

def rubi04_03_02_01Rule026TwoPowersOfLinearInTanReductionRealRemainder.heads : List HeadSemantics := []

theorem rubi04_03_02_01Rule026TwoPowersOfLinearInTanReductionRealRemainder_holds_real :
    rubi04_03_02_01Rule026TwoPowersOfLinearInTanReductionRealRemainder.HoldsForAllExponentsWithHeads
      rubi04_03_02_01Rule026TwoPowersOfLinearInTanReductionRealRemainder.heads .real := .of_off_all_cuts_real <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_03_02_01Rule026TwoPowersOfLinearInTanReductionRealRemainder.heads], fun E _ => ?_⟩
  exact chart_holds E rubi04_03_02_01Rule026TwoPowersOfLinearInTanReduction .lower

private theorem affine_product_instance_26 :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let r := rubi04_03_02_01Rule026TwoPowersOfLinearInTanReductionRealRemainder
    let s : String → ℝ := fun s => if s = "e" then -1 else if s = "m" then 2 else
      if s = "n" then -2 else if s = "c" then 2 else if s = "d" then 3 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P s c) ∧ DefinedWithPowers I P s r.body := by
  simp only [rubi04_03_02_01Rule026TwoPowersOfLinearInTanReductionRealRemainder]
  read_affine_product
  norm_num [RealPowerIsDefined]

/-- Keep the real remainder proportional to `a² + b²`. -/
def rubi04_03_02_01Rule027TwoPowersOfLinearInTanReductionRealRemainder : CalculusRule :=
  { chart rubi04_03_02_01Rule027TwoPowersOfLinearInTanReduction .raise with
    id := "integration.rubi04_03_02_01Rule027TwoPowersOfLinearInTanReductionRealRemainder" }

def rubi04_03_02_01Rule027TwoPowersOfLinearInTanReductionRealRemainder.heads : List HeadSemantics := []

theorem rubi04_03_02_01Rule027TwoPowersOfLinearInTanReductionRealRemainder_holds_real :
    rubi04_03_02_01Rule027TwoPowersOfLinearInTanReductionRealRemainder.HoldsForAllExponentsWithHeads
      rubi04_03_02_01Rule027TwoPowersOfLinearInTanReductionRealRemainder.heads .real := .of_off_all_cuts_real <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_03_02_01Rule027TwoPowersOfLinearInTanReductionRealRemainder.heads], fun E _ => ?_⟩
  exact chart_holds E rubi04_03_02_01Rule027TwoPowersOfLinearInTanReduction .raise

private theorem affine_product_instance_27 :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let r := rubi04_03_02_01Rule027TwoPowersOfLinearInTanReductionRealRemainder
    let s : String → ℝ := fun s => if s = "e" then -1 else if s = "m" then -2 else
      if s = "n" then 2 else if s = "c" then 2 else if s = "d" then 3 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P s c) ∧ DefinedWithPowers I P s r.body := by
  simp only [rubi04_03_02_01Rule027TwoPowersOfLinearInTanReductionRealRemainder]
  read_affine_product
  norm_num [RealPowerIsDefined]

/-- Keep the real remainder proportional to `a² + b²`. -/
def rubi04_03_02_01Rule028TwoPowersOfLinearInTanReductionRealRemainder : CalculusRule :=
  { chart rubi04_03_02_01Rule028TwoPowersOfLinearInTanReduction .shiftFirst with
    id := "integration.rubi04_03_02_01Rule028TwoPowersOfLinearInTanReductionRealRemainder" }

def rubi04_03_02_01Rule028TwoPowersOfLinearInTanReductionRealRemainder.heads : List HeadSemantics := []

theorem rubi04_03_02_01Rule028TwoPowersOfLinearInTanReductionRealRemainder_holds_real :
    rubi04_03_02_01Rule028TwoPowersOfLinearInTanReductionRealRemainder.HoldsForAllExponentsWithHeads
      rubi04_03_02_01Rule028TwoPowersOfLinearInTanReductionRealRemainder.heads .real := .of_off_all_cuts_real <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_03_02_01Rule028TwoPowersOfLinearInTanReductionRealRemainder.heads], fun E _ => ?_⟩
  exact chart_holds E rubi04_03_02_01Rule028TwoPowersOfLinearInTanReduction .shiftFirst

private theorem affine_product_instance_28 :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let r := rubi04_03_02_01Rule028TwoPowersOfLinearInTanReductionRealRemainder
    let s : String → ℝ := fun s => if s = "e" then -1 else if s = "m" then -2 else
      if s = "n" then 1 else if s = "c" then 2 else if s = "d" then 3 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P s c) ∧ DefinedWithPowers I P s r.body := by
  simp only [rubi04_03_02_01Rule028TwoPowersOfLinearInTanReductionRealRemainder]
  read_affine_product
  norm_num [RealPowerIsDefined]

/-- Keep the real remainder proportional to `a² + b²`. -/
def rubi04_03_02_01Rule029TwoPowersOfLinearInTanReductionRealRemainder : CalculusRule :=
  { chart rubi04_03_02_01Rule029TwoPowersOfLinearInTanReduction .shiftSecond with
    id := "integration.rubi04_03_02_01Rule029TwoPowersOfLinearInTanReductionRealRemainder" }

def rubi04_03_02_01Rule029TwoPowersOfLinearInTanReductionRealRemainder.heads : List HeadSemantics := []

theorem rubi04_03_02_01Rule029TwoPowersOfLinearInTanReductionRealRemainder_holds_real :
    rubi04_03_02_01Rule029TwoPowersOfLinearInTanReductionRealRemainder.HoldsForAllExponentsWithHeads
      rubi04_03_02_01Rule029TwoPowersOfLinearInTanReductionRealRemainder.heads .real := .of_off_all_cuts_real <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_03_02_01Rule029TwoPowersOfLinearInTanReductionRealRemainder.heads], fun E _ => ?_⟩
  exact chart_holds E rubi04_03_02_01Rule029TwoPowersOfLinearInTanReduction .shiftSecond

private theorem affine_product_instance_29 :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let r := rubi04_03_02_01Rule029TwoPowersOfLinearInTanReductionRealRemainder
    let s : String → ℝ := fun s => if s = "e" then -1 else if s = "m" then -1 else
      if s = "n" then 0 else if s = "c" then 2 else if s = "d" then 3 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P s c) ∧ DefinedWithPowers I P s r.body := by
  simp only [rubi04_03_02_01Rule029TwoPowersOfLinearInTanReductionRealRemainder]
  read_affine_product
  norm_num [RealPowerIsDefined]

end OSR.Rubi
