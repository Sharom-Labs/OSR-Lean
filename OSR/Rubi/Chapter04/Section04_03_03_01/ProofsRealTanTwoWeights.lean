module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.HeadSemantics
public import OSR.Rubi.Chapter04.Section04_03_03_01.StatedRules001To031
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.RealPowers
import OSR.Toolkit.ReductionFormula
import OSR.Toolkit.Trigonometric

@[expose] public section
noncomputable section

/-! # Real tangent reduction with two affine weights -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

namespace RealTanTwoWeights

def add := Expr.app2 .add
def mul := Expr.app2 .mul
def neg := Expr.app1 .neg
def inv (z : Expr) := Expr.pow z (.int (-1))
def sq (z : Expr) := Expr.pow z (.int 2)
def term (u v w : Expr) := mul (mul u v) w
def a := Expr.var "a"
def b := Expr.var "b"
def c := Expr.var "c"
def d := Expr.var "d"
def f := Expr.var "f"
def m := Expr.var "m"
def offset := Expr.var "A"
def slope := Expr.var "B"
def tangent := Expr.app1 .tan (add (.var "e") (mul f (.var "x")))
def poly (u v : Expr) := add u (mul v tangent)
def base := poly a b
def factor := poly c d
def weight := poly offset slope
def cross := add (mul offset b) (neg (mul a slope))
def dot := add (mul a c) (mul b d)
def quad := add (.int 1) (sq tangent)
def delta := add (sq a) (sq b)
def lead := neg (term b cross dot)
def first := poly (add (mul (add (mul offset b) (mul a slope)) c) (mul (add (mul a offset) (mul b slope)) d))
  (term (.int 2) (mul a slope) d)
def remainder := mul m (add
  (neg (mul (sq a) (poly (add (mul offset d) (mul slope c)) (term (.int 2) slope d))))
  (add (term (sq b) (mul offset d) quad)
    (term a b (add (mul offset c) (neg (term slope d (add (.int 1) (mul (.int 2) (sq tangent)))))))))

end RealTanTwoWeights

open RealTanTwoWeights

/-- Keep the real remainder proportional to `a² + b²`. -/
def rubi04_03_03_01Rule003PowerOfLinearInTanTimesTwoFactorsOfLinearInTanReductionRealRemainder : CalculusRule :=
  { rubi04_03_03_01Rule003PowerOfLinearInTanTimesTwoFactorsOfLinearInTanReduction with
    id := "integration.rubi04_03_03_01Rule003PowerOfLinearInTanTimesTwoFactorsOfLinearInTanReductionRealRemainder"
    x := "x"
    shape := .antiderivRec
    conditions := [a, b, f, m].map (fun v => .ne v (.int 0))
    body := term (.pow base m) factor weight
    result := mul (inv (term (.int 2) (mul (sq a) b) m))
      (add (add (mul (mul lead (inv f)) (.pow base m)) (term a m (.var "I1"))) (mul delta (.var "I2")))
    integrals := [("I1", mul (.pow base (add m (.int 1))) first),
      ("I2", mul (.pow base (add m (.int (-1)))) remainder)]
    excluded := [], offCutReal := [], offCutComplex := []
    description := "Real tangent recurrence with two affine weights and the full quadratic remainder" }

def rubi04_03_03_01Rule003PowerOfLinearInTanTimesTwoFactorsOfLinearInTanReductionRealRemainder.heads : List HeadSemantics := []

open Lean.Parser.Tactic in
local macro "read_two_weights" loc:(location)? : tactic =>
  `(tactic| simp [rubi04_03_03_01Rule003PowerOfLinearInTanTimesTwoFactorsOfLinearInTanReductionRealRemainder, tangent, base, factor, weight, cross,
    RealTanTwoWeights.dot, quad, RealTanTwoWeights.delta, lead, RealTanTwoWeights.first, remainder,
    term, poly, RealTanTwoWeights.slope, RealTanTwoWeights.offset, RealTanTwoWeights.add, RealTanTwoWeights.mul, RealTanTwoWeights.neg,
    RealTanTwoWeights.inv, RealTanTwoWeights.sq, RealTanTwoWeights.a, RealTanTwoWeights.b,
    RealTanTwoWeights.c, RealTanTwoWeights.d, RealTanTwoWeights.f, RealTanTwoWeights.m,
    ConditionHoldsWithPowers, assignmentWithIntegralValues, AllConditionsHold, ConditionHolds, AllIntegrandsDefined,
    TermIsDefined, IsDifferentiableTerm, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
    Function.update, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, pow_defined_iff_real,
    realWithHeads_pow, Real.rpow_two, Real.rpow_neg_one, intValue_real_two, intValue_real_neg_one] $[$loc]?)

theorem rubi04_03_03_01Rule003PowerOfLinearInTanTimesTwoFactorsOfLinearInTanReductionRealRemainder_holds_real :
    rubi04_03_03_01Rule003PowerOfLinearInTanTimesTwoFactorsOfLinearInTanReductionRealRemainder.HoldsForAllExponentsWithHeads rubi04_03_03_01Rule003PowerOfLinearInTanTimesTwoFactorsOfLinearInTanReductionRealRemainder.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_03_03_01Rule003PowerOfLinearInTanTimesTwoFactorsOfLinearInTanReductionRealRemainder.heads], fun E _ env hc x hF => ?_⟩
  read_two_weights at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f,
    env "m" = m, env "A" = A, env "B" = B at *
  obtain ⟨ha, hb, hf, hm⟩ := hc
  have hcos := hF.1.1
  have hu := hF.1.2
  have huUp := hu.mono fun _ h => by simpa using PowerDerivativeLaws.real.defined_add_int 1 h
  have huDown := hu.mono fun _ h => by simpa using PowerDerivativeLaws.real.defined_add_int (-1) h
  refine ⟨by simpa [hcos, PowerExtension.real, RealPowerIsDefined] using And.intro huUp huDown, fun Φ h1 h2 => ⟨by simp [ha, hb, hf, hm, hcos, hu], ?_⟩⟩
  have ht := hasDerivAt_real_fieldInterpretation_tan_linear e f x hcos.self_of_nhds
  have hp := PowerDerivativeLaws.real.hasDerivAt_comp_div (f := fun y => a + b * Real.tan (e + f * y))
    hu.self_of_nhds ((ht.const_mul b).const_add a)
  simp only [PowerExtension.real, FieldInterpretation.real] at hp
  simp only [← neg_mul]
  refine ((((hp.const_mul _).fun_add (h1.const_mul _)).fun_add (h2.const_mul _)).const_mul _).congr_deriv ?_
  have hu0 := hu.self_of_nhds.ne_zero
  have huUp' := PowerDerivativeLaws.real.pow_add_int _ m 1 hu0
  have huDown' := PowerDerivativeLaws.real.pow_add_int _ m (-1) hu0
  simp only [PowerExtension.real, FieldInterpretation.real, Int.cast_one, Int.cast_neg, zpow_one, zpow_neg] at huUp' huDown'
  simp only [huUp', huDown']
  generalize Real.tan (e + f * x) = t at hu0 ⊢
  generalize (a + b * t) ^ m = u
  generalize hBase : a + b * t = baseAt at hu0 ⊢
  field_simp [ha, hb, hf, hm, hu0]
  simp only [← hBase]
  ring

private theorem two_weights_instance :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let r := rubi04_03_03_01Rule003PowerOfLinearInTanTimesTwoFactorsOfLinearInTanReductionRealRemainder
    let s : String → ℝ := fun s => if s = "e" then -1 else if s = "m" then -2 else
      if s = "c" ∨ s = "A" then 2 else if s = "d" then 3 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P s c) ∧ DefinedWithPowers I P s r.body := by
  read_two_weights
  norm_num [RealPowerIsDefined]

end OSR.Rubi
