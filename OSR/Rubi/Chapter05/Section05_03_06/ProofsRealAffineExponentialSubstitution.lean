module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_06.StatedRules019To040OfExpOfArctanTimesXPowersOrOfLinear
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.RealPowers
import OSR.Toolkit.InverseSecantSubstitution

@[expose] public section
noncomputable section

/-! # Substitute the affine inverse angle in a real exponential -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter
open scoped Topology

namespace RealAffineExponentialSubstitution

def add := Expr.app2 .add
def sub := Expr.app2 .sub
def mul := Expr.app2 .mul
def div := Expr.app2 .div
def a := Expr.var "a"
def b := Expr.var "b"
def c := Expr.var "c"
def m := Expr.var "m"
def n := Expr.var "n"
def x := Expr.var "x"
def tangent := Expr.app1 .tan x
def back := div (sub (div tangent c) a) b
def arg := mul c (add a (mul b x))
def y := Expr.app1 .arctan arg

def chart (r : CalculusRule) : CalculusRule :=
  { r with
    body := mul (.pow x m) (.app1 .exp (mul n y))
    result := div (.var "I1") (mul c b)
    integrals := [("I1", mul (mul (.pow back m) (.app1 .exp (mul n x))) (add (.int 1) (.pow tangent (.int 2))))]
    substs := [("I1", y)]
    offCutComplex := []
    description := "Use the affine inverse angle as a real coordinate, without splitting the monomial power"
    conditions := [.ne b (.int 0), .ne c (.int 0)] }

open Lean.Parser.Tactic in
macro "read_affine_exponential_substitution" loc:(location)? : tactic =>
  `(tactic| simp [chart, back, arg, y, tangent, a, b, c, m, n, x,
    RealAffineExponentialSubstitution.add, RealAffineExponentialSubstitution.sub,
    RealAffineExponentialSubstitution.mul, RealAffineExponentialSubstitution.div,
    AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, Function.update, pow_defined_iff_real,
    realWithHeads_pow, Real.rpow_two, intValue_real_two, -mul_eq_zero] $[$loc]?)

private theorem holds (E : HeadInterpretation ℝ) (r : CalculusRule)
    (hs : r.shape = .antiderivSubst) (hx : r.x = "x") :
    (chart r).HoldsForIntegrandWithPowers (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) (chart r).body := by
  simp only [CalculusRule.HoldsForIntegrandWithPowers, chart, hs, hx]
  let L := InterpretationLaws.realWithHeads E
  refine L.substitution_open_map_near nonzeroDerivativeMapsAreOpen_real ?_
  intro env hc
  let Z v := env "c"*(env "a"+env "b"*v)
  let C := env "c"*env "b"
  refine ⟨(fun v => Real.arctan (Z v)), (fun v => C/(1+(Z v)^2)), (fun _ => C⁻¹), ?_, ?_, ?_⟩
  · intro v; read_affine_exponential_substitution; rfl
  · intro v q
    read_affine_exponential_substitution
    rw [div_eq_mul_inv, mul_comm]
  · intro v hF _
    read_affine_exponential_substitution at hc hF ⊢
    have hC : C ≠ 0 := mul_ne_zero hc.2 hc.1
    have hK : 1+(Z v)^2 ≠ 0 := by positivity
    have hZ : HasDerivAt Z C v := by
      simpa [Z, C] using (((hasDerivAt_id' v).const_mul (env "b")).const_add (env "a")).const_mul (env "c")
    have hd := (Real.hasDerivAt_arctan (Z v)).comp v hZ
    have hb : ((Z v)/(env "c")-env "a")/env "b" = v := by dsimp [Z]; field_simp [hc.1, hc.2]; ring
    simp only [Real.tan_arctan, hb, (Real.cos_arctan_pos _).ne', hc.1, hc.2, not_false_eq_true, true_and]
    refine ⟨hd.congr_deriv (by simp [div_eq_mul_inv, mul_comm]), ⟨hC,hK⟩, hasDerivAt_const _ _, ⟨hF, trivial⟩, ?_, hC⟩
    change v ^ env "m" * Real.exp (env "n"*Real.arctan (Z v)) =
      C⁻¹ * (v ^ env "m" * Real.exp (env "n"*Real.arctan (Z v)) * (1+(Z v)^2) * (C/(1+(Z v)^2)))
    field_simp

end RealAffineExponentialSubstitution

/-- Substitute the affine inverse angle and retain the full real monomial power. -/
def rubi05_03_06Rule038XPowerTimesExpOfArctanOfLinearSubstitutionRealAngleCoordinate : CalculusRule :=
  { RealAffineExponentialSubstitution.chart rubi05_03_06Rule038XPowerTimesExpOfArctanOfLinearSubstitution with
    id := "integration.rubi05_03_06Rule038XPowerTimesExpOfArctanOfLinearSubstitutionRealAngleCoordinate" }

def rubi05_03_06Rule038XPowerTimesExpOfArctanOfLinearSubstitutionRealAngleCoordinate.heads : List HeadSemantics := []

theorem rubi05_03_06Rule038XPowerTimesExpOfArctanOfLinearSubstitutionRealAngleCoordinate_holds_real :
    rubi05_03_06Rule038XPowerTimesExpOfArctanOfLinearSubstitutionRealAngleCoordinate.HoldsForAllExponentsWithHeads
      rubi05_03_06Rule038XPowerTimesExpOfArctanOfLinearSubstitutionRealAngleCoordinate.heads .real :=
  ⟨by simp [rubi05_03_06Rule038XPowerTimesExpOfArctanOfLinearSubstitutionRealAngleCoordinate.heads, AllHeadsHaveMeaning],
    fun E _ => RealAffineExponentialSubstitution.holds E rubi05_03_06Rule038XPowerTimesExpOfArctanOfLinearSubstitution rfl rfl⟩

/-- The positive slope and nonconstant input coexist at a=0 and b=c=m=n=1. -/
private theorem affine_substitution_example :
    ∃ v : ℝ, 0 < v ∧ HasDerivAt (fun t : ℝ => t * Real.exp (Real.arctan t)) v 1 := by
  have h := (hasDerivAt_id' (1 : ℝ)).fun_mul ((Real.hasDerivAt_arctan 1).exp)
  exact ⟨_, by norm_num; positivity, h⟩

end OSR.Rubi
