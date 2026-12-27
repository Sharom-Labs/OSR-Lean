module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_02.StatedRules001To022
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.RealPowers
public import OSR.Toolkit.RealRootSigns

@[expose] public section
noncomputable section

/-! # Use a bounded real arcsine coordinate instead of complex logarithms -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter
open scoped Topology

namespace BoundedInverseAngle11

def mul := Expr.app2 .mul
def add := Expr.app2 .add
def dv := Expr.app2 .div
def x := Expr.var "x"
def u := mul (.var "c") (.pow x (.var "n"))
def arg (cot : Bool) := if cot then Expr.pow u (.int (-1)) else u
def outer (angle : Expr) := mul (.pow x (.var "m")) (.pow (add (.var "a") (mul (.var "b") angle)) (.var "p"))
def bounded (v : Expr) := dv v (.app2 .root (add (.int 1) (.pow v (.int 2))) (.int 2))
def chart (r : CalculusRule) (cot : Bool) : CalculusRule :=
  { r with
    body := outer (.app1 .arctan (arg cot))
    result := .var "I1"
    integrals := [("I1", outer (.app1 .arcsin (bounded (arg cot))))]
    offCutComplex := []
    description := "Replace the inverse tangent by arcsine of a bounded real algebraic argument"
    conditions := [] }

private theorem negative_one (u : ℝ) : RealPowerIsDefined u (-1) ↔ u ≠ 0 :=
  ⟨RealPowerIsDefined.ne_zero, fun h => Or.inr ⟨h, -1, by norm_num⟩⟩

private theorem bounded_domain (v : ℝ) :
    0 ≤ 1 + v^2 ∧ √(1 + v^2) ≠ 0 ∧ -1 ≤ v / √(1 + v^2) ∧ v / √(1 + v^2) ≤ 1 := by
  have hp : 0 < 1 + v^2 := by positivity
  have hs := Real.sqrt_pos.2 hp
  have h := Real.sq_sqrt hp.le
  refine ⟨hp.le, hs.ne', (le_div_iff₀ hs).2 ?_, (div_le_iff₀ hs).2 ?_⟩
  · by_contra! H; nlinarith
  · by_contra! H; nlinarith

open Lean.Parser.Tactic in
macro "read_bounded_inverse_angle_11" loc:(location)? : tactic =>
  `(tactic| simp [chart, outer, bounded, arg, u, x, BoundedInverseAngle11.mul, add, dv,
    assignmentWithIntegralValues, DefinedWithPowers, evalWithPowers, Function.update, FieldInterpretation.withHeadInterpretation,
    real_root_two, real_root_defined_two, FieldInterpretation.real, pow_defined_iff_real, realWithHeads_pow,
    Real.rpow_two, Real.rpow_neg_one, intValue_real_two, negative_one, -mul_inv_rev, -mul_eq_zero, -inv_pow] $[$loc]?)

private theorem holds (E : HeadInterpretation ℝ) (r : CalculusRule) (cot : Bool)
    (hs : r.shape = .antiderivRec) (hx : r.x = "x") :
    (chart r cot).HoldsForIntegrandWithPowers (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) (chart r cot).body := by
  simp only [CalculusRule.HoldsForIntegrandWithPowers, chart, hs, hx]
  cases cot <;> intro env _ t hF
  all_goals
    read_bounded_inverse_angle_11 at hF ⊢
    simp only [← Real.arctan_eq_arcsin]
    refine ⟨?_, fun _ hI => hI⟩
  case false =>
    have h := Filter.Eventually.of_forall (fun x : ℝ => bounded_domain (env "c" * x ^ env "n")) (f := 𝓝 t)
    have h1 := h.mono fun _ h => h.1
    have h2 := h.mono fun _ h => h.2.1
    have h3 := h.mono fun _ h => h.2.2.1
    have h4 := h.mono fun _ h => h.2.2.2
    tauto
  case true =>
    have h := Filter.Eventually.of_forall (fun x : ℝ => bounded_domain ((env "c" * x ^ env "n")⁻¹)) (f := 𝓝 t)
    have h1 := h.mono fun _ h => h.1
    have h2 := h.mono fun _ h => h.2.1
    have h3 := h.mono fun _ h => h.2.2.1
    have h4 := h.mono fun _ h => h.2.2.2
    tauto

end BoundedInverseAngle11

/-- Express the same input power in a real, bounded inverse-trigonometric coordinate. -/
def rubi05_03_02Rule011XPowerTimesPowerOfLinearInArctanOfXPowerRewritingRealArcsineCoordinate : CalculusRule :=
  { BoundedInverseAngle11.chart rubi05_03_02Rule011XPowerTimesPowerOfLinearInArctanOfXPowerRewriting false with id := "integration.rubi05_03_02Rule011XPowerTimesPowerOfLinearInArctanOfXPowerRewritingRealArcsineCoordinate" }

def rubi05_03_02Rule011XPowerTimesPowerOfLinearInArctanOfXPowerRewritingRealArcsineCoordinate.heads : List HeadSemantics := []

theorem rubi05_03_02Rule011XPowerTimesPowerOfLinearInArctanOfXPowerRewritingRealArcsineCoordinate_holds_real :
    rubi05_03_02Rule011XPowerTimesPowerOfLinearInArctanOfXPowerRewritingRealArcsineCoordinate.HoldsForAllExponentsWithHeads rubi05_03_02Rule011XPowerTimesPowerOfLinearInArctanOfXPowerRewritingRealArcsineCoordinate.heads .real :=
  ⟨by simp [rubi05_03_02Rule011XPowerTimesPowerOfLinearInArctanOfXPowerRewritingRealArcsineCoordinate.heads, AllHeadsHaveMeaning],
    fun E _ => BoundedInverseAngle11.holds E rubi05_03_02Rule011XPowerTimesPowerOfLinearInArctanOfXPowerRewriting false rfl rfl⟩

/-- Express the same input power in a real, bounded inverse-trigonometric coordinate. -/
def rubi05_03_02Rule012XPowerTimesPowerOfLinearInArccotOfXPowerRewritingRealArcsineCoordinate : CalculusRule :=
  { BoundedInverseAngle11.chart rubi05_03_02Rule012XPowerTimesPowerOfLinearInArccotOfXPowerRewriting true with id := "integration.rubi05_03_02Rule012XPowerTimesPowerOfLinearInArccotOfXPowerRewritingRealArcsineCoordinate" }

def rubi05_03_02Rule012XPowerTimesPowerOfLinearInArccotOfXPowerRewritingRealArcsineCoordinate.heads : List HeadSemantics := []

theorem rubi05_03_02Rule012XPowerTimesPowerOfLinearInArccotOfXPowerRewritingRealArcsineCoordinate_holds_real :
    rubi05_03_02Rule012XPowerTimesPowerOfLinearInArccotOfXPowerRewritingRealArcsineCoordinate.HoldsForAllExponentsWithHeads rubi05_03_02Rule012XPowerTimesPowerOfLinearInArccotOfXPowerRewritingRealArcsineCoordinate.heads .real :=
  ⟨by simp [rubi05_03_02Rule012XPowerTimesPowerOfLinearInArccotOfXPowerRewritingRealArcsineCoordinate.heads, AllHeadsHaveMeaning],
    fun E _ => BoundedInverseAngle11.holds E rubi05_03_02Rule012XPowerTimesPowerOfLinearInArccotOfXPowerRewriting true rfl rfl⟩

/-- All parameters one give a nonconstant real power around x=1. -/
private theorem arctan_coordinate_instance : HasDerivAt (fun t : ℝ => t * (1 + Real.arctan t)) (3/2 + Real.pi/4) 1 := by
  have d := hasDerivAt_id (1 : ℝ)
  have h := (Real.hasDerivAt_arctan 1).const_add 1
  have h := d.mul h
  convert h using 1
  · rfl
  · norm_num [Real.arctan_one]
    ring

/-- All parameters one give a nonconstant real power around x=1. -/
private theorem arccot_coordinate_instance : HasDerivAt (fun t : ℝ => t * (1 + Real.arctan t⁻¹)) (1/2 + Real.pi/4) 1 := by
  have d := hasDerivAt_id (1 : ℝ)
  have h := ((Real.hasDerivAt_arctan ((1 : ℝ)⁻¹)).comp 1 (d.inv (by norm_num))).const_add 1
  have h := d.mul h
  convert h using 1
  · rfl
  · norm_num [Real.arctan_one]
    ring

end OSR.Rubi
