module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_04.StatedRules007To163AndUnreleasedRules148To161
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.RealPowers
public import OSR.Toolkit.RealRootSigns
import Mathlib.Analysis.Real.Pi.Bounds
import OSR.Toolkit.RealInverseAngleLogParts

@[expose] public section
noncomputable section

/-! # Remove complex logarithms from weighted inverse-angle expansions -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter
open scoped Topology

namespace RealBoundedCoordinateWeights

inductive Weight where | quadratic | binomial | logMonomial | logQuadratic

def mul := Expr.app2 .mul
def add := Expr.app2 .add
def div := Expr.app2 .div
def inv (u : Expr) := Expr.pow u (.int (-1))
def x := Expr.var "x"
def xPower (n : String) := Expr.pow x (.var n)
def quadratic (a b : String) := add (.var a) (mul (.var b) (.pow x (.int 2)))
def rawArg : Weight → Expr
  | .quadratic | .logQuadratic => mul (.var "c") x
  | .binomial => mul (.var "a") x
  | .logMonomial => mul (.var "c") (xPower "n")
def arg (w : Weight) (cot : Bool) := if cot then inv (rawArg w) else rawArg w
def withWeight (θ : Expr) : Weight → Expr
  | .quadratic => mul θ (inv (quadratic "d" "e"))
  | .binomial => mul θ (inv (add (.var "c") (mul (.var "d") (xPower "n"))))
  | .logMonomial => mul (mul (.app1 .ln (mul (.var "d") (xPower "m"))) θ) (inv x)
  | .logQuadratic => mul (mul (.app1 .ln (quadratic "f" "g")) θ) (inv x)
def bounded (v : Expr) := div v (.app2 .root (add (.int 1) (.pow v (.int 2))) (.int 2))
def chart (r : CalculusRule) (w : Weight) (cot : Bool) : CalculusRule :=
  let v := arg w cot
  { r with
    body := withWeight (.app1 .arctan v) w
    result := .var "I1"
    integrals := [("I1", withWeight (.app1 .arcsin (bounded v)) w)]
    offCutComplex := []
    description := "Use the bounded real arcsine coordinate and preserve the weight"
    conditions := [] }

private theorem negative_one (u : ℝ) : RealPowerIsDefined u (-1) ↔ u ≠ 0 :=
  ⟨RealPowerIsDefined.ne_zero, fun h => Or.inr ⟨h, -1, by norm_num⟩⟩

private theorem domain (v : ℝ) :
    0 ≤ 1 + v^2 ∧ √(1 + v^2) ≠ 0 ∧ -1 ≤ v / √(1 + v^2) ∧ v / √(1 + v^2) ≤ 1 := by
  have hp : 0 < 1 + v^2 := by positivity
  have hs := Real.sqrt_pos.2 hp
  have h := Real.sq_sqrt hp.le
  refine ⟨hp.le, hs.ne', (le_div_iff₀ hs).2 ?_, (div_le_iff₀ hs).2 ?_⟩
  · by_contra! H; nlinarith
  · by_contra! H; nlinarith

open Lean.Parser.Tactic in
macro "read_weighted_inverse_coordinate" loc:(location)? : tactic =>
  `(tactic| simp [chart, arg, rawArg, withWeight, bounded, quadratic, xPower, inv, x, add,
    RealBoundedCoordinateWeights.mul, RealBoundedCoordinateWeights.div,
    assignmentWithIntegralValues, DefinedWithPowers, evalWithPowers, Function.update, FieldInterpretation.withHeadInterpretation,
    real_root_two, real_root_defined_two, FieldInterpretation.real, pow_defined_iff_real, realWithHeads_pow,
    Real.rpow_two, Real.rpow_neg_one, intValue_real_two, intValue_real_neg_one, negative_one,
    -mul_inv_rev, -mul_eq_zero, -inv_pow] $[$loc]?)

set_option hygiene false in
macro "justify_bounded_inverse_coordinate" val:term : tactic => `(tactic| (
  have h := Filter.Eventually.of_forall (fun x : ℝ => domain (($val) x)) (f := 𝓝 t)
  have h1 := h.mono fun _ h => h.1
  have h2 := h.mono fun _ h => h.2.1
  have h3 := h.mono fun _ h => h.2.2.1
  have h4 := h.mono fun _ h => h.2.2.2
  tauto
  ))

private theorem holds (E : HeadInterpretation ℝ) (r : CalculusRule) (w : Weight) (cot : Bool)
    (hs : r.shape = .antiderivRec) (hx : r.x = "x") :
    (chart r w cot).HoldsForIntegrandWithPowers (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) (chart r w cot).body := by
  simp only [CalculusRule.HoldsForIntegrandWithPowers, chart, hs, hx]
  cases w <;> cases cot <;> intro env _ t hF
  all_goals
    read_weighted_inverse_coordinate at hF ⊢
    simp only [← Real.arctan_eq_arcsin]
    refine ⟨?_, fun _ hI => hI⟩
  case quadratic.false => justify_bounded_inverse_coordinate (fun x : ℝ => env "c" * x)
  case quadratic.true => justify_bounded_inverse_coordinate (fun x : ℝ => (env "c" * x)⁻¹)
  case binomial.false => justify_bounded_inverse_coordinate (fun x : ℝ => env "a" * x)
  case binomial.true => justify_bounded_inverse_coordinate (fun x : ℝ => (env "a" * x)⁻¹)
  case logMonomial.false => justify_bounded_inverse_coordinate (fun x : ℝ => env "c" * x ^ env "n")
  case logMonomial.true => justify_bounded_inverse_coordinate (fun x : ℝ => (env "c" * x ^ env "n")⁻¹)
  case logQuadratic.false => justify_bounded_inverse_coordinate (fun x : ℝ => env "c" * x)
  case logQuadratic.true => justify_bounded_inverse_coordinate (fun x : ℝ => (env "c" * x)⁻¹)

end RealBoundedCoordinateWeights

/-- Use the equivalent bounded arcsine coordinate while retaining the original weight. -/
def rubi05_03_04Rule045ArctanOverQuadraticBinomialExpansionRealArcsineCoordinate : CalculusRule :=
  { RealBoundedCoordinateWeights.chart rubi05_03_04Rule045ArctanOverQuadraticBinomialExpansion .quadratic false with id := "integration.rubi05_03_04Rule045ArctanOverQuadraticBinomialExpansionRealArcsineCoordinate" }

def rubi05_03_04Rule045ArctanOverQuadraticBinomialExpansionRealArcsineCoordinate.heads : List HeadSemantics := []

theorem rubi05_03_04Rule045ArctanOverQuadraticBinomialExpansionRealArcsineCoordinate_holds_real :
    rubi05_03_04Rule045ArctanOverQuadraticBinomialExpansionRealArcsineCoordinate.HoldsForAllExponentsWithHeads rubi05_03_04Rule045ArctanOverQuadraticBinomialExpansionRealArcsineCoordinate.heads .real :=
  ⟨by simp [rubi05_03_04Rule045ArctanOverQuadraticBinomialExpansionRealArcsineCoordinate.heads, AllHeadsHaveMeaning],
    fun E _ => RealBoundedCoordinateWeights.holds E rubi05_03_04Rule045ArctanOverQuadraticBinomialExpansion .quadratic false rfl rfl⟩

/-- Use the equivalent bounded arcsine coordinate while retaining the original weight. -/
def rubi05_03_04Rule046ArccotOverQuadraticBinomialExpansionRealArcsineCoordinate : CalculusRule :=
  { RealBoundedCoordinateWeights.chart rubi05_03_04Rule046ArccotOverQuadraticBinomialExpansion .quadratic true with id := "integration.rubi05_03_04Rule046ArccotOverQuadraticBinomialExpansionRealArcsineCoordinate" }

def rubi05_03_04Rule046ArccotOverQuadraticBinomialExpansionRealArcsineCoordinate.heads : List HeadSemantics := []

theorem rubi05_03_04Rule046ArccotOverQuadraticBinomialExpansionRealArcsineCoordinate_holds_real :
    rubi05_03_04Rule046ArccotOverQuadraticBinomialExpansionRealArcsineCoordinate.HoldsForAllExponentsWithHeads rubi05_03_04Rule046ArccotOverQuadraticBinomialExpansionRealArcsineCoordinate.heads .real :=
  ⟨by simp [rubi05_03_04Rule046ArccotOverQuadraticBinomialExpansionRealArcsineCoordinate.heads, AllHeadsHaveMeaning],
    fun E _ => RealBoundedCoordinateWeights.holds E rubi05_03_04Rule046ArccotOverQuadraticBinomialExpansion .quadratic true rfl rfl⟩

/-- Use the equivalent bounded arcsine coordinate while retaining the original weight. -/
def rubi05_03_04Rule140ArctanOverBinomialExpansionRealArcsineCoordinate : CalculusRule :=
  { RealBoundedCoordinateWeights.chart rubi05_03_04Rule140ArctanOverBinomialExpansion .binomial false with id := "integration.rubi05_03_04Rule140ArctanOverBinomialExpansionRealArcsineCoordinate" }

def rubi05_03_04Rule140ArctanOverBinomialExpansionRealArcsineCoordinate.heads : List HeadSemantics := []

theorem rubi05_03_04Rule140ArctanOverBinomialExpansionRealArcsineCoordinate_holds_real :
    rubi05_03_04Rule140ArctanOverBinomialExpansionRealArcsineCoordinate.HoldsForAllExponentsWithHeads rubi05_03_04Rule140ArctanOverBinomialExpansionRealArcsineCoordinate.heads .real :=
  ⟨by simp [rubi05_03_04Rule140ArctanOverBinomialExpansionRealArcsineCoordinate.heads, AllHeadsHaveMeaning],
    fun E _ => RealBoundedCoordinateWeights.holds E rubi05_03_04Rule140ArctanOverBinomialExpansion .binomial false rfl rfl⟩

/-- Use the equivalent bounded arcsine coordinate while retaining the original weight. -/
def rubi05_03_04Rule141ArccotOverBinomialExpansionRealArcsineCoordinate : CalculusRule :=
  { RealBoundedCoordinateWeights.chart rubi05_03_04Rule141ArccotOverBinomialExpansion .binomial true with id := "integration.rubi05_03_04Rule141ArccotOverBinomialExpansionRealArcsineCoordinate" }

def rubi05_03_04Rule141ArccotOverBinomialExpansionRealArcsineCoordinate.heads : List HeadSemantics := []

theorem rubi05_03_04Rule141ArccotOverBinomialExpansionRealArcsineCoordinate_holds_real :
    rubi05_03_04Rule141ArccotOverBinomialExpansionRealArcsineCoordinate.HoldsForAllExponentsWithHeads rubi05_03_04Rule141ArccotOverBinomialExpansionRealArcsineCoordinate.heads .real :=
  ⟨by simp [rubi05_03_04Rule141ArccotOverBinomialExpansionRealArcsineCoordinate.heads, AllHeadsHaveMeaning],
    fun E _ => RealBoundedCoordinateWeights.holds E rubi05_03_04Rule141ArccotOverBinomialExpansion .binomial true rfl rfl⟩

/-- Use the equivalent bounded arcsine coordinate while retaining the original weight. -/
def rubi05_03_04Rule142LogOfXPowerTimesArctanOfXPowerOverXExpansionRealArcsineCoordinate : CalculusRule :=
  { RealBoundedCoordinateWeights.chart rubi05_03_04Rule142LogOfXPowerTimesArctanOfXPowerOverXExpansion .logMonomial false with id := "integration.rubi05_03_04Rule142LogOfXPowerTimesArctanOfXPowerOverXExpansionRealArcsineCoordinate" }

def rubi05_03_04Rule142LogOfXPowerTimesArctanOfXPowerOverXExpansionRealArcsineCoordinate.heads : List HeadSemantics := []

theorem rubi05_03_04Rule142LogOfXPowerTimesArctanOfXPowerOverXExpansionRealArcsineCoordinate_holds_real :
    rubi05_03_04Rule142LogOfXPowerTimesArctanOfXPowerOverXExpansionRealArcsineCoordinate.HoldsForAllExponentsWithHeads rubi05_03_04Rule142LogOfXPowerTimesArctanOfXPowerOverXExpansionRealArcsineCoordinate.heads .real :=
  ⟨by simp [rubi05_03_04Rule142LogOfXPowerTimesArctanOfXPowerOverXExpansionRealArcsineCoordinate.heads, AllHeadsHaveMeaning],
    fun E _ => RealBoundedCoordinateWeights.holds E rubi05_03_04Rule142LogOfXPowerTimesArctanOfXPowerOverXExpansion .logMonomial false rfl rfl⟩

/-- Use the equivalent bounded arcsine coordinate while retaining the original weight. -/
def rubi05_03_04Rule143LogOfXPowerTimesArccotOfXPowerOverXExpansionRealArcsineCoordinate : CalculusRule :=
  { RealBoundedCoordinateWeights.chart rubi05_03_04Rule143LogOfXPowerTimesArccotOfXPowerOverXExpansion .logMonomial true with id := "integration.rubi05_03_04Rule143LogOfXPowerTimesArccotOfXPowerOverXExpansionRealArcsineCoordinate" }

def rubi05_03_04Rule143LogOfXPowerTimesArccotOfXPowerOverXExpansionRealArcsineCoordinate.heads : List HeadSemantics := []

theorem rubi05_03_04Rule143LogOfXPowerTimesArccotOfXPowerOverXExpansionRealArcsineCoordinate_holds_real :
    rubi05_03_04Rule143LogOfXPowerTimesArccotOfXPowerOverXExpansionRealArcsineCoordinate.HoldsForAllExponentsWithHeads rubi05_03_04Rule143LogOfXPowerTimesArccotOfXPowerOverXExpansionRealArcsineCoordinate.heads .real :=
  ⟨by simp [rubi05_03_04Rule143LogOfXPowerTimesArccotOfXPowerOverXExpansionRealArcsineCoordinate.heads, AllHeadsHaveMeaning],
    fun E _ => RealBoundedCoordinateWeights.holds E rubi05_03_04Rule143LogOfXPowerTimesArccotOfXPowerOverXExpansion .logMonomial true rfl rfl⟩

/-- Use the equivalent bounded arcsine coordinate while retaining the original weight. -/
def rubi05_03_04Rule148LogOfQuadraticBinomialTimesArctanOverXExpansionRealArcsineCoordinate : CalculusRule :=
  { RealBoundedCoordinateWeights.chart rubi05_03_04Rule148LogOfQuadraticBinomialTimesArctanOverXExpansion .logQuadratic false with id := "integration.rubi05_03_04Rule148LogOfQuadraticBinomialTimesArctanOverXExpansionRealArcsineCoordinate" }

def rubi05_03_04Rule148LogOfQuadraticBinomialTimesArctanOverXExpansionRealArcsineCoordinate.heads : List HeadSemantics := []

theorem rubi05_03_04Rule148LogOfQuadraticBinomialTimesArctanOverXExpansionRealArcsineCoordinate_holds_real :
    rubi05_03_04Rule148LogOfQuadraticBinomialTimesArctanOverXExpansionRealArcsineCoordinate.HoldsForAllExponentsWithHeads rubi05_03_04Rule148LogOfQuadraticBinomialTimesArctanOverXExpansionRealArcsineCoordinate.heads .real :=
  ⟨by simp [rubi05_03_04Rule148LogOfQuadraticBinomialTimesArctanOverXExpansionRealArcsineCoordinate.heads, AllHeadsHaveMeaning],
    fun E _ => RealBoundedCoordinateWeights.holds E rubi05_03_04Rule148LogOfQuadraticBinomialTimesArctanOverXExpansion .logQuadratic false rfl rfl⟩

/-- Use the equivalent bounded arcsine coordinate while retaining the original weight. -/
def rubi05_03_04Rule149LogOfQuadraticBinomialTimesArccotOverXExpansionRealArcsineCoordinate : CalculusRule :=
  { RealBoundedCoordinateWeights.chart rubi05_03_04Rule149LogOfQuadraticBinomialTimesArccotOverXExpansion .logQuadratic true with id := "integration.rubi05_03_04Rule149LogOfQuadraticBinomialTimesArccotOverXExpansionRealArcsineCoordinate" }

def rubi05_03_04Rule149LogOfQuadraticBinomialTimesArccotOverXExpansionRealArcsineCoordinate.heads : List HeadSemantics := []

theorem rubi05_03_04Rule149LogOfQuadraticBinomialTimesArccotOverXExpansionRealArcsineCoordinate_holds_real :
    rubi05_03_04Rule149LogOfQuadraticBinomialTimesArccotOverXExpansionRealArcsineCoordinate.HoldsForAllExponentsWithHeads rubi05_03_04Rule149LogOfQuadraticBinomialTimesArccotOverXExpansionRealArcsineCoordinate.heads .real :=
  ⟨by simp [rubi05_03_04Rule149LogOfQuadraticBinomialTimesArccotOverXExpansionRealArcsineCoordinate.heads, AllHeadsHaveMeaning],
    fun E _ => RealBoundedCoordinateWeights.holds E rubi05_03_04Rule149LogOfQuadraticBinomialTimesArccotOverXExpansion .logQuadratic true rfl rfl⟩

/-- The quadratic and binomial examples coincide on choosing n=2 and the other parameters one. -/
private theorem reciprocal_quadratic_example (cot : Bool) :
    ∃ v : ℝ, v ≠ 0 ∧ HasDerivAt
      (fun t : ℝ => Real.arctan (if cot then t⁻¹ else t) * (1+t^2)⁻¹) v 1 := by
  let s : ℝ := if cot then -1 else 1
  have d := hasDerivAt_id' (1 : ℝ)
  have hU : HasDerivAt (fun t : ℝ => Real.arctan (if cot then t⁻¹ else t)) (s/2) 1 := by
    cases cot
    · have h := hasDerivAt_scaled_arctan 1 1
      norm_num [s] at h ⊢
      exact h
    · have h := hasDerivAt_scaled_arccot (c := 1) (t := 1) (by norm_num)
      norm_num [s] at h ⊢
      exact h
  have h := hU.mul (((d.pow 2).const_add 1).inv (by norm_num))
  refine ⟨s/4 - Real.pi/8, ?_, ?_⟩
  · cases cot <;> simp [s] <;> linarith [Real.pi_gt_three]
  · exact h.congr_deriv (by cases cot <;> norm_num [s, Real.arctan_one] <;> ring)

/-- With c=d=m=n=1, the logarithmic monomial vanishes at x=1 but has derivative one. -/
private theorem log_monomial_example (cot : Bool) :
    HasDerivAt (fun t : ℝ => Real.log t * Real.arctan (if cot then t⁻¹ else t) * t⁻¹) (Real.pi/4) 1 := by
  let s : ℝ := if cot then -1 else 1
  have d := hasDerivAt_id' (1 : ℝ)
  have hU : HasDerivAt (fun t : ℝ => Real.arctan (if cot then t⁻¹ else t)) (s/2) 1 := by
    cases cot
    · have h := hasDerivAt_scaled_arctan 1 1
      norm_num [s] at h ⊢
      exact h
    · have h := hasDerivAt_scaled_arccot (c := 1) (t := 1) (by norm_num)
      norm_num [s] at h ⊢
      exact h
  have h := ((d.log (by norm_num)).mul hU).mul (d.inv (by norm_num))
  exact h.congr_deriv (by cases cot <;> norm_num [s, Real.arctan_one])

/-- With c=1 and f=g=1/2 the quadratic logarithm also vanishes at x=1, with derivative one. -/
private theorem log_quadratic_example (cot : Bool) :
    HasDerivAt (fun t : ℝ => Real.log (1/2 + t^2/2) * Real.arctan (if cot then t⁻¹ else t) * t⁻¹)
      (Real.pi/4) 1 := by
  let s : ℝ := if cot then -1 else 1
  have d := hasDerivAt_id' (1 : ℝ)
  have hU : HasDerivAt (fun t : ℝ => Real.arctan (if cot then t⁻¹ else t)) (s/2) 1 := by
    cases cot
    · have h := hasDerivAt_scaled_arctan 1 1
      norm_num [s] at h ⊢
      exact h
    · have h := hasDerivAt_scaled_arccot (c := 1) (t := 1) (by norm_num)
      norm_num [s] at h ⊢
      exact h
  have h := (((((d.pow 2).div_const (2 : ℝ)).const_add (1/2)).log (by norm_num)).mul hU).mul (d.inv (by norm_num))
  exact h.congr_deriv (by cases cot <;> norm_num [s, Real.arctan_one])

end OSR.Rubi
