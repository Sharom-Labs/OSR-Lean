module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_06.ProofsRealExponentialCoordinates
public import OSR.Rubi.Chapter05.Section05_03_06.StatedRules043To056OfExpOfArccot
public import OSR.Rubi.Chapter05.Section05_03_06.StatedRules058To071OfExpOfArccotAndPowersOfQuadraticBinomial
public import OSR.Rubi.Chapter05.Section05_03_06.StatedRules072To077AndVersion4_16Rule033WithExpOfArccotOrArccothOfLinear
import OSR.Rubi.Chapter07.Section07_03.Lemmas
import OSR.Toolkit.RealInverseAngleLogParts

@[expose] public section
noncomputable section

/-! # Real exponentials of reciprocal circular or hyperbolic inverse angles -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter
open scoped Topology

namespace RealReciprocalExponentialRewriting
open RealExponentialCoordinates (mul add x inv n bounded binomial power splitHyperbolic)

inductive Form where
  | functionScale | reciprocalSquare | functionAffine | affine | hyperbolicMonomial | hyperbolicLinear | quadratic

def affine := add (.var "a") (mul (.var "b") x)
def arg : Form → Expr
  | .functionScale | .reciprocalSquare => mul (.var "a") x
  | .quadratic => affine
  | _ => mul (.var "c") affine

def hyperbolic : Form → Bool
  | .hyperbolicMonomial | .hyperbolicLinear => true
  | _ => false

def weight (v : Expr) : Form → Expr
  | .functionScale | .functionAffine => mul (.fn "u" (.args [x])) v
  | .reciprocalSquare => mul (mul (.fn "u" (.args [x])) (power (binomial (inv (.pow x (.int 2)))))) v
  | .affine => v
  | .hyperbolicMonomial => mul (.pow x (.var "m")) v
  | .hyperbolicLinear => mul (.pow (add (.var "d") (mul (.var "e") x)) (.var "m")) v
  | .quadratic => mul (mul (.fn "u" (.args [x]))
      (power (add (binomial x) (mul (.var "e") (.pow x (.int 2)))))) v

def chart (r : CalculusRule) (form : Form) : CalculusRule :=
  let v := inv (arg form)
  { r with
    shape := .antiderivRec
    body := weight (.app1 .exp (mul n (.app1 (if hyperbolic form then .arctanh else .arctan) v))) form
    result := .var "I1"
    integrals := [("I1", weight (if hyperbolic form then splitHyperbolic v else .app1 .exp (mul n (bounded v))) form)]
    substs := []
    offCutComplex := []
    description := "Retain the real weight and eliminate the complex factors in the exponential"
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
macro "read_reciprocal_exponential" loc:(location)? : tactic =>
  `(tactic| simp [arg, affine, weight, bounded, splitHyperbolic, power, binomial, hyperbolic,
    RealExponentialCoordinates.mul, RealExponentialCoordinates.add, RealExponentialCoordinates.div, n, x, inv,
    assignmentWithIntegralValues, DefinedWithPowers, evalWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers,
    Function.update, FieldInterpretation.withHeadInterpretation, real_root_two, real_root_defined_two,
    FieldInterpretation.real, pow_defined_iff_real, realWithHeads_pow, Real.rpow_two, Real.rpow_neg_one,
    intValue_real_two, intValue_real_neg_one, negative_one, -mul_inv_rev, -inv_pow] $[$loc]?)

set_option hygiene false in
macro "finish_reciprocal_circular" z:term : tactic => `(tactic| (
  have h := Filter.Eventually.of_forall (fun v : ℝ => domain (($z) v)) (f := 𝓝 t)
  have h1 := h.mono (fun _ hv => hv.1)
  have h2 := h.mono (fun _ hv => hv.2.1)
  have h3 := h.mono (fun _ hv => hv.2.2.1)
  have h4 := h.mono (fun _ hv => hv.2.2.2)
  simp only [← Real.arctan_eq_arcsin]
  refine ⟨?_, fun _ hI => hI⟩
  tauto
  ))

private theorem holds (E : HeadInterpretation ℝ) (r : CalculusRule) (form : Form) (hx : r.x = "x") :
    (chart r form).HoldsForIntegrandWithPowers (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) (chart r form).body := by
  simp only [CalculusRule.HoldsForIntegrandWithPowers, chart, hx]
  cases form <;> intro env _ t hF
  all_goals read_reciprocal_exponential at hF ⊢
  case functionScale => finish_reciprocal_circular (fun v : ℝ => (env "a"*v)⁻¹)
  case reciprocalSquare => finish_reciprocal_circular (fun v : ℝ => (env "a"*v)⁻¹)
  case functionAffine => finish_reciprocal_circular (fun v : ℝ => (env "c"*(env "a"+env "b"*v))⁻¹)
  case affine => finish_reciprocal_circular (fun v : ℝ => (env "c"*(env "a"+env "b"*v))⁻¹)
  case quadratic => finish_reciprocal_circular (fun v : ℝ => (env "a"+env "b"*v)⁻¹)
  all_goals
    let z v := (env "c"*(env "a"+env "b"*v))⁻¹
    have hp := hF.2.2.1.mono (fun v hv => show 0 < 1 + z v by dsimp [z]; linarith)
    have hm := hF.2.2.2.mono (fun v hv => show 0 < 1 + -z v by dsimp [z]; linarith)
    have hEq := Section07_03.exp_mul_artanh_eq_rpow_div_rpow (env "n") hp.self_of_nhds hm.self_of_nhds
    rw [show Real.exp (env "n" * Real.artanh (z t)) = _ by simpa [div_eq_mul_inv] using hEq]
    refine ⟨⟨hF.1, ⟨hF.2.1, hp.mono (fun _ hv => Or.inl hv)⟩,
      ⟨hF.2.1, hm.mono (fun _ hv => Or.inl hv)⟩, hm.mono (fun _ hv => (Real.rpow_pos_of_pos hv _).ne')⟩,
      fun _ hI => hI⟩

end RealReciprocalExponentialRewriting

/-- Use the bounded real arcsine coordinate and keep the free function arbitrary. -/
def rubi05_03_06Rule043FunctionTimesExpOfArccotRewritingRealArcsineCoordinate : CalculusRule :=
  { RealReciprocalExponentialRewriting.chart rubi05_03_06Rule043FunctionTimesExpOfArccotRewriting .functionScale with id := "integration.rubi05_03_06Rule043FunctionTimesExpOfArccotRewritingRealArcsineCoordinate" }

def rubi05_03_06Rule043FunctionTimesExpOfArccotRewritingRealArcsineCoordinate.heads : List HeadSemantics := []

theorem rubi05_03_06Rule043FunctionTimesExpOfArccotRewritingRealArcsineCoordinate_holds_real :
    rubi05_03_06Rule043FunctionTimesExpOfArccotRewritingRealArcsineCoordinate.HoldsForAllExponentsWithHeads rubi05_03_06Rule043FunctionTimesExpOfArccotRewritingRealArcsineCoordinate.heads .real :=
  ⟨by simp [rubi05_03_06Rule043FunctionTimesExpOfArccotRewritingRealArcsineCoordinate.heads, AllHeadsHaveMeaning],
    fun E _ => RealReciprocalExponentialRewriting.holds E rubi05_03_06Rule043FunctionTimesExpOfArccotRewriting .functionScale rfl⟩

/-- Use the bounded real arcsine coordinate and keep the free function arbitrary. -/
def rubi05_03_06Rule067FunctionTimesBinomialPowerTimesExpOfArccotRewritingRealArcsineCoordinate : CalculusRule :=
  { RealReciprocalExponentialRewriting.chart rubi05_03_06Rule067FunctionTimesBinomialPowerTimesExpOfArccotRewriting .reciprocalSquare with id := "integration.rubi05_03_06Rule067FunctionTimesBinomialPowerTimesExpOfArccotRewritingRealArcsineCoordinate" }

def rubi05_03_06Rule067FunctionTimesBinomialPowerTimesExpOfArccotRewritingRealArcsineCoordinate.heads : List HeadSemantics := []

theorem rubi05_03_06Rule067FunctionTimesBinomialPowerTimesExpOfArccotRewritingRealArcsineCoordinate_holds_real :
    rubi05_03_06Rule067FunctionTimesBinomialPowerTimesExpOfArccotRewritingRealArcsineCoordinate.HoldsForAllExponentsWithHeads rubi05_03_06Rule067FunctionTimesBinomialPowerTimesExpOfArccotRewritingRealArcsineCoordinate.heads .real :=
  ⟨by simp [rubi05_03_06Rule067FunctionTimesBinomialPowerTimesExpOfArccotRewritingRealArcsineCoordinate.heads, AllHeadsHaveMeaning],
    fun E _ => RealReciprocalExponentialRewriting.holds E rubi05_03_06Rule067FunctionTimesBinomialPowerTimesExpOfArccotRewriting .reciprocalSquare rfl⟩

/-- Use the bounded real arcsine coordinate and keep the free function arbitrary. -/
def rubi05_03_06Rule072FunctionTimesExpOfArccotOfLinearRewritingRealArcsineCoordinate : CalculusRule :=
  { RealReciprocalExponentialRewriting.chart rubi05_03_06Rule072FunctionTimesExpOfArccotOfLinearRewriting .functionAffine with id := "integration.rubi05_03_06Rule072FunctionTimesExpOfArccotOfLinearRewritingRealArcsineCoordinate" }

def rubi05_03_06Rule072FunctionTimesExpOfArccotOfLinearRewritingRealArcsineCoordinate.heads : List HeadSemantics := []

theorem rubi05_03_06Rule072FunctionTimesExpOfArccotOfLinearRewritingRealArcsineCoordinate_holds_real :
    rubi05_03_06Rule072FunctionTimesExpOfArccotOfLinearRewritingRealArcsineCoordinate.HoldsForAllExponentsWithHeads rubi05_03_06Rule072FunctionTimesExpOfArccotOfLinearRewritingRealArcsineCoordinate.heads .real :=
  ⟨by simp [rubi05_03_06Rule072FunctionTimesExpOfArccotOfLinearRewritingRealArcsineCoordinate.heads, AllHeadsHaveMeaning],
    fun E _ => RealReciprocalExponentialRewriting.holds E rubi05_03_06Rule072FunctionTimesExpOfArccotOfLinearRewriting .functionAffine rfl⟩

/-- Use the bounded real arcsine coordinate and keep the free function arbitrary. -/
def rubi05_03_06Rule073ExpOfArccotOfLinearRewritingRealArcsineCoordinate : CalculusRule :=
  { RealReciprocalExponentialRewriting.chart rubi05_03_06Rule073ExpOfArccotOfLinearRewriting .affine with id := "integration.rubi05_03_06Rule073ExpOfArccotOfLinearRewritingRealArcsineCoordinate" }

def rubi05_03_06Rule073ExpOfArccotOfLinearRewritingRealArcsineCoordinate.heads : List HeadSemantics := []

theorem rubi05_03_06Rule073ExpOfArccotOfLinearRewritingRealArcsineCoordinate_holds_real :
    rubi05_03_06Rule073ExpOfArccotOfLinearRewritingRealArcsineCoordinate.HoldsForAllExponentsWithHeads rubi05_03_06Rule073ExpOfArccotOfLinearRewritingRealArcsineCoordinate.heads .real :=
  ⟨by simp [rubi05_03_06Rule073ExpOfArccotOfLinearRewritingRealArcsineCoordinate.heads, AllHeadsHaveMeaning],
    fun E _ => RealReciprocalExponentialRewriting.holds E rubi05_03_06Rule073ExpOfArccotOfLinearRewriting .affine rfl⟩

/-- Use positive real powers on both real components of the arccoth domain. -/
def rubi05_03_06Rule074XPowerTimesExpOfArccothOfLinearSubstitutionRealPositivePowers : CalculusRule :=
  { RealReciprocalExponentialRewriting.chart rubi05_03_06Rule074XPowerTimesExpOfArccothOfLinearSubstitution .hyperbolicMonomial with id := "integration.rubi05_03_06Rule074XPowerTimesExpOfArccothOfLinearSubstitutionRealPositivePowers" }

def rubi05_03_06Rule074XPowerTimesExpOfArccothOfLinearSubstitutionRealPositivePowers.heads : List HeadSemantics := []

theorem rubi05_03_06Rule074XPowerTimesExpOfArccothOfLinearSubstitutionRealPositivePowers_holds_real :
    rubi05_03_06Rule074XPowerTimesExpOfArccothOfLinearSubstitutionRealPositivePowers.HoldsForAllExponentsWithHeads rubi05_03_06Rule074XPowerTimesExpOfArccothOfLinearSubstitutionRealPositivePowers.heads .real :=
  ⟨by simp [rubi05_03_06Rule074XPowerTimesExpOfArccothOfLinearSubstitutionRealPositivePowers.heads, AllHeadsHaveMeaning],
    fun E _ => RealReciprocalExponentialRewriting.holds E rubi05_03_06Rule074XPowerTimesExpOfArccothOfLinearSubstitution .hyperbolicMonomial rfl⟩

/-- Use positive real powers on both real components of the arccoth domain. -/
def rubi05_03_06Rule075LinearPowerTimesExpOfArccothOfLinearRewritingRealPositivePowers : CalculusRule :=
  { RealReciprocalExponentialRewriting.chart rubi05_03_06Rule075LinearPowerTimesExpOfArccothOfLinearRewriting .hyperbolicLinear with id := "integration.rubi05_03_06Rule075LinearPowerTimesExpOfArccothOfLinearRewritingRealPositivePowers" }

def rubi05_03_06Rule075LinearPowerTimesExpOfArccothOfLinearRewritingRealPositivePowers.heads : List HeadSemantics := []

theorem rubi05_03_06Rule075LinearPowerTimesExpOfArccothOfLinearRewritingRealPositivePowers_holds_real :
    rubi05_03_06Rule075LinearPowerTimesExpOfArccothOfLinearRewritingRealPositivePowers.HoldsForAllExponentsWithHeads rubi05_03_06Rule075LinearPowerTimesExpOfArccothOfLinearRewritingRealPositivePowers.heads .real :=
  ⟨by simp [rubi05_03_06Rule075LinearPowerTimesExpOfArccothOfLinearRewritingRealPositivePowers.heads, AllHeadsHaveMeaning],
    fun E _ => RealReciprocalExponentialRewriting.holds E rubi05_03_06Rule075LinearPowerTimesExpOfArccothOfLinearRewriting .hyperbolicLinear rfl⟩

/-- Use the bounded real arcsine coordinate and keep the free function arbitrary. -/
def rubi05_03_06Rule076FunctionTimesQuadraticPowerTimesExpOfArccotOfLinearRewritingRealArcsineCoordinate : CalculusRule :=
  { RealReciprocalExponentialRewriting.chart rubi05_03_06Rule076FunctionTimesQuadraticPowerTimesExpOfArccotOfLinearRewriting .quadratic with id := "integration.rubi05_03_06Rule076FunctionTimesQuadraticPowerTimesExpOfArccotOfLinearRewritingRealArcsineCoordinate" }

def rubi05_03_06Rule076FunctionTimesQuadraticPowerTimesExpOfArccotOfLinearRewritingRealArcsineCoordinate.heads : List HeadSemantics := []

theorem rubi05_03_06Rule076FunctionTimesQuadraticPowerTimesExpOfArccotOfLinearRewritingRealArcsineCoordinate_holds_real :
    rubi05_03_06Rule076FunctionTimesQuadraticPowerTimesExpOfArccotOfLinearRewritingRealArcsineCoordinate.HoldsForAllExponentsWithHeads rubi05_03_06Rule076FunctionTimesQuadraticPowerTimesExpOfArccotOfLinearRewritingRealArcsineCoordinate.heads .real :=
  ⟨by simp [rubi05_03_06Rule076FunctionTimesQuadraticPowerTimesExpOfArccotOfLinearRewritingRealArcsineCoordinate.heads, AllHeadsHaveMeaning],
    fun E _ => RealReciprocalExponentialRewriting.holds E rubi05_03_06Rule076FunctionTimesQuadraticPowerTimesExpOfArccotOfLinearRewriting .quadratic rfl⟩

/-- At unit scale and x=1, the unweighted circular exponential has negative derivative. -/
private theorem reciprocal_exponential_example :
    HasDerivAt (fun v : ℝ => Real.exp (Real.arctan v⁻¹)) (-(Real.exp (Real.pi/4)/2)) 1 := by
  have h := (hasDerivAt_scaled_arccot (c := 1) (t := 1) (by norm_num)).exp
  simp only [one_mul] at h
  exact h.congr_deriv (by norm_num [Real.arctan_one, div_eq_mul_inv])

/-- At x=1, the affine argument 1+x lies strictly in the positive exterior component.
The real exponential with n=2 has a nonconstant rational form there. -/
private theorem exterior_exponential_example {v : ℝ} (hv : 0 < v) :
    Real.exp (2*Real.artanh (1+v)⁻¹) = (v+2)/v := by
  have hP : 0 < 1+((1+v)⁻¹) := by positivity
  have hM : 0 < 1+-((1+v)⁻¹) := by
    have h : (1+v)⁻¹ < 1 := (inv_lt_one₀ (by positivity)).2 (by linarith)
    linarith
  rw [Section07_03.exp_mul_artanh_eq_rpow_div_rpow 2 hP hM]
  norm_num
  have h1 : 1 + v ≠ 0 := by positivity
  field_simp [hv.ne', h1, hM.ne']
  ring

end OSR.Rubi
