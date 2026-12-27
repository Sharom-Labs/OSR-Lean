module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_06.ProofsRealExponentialCoordinates
public import OSR.Rubi.Chapter05.Section05_03_06.StatedRules019To040OfExpOfArctanTimesXPowersOrOfLinear
public import OSR.Rubi.Chapter05.Section05_03_06.StatedRules072To077AndVersion4_16Rule033WithExpOfArccotOrArccothOfLinear

@[expose] public section
noncomputable section

/-! # Real exponential rewrites retaining monomial, quadratic and arbitrary weights -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter
open scoped Topology

namespace RealWeightedExponentialCoordinates

open RealExponentialCoordinates (mul add x inv n bounded binomial power)

inductive Form where
  | monomialQuadratic | functionQuadratic | functionReciprocalSquare | affineNone | affineLinear | affineQuadratic

def affine := add (.var "a") (mul (.var "b") x)
def argument : Form → Expr
  | .affineNone | .affineLinear => mul (.var "c") affine
  | .affineQuadratic => affine
  | _ => mul (.var "a") x

def weighted (v : Expr) : Form → Expr
  | .monomialQuadratic => mul (mul (.pow x (.var "m")) (power (binomial (.pow x (.int 2))))) v
  | .functionQuadratic => mul (mul (.fn "u" (.args [x])) (power (binomial (.pow x (.int 2))))) v
  | .functionReciprocalSquare => mul (mul (.fn "u" (.args [x])) (power (binomial (inv (.pow x (.int 2)))))) v
  | .affineNone => v
  | .affineLinear => mul (.pow (add (.var "d") (mul (.var "e") x)) (.var "m")) v
  | .affineQuadratic => mul (mul (.fn "u" (.args [x]))
      (power (add (binomial x) (mul (.var "e") (.pow x (.int 2)))))) v

def chart (r : CalculusRule) (w : Form) : CalculusRule :=
  { r with
    body := weighted (.app1 .exp (mul n (.app1 .arctan (argument w)))) w
    result := .var "I1"
    integrals := [("I1", weighted (.app1 .exp (mul n (bounded (argument w)))) w)]
    offCutComplex := []
    description := "Retain the original weight and replace complex powers by a real exponential in the bounded arcsine coordinate"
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

private theorem holds (E : HeadInterpretation ℝ) (r : CalculusRule) (w : Form)
    (hs : r.shape = .antiderivRec) (hx : r.x = "x") :
    (chart r w).HoldsForIntegrandWithPowers (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) (chart r w).body := by
  simp only [CalculusRule.HoldsForIntegrandWithPowers, chart, hs, hx]
  cases w <;> intro env _ t hF
  all_goals
    have h := Filter.Eventually.of_forall (fun v : ℝ => domain (env "a"*v)) (f := 𝓝 t)
    have h' := Filter.Eventually.of_forall (fun v : ℝ => domain (env "c"*(env "a"+env "b"*v))) (f := 𝓝 t)
    have h'' := Filter.Eventually.of_forall (fun v : ℝ => domain (env "a"+env "b"*v)) (f := 𝓝 t)
    simp [argument, affine, weighted, bounded, power, binomial, RealExponentialCoordinates.mul,
      RealExponentialCoordinates.add, RealExponentialCoordinates.div, n, x, inv, assignmentWithIntegralValues,
      DefinedWithPowers, evalWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, Function.update,
      FieldInterpretation.withHeadInterpretation, real_root_two, real_root_defined_two, FieldInterpretation.real,
      pow_defined_iff_real, realWithHeads_pow, Real.rpow_two, Real.rpow_neg_one, intValue_real_two,
      intValue_real_neg_one, negative_one, -mul_inv_rev, -inv_pow] at hF ⊢
    simp only [← Real.arctan_eq_arcsin]
    refine ⟨?_, fun _ hI => hI⟩
    first
      | exact ⟨hF, ⟨h.mono (fun _ hv => hv.1), h.mono (fun _ hv => hv.2.1)⟩,
          h.mono (fun _ hv => hv.2.2.1), h.mono (fun _ hv => hv.2.2.2)⟩
      | exact ⟨hF, ⟨h'.mono (fun _ hv => hv.1), h'.mono (fun _ hv => hv.2.1)⟩,
          h'.mono (fun _ hv => hv.2.2.1), h'.mono (fun _ hv => hv.2.2.2)⟩
      | exact ⟨⟨h'.mono (fun _ hv => hv.1), h'.mono (fun _ hv => hv.2.1)⟩,
          h'.mono (fun _ hv => hv.2.2.1), h'.mono (fun _ hv => hv.2.2.2)⟩
      | exact ⟨hF, ⟨h''.mono (fun _ hv => hv.1), h''.mono (fun _ hv => hv.2.1)⟩,
          h''.mono (fun _ hv => hv.2.2.1), h''.mono (fun _ hv => hv.2.2.2)⟩

end RealWeightedExponentialCoordinates

/-- Keep the complete weight and use a bounded real coordinate in the exponential. -/
def rubi05_03_06Rule024XPowerTimesQuadraticBinomialPowerTimesExpOfArctanRewritingRealArcsineCoordinate : CalculusRule :=
  { RealWeightedExponentialCoordinates.chart rubi05_03_06Rule024XPowerTimesQuadraticBinomialPowerTimesExpOfArctanRewriting .monomialQuadratic with id := "integration.rubi05_03_06Rule024XPowerTimesQuadraticBinomialPowerTimesExpOfArctanRewritingRealArcsineCoordinate" }

def rubi05_03_06Rule024XPowerTimesQuadraticBinomialPowerTimesExpOfArctanRewritingRealArcsineCoordinate.heads : List HeadSemantics := []

theorem rubi05_03_06Rule024XPowerTimesQuadraticBinomialPowerTimesExpOfArctanRewritingRealArcsineCoordinate_holds_real :
    rubi05_03_06Rule024XPowerTimesQuadraticBinomialPowerTimesExpOfArctanRewritingRealArcsineCoordinate.HoldsForAllExponentsWithHeads rubi05_03_06Rule024XPowerTimesQuadraticBinomialPowerTimesExpOfArctanRewritingRealArcsineCoordinate.heads .real :=
  ⟨by simp [rubi05_03_06Rule024XPowerTimesQuadraticBinomialPowerTimesExpOfArctanRewritingRealArcsineCoordinate.heads, AllHeadsHaveMeaning],
    fun E _ => RealWeightedExponentialCoordinates.holds E rubi05_03_06Rule024XPowerTimesQuadraticBinomialPowerTimesExpOfArctanRewriting .monomialQuadratic rfl rfl⟩

/-- Keep the complete weight and use a bounded real coordinate in the exponential. -/
def rubi05_03_06Rule025XPowerTimesQuadraticBinomialPowerTimesExpOfArctanRewritingRealArcsineCoordinate : CalculusRule :=
  { RealWeightedExponentialCoordinates.chart rubi05_03_06Rule025XPowerTimesQuadraticBinomialPowerTimesExpOfArctanRewriting .monomialQuadratic with id := "integration.rubi05_03_06Rule025XPowerTimesQuadraticBinomialPowerTimesExpOfArctanRewritingRealArcsineCoordinate" }

def rubi05_03_06Rule025XPowerTimesQuadraticBinomialPowerTimesExpOfArctanRewritingRealArcsineCoordinate.heads : List HeadSemantics := []

theorem rubi05_03_06Rule025XPowerTimesQuadraticBinomialPowerTimesExpOfArctanRewritingRealArcsineCoordinate_holds_real :
    rubi05_03_06Rule025XPowerTimesQuadraticBinomialPowerTimesExpOfArctanRewritingRealArcsineCoordinate.HoldsForAllExponentsWithHeads rubi05_03_06Rule025XPowerTimesQuadraticBinomialPowerTimesExpOfArctanRewritingRealArcsineCoordinate.heads .real :=
  ⟨by simp [rubi05_03_06Rule025XPowerTimesQuadraticBinomialPowerTimesExpOfArctanRewritingRealArcsineCoordinate.heads, AllHeadsHaveMeaning],
    fun E _ => RealWeightedExponentialCoordinates.holds E rubi05_03_06Rule025XPowerTimesQuadraticBinomialPowerTimesExpOfArctanRewriting .monomialQuadratic rfl rfl⟩

/-- Keep the complete weight and use a bounded real coordinate in the exponential. -/
def rubi05_03_06Rule026XPowerTimesQuadraticBinomialPowerTimesExpOfArctanRewritingRealArcsineCoordinate : CalculusRule :=
  { RealWeightedExponentialCoordinates.chart rubi05_03_06Rule026XPowerTimesQuadraticBinomialPowerTimesExpOfArctanRewriting .monomialQuadratic with id := "integration.rubi05_03_06Rule026XPowerTimesQuadraticBinomialPowerTimesExpOfArctanRewritingRealArcsineCoordinate" }

def rubi05_03_06Rule026XPowerTimesQuadraticBinomialPowerTimesExpOfArctanRewritingRealArcsineCoordinate.heads : List HeadSemantics := []

theorem rubi05_03_06Rule026XPowerTimesQuadraticBinomialPowerTimesExpOfArctanRewritingRealArcsineCoordinate_holds_real :
    rubi05_03_06Rule026XPowerTimesQuadraticBinomialPowerTimesExpOfArctanRewritingRealArcsineCoordinate.HoldsForAllExponentsWithHeads rubi05_03_06Rule026XPowerTimesQuadraticBinomialPowerTimesExpOfArctanRewritingRealArcsineCoordinate.heads .real :=
  ⟨by simp [rubi05_03_06Rule026XPowerTimesQuadraticBinomialPowerTimesExpOfArctanRewritingRealArcsineCoordinate.heads, AllHeadsHaveMeaning],
    fun E _ => RealWeightedExponentialCoordinates.holds E rubi05_03_06Rule026XPowerTimesQuadraticBinomialPowerTimesExpOfArctanRewriting .monomialQuadratic rfl rfl⟩

/-- Keep the complete weight and use a bounded real coordinate in the exponential. -/
def rubi05_03_06Rule027XPowerTimesQuadraticBinomialPowerTimesExpOfArctanRewritingRealArcsineCoordinate : CalculusRule :=
  { RealWeightedExponentialCoordinates.chart rubi05_03_06Rule027XPowerTimesQuadraticBinomialPowerTimesExpOfArctanRewriting .monomialQuadratic with id := "integration.rubi05_03_06Rule027XPowerTimesQuadraticBinomialPowerTimesExpOfArctanRewritingRealArcsineCoordinate" }

def rubi05_03_06Rule027XPowerTimesQuadraticBinomialPowerTimesExpOfArctanRewritingRealArcsineCoordinate.heads : List HeadSemantics := []

theorem rubi05_03_06Rule027XPowerTimesQuadraticBinomialPowerTimesExpOfArctanRewritingRealArcsineCoordinate_holds_real :
    rubi05_03_06Rule027XPowerTimesQuadraticBinomialPowerTimesExpOfArctanRewritingRealArcsineCoordinate.HoldsForAllExponentsWithHeads rubi05_03_06Rule027XPowerTimesQuadraticBinomialPowerTimesExpOfArctanRewritingRealArcsineCoordinate.heads .real :=
  ⟨by simp [rubi05_03_06Rule027XPowerTimesQuadraticBinomialPowerTimesExpOfArctanRewritingRealArcsineCoordinate.heads, AllHeadsHaveMeaning],
    fun E _ => RealWeightedExponentialCoordinates.holds E rubi05_03_06Rule027XPowerTimesQuadraticBinomialPowerTimesExpOfArctanRewriting .monomialQuadratic rfl rfl⟩

/-- Keep the complete weight and use a bounded real coordinate in the exponential. -/
def rubi05_03_06Rule029FunctionTimesQuadraticBinomialPowerTimesExpOfArctanRewritingRealArcsineCoordinate : CalculusRule :=
  { RealWeightedExponentialCoordinates.chart rubi05_03_06Rule029FunctionTimesQuadraticBinomialPowerTimesExpOfArctanRewriting .functionQuadratic with id := "integration.rubi05_03_06Rule029FunctionTimesQuadraticBinomialPowerTimesExpOfArctanRewritingRealArcsineCoordinate" }

def rubi05_03_06Rule029FunctionTimesQuadraticBinomialPowerTimesExpOfArctanRewritingRealArcsineCoordinate.heads : List HeadSemantics := []

theorem rubi05_03_06Rule029FunctionTimesQuadraticBinomialPowerTimesExpOfArctanRewritingRealArcsineCoordinate_holds_real :
    rubi05_03_06Rule029FunctionTimesQuadraticBinomialPowerTimesExpOfArctanRewritingRealArcsineCoordinate.HoldsForAllExponentsWithHeads rubi05_03_06Rule029FunctionTimesQuadraticBinomialPowerTimesExpOfArctanRewritingRealArcsineCoordinate.heads .real :=
  ⟨by simp [rubi05_03_06Rule029FunctionTimesQuadraticBinomialPowerTimesExpOfArctanRewritingRealArcsineCoordinate.heads, AllHeadsHaveMeaning],
    fun E _ => RealWeightedExponentialCoordinates.holds E rubi05_03_06Rule029FunctionTimesQuadraticBinomialPowerTimesExpOfArctanRewriting .functionQuadratic rfl rfl⟩

/-- Keep the complete weight and use a bounded real coordinate in the exponential. -/
def rubi05_03_06Rule030FunctionTimesQuadraticBinomialPowerTimesExpOfArctanRewritingRealArcsineCoordinate : CalculusRule :=
  { RealWeightedExponentialCoordinates.chart rubi05_03_06Rule030FunctionTimesQuadraticBinomialPowerTimesExpOfArctanRewriting .functionQuadratic with id := "integration.rubi05_03_06Rule030FunctionTimesQuadraticBinomialPowerTimesExpOfArctanRewritingRealArcsineCoordinate" }

def rubi05_03_06Rule030FunctionTimesQuadraticBinomialPowerTimesExpOfArctanRewritingRealArcsineCoordinate.heads : List HeadSemantics := []

theorem rubi05_03_06Rule030FunctionTimesQuadraticBinomialPowerTimesExpOfArctanRewritingRealArcsineCoordinate_holds_real :
    rubi05_03_06Rule030FunctionTimesQuadraticBinomialPowerTimesExpOfArctanRewritingRealArcsineCoordinate.HoldsForAllExponentsWithHeads rubi05_03_06Rule030FunctionTimesQuadraticBinomialPowerTimesExpOfArctanRewritingRealArcsineCoordinate.heads .real :=
  ⟨by simp [rubi05_03_06Rule030FunctionTimesQuadraticBinomialPowerTimesExpOfArctanRewritingRealArcsineCoordinate.heads, AllHeadsHaveMeaning],
    fun E _ => RealWeightedExponentialCoordinates.holds E rubi05_03_06Rule030FunctionTimesQuadraticBinomialPowerTimesExpOfArctanRewriting .functionQuadratic rfl rfl⟩

/-- Keep the complete weight and use a bounded real coordinate in the exponential. -/
def rubi05_03_06Rule033FunctionTimesBinomialPowerTimesExpOfArctanRewritingRealArcsineCoordinate : CalculusRule :=
  { RealWeightedExponentialCoordinates.chart rubi05_03_06Rule033FunctionTimesBinomialPowerTimesExpOfArctanRewriting .functionReciprocalSquare with id := "integration.rubi05_03_06Rule033FunctionTimesBinomialPowerTimesExpOfArctanRewritingRealArcsineCoordinate" }

def rubi05_03_06Rule033FunctionTimesBinomialPowerTimesExpOfArctanRewritingRealArcsineCoordinate.heads : List HeadSemantics := []

theorem rubi05_03_06Rule033FunctionTimesBinomialPowerTimesExpOfArctanRewritingRealArcsineCoordinate_holds_real :
    rubi05_03_06Rule033FunctionTimesBinomialPowerTimesExpOfArctanRewritingRealArcsineCoordinate.HoldsForAllExponentsWithHeads rubi05_03_06Rule033FunctionTimesBinomialPowerTimesExpOfArctanRewritingRealArcsineCoordinate.heads .real :=
  ⟨by simp [rubi05_03_06Rule033FunctionTimesBinomialPowerTimesExpOfArctanRewritingRealArcsineCoordinate.heads, AllHeadsHaveMeaning],
    fun E _ => RealWeightedExponentialCoordinates.holds E rubi05_03_06Rule033FunctionTimesBinomialPowerTimesExpOfArctanRewriting .functionReciprocalSquare rfl rfl⟩

/-- Keep the complete weight and use a bounded real coordinate in the exponential. -/
def rubi05_03_06Rule035FunctionTimesBinomialPowerTimesExpOfArctanRewritingRealArcsineCoordinate : CalculusRule :=
  { RealWeightedExponentialCoordinates.chart rubi05_03_06Rule035FunctionTimesBinomialPowerTimesExpOfArctanRewriting .functionReciprocalSquare with id := "integration.rubi05_03_06Rule035FunctionTimesBinomialPowerTimesExpOfArctanRewritingRealArcsineCoordinate" }

def rubi05_03_06Rule035FunctionTimesBinomialPowerTimesExpOfArctanRewritingRealArcsineCoordinate.heads : List HeadSemantics := []

theorem rubi05_03_06Rule035FunctionTimesBinomialPowerTimesExpOfArctanRewritingRealArcsineCoordinate_holds_real :
    rubi05_03_06Rule035FunctionTimesBinomialPowerTimesExpOfArctanRewritingRealArcsineCoordinate.HoldsForAllExponentsWithHeads rubi05_03_06Rule035FunctionTimesBinomialPowerTimesExpOfArctanRewritingRealArcsineCoordinate.heads .real :=
  ⟨by simp [rubi05_03_06Rule035FunctionTimesBinomialPowerTimesExpOfArctanRewritingRealArcsineCoordinate.heads, AllHeadsHaveMeaning],
    fun E _ => RealWeightedExponentialCoordinates.holds E rubi05_03_06Rule035FunctionTimesBinomialPowerTimesExpOfArctanRewriting .functionReciprocalSquare rfl rfl⟩

/-- Keep the complete weight and use a bounded real coordinate in the exponential. -/
def rubi05_03_06Rule037ExpOfArctanOfLinearRewritingRealArcsineCoordinate : CalculusRule :=
  { RealWeightedExponentialCoordinates.chart rubi05_03_06Rule037ExpOfArctanOfLinearRewriting .affineNone with id := "integration.rubi05_03_06Rule037ExpOfArctanOfLinearRewritingRealArcsineCoordinate" }

def rubi05_03_06Rule037ExpOfArctanOfLinearRewritingRealArcsineCoordinate.heads : List HeadSemantics := []

theorem rubi05_03_06Rule037ExpOfArctanOfLinearRewritingRealArcsineCoordinate_holds_real :
    rubi05_03_06Rule037ExpOfArctanOfLinearRewritingRealArcsineCoordinate.HoldsForAllExponentsWithHeads rubi05_03_06Rule037ExpOfArctanOfLinearRewritingRealArcsineCoordinate.heads .real :=
  ⟨by simp [rubi05_03_06Rule037ExpOfArctanOfLinearRewritingRealArcsineCoordinate.heads, AllHeadsHaveMeaning],
    fun E _ => RealWeightedExponentialCoordinates.holds E rubi05_03_06Rule037ExpOfArctanOfLinearRewriting .affineNone rfl rfl⟩

/-- Keep the complete weight and use a bounded real coordinate in the exponential. -/
def rubi05_03_06Rule039LinearPowerTimesExpOfArctanOfLinearRewritingRealArcsineCoordinate : CalculusRule :=
  { RealWeightedExponentialCoordinates.chart rubi05_03_06Rule039LinearPowerTimesExpOfArctanOfLinearRewriting .affineLinear with id := "integration.rubi05_03_06Rule039LinearPowerTimesExpOfArctanOfLinearRewritingRealArcsineCoordinate" }

def rubi05_03_06Rule039LinearPowerTimesExpOfArctanOfLinearRewritingRealArcsineCoordinate.heads : List HeadSemantics := []

theorem rubi05_03_06Rule039LinearPowerTimesExpOfArctanOfLinearRewritingRealArcsineCoordinate_holds_real :
    rubi05_03_06Rule039LinearPowerTimesExpOfArctanOfLinearRewritingRealArcsineCoordinate.HoldsForAllExponentsWithHeads rubi05_03_06Rule039LinearPowerTimesExpOfArctanOfLinearRewritingRealArcsineCoordinate.heads .real :=
  ⟨by simp [rubi05_03_06Rule039LinearPowerTimesExpOfArctanOfLinearRewritingRealArcsineCoordinate.heads, AllHeadsHaveMeaning],
    fun E _ => RealWeightedExponentialCoordinates.holds E rubi05_03_06Rule039LinearPowerTimesExpOfArctanOfLinearRewriting .affineLinear rfl rfl⟩

/-- Keep the complete weight and use a bounded real coordinate in the exponential. -/
def rubi05_03_06Rule040FunctionTimesQuadraticPowerTimesExpOfArctanOfLinearRewritingRealArcsineCoordinate : CalculusRule :=
  { RealWeightedExponentialCoordinates.chart rubi05_03_06Rule040FunctionTimesQuadraticPowerTimesExpOfArctanOfLinearRewriting .affineQuadratic with id := "integration.rubi05_03_06Rule040FunctionTimesQuadraticPowerTimesExpOfArctanOfLinearRewritingRealArcsineCoordinate" }

def rubi05_03_06Rule040FunctionTimesQuadraticPowerTimesExpOfArctanOfLinearRewritingRealArcsineCoordinate.heads : List HeadSemantics := []

theorem rubi05_03_06Rule040FunctionTimesQuadraticPowerTimesExpOfArctanOfLinearRewritingRealArcsineCoordinate_holds_real :
    rubi05_03_06Rule040FunctionTimesQuadraticPowerTimesExpOfArctanOfLinearRewritingRealArcsineCoordinate.HoldsForAllExponentsWithHeads rubi05_03_06Rule040FunctionTimesQuadraticPowerTimesExpOfArctanOfLinearRewritingRealArcsineCoordinate.heads .real :=
  ⟨by simp [rubi05_03_06Rule040FunctionTimesQuadraticPowerTimesExpOfArctanOfLinearRewritingRealArcsineCoordinate.heads, AllHeadsHaveMeaning],
    fun E _ => RealWeightedExponentialCoordinates.holds E rubi05_03_06Rule040FunctionTimesQuadraticPowerTimesExpOfArctanOfLinearRewriting .affineQuadratic rfl rfl⟩

/-- Keep the complete weight and use a bounded real coordinate in the exponential. -/
def rubi05_03_06Version4_16Rule033FunctionTimesBinomialPowerTimesExpOfArctanRewritingRealArcsineCoordinate : CalculusRule :=
  { RealWeightedExponentialCoordinates.chart rubi05_03_06Version4_16Rule033FunctionTimesBinomialPowerTimesExpOfArctanRewriting .functionReciprocalSquare with id := "integration.rubi05_03_06Version4_16Rule033FunctionTimesBinomialPowerTimesExpOfArctanRewritingRealArcsineCoordinate" }

def rubi05_03_06Version4_16Rule033FunctionTimesBinomialPowerTimesExpOfArctanRewritingRealArcsineCoordinate.heads : List HeadSemantics := []

theorem rubi05_03_06Version4_16Rule033FunctionTimesBinomialPowerTimesExpOfArctanRewritingRealArcsineCoordinate_holds_real :
    rubi05_03_06Version4_16Rule033FunctionTimesBinomialPowerTimesExpOfArctanRewritingRealArcsineCoordinate.HoldsForAllExponentsWithHeads rubi05_03_06Version4_16Rule033FunctionTimesBinomialPowerTimesExpOfArctanRewritingRealArcsineCoordinate.heads .real :=
  ⟨by simp [rubi05_03_06Version4_16Rule033FunctionTimesBinomialPowerTimesExpOfArctanRewritingRealArcsineCoordinate.heads, AllHeadsHaveMeaning],
    fun E _ => RealWeightedExponentialCoordinates.holds E rubi05_03_06Version4_16Rule033FunctionTimesBinomialPowerTimesExpOfArctanRewriting .functionReciprocalSquare rfl rfl⟩

/-- For the x-power and quadratic weights take a=c=d=m=n=p=1. -/
private theorem monomial_quadratic_example :
    ∃ v : ℝ, 0 < v ∧ HasDerivAt (fun t : ℝ => t*(1+t^2)*Real.exp (Real.arctan t)) v 1 := by
  let d := hasDerivAt_id' (1 : ℝ)
  have h := (d.fun_mul ((d.pow 2).const_add 1)).fun_mul ((Real.hasDerivAt_arctan 1).exp)
  exact ⟨_, by norm_num; positivity, h⟩

/-- At a=0 and b=c=n=1, use the affine exponential directly or multiply it by 1+x. -/
private theorem affine_exponential_example (weighted : Bool) :
    ∃ v : ℝ, 0 < v ∧ HasDerivAt
      (fun t : ℝ => (if weighted then 1+t else 1)*Real.exp (Real.arctan t)) v 1 := by
  have h := (Real.hasDerivAt_arctan 1).exp
  cases weighted
  · refine ⟨Real.exp (Real.arctan 1) * (1/(1+(1:ℝ)^2)), by positivity, ?_⟩
    simpa using h
  · exact ⟨_, by norm_num; positivity, ((hasDerivAt_id' (1 : ℝ)).const_add 1).fun_mul h⟩

/-- For the arbitrary-function weights, u(x)=x−1 gives a simple zero with any positive
smooth remaining factor at x=1, including the reciprocal-square weights. -/
private theorem function_weight_example {g : ℝ → ℝ} {d : ℝ} (hg : HasDerivAt g d 1) (hp : 0 < g 1) :
    HasDerivAt (fun t : ℝ => (t-1)*g t) (g 1) 1 ∧ 0 < g 1 := by
  refine ⟨(((hasDerivAt_id' (1 : ℝ)).sub_const 1).fun_mul hg).congr_deriv ?_, hp⟩
  ring

end OSR.Rubi
