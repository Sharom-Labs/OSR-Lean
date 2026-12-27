module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_06.StatedRules001To018OfExpOfArctanAndPowersOfQuadraticBinomial
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.RealPowers
public import OSR.Toolkit.RealRootSigns
import OSR.Rubi.Chapter07.Section07_03.Lemmas

@[expose] public section
noncomputable section

/-! # Remove complex factors from real exponentials of inverse angles -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter
open scoped Topology

namespace RealExponentialCoordinates

inductive Weight where | none | monomial | functionAffine | functionReciprocal | quadratic

def mul := Expr.app2 .mul
def add := Expr.app2 .add
def div := Expr.app2 .div
def inv (v : Expr) := Expr.pow v (.int (-1))
def x := Expr.var "x"
def arg := mul (.var "a") x
def n := Expr.var "n"
def power (v : Expr) := v.pow (.var "p")
def binomial (v : Expr) := add (.var "c") (mul (.var "d") v)
def weighted (v : Expr) : Weight → Expr
  | .none => v
  | .monomial => mul (.pow x (.var "m")) v
  | .functionAffine => mul (mul (.fn "u" (.args [x])) (power (binomial x))) v
  | .functionReciprocal => mul (mul (.fn "u" (.args [x])) (power (binomial (inv x)))) v
  | .quadratic => mul (power (binomial (.pow x (.int 2)))) v

def bounded (z : Expr) : Expr :=
  .app1 .arcsin (div z (.app2 .root (add (.int 1) (.pow z (.int 2))) (.int 2)))

def splitHyperbolic (z : Expr) : Expr :=
  let h := div n (.int 2)
  mul (.pow (add (.int 1) z) h) (inv (.pow (add (.int 1) (.app1 .neg z)) h))

def chart (r : CalculusRule) (w : Weight) (hyperbolic : Bool) : CalculusRule :=
  { r with
    body := weighted (.app1 .exp (mul n (.app1 (if hyperbolic then .arctanh else .arctan) arg))) w
    result := .var "I1"
    integrals := [("I1", weighted (if hyperbolic then splitHyperbolic arg else .app1 .exp (mul n (bounded arg))) w)]
    offCutComplex := []
    description := "Use the real inverse-angle coordinate without complex powers or splitting the weight"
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
macro "read_real_exponential_coordinate" loc:(location)? : tactic =>
  `(tactic| simp [arg, n, x, weighted, bounded, splitHyperbolic, power, binomial,
    RealExponentialCoordinates.mul, RealExponentialCoordinates.add, RealExponentialCoordinates.div,
    inv, assignmentWithIntegralValues, DefinedWithPowers, evalWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Function.update, FieldInterpretation.withHeadInterpretation,
    real_root_two, real_root_defined_two, FieldInterpretation.real, pow_defined_iff_real, realWithHeads_pow,
    Real.rpow_two, Real.rpow_neg_one, intValue_real_two, intValue_real_neg_one, negative_one,
    -mul_inv_rev, -inv_pow] $[$loc]?)

private theorem holds_circular (E : HeadInterpretation ℝ) (r : CalculusRule) (w : Weight)
    (hs : r.shape = .antiderivRec) (hx : r.x = "x") :
    (chart r w false).HoldsForIntegrandWithPowers (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) (chart r w false).body := by
  simp only [CalculusRule.HoldsForIntegrandWithPowers, chart, hs, hx]
  cases w <;> intro env _ t hF
  all_goals
    read_real_exponential_coordinate at hF ⊢
    have h := Filter.Eventually.of_forall (fun v : ℝ => domain (env "a"*v)) (f := 𝓝 t)
    have hD : (∀ᶠ v in 𝓝 t, 0 ≤ 1+(env "a"*v)^2) ∧ (∀ᶠ v in 𝓝 t, √(1+(env "a"*v)^2) ≠ 0) := by exact ⟨h.mono (fun _ hv => hv.1), h.mono (fun _ hv => hv.2.1)⟩
    have hL := h.mono (fun _ hv => hv.2.2.1)
    have hU := h.mono (fun _ hv => hv.2.2.2)
    simp only [← Real.arctan_eq_arcsin]
    exact ⟨by first | exact ⟨hD,hL,hU⟩ | exact ⟨hF,hD,hL,hU⟩, fun _ hI => hI⟩

private theorem holds_hyperbolic (E : HeadInterpretation ℝ) (r : CalculusRule)
    (hs : r.shape = .antiderivRec) (hx : r.x = "x") :
    (chart r .functionReciprocal true).HoldsForIntegrandWithPowers (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) (chart r .functionReciprocal true).body := by
  simp only [CalculusRule.HoldsForIntegrandWithPowers, chart, hs, hx]
  intro env _ t hF
  read_real_exponential_coordinate at hF ⊢
  have hp := hF.2.1.mono fun v hv => show 0 < 1 + env "a"*v by linarith
  have hm := hF.2.2.mono fun v hv => show 0 < 1 + -(env "a"*v) by linarith
  have hEq := Section07_03.exp_mul_artanh_eq_rpow_div_rpow (env "n") hp.self_of_nhds hm.self_of_nhds
  rw [show Real.exp (env "n" * Real.artanh (env "a"*t)) = _ by
    simpa [div_eq_mul_inv] using hEq]
  refine ⟨⟨hF.1, hp.mono (fun _ hv => Or.inl hv), hm.mono (fun _ hv => Or.inl hv),
    hm.mono (fun _ hv => (Real.rpow_pos_of_pos hv _).ne')⟩, fun _ hI => hI⟩

end RealExponentialCoordinates

/-- Use the bounded real arcsine coordinate and preserve the original weight. -/
def rubi05_03_06Rule001ExpOfArctanRewritingRealArcsineCoordinate : CalculusRule :=
  { RealExponentialCoordinates.chart rubi05_03_06Rule001ExpOfArctanRewriting .none false with id := "integration.rubi05_03_06Rule001ExpOfArctanRewritingRealArcsineCoordinate" }

def rubi05_03_06Rule001ExpOfArctanRewritingRealArcsineCoordinate.heads : List HeadSemantics := []

theorem rubi05_03_06Rule001ExpOfArctanRewritingRealArcsineCoordinate_holds_real :
    rubi05_03_06Rule001ExpOfArctanRewritingRealArcsineCoordinate.HoldsForAllExponentsWithHeads rubi05_03_06Rule001ExpOfArctanRewritingRealArcsineCoordinate.heads .real :=
  ⟨by simp [rubi05_03_06Rule001ExpOfArctanRewritingRealArcsineCoordinate.heads, AllHeadsHaveMeaning],
    fun E _ => RealExponentialCoordinates.holds_circular E rubi05_03_06Rule001ExpOfArctanRewriting .none rfl rfl⟩

/-- Use the bounded real arcsine coordinate and preserve the original weight. -/
def rubi05_03_06Rule002XPowerTimesExpOfArctanRewritingRealArcsineCoordinate : CalculusRule :=
  { RealExponentialCoordinates.chart rubi05_03_06Rule002XPowerTimesExpOfArctanRewriting .monomial false with id := "integration.rubi05_03_06Rule002XPowerTimesExpOfArctanRewritingRealArcsineCoordinate" }

def rubi05_03_06Rule002XPowerTimesExpOfArctanRewritingRealArcsineCoordinate.heads : List HeadSemantics := []

theorem rubi05_03_06Rule002XPowerTimesExpOfArctanRewritingRealArcsineCoordinate_holds_real :
    rubi05_03_06Rule002XPowerTimesExpOfArctanRewritingRealArcsineCoordinate.HoldsForAllExponentsWithHeads rubi05_03_06Rule002XPowerTimesExpOfArctanRewritingRealArcsineCoordinate.heads .real :=
  ⟨by simp [rubi05_03_06Rule002XPowerTimesExpOfArctanRewritingRealArcsineCoordinate.heads, AllHeadsHaveMeaning],
    fun E _ => RealExponentialCoordinates.holds_circular E rubi05_03_06Rule002XPowerTimesExpOfArctanRewriting .monomial rfl rfl⟩

/-- Use the bounded real arcsine coordinate and preserve the original weight. -/
def rubi05_03_06Rule003ExpOfArctanRewritingRealArcsineCoordinate : CalculusRule :=
  { RealExponentialCoordinates.chart rubi05_03_06Rule003ExpOfArctanRewriting .none false with id := "integration.rubi05_03_06Rule003ExpOfArctanRewritingRealArcsineCoordinate" }

def rubi05_03_06Rule003ExpOfArctanRewritingRealArcsineCoordinate.heads : List HeadSemantics := []

theorem rubi05_03_06Rule003ExpOfArctanRewritingRealArcsineCoordinate_holds_real :
    rubi05_03_06Rule003ExpOfArctanRewritingRealArcsineCoordinate.HoldsForAllExponentsWithHeads rubi05_03_06Rule003ExpOfArctanRewritingRealArcsineCoordinate.heads .real :=
  ⟨by simp [rubi05_03_06Rule003ExpOfArctanRewritingRealArcsineCoordinate.heads, AllHeadsHaveMeaning],
    fun E _ => RealExponentialCoordinates.holds_circular E rubi05_03_06Rule003ExpOfArctanRewriting .none rfl rfl⟩

/-- Use the bounded real arcsine coordinate and preserve the original weight. -/
def rubi05_03_06Rule004XPowerTimesExpOfArctanRewritingRealArcsineCoordinate : CalculusRule :=
  { RealExponentialCoordinates.chart rubi05_03_06Rule004XPowerTimesExpOfArctanRewriting .monomial false with id := "integration.rubi05_03_06Rule004XPowerTimesExpOfArctanRewritingRealArcsineCoordinate" }

def rubi05_03_06Rule004XPowerTimesExpOfArctanRewritingRealArcsineCoordinate.heads : List HeadSemantics := []

theorem rubi05_03_06Rule004XPowerTimesExpOfArctanRewritingRealArcsineCoordinate_holds_real :
    rubi05_03_06Rule004XPowerTimesExpOfArctanRewritingRealArcsineCoordinate.HoldsForAllExponentsWithHeads rubi05_03_06Rule004XPowerTimesExpOfArctanRewritingRealArcsineCoordinate.heads .real :=
  ⟨by simp [rubi05_03_06Rule004XPowerTimesExpOfArctanRewritingRealArcsineCoordinate.heads, AllHeadsHaveMeaning],
    fun E _ => RealExponentialCoordinates.holds_circular E rubi05_03_06Rule004XPowerTimesExpOfArctanRewriting .monomial rfl rfl⟩

/-- Use the bounded real arcsine coordinate and preserve the original weight. -/
def rubi05_03_06Rule005FunctionTimesLinearPowerTimesExpOfArctanRewritingRealArcsineCoordinate : CalculusRule :=
  { RealExponentialCoordinates.chart rubi05_03_06Rule005FunctionTimesLinearPowerTimesExpOfArctanRewriting .functionAffine false with id := "integration.rubi05_03_06Rule005FunctionTimesLinearPowerTimesExpOfArctanRewritingRealArcsineCoordinate" }

def rubi05_03_06Rule005FunctionTimesLinearPowerTimesExpOfArctanRewritingRealArcsineCoordinate.heads : List HeadSemantics := []

theorem rubi05_03_06Rule005FunctionTimesLinearPowerTimesExpOfArctanRewritingRealArcsineCoordinate_holds_real :
    rubi05_03_06Rule005FunctionTimesLinearPowerTimesExpOfArctanRewritingRealArcsineCoordinate.HoldsForAllExponentsWithHeads rubi05_03_06Rule005FunctionTimesLinearPowerTimesExpOfArctanRewritingRealArcsineCoordinate.heads .real :=
  ⟨by simp [rubi05_03_06Rule005FunctionTimesLinearPowerTimesExpOfArctanRewritingRealArcsineCoordinate.heads, AllHeadsHaveMeaning],
    fun E _ => RealExponentialCoordinates.holds_circular E rubi05_03_06Rule005FunctionTimesLinearPowerTimesExpOfArctanRewriting .functionAffine rfl rfl⟩

/-- Use the bounded real arcsine coordinate and preserve the original weight. -/
def rubi05_03_06Rule006FunctionTimesLinearPowerTimesExpOfArctanRewritingRealArcsineCoordinate : CalculusRule :=
  { RealExponentialCoordinates.chart rubi05_03_06Rule006FunctionTimesLinearPowerTimesExpOfArctanRewriting .functionAffine false with id := "integration.rubi05_03_06Rule006FunctionTimesLinearPowerTimesExpOfArctanRewritingRealArcsineCoordinate" }

def rubi05_03_06Rule006FunctionTimesLinearPowerTimesExpOfArctanRewritingRealArcsineCoordinate.heads : List HeadSemantics := []

theorem rubi05_03_06Rule006FunctionTimesLinearPowerTimesExpOfArctanRewritingRealArcsineCoordinate_holds_real :
    rubi05_03_06Rule006FunctionTimesLinearPowerTimesExpOfArctanRewritingRealArcsineCoordinate.HoldsForAllExponentsWithHeads rubi05_03_06Rule006FunctionTimesLinearPowerTimesExpOfArctanRewritingRealArcsineCoordinate.heads .real :=
  ⟨by simp [rubi05_03_06Rule006FunctionTimesLinearPowerTimesExpOfArctanRewritingRealArcsineCoordinate.heads, AllHeadsHaveMeaning],
    fun E _ => RealExponentialCoordinates.holds_circular E rubi05_03_06Rule006FunctionTimesLinearPowerTimesExpOfArctanRewriting .functionAffine rfl rfl⟩

/-- Use positive real powers on the open real artanh interval. -/
def rubi05_03_06Rule008FunctionTimesBinomialPowerTimesExpOfArctanhRewritingRealPositivePowers : CalculusRule :=
  { RealExponentialCoordinates.chart rubi05_03_06Rule008FunctionTimesBinomialPowerTimesExpOfArctanhRewriting .functionReciprocal true with id := "integration.rubi05_03_06Rule008FunctionTimesBinomialPowerTimesExpOfArctanhRewritingRealPositivePowers" }

def rubi05_03_06Rule008FunctionTimesBinomialPowerTimesExpOfArctanhRewritingRealPositivePowers.heads : List HeadSemantics := []

theorem rubi05_03_06Rule008FunctionTimesBinomialPowerTimesExpOfArctanhRewritingRealPositivePowers_holds_real :
    rubi05_03_06Rule008FunctionTimesBinomialPowerTimesExpOfArctanhRewritingRealPositivePowers.HoldsForAllExponentsWithHeads rubi05_03_06Rule008FunctionTimesBinomialPowerTimesExpOfArctanhRewritingRealPositivePowers.heads .real :=
  ⟨by simp [rubi05_03_06Rule008FunctionTimesBinomialPowerTimesExpOfArctanhRewritingRealPositivePowers.heads, AllHeadsHaveMeaning],
    fun E _ => RealExponentialCoordinates.holds_hyperbolic E rubi05_03_06Rule008FunctionTimesBinomialPowerTimesExpOfArctanhRewriting rfl rfl⟩

/-- Use the bounded real arcsine coordinate and preserve the original weight. -/
def rubi05_03_06Rule009FunctionTimesBinomialPowerTimesExpOfArctanRewritingRealArcsineCoordinate : CalculusRule :=
  { RealExponentialCoordinates.chart rubi05_03_06Rule009FunctionTimesBinomialPowerTimesExpOfArctanRewriting .functionReciprocal false with id := "integration.rubi05_03_06Rule009FunctionTimesBinomialPowerTimesExpOfArctanRewritingRealArcsineCoordinate" }

def rubi05_03_06Rule009FunctionTimesBinomialPowerTimesExpOfArctanRewritingRealArcsineCoordinate.heads : List HeadSemantics := []

theorem rubi05_03_06Rule009FunctionTimesBinomialPowerTimesExpOfArctanRewritingRealArcsineCoordinate_holds_real :
    rubi05_03_06Rule009FunctionTimesBinomialPowerTimesExpOfArctanRewritingRealArcsineCoordinate.HoldsForAllExponentsWithHeads rubi05_03_06Rule009FunctionTimesBinomialPowerTimesExpOfArctanRewritingRealArcsineCoordinate.heads .real :=
  ⟨by simp [rubi05_03_06Rule009FunctionTimesBinomialPowerTimesExpOfArctanRewritingRealArcsineCoordinate.heads, AllHeadsHaveMeaning],
    fun E _ => RealExponentialCoordinates.holds_circular E rubi05_03_06Rule009FunctionTimesBinomialPowerTimesExpOfArctanRewriting .functionReciprocal rfl rfl⟩

/-- Use the bounded real arcsine coordinate and preserve the original weight. -/
def rubi05_03_06Rule014QuadraticBinomialPowerTimesExpOfArctanRewritingRealArcsineCoordinate : CalculusRule :=
  { RealExponentialCoordinates.chart rubi05_03_06Rule014QuadraticBinomialPowerTimesExpOfArctanRewriting .quadratic false with id := "integration.rubi05_03_06Rule014QuadraticBinomialPowerTimesExpOfArctanRewritingRealArcsineCoordinate" }

def rubi05_03_06Rule014QuadraticBinomialPowerTimesExpOfArctanRewritingRealArcsineCoordinate.heads : List HeadSemantics := []

theorem rubi05_03_06Rule014QuadraticBinomialPowerTimesExpOfArctanRewritingRealArcsineCoordinate_holds_real :
    rubi05_03_06Rule014QuadraticBinomialPowerTimesExpOfArctanRewritingRealArcsineCoordinate.HoldsForAllExponentsWithHeads rubi05_03_06Rule014QuadraticBinomialPowerTimesExpOfArctanRewritingRealArcsineCoordinate.heads .real :=
  ⟨by simp [rubi05_03_06Rule014QuadraticBinomialPowerTimesExpOfArctanRewritingRealArcsineCoordinate.heads, AllHeadsHaveMeaning],
    fun E _ => RealExponentialCoordinates.holds_circular E rubi05_03_06Rule014QuadraticBinomialPowerTimesExpOfArctanRewriting .quadratic rfl rfl⟩

/-- Use the bounded real arcsine coordinate and preserve the original weight. -/
def rubi05_03_06Rule015QuadraticBinomialPowerTimesExpOfArctanRewritingRealArcsineCoordinate : CalculusRule :=
  { RealExponentialCoordinates.chart rubi05_03_06Rule015QuadraticBinomialPowerTimesExpOfArctanRewriting .quadratic false with id := "integration.rubi05_03_06Rule015QuadraticBinomialPowerTimesExpOfArctanRewritingRealArcsineCoordinate" }

def rubi05_03_06Rule015QuadraticBinomialPowerTimesExpOfArctanRewritingRealArcsineCoordinate.heads : List HeadSemantics := []

theorem rubi05_03_06Rule015QuadraticBinomialPowerTimesExpOfArctanRewritingRealArcsineCoordinate_holds_real :
    rubi05_03_06Rule015QuadraticBinomialPowerTimesExpOfArctanRewritingRealArcsineCoordinate.HoldsForAllExponentsWithHeads rubi05_03_06Rule015QuadraticBinomialPowerTimesExpOfArctanRewritingRealArcsineCoordinate.heads .real :=
  ⟨by simp [rubi05_03_06Rule015QuadraticBinomialPowerTimesExpOfArctanRewritingRealArcsineCoordinate.heads, AllHeadsHaveMeaning],
    fun E _ => RealExponentialCoordinates.holds_circular E rubi05_03_06Rule015QuadraticBinomialPowerTimesExpOfArctanRewriting .quadratic rfl rfl⟩

/-- Use the bounded real arcsine coordinate and preserve the original weight. -/
def rubi05_03_06Rule016QuadraticBinomialPowerTimesExpOfArctanRewritingRealArcsineCoordinate : CalculusRule :=
  { RealExponentialCoordinates.chart rubi05_03_06Rule016QuadraticBinomialPowerTimesExpOfArctanRewriting .quadratic false with id := "integration.rubi05_03_06Rule016QuadraticBinomialPowerTimesExpOfArctanRewritingRealArcsineCoordinate" }

def rubi05_03_06Rule016QuadraticBinomialPowerTimesExpOfArctanRewritingRealArcsineCoordinate.heads : List HeadSemantics := []

theorem rubi05_03_06Rule016QuadraticBinomialPowerTimesExpOfArctanRewritingRealArcsineCoordinate_holds_real :
    rubi05_03_06Rule016QuadraticBinomialPowerTimesExpOfArctanRewritingRealArcsineCoordinate.HoldsForAllExponentsWithHeads rubi05_03_06Rule016QuadraticBinomialPowerTimesExpOfArctanRewritingRealArcsineCoordinate.heads .real :=
  ⟨by simp [rubi05_03_06Rule016QuadraticBinomialPowerTimesExpOfArctanRewritingRealArcsineCoordinate.heads, AllHeadsHaveMeaning],
    fun E _ => RealExponentialCoordinates.holds_circular E rubi05_03_06Rule016QuadraticBinomialPowerTimesExpOfArctanRewriting .quadratic rfl rfl⟩

/-- Use the bounded real arcsine coordinate and preserve the original weight. -/
def rubi05_03_06Rule017QuadraticBinomialPowerTimesExpOfArctanRewritingRealArcsineCoordinate : CalculusRule :=
  { RealExponentialCoordinates.chart rubi05_03_06Rule017QuadraticBinomialPowerTimesExpOfArctanRewriting .quadratic false with id := "integration.rubi05_03_06Rule017QuadraticBinomialPowerTimesExpOfArctanRewritingRealArcsineCoordinate" }

def rubi05_03_06Rule017QuadraticBinomialPowerTimesExpOfArctanRewritingRealArcsineCoordinate.heads : List HeadSemantics := []

theorem rubi05_03_06Rule017QuadraticBinomialPowerTimesExpOfArctanRewritingRealArcsineCoordinate_holds_real :
    rubi05_03_06Rule017QuadraticBinomialPowerTimesExpOfArctanRewritingRealArcsineCoordinate.HoldsForAllExponentsWithHeads rubi05_03_06Rule017QuadraticBinomialPowerTimesExpOfArctanRewritingRealArcsineCoordinate.heads .real :=
  ⟨by simp [rubi05_03_06Rule017QuadraticBinomialPowerTimesExpOfArctanRewritingRealArcsineCoordinate.heads, AllHeadsHaveMeaning],
    fun E _ => RealExponentialCoordinates.holds_circular E rubi05_03_06Rule017QuadraticBinomialPowerTimesExpOfArctanRewriting .quadratic rfl rfl⟩

/-- All circular examples use a=n=1; the monomial and quadratic weights increase at x=1. -/
private theorem positive_exponential_example (j : ℕ) :
    ∃ v : ℝ, 0 < v ∧ HasDerivAt (fun t : ℝ => t^j * Real.exp (Real.arctan t)) v 1 := by
  have h := (Real.hasDerivAt_arctan 1).exp
  refine ⟨_, ?_, ((hasDerivAt_id' (1 : ℝ)).pow j).fun_mul h⟩
  simp only [one_pow, mul_one, Real.arctan_one]
  norm_num; positivity

private theorem positive_quadratic_example :
    ∃ v : ℝ, 0 < v ∧ HasDerivAt (fun t : ℝ => (1+t^2) * Real.exp (Real.arctan t)) v 1 := by
  have h := (Real.hasDerivAt_arctan 1).exp
  refine ⟨_, ?_, (((hasDerivAt_id' (1 : ℝ)).pow 2).const_add 1).fun_mul h⟩
  norm_num; positivity

/-- For an arbitrary-function weight, choose u(x)=x−1. Every positive continuous remaining
factor then gives a simple zero at x=1. This includes the artanh example with a=1/2. -/
private theorem arbitrary_weight_example {g : ℝ → ℝ} {d : ℝ} (hg : HasDerivAt g d 1) (hp : 0 < g 1) :
    ∃ v : ℝ, 0 < v ∧ HasDerivAt (fun t : ℝ => (t-1) * g t) v 1 := by
  refine ⟨g 1, hp, (((hasDerivAt_id' (1 : ℝ)).sub_const 1).fun_mul hg).congr_deriv ?_⟩
  ring

end OSR.Rubi
