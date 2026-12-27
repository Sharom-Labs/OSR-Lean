module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_07.StatedRule075
public import OSR.Rubi.Chapter05.Section05_03_07.StatedRules003To079AndUnreleasedRules076To079
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.RealPowers
import OSR.Toolkit.RealRootSigns

@[expose] public section
noncomputable section

/-! # Real inverse angles of powers, exponentials and logarithmic weights -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter
open scoped Topology

namespace RealExpansionCoordinates

inductive Form where | binomial | exponential | monomialExponential | logarithmic

def mul := Expr.app2 .mul
def add := Expr.app2 .add
def div := Expr.app2 .div
def inv (v : Expr) := Expr.pow v (.int (-1))
def x := Expr.var "x"
def linear (a b : String) := add (.var a) (mul (.var b) x)
def scaled (v : Expr) := add (.var "a") (mul (.var "b") v)
def arg : Form → Expr
  | .binomial => scaled (.pow x (.var "n"))
  | .exponential | .monomialExponential => scaled (.pow (.var "f") (linear "c" "d"))
  | .logarithmic => linear "v0" "v1"
def weight (v : Expr) : Form → Expr
  | .binomial => mul v (inv x)
  | .exponential => v
  | .monomialExponential => mul (.pow x (.var "m")) v
  | .logarithmic => mul (mul v (.app1 .ln (linear "w0" "w1"))) (inv (linear "a" "b"))
def bounded (v : Expr) : Expr :=
  .app1 .arcsin (div v (.app2 .root (add (.int 1) (.pow v (.int 2))) (.int 2)))
def chart (r : CalculusRule) (form : Form) (cot : Bool) : CalculusRule :=
  let z := if cot then inv (arg form) else arg form
  { r with
    body := weight (.app1 .arctan z) form
    result := .var "I1"
    integrals := [("I1", weight (bounded z) form)]
    offCutComplex := []
    description := "Replace the complex logarithms by the bounded real arcsine coordinate"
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

set_option hygiene false in
macro "prove_bounded_expansion_domain" z:term : tactic => `(tactic| (
  have h := Filter.Eventually.of_forall (fun v : ℝ => domain (($z) v)) (f := 𝓝 t)
  have h1 := h.mono (fun _ hv => hv.1)
  have h2 := h.mono (fun _ hv => hv.2.1)
  have h3 := h.mono (fun _ hv => hv.2.2.1)
  have h4 := h.mono (fun _ hv => hv.2.2.2)
  tauto
  ))

private theorem holds (E : HeadInterpretation ℝ) (r : CalculusRule) (form : Form) (cot : Bool)
    (hs : r.shape = .antiderivRec) (hx : r.x = "x") :
    (chart r form cot).HoldsForIntegrandWithPowers (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) (chart r form cot).body := by
  simp only [CalculusRule.HoldsForIntegrandWithPowers, chart, hs, hx]
  cases form <;> cases cot <;> intro env _ t hF
  all_goals
    simp [arg, linear, scaled, weight, bounded, inv, x, RealExpansionCoordinates.mul,
      RealExpansionCoordinates.add, RealExpansionCoordinates.div, assignmentWithIntegralValues, DefinedWithPowers,
      evalWithPowers, Function.update, FieldInterpretation.withHeadInterpretation, real_root_two, real_root_defined_two,
      FieldInterpretation.real, pow_defined_iff_real, realWithHeads_pow, Real.rpow_two, Real.rpow_neg_one,
      intValue_real_two, intValue_real_neg_one, negative_one, -mul_inv_rev, -inv_pow] at hF ⊢
    simp only [← Real.arctan_eq_arcsin]
    refine ⟨?_, fun _ hI => hI⟩
  case binomial.false => prove_bounded_expansion_domain (fun v : ℝ => env "a"+env "b"*v^(env "n"))
  case binomial.true => prove_bounded_expansion_domain (fun v : ℝ => (env "a"+env "b"*v^(env "n"))⁻¹)
  case exponential.false | monomialExponential.false =>
    prove_bounded_expansion_domain (fun v : ℝ => env "a"+env "b"*env "f"^(env "c"+env "d"*v))
  case exponential.true | monomialExponential.true =>
    prove_bounded_expansion_domain (fun v : ℝ => (env "a"+env "b"*env "f"^(env "c"+env "d"*v))⁻¹)
  case logarithmic.false => prove_bounded_expansion_domain (fun v : ℝ => env "v0"+env "v1"*v)
  case logarithmic.true => prove_bounded_expansion_domain (fun v : ℝ => (env "v0"+env "v1"*v)⁻¹)

end RealExpansionCoordinates

/-- Use a bounded real inverse-angle coordinate and retain the original factors. -/
def rubi05_03_07Rule003ArctanOfBinomialOverXExpansionRealArcsineCoordinate : CalculusRule :=
  { RealExpansionCoordinates.chart rubi05_03_07Rule003ArctanOfBinomialOverXExpansion .binomial false with id := "integration.rubi05_03_07Rule003ArctanOfBinomialOverXExpansionRealArcsineCoordinate" }

def rubi05_03_07Rule003ArctanOfBinomialOverXExpansionRealArcsineCoordinate.heads : List HeadSemantics := []

theorem rubi05_03_07Rule003ArctanOfBinomialOverXExpansionRealArcsineCoordinate_holds_real :
    rubi05_03_07Rule003ArctanOfBinomialOverXExpansionRealArcsineCoordinate.HoldsForAllExponentsWithHeads rubi05_03_07Rule003ArctanOfBinomialOverXExpansionRealArcsineCoordinate.heads .real :=
  ⟨by simp [rubi05_03_07Rule003ArctanOfBinomialOverXExpansionRealArcsineCoordinate.heads, AllHeadsHaveMeaning],
    fun E _ => RealExpansionCoordinates.holds E rubi05_03_07Rule003ArctanOfBinomialOverXExpansion .binomial false rfl rfl⟩

/-- Use a bounded real inverse-angle coordinate and retain the original factors. -/
def rubi05_03_07Rule004ArccotOfBinomialOverXExpansionRealArcsineCoordinate : CalculusRule :=
  { RealExpansionCoordinates.chart rubi05_03_07Rule004ArccotOfBinomialOverXExpansion .binomial true with id := "integration.rubi05_03_07Rule004ArccotOfBinomialOverXExpansionRealArcsineCoordinate" }

def rubi05_03_07Rule004ArccotOfBinomialOverXExpansionRealArcsineCoordinate.heads : List HeadSemantics := []

theorem rubi05_03_07Rule004ArccotOfBinomialOverXExpansionRealArcsineCoordinate_holds_real :
    rubi05_03_07Rule004ArccotOfBinomialOverXExpansionRealArcsineCoordinate.HoldsForAllExponentsWithHeads rubi05_03_07Rule004ArccotOfBinomialOverXExpansionRealArcsineCoordinate.heads .real :=
  ⟨by simp [rubi05_03_07Rule004ArccotOfBinomialOverXExpansionRealArcsineCoordinate.heads, AllHeadsHaveMeaning],
    fun E _ => RealExpansionCoordinates.holds E rubi05_03_07Rule004ArccotOfBinomialOverXExpansion .binomial true rfl rfl⟩

/-- Use a bounded real inverse-angle coordinate and retain the original factors. -/
def rubi05_03_07Rule007ArctanOfLinearInExpExpansionRealArcsineCoordinate : CalculusRule :=
  { RealExpansionCoordinates.chart rubi05_03_07Rule007ArctanOfLinearInExpExpansion .exponential false with id := "integration.rubi05_03_07Rule007ArctanOfLinearInExpExpansionRealArcsineCoordinate" }

def rubi05_03_07Rule007ArctanOfLinearInExpExpansionRealArcsineCoordinate.heads : List HeadSemantics := []

theorem rubi05_03_07Rule007ArctanOfLinearInExpExpansionRealArcsineCoordinate_holds_real :
    rubi05_03_07Rule007ArctanOfLinearInExpExpansionRealArcsineCoordinate.HoldsForAllExponentsWithHeads rubi05_03_07Rule007ArctanOfLinearInExpExpansionRealArcsineCoordinate.heads .real :=
  ⟨by simp [rubi05_03_07Rule007ArctanOfLinearInExpExpansionRealArcsineCoordinate.heads, AllHeadsHaveMeaning],
    fun E _ => RealExpansionCoordinates.holds E rubi05_03_07Rule007ArctanOfLinearInExpExpansion .exponential false rfl rfl⟩

/-- Use a bounded real inverse-angle coordinate and retain the original factors. -/
def rubi05_03_07Rule008ArccotOfLinearInExpExpansionRealArcsineCoordinate : CalculusRule :=
  { RealExpansionCoordinates.chart rubi05_03_07Rule008ArccotOfLinearInExpExpansion .exponential true with id := "integration.rubi05_03_07Rule008ArccotOfLinearInExpExpansionRealArcsineCoordinate" }

def rubi05_03_07Rule008ArccotOfLinearInExpExpansionRealArcsineCoordinate.heads : List HeadSemantics := []

theorem rubi05_03_07Rule008ArccotOfLinearInExpExpansionRealArcsineCoordinate_holds_real :
    rubi05_03_07Rule008ArccotOfLinearInExpExpansionRealArcsineCoordinate.HoldsForAllExponentsWithHeads rubi05_03_07Rule008ArccotOfLinearInExpExpansionRealArcsineCoordinate.heads .real :=
  ⟨by simp [rubi05_03_07Rule008ArccotOfLinearInExpExpansionRealArcsineCoordinate.heads, AllHeadsHaveMeaning],
    fun E _ => RealExpansionCoordinates.holds E rubi05_03_07Rule008ArccotOfLinearInExpExpansion .exponential true rfl rfl⟩

/-- Use a bounded real inverse-angle coordinate and retain the original factors. -/
def rubi05_03_07Rule009XPowerTimesArctanOfLinearInExpExpansionRealArcsineCoordinate : CalculusRule :=
  { RealExpansionCoordinates.chart rubi05_03_07Rule009XPowerTimesArctanOfLinearInExpExpansion .monomialExponential false with id := "integration.rubi05_03_07Rule009XPowerTimesArctanOfLinearInExpExpansionRealArcsineCoordinate" }

def rubi05_03_07Rule009XPowerTimesArctanOfLinearInExpExpansionRealArcsineCoordinate.heads : List HeadSemantics := []

theorem rubi05_03_07Rule009XPowerTimesArctanOfLinearInExpExpansionRealArcsineCoordinate_holds_real :
    rubi05_03_07Rule009XPowerTimesArctanOfLinearInExpExpansionRealArcsineCoordinate.HoldsForAllExponentsWithHeads rubi05_03_07Rule009XPowerTimesArctanOfLinearInExpExpansionRealArcsineCoordinate.heads .real :=
  ⟨by simp [rubi05_03_07Rule009XPowerTimesArctanOfLinearInExpExpansionRealArcsineCoordinate.heads, AllHeadsHaveMeaning],
    fun E _ => RealExpansionCoordinates.holds E rubi05_03_07Rule009XPowerTimesArctanOfLinearInExpExpansion .monomialExponential false rfl rfl⟩

/-- Use a bounded real inverse-angle coordinate and retain the original factors. -/
def rubi05_03_07Rule010XPowerTimesArccotOfLinearInExpExpansionRealArcsineCoordinate : CalculusRule :=
  { RealExpansionCoordinates.chart rubi05_03_07Rule010XPowerTimesArccotOfLinearInExpExpansion .monomialExponential true with id := "integration.rubi05_03_07Rule010XPowerTimesArccotOfLinearInExpExpansionRealArcsineCoordinate" }

def rubi05_03_07Rule010XPowerTimesArccotOfLinearInExpExpansionRealArcsineCoordinate.heads : List HeadSemantics := []

theorem rubi05_03_07Rule010XPowerTimesArccotOfLinearInExpExpansionRealArcsineCoordinate_holds_real :
    rubi05_03_07Rule010XPowerTimesArccotOfLinearInExpExpansionRealArcsineCoordinate.HoldsForAllExponentsWithHeads rubi05_03_07Rule010XPowerTimesArccotOfLinearInExpExpansionRealArcsineCoordinate.heads .real :=
  ⟨by simp [rubi05_03_07Rule010XPowerTimesArccotOfLinearInExpExpansionRealArcsineCoordinate.heads, AllHeadsHaveMeaning],
    fun E _ => RealExpansionCoordinates.holds E rubi05_03_07Rule010XPowerTimesArccotOfLinearInExpExpansion .monomialExponential true rfl rfl⟩

/-- Use a bounded real inverse-angle coordinate and retain the original factors. -/
def rubi05_03_07Rule075ArctanOfLinearTimesLogOfLinearOverLinearExpansionRealArcsineCoordinate : CalculusRule :=
  { RealExpansionCoordinates.chart rubi05_03_07Rule075ArctanOfLinearTimesLogOfLinearOverLinearExpansion .logarithmic false with id := "integration.rubi05_03_07Rule075ArctanOfLinearTimesLogOfLinearOverLinearExpansionRealArcsineCoordinate" }

def rubi05_03_07Rule075ArctanOfLinearTimesLogOfLinearOverLinearExpansionRealArcsineCoordinate.heads : List HeadSemantics := []

theorem rubi05_03_07Rule075ArctanOfLinearTimesLogOfLinearOverLinearExpansionRealArcsineCoordinate_holds_real :
    rubi05_03_07Rule075ArctanOfLinearTimesLogOfLinearOverLinearExpansionRealArcsineCoordinate.HoldsForAllExponentsWithHeads rubi05_03_07Rule075ArctanOfLinearTimesLogOfLinearOverLinearExpansionRealArcsineCoordinate.heads .real :=
  ⟨by simp [rubi05_03_07Rule075ArctanOfLinearTimesLogOfLinearOverLinearExpansionRealArcsineCoordinate.heads, AllHeadsHaveMeaning],
    fun E _ => RealExpansionCoordinates.holds E rubi05_03_07Rule075ArctanOfLinearTimesLogOfLinearOverLinearExpansion .logarithmic false rfl rfl⟩


/-- For v0=w0=0 and v1=w1=a=b=1, the logarithmic weight gives a simple zero at x=1. -/
private theorem logarithmic_example :
    HasDerivAt (fun t : ℝ => Real.arctan t * Real.log t * (1+t)⁻¹) (Real.pi/8) 1 := by
  let d := hasDerivAt_id' (1 : ℝ)
  refine (((Real.hasDerivAt_arctan 1).fun_mul (d.log (by norm_num))).fun_mul
    ((d.const_add 1).inv (by norm_num))).congr_deriv ?_
  norm_num [Real.arctan_one]
  ring

/-- The base exp(1), with affine exponent x−1, gives a nonconstant positive input to either inverse tangent. -/
private theorem exponential_argument_example : HasDerivAt (fun t : ℝ => Real.exp (t-1)) 1 1 := by
  simpa using (((hasDerivAt_id' (1 : ℝ)).sub_const 1).exp)

end OSR.Rubi
