module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_06.StatedRules043To056OfExpOfArccot
public import OSR.Rubi.Chapter05.Section05_03_06.StatedRules058To071OfExpOfArccotAndPowersOfQuadraticBinomial
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.RealPowers
import OSR.Toolkit.InverseSecantSubstitution
import OSR.Toolkit.RealInverseAngleLogParts

@[expose] public section
noncomputable section

/-! # Substitute the real reciprocal inverse tangent in weighted exponentials -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter
open scoped Topology

namespace RealArccotExponentialSubstitution

inductive Weight where | none | monomial | linear | monomialLinear | quadratic | monomialQuadratic

def add := Expr.app2 .add
def mul := Expr.app2 .mul
def div := Expr.app2 .div
def inv (v : Expr) := Expr.pow v (.int (-1))
def sq (v : Expr) := Expr.pow v (.int 2)
def a := Expr.var "a"
def m := Expr.var "m"
def n := Expr.var "n"
def x := Expr.var "x"
def back := div (inv (.app1 .tan x)) a
def arg := mul a x
def y := Expr.app1 .arctan (inv arg)
def exp (z : Expr) := Expr.app1 .exp (mul n z)
def k (z : Expr) := add (.int 1) (sq (mul a z))
def binomial (v : Expr) := Expr.pow (add (.var "c") (mul (.var "d") v)) (.var "p")
def weighted (z v : Expr) : Weight → Expr
  | .none => v
  | .monomial => mul (.pow z m) v
  | .linear => mul (binomial (inv z)) v
  | .monomialLinear => mul (mul (.pow z m) (binomial (inv z))) v
  | .quadratic => mul (binomial (inv (sq z))) v
  | .monomialQuadratic => mul (mul (.pow z m) (binomial (inv (sq z)))) v

def chart (r : CalculusRule) (w : Weight) : CalculusRule :=
  { r with
    shape := .antiderivSubst
    body := weighted x (exp y) w
    result := div (.var "I1") (.app1 .neg a)
    integrals := [("I1", mul (weighted back (exp x) w) (k back))]
    substs := [("I1", y)]
    offCutComplex := []
    description := "Use the reciprocal inverse tangent as a real coordinate without splitting powers"
    conditions := [] }

private theorem negative_one (u : ℝ) : RealPowerIsDefined u (-1) ↔ u ≠ 0 :=
  ⟨RealPowerIsDefined.ne_zero, fun h => Or.inr ⟨h, -1, by norm_num⟩⟩

open Lean.Parser.Tactic in
macro "read_arccot_exponential_substitution" loc:(location)? : tactic =>
  `(tactic| simp [chart, back, arg, y, exp, k, sq, a, m, n, x, weighted, binomial, inv,
    RealArccotExponentialSubstitution.add, RealArccotExponentialSubstitution.mul,
    RealArccotExponentialSubstitution.div, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue,
    DefinedWithPowers, evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real,
    Function.update, pow_defined_iff_real, realWithHeads_pow, Real.rpow_two, Real.rpow_neg_one,
    intValue_real_two, intValue_real_neg_one, negative_one, -mul_eq_zero, -mul_inv_rev, -inv_pow] $[$loc]?)

private theorem cot_arctan_inv (z : ℝ) : Real.cot (Real.arctan z⁻¹) = z := by
  rw [Real.cot_eq_cos_div_sin, ← inv_div (Real.sin _) (Real.cos _), ← Real.tan_eq_sin_div_cos,
    Real.tan_arctan, inv_inv]

private theorem holds (E : HeadInterpretation ℝ) (r : CalculusRule) (w : Weight)
    (hx : r.x = "x") :
    (chart r w).HoldsForIntegrandWithPowers (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) (chart r w).body := by
  let L := InterpretationLaws.realWithHeads E
  cases w
  all_goals
    simp only [CalculusRule.HoldsForIntegrandWithPowers, chart, hx]
    refine L.substitution_open_map_near nonzeroDerivativeMapsAreOpen_real ?_
    intro env _
    let y v := Real.arctan (env "a"*v)⁻¹
    let C := -env "a"
    let K v := 1+(env "a"*v)^2
    refine ⟨y, (fun v => C/K v), (fun _ => C⁻¹), ?_, ?_, ?_⟩
    · intro v; read_arccot_exponential_substitution; rfl
    · intro v q
      read_arccot_exponential_substitution
      simp [C, div_eq_mul_inv, mul_comm]
    · intro v hF _
      read_arccot_exponential_substitution at hF ⊢
      have hz : env "a" * v ≠ 0 := by tauto
      have ha : env "a" ≠ 0 := left_ne_zero_of_mul hz
      have ht : v ≠ 0 := right_ne_zero_of_mul hz
      have hC : C ≠ 0 := neg_ne_zero.mpr ha
      have hk : K v ≠ 0 := by dsimp [K]; positivity
      have hcos := (Real.cos_arctan_pos (env "a"*v)⁻¹).ne'
      have htan : (env "a"*v)⁻¹ ≠ 0 := inv_ne_zero hz
      have hback : env "a"*v / env "a" = v := by field_simp
      have hrec : env "a" / (env "a"*v) = v⁻¹ := by field_simp
      simp only [y, hrec, cot_arctan_inv, Real.tan_arctan, inv_inv, hback, htan, hcos, ha, hz, ht, not_false_eq_true,
        pow_ne_zero 2 ht, true_and, and_true] at hF ⊢
      refine ⟨hasDerivAt_scaled_arccot hz, ⟨hC,hk⟩, hasDerivAt_const _ _, ?_⟩
      repeat' apply And.intro
      all_goals first | exact hF | exact hF.1 | exact hF.2 | (dsimp [C, K]; field_simp)

end RealArccotExponentialSubstitution

/-- Use the real reciprocal inverse tangent as the coordinate, keeping every power intact. -/
def rubi05_03_06Rule044ExpOfArccotSubstitutionRealAngleCoordinate : CalculusRule :=
  { RealArccotExponentialSubstitution.chart rubi05_03_06Rule044ExpOfArccotSubstitution .none with id := "integration.rubi05_03_06Rule044ExpOfArccotSubstitutionRealAngleCoordinate" }

def rubi05_03_06Rule044ExpOfArccotSubstitutionRealAngleCoordinate.heads : List HeadSemantics := []

theorem rubi05_03_06Rule044ExpOfArccotSubstitutionRealAngleCoordinate_holds_real :
    rubi05_03_06Rule044ExpOfArccotSubstitutionRealAngleCoordinate.HoldsForAllExponentsWithHeads rubi05_03_06Rule044ExpOfArccotSubstitutionRealAngleCoordinate.heads .real :=
  ⟨by simp [rubi05_03_06Rule044ExpOfArccotSubstitutionRealAngleCoordinate.heads, AllHeadsHaveMeaning],
    fun E _ => RealArccotExponentialSubstitution.holds E rubi05_03_06Rule044ExpOfArccotSubstitution .none rfl⟩

/-- Use the real reciprocal inverse tangent as the coordinate, keeping every power intact. -/
def rubi05_03_06Rule045XPowerTimesExpOfArccotSubstitutionRealAngleCoordinate : CalculusRule :=
  { RealArccotExponentialSubstitution.chart rubi05_03_06Rule045XPowerTimesExpOfArccotSubstitution .monomial with id := "integration.rubi05_03_06Rule045XPowerTimesExpOfArccotSubstitutionRealAngleCoordinate" }

def rubi05_03_06Rule045XPowerTimesExpOfArccotSubstitutionRealAngleCoordinate.heads : List HeadSemantics := []

theorem rubi05_03_06Rule045XPowerTimesExpOfArccotSubstitutionRealAngleCoordinate_holds_real :
    rubi05_03_06Rule045XPowerTimesExpOfArccotSubstitutionRealAngleCoordinate.HoldsForAllExponentsWithHeads rubi05_03_06Rule045XPowerTimesExpOfArccotSubstitutionRealAngleCoordinate.heads .real :=
  ⟨by simp [rubi05_03_06Rule045XPowerTimesExpOfArccotSubstitutionRealAngleCoordinate.heads, AllHeadsHaveMeaning],
    fun E _ => RealArccotExponentialSubstitution.holds E rubi05_03_06Rule045XPowerTimesExpOfArccotSubstitution .monomial rfl⟩

/-- Use the real reciprocal inverse tangent as the coordinate, keeping every power intact. -/
def rubi05_03_06Rule046ExpOfArccotSubstitutionRealAngleCoordinate : CalculusRule :=
  { RealArccotExponentialSubstitution.chart rubi05_03_06Rule046ExpOfArccotSubstitution .none with id := "integration.rubi05_03_06Rule046ExpOfArccotSubstitutionRealAngleCoordinate" }

def rubi05_03_06Rule046ExpOfArccotSubstitutionRealAngleCoordinate.heads : List HeadSemantics := []

theorem rubi05_03_06Rule046ExpOfArccotSubstitutionRealAngleCoordinate_holds_real :
    rubi05_03_06Rule046ExpOfArccotSubstitutionRealAngleCoordinate.HoldsForAllExponentsWithHeads rubi05_03_06Rule046ExpOfArccotSubstitutionRealAngleCoordinate.heads .real :=
  ⟨by simp [rubi05_03_06Rule046ExpOfArccotSubstitutionRealAngleCoordinate.heads, AllHeadsHaveMeaning],
    fun E _ => RealArccotExponentialSubstitution.holds E rubi05_03_06Rule046ExpOfArccotSubstitution .none rfl⟩

/-- Use the real reciprocal inverse tangent as the coordinate, keeping every power intact. -/
def rubi05_03_06Rule047XPowerTimesExpOfArccotSubstitutionRealAngleCoordinate : CalculusRule :=
  { RealArccotExponentialSubstitution.chart rubi05_03_06Rule047XPowerTimesExpOfArccotSubstitution .monomial with id := "integration.rubi05_03_06Rule047XPowerTimesExpOfArccotSubstitutionRealAngleCoordinate" }

def rubi05_03_06Rule047XPowerTimesExpOfArccotSubstitutionRealAngleCoordinate.heads : List HeadSemantics := []

theorem rubi05_03_06Rule047XPowerTimesExpOfArccotSubstitutionRealAngleCoordinate_holds_real :
    rubi05_03_06Rule047XPowerTimesExpOfArccotSubstitutionRealAngleCoordinate.HoldsForAllExponentsWithHeads rubi05_03_06Rule047XPowerTimesExpOfArccotSubstitutionRealAngleCoordinate.heads .real :=
  ⟨by simp [rubi05_03_06Rule047XPowerTimesExpOfArccotSubstitutionRealAngleCoordinate.heads, AllHeadsHaveMeaning],
    fun E _ => RealArccotExponentialSubstitution.holds E rubi05_03_06Rule047XPowerTimesExpOfArccotSubstitution .monomial rfl⟩

/-- Use the real reciprocal inverse tangent as the coordinate, keeping every power intact. -/
def rubi05_03_06Rule048XPowerTimesExpOfArccotSubstitutionRealAngleCoordinate : CalculusRule :=
  { RealArccotExponentialSubstitution.chart rubi05_03_06Rule048XPowerTimesExpOfArccotSubstitution .monomial with id := "integration.rubi05_03_06Rule048XPowerTimesExpOfArccotSubstitutionRealAngleCoordinate" }

def rubi05_03_06Rule048XPowerTimesExpOfArccotSubstitutionRealAngleCoordinate.heads : List HeadSemantics := []

theorem rubi05_03_06Rule048XPowerTimesExpOfArccotSubstitutionRealAngleCoordinate_holds_real :
    rubi05_03_06Rule048XPowerTimesExpOfArccotSubstitutionRealAngleCoordinate.HoldsForAllExponentsWithHeads rubi05_03_06Rule048XPowerTimesExpOfArccotSubstitutionRealAngleCoordinate.heads .real :=
  ⟨by simp [rubi05_03_06Rule048XPowerTimesExpOfArccotSubstitutionRealAngleCoordinate.heads, AllHeadsHaveMeaning],
    fun E _ => RealArccotExponentialSubstitution.holds E rubi05_03_06Rule048XPowerTimesExpOfArccotSubstitution .monomial rfl⟩

/-- Use the real reciprocal inverse tangent as the coordinate, keeping every power intact. -/
def rubi05_03_06Rule049XPowerTimesExpOfArccotSubstitutionRealAngleCoordinate : CalculusRule :=
  { RealArccotExponentialSubstitution.chart rubi05_03_06Rule049XPowerTimesExpOfArccotSubstitution .monomial with id := "integration.rubi05_03_06Rule049XPowerTimesExpOfArccotSubstitutionRealAngleCoordinate" }

def rubi05_03_06Rule049XPowerTimesExpOfArccotSubstitutionRealAngleCoordinate.heads : List HeadSemantics := []

theorem rubi05_03_06Rule049XPowerTimesExpOfArccotSubstitutionRealAngleCoordinate_holds_real :
    rubi05_03_06Rule049XPowerTimesExpOfArccotSubstitutionRealAngleCoordinate.HoldsForAllExponentsWithHeads rubi05_03_06Rule049XPowerTimesExpOfArccotSubstitutionRealAngleCoordinate.heads .real :=
  ⟨by simp [rubi05_03_06Rule049XPowerTimesExpOfArccotSubstitutionRealAngleCoordinate.heads, AllHeadsHaveMeaning],
    fun E _ => RealArccotExponentialSubstitution.holds E rubi05_03_06Rule049XPowerTimesExpOfArccotSubstitution .monomial rfl⟩

/-- Use the real reciprocal inverse tangent as the coordinate, keeping every power intact. -/
def rubi05_03_06Rule052BinomialPowerTimesExpOfArccotSubstitutionRealAngleCoordinate : CalculusRule :=
  { RealArccotExponentialSubstitution.chart rubi05_03_06Rule052BinomialPowerTimesExpOfArccotSubstitution .linear with id := "integration.rubi05_03_06Rule052BinomialPowerTimesExpOfArccotSubstitutionRealAngleCoordinate" }

def rubi05_03_06Rule052BinomialPowerTimesExpOfArccotSubstitutionRealAngleCoordinate.heads : List HeadSemantics := []

theorem rubi05_03_06Rule052BinomialPowerTimesExpOfArccotSubstitutionRealAngleCoordinate_holds_real :
    rubi05_03_06Rule052BinomialPowerTimesExpOfArccotSubstitutionRealAngleCoordinate.HoldsForAllExponentsWithHeads rubi05_03_06Rule052BinomialPowerTimesExpOfArccotSubstitutionRealAngleCoordinate.heads .real :=
  ⟨by simp [rubi05_03_06Rule052BinomialPowerTimesExpOfArccotSubstitutionRealAngleCoordinate.heads, AllHeadsHaveMeaning],
    fun E _ => RealArccotExponentialSubstitution.holds E rubi05_03_06Rule052BinomialPowerTimesExpOfArccotSubstitution .linear rfl⟩

/-- Use the real reciprocal inverse tangent as the coordinate, keeping every power intact. -/
def rubi05_03_06Rule053XPowerTimesBinomialPowerTimesExpOfArccotSubstitutionRealAngleCoordinate : CalculusRule :=
  { RealArccotExponentialSubstitution.chart rubi05_03_06Rule053XPowerTimesBinomialPowerTimesExpOfArccotSubstitution .monomialLinear with id := "integration.rubi05_03_06Rule053XPowerTimesBinomialPowerTimesExpOfArccotSubstitutionRealAngleCoordinate" }

def rubi05_03_06Rule053XPowerTimesBinomialPowerTimesExpOfArccotSubstitutionRealAngleCoordinate.heads : List HeadSemantics := []

theorem rubi05_03_06Rule053XPowerTimesBinomialPowerTimesExpOfArccotSubstitutionRealAngleCoordinate_holds_real :
    rubi05_03_06Rule053XPowerTimesBinomialPowerTimesExpOfArccotSubstitutionRealAngleCoordinate.HoldsForAllExponentsWithHeads rubi05_03_06Rule053XPowerTimesBinomialPowerTimesExpOfArccotSubstitutionRealAngleCoordinate.heads .real :=
  ⟨by simp [rubi05_03_06Rule053XPowerTimesBinomialPowerTimesExpOfArccotSubstitutionRealAngleCoordinate.heads, AllHeadsHaveMeaning],
    fun E _ => RealArccotExponentialSubstitution.holds E rubi05_03_06Rule053XPowerTimesBinomialPowerTimesExpOfArccotSubstitution .monomialLinear rfl⟩

/-- Use the real reciprocal inverse tangent as the coordinate, keeping every power intact. -/
def rubi05_03_06Rule055XPowerTimesBinomialPowerTimesExpOfArccotSubstitutionRealAngleCoordinate : CalculusRule :=
  { RealArccotExponentialSubstitution.chart rubi05_03_06Rule055XPowerTimesBinomialPowerTimesExpOfArccotSubstitution .monomialLinear with id := "integration.rubi05_03_06Rule055XPowerTimesBinomialPowerTimesExpOfArccotSubstitutionRealAngleCoordinate" }

def rubi05_03_06Rule055XPowerTimesBinomialPowerTimesExpOfArccotSubstitutionRealAngleCoordinate.heads : List HeadSemantics := []

theorem rubi05_03_06Rule055XPowerTimesBinomialPowerTimesExpOfArccotSubstitutionRealAngleCoordinate_holds_real :
    rubi05_03_06Rule055XPowerTimesBinomialPowerTimesExpOfArccotSubstitutionRealAngleCoordinate.HoldsForAllExponentsWithHeads rubi05_03_06Rule055XPowerTimesBinomialPowerTimesExpOfArccotSubstitutionRealAngleCoordinate.heads .real :=
  ⟨by simp [rubi05_03_06Rule055XPowerTimesBinomialPowerTimesExpOfArccotSubstitutionRealAngleCoordinate.heads, AllHeadsHaveMeaning],
    fun E _ => RealArccotExponentialSubstitution.holds E rubi05_03_06Rule055XPowerTimesBinomialPowerTimesExpOfArccotSubstitution .monomialLinear rfl⟩

/-- Use the real reciprocal inverse tangent as the coordinate, keeping every power intact. -/
def rubi05_03_06Rule068BinomialPowerTimesExpOfArccotSubstitutionRealAngleCoordinate : CalculusRule :=
  { RealArccotExponentialSubstitution.chart rubi05_03_06Rule068BinomialPowerTimesExpOfArccotSubstitution .quadratic with id := "integration.rubi05_03_06Rule068BinomialPowerTimesExpOfArccotSubstitutionRealAngleCoordinate" }

def rubi05_03_06Rule068BinomialPowerTimesExpOfArccotSubstitutionRealAngleCoordinate.heads : List HeadSemantics := []

theorem rubi05_03_06Rule068BinomialPowerTimesExpOfArccotSubstitutionRealAngleCoordinate_holds_real :
    rubi05_03_06Rule068BinomialPowerTimesExpOfArccotSubstitutionRealAngleCoordinate.HoldsForAllExponentsWithHeads rubi05_03_06Rule068BinomialPowerTimesExpOfArccotSubstitutionRealAngleCoordinate.heads .real :=
  ⟨by simp [rubi05_03_06Rule068BinomialPowerTimesExpOfArccotSubstitutionRealAngleCoordinate.heads, AllHeadsHaveMeaning],
    fun E _ => RealArccotExponentialSubstitution.holds E rubi05_03_06Rule068BinomialPowerTimesExpOfArccotSubstitution .quadratic rfl⟩

/-- Use the real reciprocal inverse tangent as the coordinate, keeping every power intact. -/
def rubi05_03_06Rule069XPowerTimesBinomialPowerTimesExpOfArccotSubstitutionRealAngleCoordinate : CalculusRule :=
  { RealArccotExponentialSubstitution.chart rubi05_03_06Rule069XPowerTimesBinomialPowerTimesExpOfArccotSubstitution .monomialQuadratic with id := "integration.rubi05_03_06Rule069XPowerTimesBinomialPowerTimesExpOfArccotSubstitutionRealAngleCoordinate" }

def rubi05_03_06Rule069XPowerTimesBinomialPowerTimesExpOfArccotSubstitutionRealAngleCoordinate.heads : List HeadSemantics := []

theorem rubi05_03_06Rule069XPowerTimesBinomialPowerTimesExpOfArccotSubstitutionRealAngleCoordinate_holds_real :
    rubi05_03_06Rule069XPowerTimesBinomialPowerTimesExpOfArccotSubstitutionRealAngleCoordinate.HoldsForAllExponentsWithHeads rubi05_03_06Rule069XPowerTimesBinomialPowerTimesExpOfArccotSubstitutionRealAngleCoordinate.heads .real :=
  ⟨by simp [rubi05_03_06Rule069XPowerTimesBinomialPowerTimesExpOfArccotSubstitutionRealAngleCoordinate.heads, AllHeadsHaveMeaning],
    fun E _ => RealArccotExponentialSubstitution.holds E rubi05_03_06Rule069XPowerTimesBinomialPowerTimesExpOfArccotSubstitution .monomialQuadratic rfl⟩

/-- Use the real reciprocal inverse tangent as the coordinate, keeping every power intact. -/
def rubi05_03_06Rule070XPowerTimesBinomialPowerTimesExpOfArccotSubstitutionRealAngleCoordinate : CalculusRule :=
  { RealArccotExponentialSubstitution.chart rubi05_03_06Rule070XPowerTimesBinomialPowerTimesExpOfArccotSubstitution .monomialQuadratic with id := "integration.rubi05_03_06Rule070XPowerTimesBinomialPowerTimesExpOfArccotSubstitutionRealAngleCoordinate" }

def rubi05_03_06Rule070XPowerTimesBinomialPowerTimesExpOfArccotSubstitutionRealAngleCoordinate.heads : List HeadSemantics := []

theorem rubi05_03_06Rule070XPowerTimesBinomialPowerTimesExpOfArccotSubstitutionRealAngleCoordinate_holds_real :
    rubi05_03_06Rule070XPowerTimesBinomialPowerTimesExpOfArccotSubstitutionRealAngleCoordinate.HoldsForAllExponentsWithHeads rubi05_03_06Rule070XPowerTimesBinomialPowerTimesExpOfArccotSubstitutionRealAngleCoordinate.heads .real :=
  ⟨by simp [rubi05_03_06Rule070XPowerTimesBinomialPowerTimesExpOfArccotSubstitutionRealAngleCoordinate.heads, AllHeadsHaveMeaning],
    fun E _ => RealArccotExponentialSubstitution.holds E rubi05_03_06Rule070XPowerTimesBinomialPowerTimesExpOfArccotSubstitution .monomialQuadratic rfl⟩


/-- The scaled arccot exponential can be paired with any positive weight at x=1. -/
private theorem reciprocal_product_example {g : ℝ → ℝ} {G : ℝ} (hg : HasDerivAt g G 1)
    (hne : G ≠ g 1/2) :
    ∃ v : ℝ, v ≠ 0 ∧ HasDerivAt (fun t : ℝ => g t * Real.exp (Real.arctan t⁻¹)) v 1 := by
  have h := (hasDerivAt_scaled_arccot (c := 1) (t := 1) (by norm_num)).exp
  simp only [one_mul] at h
  refine ⟨(G-g 1/2)*Real.exp (Real.pi/4), mul_ne_zero (sub_ne_zero.mpr hne) (Real.exp_ne_zero _), ?_⟩
  exact (hg.fun_mul h).congr_deriv (by norm_num [Real.arctan_one, div_eq_mul_inv]; ring)

end OSR.Rubi
