module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_01_06.StatedRules001To016
public import OSR.Rubi.Chapter07.Section07_01_06.StatedRules005To009
public import OSR.Rubi.Chapter07.Section07_01_06.StatedRules007To010
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.RealPowers
import OSR.Toolkit.RealRootSigns

@[expose] public section
noncomputable section

/-! # A positive algebraic coordinate for a real arcsinh of a quadratic -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter
open scoped Topology

namespace RealArcsinhLogCoordinates

inductive Form where | root | power | reciprocal | inverseRoot | inverseThreeHalves | inverseSquare

def mul := Expr.app2 .mul
def add := Expr.app2 .add
def inv (v : Expr) := Expr.pow v (.int (-1))
def sq (v : Expr) := Expr.pow v (.int 2)
def root (v : Expr) := Expr.app2 .root v (.int 2)
def q := add (.var "c") (mul (.var "d") (sq (.var "x")))
def coord := add q (root (add (.int 1) (sq q)))
def affine (u : Expr) := add (.var "a") (mul (.var "b") u)
def shape (u : Expr) : Form → Expr
  | .root => root u
  | .power => .pow u (.var "n")
  | .reciprocal => inv u
  | .inverseRoot => inv (root u)
  | .inverseThreeHalves => inv (.pow u (mul (.int 3) (inv (.int 2))))
  | .inverseSquare => inv (sq u)
def chart (r : CalculusRule) (k : Form) : CalculusRule :=
  { r with
    shape := .antiderivRec
    body := shape (affine (.app1 .arcsinh q)) k
    result := .var "I1"
    integrals := [("I1", shape (affine (.app1 .ln coord)) k)]
    offCutComplex := []
    description := "Replace the inverse hyperbolic sine by a logarithm of a positive algebraic expression"
    conditions := [] }

private theorem domain (v : ℝ) : 0 ≤ 1+v^2 ∧ 0 < v+√(1+v^2) := by
  have h : 0 ≤ 1+v^2 := by positivity
  refine ⟨h,?_⟩
  have hs := Real.sq_sqrt h
  have hr := Real.sqrt_nonneg (1+v^2)
  by_contra! hn
  nlinarith

private theorem holds (E : HeadInterpretation ℝ) (r : CalculusRule) (k : Form) (hx : r.x = "x") :
    (chart r k).HoldsForIntegrandWithPowers (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) (chart r k).body := by
  simp only [CalculusRule.HoldsForIntegrandWithPowers, chart, hx]
  cases k <;> intro env _ t hF
  all_goals
    simp [shape, affine, q, sq, root, inv, coord, RealArcsinhLogCoordinates.mul, RealArcsinhLogCoordinates.add,
      DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, Function.update,
      FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, pow_defined_iff_real, realWithHeads_pow,
      Real.rpow_two, Real.rpow_neg_one, intValue_real_two, intValue_real_neg_one, real_root_two,
      real_root_defined_two, Real.arsinh] at hF ⊢
    have h := Filter.Eventually.of_forall (fun v : ℝ => domain (env "c"+env "d"*v^2)) (f := 𝓝 t)
    have hr := h.mono fun _ hv => hv.1
    have hl := h.mono fun _ hv => hv.2
    tauto

end RealArcsinhLogCoordinates
/-- Keep the original power, replacing the inverse hyperbolic sine by a real logarithm. -/
def rubi07_01_06Rule005SqrtOfLinearInArcsinhOfQuadraticBinomialClosedFormRealLogCoordinate : CalculusRule :=
  { RealArcsinhLogCoordinates.chart rubi07_01_06Rule005SqrtOfLinearInArcsinhOfQuadraticBinomialClosedForm .root with id := "integration.rubi07_01_06Rule005SqrtOfLinearInArcsinhOfQuadraticBinomialClosedFormRealLogCoordinate" }

def rubi07_01_06Rule005SqrtOfLinearInArcsinhOfQuadraticBinomialClosedFormRealLogCoordinate.heads : List HeadSemantics := []

theorem rubi07_01_06Rule005SqrtOfLinearInArcsinhOfQuadraticBinomialClosedFormRealLogCoordinate_holds_real :
    rubi07_01_06Rule005SqrtOfLinearInArcsinhOfQuadraticBinomialClosedFormRealLogCoordinate.HoldsForAllExponentsWithHeads rubi07_01_06Rule005SqrtOfLinearInArcsinhOfQuadraticBinomialClosedFormRealLogCoordinate.heads .real :=
  ⟨by simp [rubi07_01_06Rule005SqrtOfLinearInArcsinhOfQuadraticBinomialClosedFormRealLogCoordinate.heads, AllHeadsHaveMeaning],
    fun E _ => RealArcsinhLogCoordinates.holds E rubi07_01_06Rule005SqrtOfLinearInArcsinhOfQuadraticBinomialClosedForm .root rfl⟩

/-- Keep the original power, replacing the inverse hyperbolic sine by a real logarithm. -/
def rubi07_01_06Rule006PowerOfLinearInArcsinhOfQuadraticBinomialReductionRealLogCoordinate : CalculusRule :=
  { RealArcsinhLogCoordinates.chart rubi07_01_06Rule006PowerOfLinearInArcsinhOfQuadraticBinomialReduction .power with id := "integration.rubi07_01_06Rule006PowerOfLinearInArcsinhOfQuadraticBinomialReductionRealLogCoordinate" }

def rubi07_01_06Rule006PowerOfLinearInArcsinhOfQuadraticBinomialReductionRealLogCoordinate.heads : List HeadSemantics := []

theorem rubi07_01_06Rule006PowerOfLinearInArcsinhOfQuadraticBinomialReductionRealLogCoordinate_holds_real :
    rubi07_01_06Rule006PowerOfLinearInArcsinhOfQuadraticBinomialReductionRealLogCoordinate.HoldsForAllExponentsWithHeads rubi07_01_06Rule006PowerOfLinearInArcsinhOfQuadraticBinomialReductionRealLogCoordinate.heads .real :=
  ⟨by simp [rubi07_01_06Rule006PowerOfLinearInArcsinhOfQuadraticBinomialReductionRealLogCoordinate.heads, AllHeadsHaveMeaning],
    fun E _ => RealArcsinhLogCoordinates.holds E rubi07_01_06Rule006PowerOfLinearInArcsinhOfQuadraticBinomialReduction .power rfl⟩

/-- Keep the original power, replacing the inverse hyperbolic sine by a real logarithm. -/
def rubi07_01_06Rule007OneOverLinearInArcsinhOfQuadraticBinomialClosedFormRealLogCoordinate : CalculusRule :=
  { RealArcsinhLogCoordinates.chart rubi07_01_06Rule007OneOverLinearInArcsinhOfQuadraticBinomialClosedForm .reciprocal with id := "integration.rubi07_01_06Rule007OneOverLinearInArcsinhOfQuadraticBinomialClosedFormRealLogCoordinate" }

def rubi07_01_06Rule007OneOverLinearInArcsinhOfQuadraticBinomialClosedFormRealLogCoordinate.heads : List HeadSemantics := []

theorem rubi07_01_06Rule007OneOverLinearInArcsinhOfQuadraticBinomialClosedFormRealLogCoordinate_holds_real :
    rubi07_01_06Rule007OneOverLinearInArcsinhOfQuadraticBinomialClosedFormRealLogCoordinate.HoldsForAllExponentsWithHeads rubi07_01_06Rule007OneOverLinearInArcsinhOfQuadraticBinomialClosedFormRealLogCoordinate.heads .real :=
  ⟨by simp [rubi07_01_06Rule007OneOverLinearInArcsinhOfQuadraticBinomialClosedFormRealLogCoordinate.heads, AllHeadsHaveMeaning],
    fun E _ => RealArcsinhLogCoordinates.holds E rubi07_01_06Rule007OneOverLinearInArcsinhOfQuadraticBinomialClosedForm .reciprocal rfl⟩

/-- Keep the original power, replacing the inverse hyperbolic sine by a real logarithm. -/
def rubi07_01_06Rule008OneOverSqrtOfLinearInArcsinhOfQuadraticBinomialClosedFormRealLogCoordinate : CalculusRule :=
  { RealArcsinhLogCoordinates.chart rubi07_01_06Rule008OneOverSqrtOfLinearInArcsinhOfQuadraticBinomialClosedForm .inverseRoot with id := "integration.rubi07_01_06Rule008OneOverSqrtOfLinearInArcsinhOfQuadraticBinomialClosedFormRealLogCoordinate" }

def rubi07_01_06Rule008OneOverSqrtOfLinearInArcsinhOfQuadraticBinomialClosedFormRealLogCoordinate.heads : List HeadSemantics := []

theorem rubi07_01_06Rule008OneOverSqrtOfLinearInArcsinhOfQuadraticBinomialClosedFormRealLogCoordinate_holds_real :
    rubi07_01_06Rule008OneOverSqrtOfLinearInArcsinhOfQuadraticBinomialClosedFormRealLogCoordinate.HoldsForAllExponentsWithHeads rubi07_01_06Rule008OneOverSqrtOfLinearInArcsinhOfQuadraticBinomialClosedFormRealLogCoordinate.heads .real :=
  ⟨by simp [rubi07_01_06Rule008OneOverSqrtOfLinearInArcsinhOfQuadraticBinomialClosedFormRealLogCoordinate.heads, AllHeadsHaveMeaning],
    fun E _ => RealArcsinhLogCoordinates.holds E rubi07_01_06Rule008OneOverSqrtOfLinearInArcsinhOfQuadraticBinomialClosedForm .inverseRoot rfl⟩

/-- Keep the original power, replacing the inverse hyperbolic sine by a real logarithm. -/
def rubi07_01_06Rule009OneOverThreeHalvesPowerOfLinearInArcsinhOfQuadraticBinomialClosedFormRealLogCoordinate : CalculusRule :=
  { RealArcsinhLogCoordinates.chart rubi07_01_06Rule009OneOverThreeHalvesPowerOfLinearInArcsinhOfQuadraticBinomialClosedForm .inverseThreeHalves with id := "integration.rubi07_01_06Rule009OneOverThreeHalvesPowerOfLinearInArcsinhOfQuadraticBinomialClosedFormRealLogCoordinate" }

def rubi07_01_06Rule009OneOverThreeHalvesPowerOfLinearInArcsinhOfQuadraticBinomialClosedFormRealLogCoordinate.heads : List HeadSemantics := []

theorem rubi07_01_06Rule009OneOverThreeHalvesPowerOfLinearInArcsinhOfQuadraticBinomialClosedFormRealLogCoordinate_holds_real :
    rubi07_01_06Rule009OneOverThreeHalvesPowerOfLinearInArcsinhOfQuadraticBinomialClosedFormRealLogCoordinate.HoldsForAllExponentsWithHeads rubi07_01_06Rule009OneOverThreeHalvesPowerOfLinearInArcsinhOfQuadraticBinomialClosedFormRealLogCoordinate.heads .real :=
  ⟨by simp [rubi07_01_06Rule009OneOverThreeHalvesPowerOfLinearInArcsinhOfQuadraticBinomialClosedFormRealLogCoordinate.heads, AllHeadsHaveMeaning],
    fun E _ => RealArcsinhLogCoordinates.holds E rubi07_01_06Rule009OneOverThreeHalvesPowerOfLinearInArcsinhOfQuadraticBinomialClosedForm .inverseThreeHalves rfl⟩

/-- Keep the original power, replacing the inverse hyperbolic sine by a real logarithm. -/
def rubi07_01_06Rule010OneOverSquareOfLinearInArcsinhOfQuadraticBinomialClosedFormRealLogCoordinate : CalculusRule :=
  { RealArcsinhLogCoordinates.chart rubi07_01_06Rule010OneOverSquareOfLinearInArcsinhOfQuadraticBinomialClosedForm .inverseSquare with id := "integration.rubi07_01_06Rule010OneOverSquareOfLinearInArcsinhOfQuadraticBinomialClosedFormRealLogCoordinate" }

def rubi07_01_06Rule010OneOverSquareOfLinearInArcsinhOfQuadraticBinomialClosedFormRealLogCoordinate.heads : List HeadSemantics := []

theorem rubi07_01_06Rule010OneOverSquareOfLinearInArcsinhOfQuadraticBinomialClosedFormRealLogCoordinate_holds_real :
    rubi07_01_06Rule010OneOverSquareOfLinearInArcsinhOfQuadraticBinomialClosedFormRealLogCoordinate.HoldsForAllExponentsWithHeads rubi07_01_06Rule010OneOverSquareOfLinearInArcsinhOfQuadraticBinomialClosedFormRealLogCoordinate.heads .real :=
  ⟨by simp [rubi07_01_06Rule010OneOverSquareOfLinearInArcsinhOfQuadraticBinomialClosedFormRealLogCoordinate.heads, AllHeadsHaveMeaning],
    fun E _ => RealArcsinhLogCoordinates.holds E rubi07_01_06Rule010OneOverSquareOfLinearInArcsinhOfQuadraticBinomialClosedForm .inverseSquare rfl⟩

/-- Keep the original power, replacing the inverse hyperbolic sine by a real logarithm. -/
def rubi07_01_06Rule011PowerOfLinearInArcsinhOfQuadraticBinomialReductionRealLogCoordinate : CalculusRule :=
  { RealArcsinhLogCoordinates.chart rubi07_01_06Rule011PowerOfLinearInArcsinhOfQuadraticBinomialReduction .power with id := "integration.rubi07_01_06Rule011PowerOfLinearInArcsinhOfQuadraticBinomialReductionRealLogCoordinate" }

def rubi07_01_06Rule011PowerOfLinearInArcsinhOfQuadraticBinomialReductionRealLogCoordinate.heads : List HeadSemantics := []

theorem rubi07_01_06Rule011PowerOfLinearInArcsinhOfQuadraticBinomialReductionRealLogCoordinate_holds_real :
    rubi07_01_06Rule011PowerOfLinearInArcsinhOfQuadraticBinomialReductionRealLogCoordinate.HoldsForAllExponentsWithHeads rubi07_01_06Rule011PowerOfLinearInArcsinhOfQuadraticBinomialReductionRealLogCoordinate.heads .real :=
  ⟨by simp [rubi07_01_06Rule011PowerOfLinearInArcsinhOfQuadraticBinomialReductionRealLogCoordinate.heads, AllHeadsHaveMeaning],
    fun E _ => RealArcsinhLogCoordinates.holds E rubi07_01_06Rule011PowerOfLinearInArcsinhOfQuadraticBinomialReduction .power rfl⟩

end OSR.Rubi
