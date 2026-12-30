module

public import OSR.Rubi.Chapter01.Section01_02_03_06.ProofsReciprocalSubstitutionWithZeroPolynomial
import OSR.FractionalPower.WithExt

@[expose] public section

/-! # Invert the coordinate without extracting powers or polynomial degree

The reciprocal map has the same value on both sides of the usual cut, as a
rational map. Evaluating the unchanged source factors at its inverse keeps
all power branches. Multiplying only by the rational Jacobian uses neither
a degree of the zero polynomial nor a power of the new variable to a
noninteger exponent.
-/

namespace OSR.Rubi.ReciprocalPolynomialWithoutDegree
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
open ReciprocalSubstitutionWithZeroPolynomial (parent asPrinted originalHeads)

abbrev v := Expr.var
abbrev z := Expr.int
abbrev add := Expr.app2 .add
abbrev mul := Expr.app2 .mul
abbrev div := Expr.app2 .div
abbrev x := v "x"
abbrev atInverse := div (z 1) x
abbrev coordinate := Expr.pow x (z (-1))

/-- Keep the power bases in their original order with the inverse argument.
In particular, `(d/u)^m` is not implemented as `d^m * u^(-m)`. -/
abbrev bodyAt (weighted : Bool) (U : Expr) :=
  let V := if weighted then mul (v "d") U else U
  mul (mul (.pow V (v "m")) (.fn "Pq" (.args [U])))
    (.pow (add (add (v "a") (mul (v "b") (.pow U (v "n"))))
      (mul (v "c") (.pow U (v "n2")))) (v "p"))

abbrev residual (weighted : Bool) := div (bodyAt weighted atInverse) (mul x x)

/-- Use `y=1/x`, `H(y)=F(1/y)/y²`, and result `-∫ H(y)dy`. All conditions
are supplied intrinsically by the source domain, so this variant has no
`written` condition row. -/
def reciprocalRule (weighted : Bool) : CalculusRule := { parent weighted with
  id := (parent weighted).id ++ "ByReciprocalWithoutDegree"
  conditions := []
  result := mul (z (-1)) (v "I1")
  integrals := [("I1", residual weighted)]
  substs := [("I1", coordinate)]
  offCutReal := []
  offCutComplex := []
  excluded := [] }

section Proof
variable {K : Type} [NontriviallyNormedField K]
variable {I : FieldInterpretation K} {polynomialExpr : PowerExtension I}

private theorem body_is (weighted : Bool) : (parent weighted).body = bodyAt weighted x := by
  cases weighted <;> rfl

private theorem source_ne (L : PowerDerivativeLaws I polynomialExpr) (weighted : Bool) (env : String → K) (u : K)
    (hF : DefinedWithPowers I polynomialExpr (Function.update env "x" u) (bodyAt weighted x)) : u ≠ 0 := by
  exact L.ne_zero_of_variable_pow_occurs (f := bodyAt weighted x) "n" (by cases weighted <;> decide) hF

/-- At reciprocal coordinates, evaluation and definedness reduce to the
same unmodified source factors. The only new operation is division by the
square of a nonzero coordinate. -/
theorem body_at_inverse (weighted : Bool) {env : String → K} {u : K} (hu : u ≠ 0)
    (hF : DefinedWithPowers I polynomialExpr (Function.update env "x" u) (bodyAt weighted x)) :
    EqualValuesUpToFactor I polynomialExpr (u^2)⁻¹ (Function.update env "x" u)
      (Function.update env "x" u⁻¹) (bodyAt weighted x) (residual weighted) := by
  intro _
  have hinv : u⁻¹ ≠ 0 := inv_ne_zero hu
  constructor
  · refine ⟨?_, ⟨trivial, trivial⟩, mul_ne_zero hinv hinv⟩
    cases weighted <;>
      simpa [bodyAt, atInverse, x, v, z, add, mul, div, DefinedWithPowers,
        DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers,
        Expr.closed, hinv] using hF
  · have he : evalWithPowers I polynomialExpr (Function.update env "x" u⁻¹) (bodyAt weighted atInverse) =
        evalWithPowers I polynomialExpr (Function.update env "x" u) (bodyAt weighted x) := by
      cases weighted <;>
        simp [bodyAt, atInverse, x, v, z, add, mul, div, evalWithPowers, evalArgumentsWithPowers]
    change _ = (evalWithPowers I polynomialExpr (Function.update env "x" u⁻¹) (bodyAt weighted atInverse) /
      (u⁻¹ * u⁻¹)) * (u^2)⁻¹
    rw [he]
    field_simp [hu]

theorem holds_of_laws [CompleteSpace K] (L : PowerDerivativeLaws I polynomialExpr) (weighted : Bool) :
    SubstitutionHoldsForAllExponents I polynomialExpr "x" [] (parent weighted).body
      (mul (z (-1)) (v "I1")) [("I1", residual weighted)] [("I1", coordinate)] := by
  rw [body_is]
  refine substitutionHoldsForAllExponents_reciprocal L (.inl rfl) (fun env _ u hF => ?_)
  have hu := source_ne L weighted env u hF
  exact ⟨hu, body_at_inverse weighted hu hF⟩

end Proof

/-- Only the polynomial name is a free function; the variant uses no
registered predicate or binder. -/
theorem holds_real (weighted : Bool) : (reciprocalRule weighted).HoldsForAllExponentsWithHeads [] .real := by
  refine ⟨by simp [AllHeadsHaveMeaning], fun E _ => ?_⟩
  cases weighted <;> exact holds_of_laws (PowerDerivativeLaws.realWithHeads E) _

theorem holds_complex (weighted : Bool) : (reciprocalRule weighted).HoldsForAllExponentsWithHeads [] .complex := by
  apply CalculusRule.HoldsForAllExponentsWithHeads.of_off_all_cuts (by cases weighted <;> decide)
  refine ⟨by simp [AllHeadsHaveMeaning], fun E _ => ?_⟩
  cases weighted <;> exact holds_of_laws (PowerDerivativeLaws.complexWithHeads E) _

/-- Pointwise coverage does not require deciding whether the polynomial is
zero: the same inverse image and Jacobian work in either case. -/
theorem coversAt_real (E : HeadInterpretation ℝ) (weighted : Bool) :
    (CoverageReading.real E).CoversAt (asPrinted weighted) [reciprocalRule weighted] := by
  intro env t ht
  refine ⟨reciprocalRule weighted, by simp, ?_, ?_⟩
  · simp [reciprocalRule]
  · exact ht.2

theorem coversAt_complex (E : HeadInterpretation ℂ) (weighted : Bool) :
    (CoverageReading.complex E).CoversAt (asPrinted weighted) [reciprocalRule weighted] := by
  intro env t ht
  refine ⟨reciprocalRule weighted, by simp, ?_, ?_⟩
  · simp [reciprocalRule]
  · cases weighted <;> exact ht.2

private theorem preserves_source (weighted : Bool) :
    ∀ r ∈ [reciprocalRule weighted], r.x = (asPrinted weighted).x ∧
      r.body = (asPrinted weighted).body ∧ r.independent = (asPrinted weighted).independent := by
  intro r hr
  rw [List.mem_singleton.mp hr]
  exact ⟨rfl, rfl, rfl⟩

theorem covered_real :
    (asPrinted false).CoveredByVariants originalHeads [reciprocalRule false] .real :=
  ⟨by simp, preserves_source false, ReciprocalSubstitutionWithZeroPolynomial.inhabited_real,
    fun E _ => coversAt_real E false⟩

theorem covered_complex (weighted : Bool) :
    (asPrinted weighted).CoveredByVariants originalHeads [reciprocalRule weighted] .complex :=
  ⟨by simp, preserves_source weighted, ReciprocalSubstitutionWithZeroPolynomial.inhabited_complex weighted,
    fun E _ => coversAt_complex E weighted⟩

end OSR.Rubi.ReciprocalPolynomialWithoutDegree

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower ReciprocalPolynomialWithoutDegree

/-- Retain the source polynomial under the inverse coordinate instead of
reading its degree, with the reciprocal Jacobian in the residual. -/
def rubi01_02_03_06Rule015XPowerTimesPolynomialTimesTrinomialPowerSubstitutionByReciprocalWithoutDegree : CalculusRule :=
  { reciprocalRule false with
    result := (reciprocalRule false).result
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.6 P(x) (d x)^m (a+b x^n+c x^(2 n))^p:23" }

/-- Preserve the branch of the entire scaled variable power, including on
the negative ray of the unscaled variable. -/
def rubi01_02_03_06Rule017XPowerTimesPolynomialTimesTrinomialPowerSubstitutionByReciprocalWithoutDegree : CalculusRule :=
  { reciprocalRule true with
    result := (reciprocalRule true).result
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.6 P(x) (d x)^m (a+b x^n+c x^(2 n))^p:25" }

def rubi01_02_03_06Rule015XPowerTimesPolynomialTimesTrinomialPowerSubstitutionByReciprocalWithoutDegree.heads : List HeadSemantics := []

theorem rubi01_02_03_06Rule015XPowerTimesPolynomialTimesTrinomialPowerSubstitutionByReciprocalWithoutDegree_holds_real :
    rubi01_02_03_06Rule015XPowerTimesPolynomialTimesTrinomialPowerSubstitutionByReciprocalWithoutDegree.HoldsForAllExponentsWithHeads rubi01_02_03_06Rule015XPowerTimesPolynomialTimesTrinomialPowerSubstitutionByReciprocalWithoutDegree.heads .real :=
  holds_real false

theorem rubi01_02_03_06Rule015XPowerTimesPolynomialTimesTrinomialPowerSubstitutionByReciprocalWithoutDegree_holds_complex :
    rubi01_02_03_06Rule015XPowerTimesPolynomialTimesTrinomialPowerSubstitutionByReciprocalWithoutDegree.HoldsForAllExponentsWithHeads rubi01_02_03_06Rule015XPowerTimesPolynomialTimesTrinomialPowerSubstitutionByReciprocalWithoutDegree.heads .complex :=
  holds_complex false

def rubi01_02_03_06Rule017XPowerTimesPolynomialTimesTrinomialPowerSubstitutionByReciprocalWithoutDegree.heads : List HeadSemantics := []

theorem rubi01_02_03_06Rule017XPowerTimesPolynomialTimesTrinomialPowerSubstitutionByReciprocalWithoutDegree_holds_complex :
    rubi01_02_03_06Rule017XPowerTimesPolynomialTimesTrinomialPowerSubstitutionByReciprocalWithoutDegree.HoldsForAllExponentsWithHeads rubi01_02_03_06Rule017XPowerTimesPolynomialTimesTrinomialPowerSubstitutionByReciprocalWithoutDegree.heads .complex :=
  holds_complex true

open ReciprocalSubstitutionWithZeroPolynomial (originalHeads)

theorem rubi01_02_03_06Rule015XPowerTimesPolynomialTimesTrinomialPowerSubstitutionAsPrinted_covered_by_variants_real :
    rubi01_02_03_06Rule015XPowerTimesPolynomialTimesTrinomialPowerSubstitutionAsPrinted.CoveredByVariants rubi01_02_03_06Rule015XPowerTimesPolynomialTimesTrinomialPowerSubstitutionAsPrinted.heads
      [rubi01_02_03_06Rule015XPowerTimesPolynomialTimesTrinomialPowerSubstitutionByReciprocalWithoutDegree] .real :=
  covered_real

theorem rubi01_02_03_06Rule015XPowerTimesPolynomialTimesTrinomialPowerSubstitutionAsPrinted_covered_by_variants_complex :
    rubi01_02_03_06Rule015XPowerTimesPolynomialTimesTrinomialPowerSubstitutionAsPrinted.CoveredByVariants rubi01_02_03_06Rule015XPowerTimesPolynomialTimesTrinomialPowerSubstitutionAsPrinted.heads
      [rubi01_02_03_06Rule015XPowerTimesPolynomialTimesTrinomialPowerSubstitutionByReciprocalWithoutDegree] .complex :=
  covered_complex false

theorem rubi01_02_03_06Rule017XPowerTimesPolynomialTimesTrinomialPowerSubstitutionAsPrinted_covered_by_variants_complex :
    rubi01_02_03_06Rule017XPowerTimesPolynomialTimesTrinomialPowerSubstitutionAsPrinted.CoveredByVariants rubi01_02_03_06Rule017XPowerTimesPolynomialTimesTrinomialPowerSubstitutionAsPrinted.heads
      [rubi01_02_03_06Rule017XPowerTimesPolynomialTimesTrinomialPowerSubstitutionByReciprocalWithoutDegree] .complex :=
  covered_complex true

end OSR.Rubi
