module

public import OSR.Rubi.Chapter05.Section05_03_06.StatedRules072To077AndVersion4_16Rule033WithExpOfArccotOrArccothOfLinear
public import OSR.Toolkit.VariantCoverage
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.ConjugatePowers
import OSR.Toolkit.ErrorIntegrals

@[expose] public section
noncomputable section

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

namespace ArccotRationalExponential

def mul := Expr.app2 .mul
def add := Expr.app2 .add
def inv (z : Expr) := z.pow (.int (-1))
def i := Expr.head ⟨"nums1", "i"⟩ (.args [])
def z := inv (mul (.var "c") (add (.var "a") (mul (.var "b") (.var "x"))))
def k := mul (mul i (.var "n")) (inv (.int 2))
def powLeft := (add (.int 1) (Expr.app1 .neg (mul i z))).pow k
def powRight := (add (.int 1) (mul i z)).pow k

def residual := mul (Expr.fn "u" (.args [.var "x"])) (mul powLeft (inv powRight))

end ArccotRationalExponential

/-- The printed selector is integrality of `i*n/2`; it does not test the arctangent at `c*a`. -/
def rubi05_03_06Rule072FunctionTimesExpOfArccotOfLinearRewritingAsWritten : CalculusRule :=
  { rubi05_03_06Rule072FunctionTimesExpOfArccotOfLinearRewriting with
    id := "integration.rubi05_03_06Rule072FunctionTimesExpOfArccotOfLinearRewritingAsWritten"
    conditions := [.int ArccotRationalExponential.k]
    offCutComplex := [] }

def rubi05_03_06Rule072FunctionTimesExpOfArccotOfLinearRewritingAsWritten.heads : List HeadSemantics :=
  rubi05_03_06Rule072FunctionTimesExpOfArccotOfLinearRewriting.heads

/-- Evaluate the integer powers of the reciprocal arctangent factors without a new arctangent cut. -/
def rubi05_03_06Rule072FunctionTimesExpOfArccotOfLinearRewritingRational : CalculusRule :=
  { rubi05_03_06Rule072FunctionTimesExpOfArccotOfLinearRewritingAsWritten with
    id := "integration.rubi05_03_06Rule072FunctionTimesExpOfArccotOfLinearRewritingRational"
    result := .var "I1"
    integrals := [("I1", ArccotRationalExponential.residual)] }

noncomputable def rubi05_03_06Rule072FunctionTimesExpOfArccotOfLinearRewritingRational.heads : List HeadSemantics :=
  rubi05_03_06Rule072FunctionTimesExpOfArccotOfLinearRewriting.heads

theorem rubi05_03_06Rule072FunctionTimesExpOfArccotOfLinearRewritingRational_holds_complex :
    rubi05_03_06Rule072FunctionTimesExpOfArccotOfLinearRewritingRational.HoldsForAllExponentsWithHeads
      rubi05_03_06Rule072FunctionTimesExpOfArccotOfLinearRewritingRational.heads .complex :=
  .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi05_03_06Rule072FunctionTimesExpOfArccotOfLinearRewritingRational.heads,
    rubi05_03_06Rule072FunctionTimesExpOfArccotOfLinearRewriting.heads, Heads.imaginaryUnit], fun E hE => ?_⟩
  let L := InterpretationLaws.complexWithHeads E
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  have hI := imaginaryUnit_complex (by simp [rubi05_03_06Rule072FunctionTimesExpOfArccotOfLinearRewritingRational.heads,
    rubi05_03_06Rule072FunctionTimesExpOfArccotOfLinearRewriting.heads]) hE
  have hi : I.ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hI.1
  have hi' : I.ext.headDefined ⟨"nums1", "i"⟩ [] := hI.2
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc t ht => ?_
  simp [rubi05_03_06Rule072FunctionTimesExpOfArccotOfLinearRewritingRational,
    rubi05_03_06Rule072FunctionTimesExpOfArccotOfLinearRewritingAsWritten,
    rubi05_03_06Rule072FunctionTimesExpOfArccotOfLinearRewriting, AllConditionsHold, ConditionHolds,
    AllIntegrandsDefined, assignmentWithIntegrals, TermIsDefined, exprValue, ArccotRationalExponential.k,
    ArccotRationalExponential.i, ArccotRationalExponential.mul, ArccotRationalExponential.add, ArccotRationalExponential.inv,
    ArccotRationalExponential.residual, ArccotRationalExponential.powLeft, ArccotRationalExponential.powRight,
    ArccotRationalExponential.z, DefinedWithPowers, evalWithPowers, DefinedArgumentsWithPowers, evalArgumentsWithPowers,
    FieldInterpretation.withHeadInterpretation, hI.1, hI.2] at hc ht ⊢
  obtain ⟨j, hj⟩ := hc
  obtain ⟨h1, h2, heq⟩ := exp_mul_arctan_eq_zpow_div_zpow E ht.2.2 j hj
  rw [hj]

  refine ⟨⟨ht.1, ⟨ht.2.1, L.pow.int_defined _ j h1⟩, ⟨ht.2.1, L.pow.int_defined _ j h2⟩, ?_⟩, ?_⟩
  · rw [L.pow.pow_int]
    exact zpow_ne_zero _ h2
  · left
    rw [L.pow.pow_int, L.pow.pow_int]
    exact heq.symm


theorem rubi05_03_06Rule072FunctionTimesExpOfArccotOfLinearRewritingAsWritten_covered_by_variants_complex :
    rubi05_03_06Rule072FunctionTimesExpOfArccotOfLinearRewritingAsWritten.CoveredByVariants rubi05_03_06Rule072FunctionTimesExpOfArccotOfLinearRewritingAsWritten.heads [rubi05_03_06Rule072FunctionTimesExpOfArccotOfLinearRewritingRational] .complex := by
  refine ⟨by simp, by decide, ?_, ?_⟩
  · have hheads : AllHeadsHaveMeaning HeadSemantics.complex rubi05_03_06Rule072FunctionTimesExpOfArccotOfLinearRewriting.heads := by
      simp [AllHeadsHaveMeaning, rubi05_03_06Rule072FunctionTimesExpOfArccotOfLinearRewriting.heads, Heads.imaginaryUnit]
    obtain ⟨E', hE'⟩ := exists_admits_of_allHeadsHaveMeaning _ _ hheads
    let E : HeadInterpretation ℂ := { E' with fnDefined := fun _ _ => True }
    have hE : E.Admits HeadSemantics.complex rubi05_03_06Rule072FunctionTimesExpOfArccotOfLinearRewriting.heads := hE'
    have K := PowerDerivativeLaws.complexWithHeads E
    let env : String → ℂ := fun s => if s = "a" then 2 * Complex.I else if s = "c" then 1 else 0
    have hi := imaginaryUnit_complex (by simp [rubi05_03_06Rule072FunctionTimesExpOfArccotOfLinearRewriting.heads]) hE
    have h2 : (2 * Complex.I) ^ 2 = -4 := by rw [mul_pow, Complex.I_sq]; norm_num
    refine ⟨E, env, 0, hE, ?_⟩
    constructor
    · simp [rubi05_03_06Rule072FunctionTimesExpOfArccotOfLinearRewritingAsWritten, CoverageReading.complex, HasValueOffCuts, ConditionHoldsWithPrincipalValues,
        ArccotRationalExponential.k, ArccotRationalExponential.mul, ArccotRationalExponential.i,
        ArccotRationalExponential.inv, Expr.variesWith, Expr.varList, ArgumentsHaveValuesOffCuts,
        evalWithPowers, evalArgumentsWithPowers, FieldInterpretation.withHeadInterpretation, hi.2, K.pow_neg_one, env]
    · refine .of_forall fun t => ?_
      simp [rubi05_03_06Rule072FunctionTimesExpOfArccotOfLinearRewritingAsWritten, rubi05_03_06Rule072FunctionTimesExpOfArccotOfLinearRewriting, CoverageReading.complex,
        HasValueOffCuts, evalWithPowers, env, Expr.variesWith, Expr.varList, Expr.closed,
        CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, PrincipalDomain.complex, ArgumentsHaveValuesOffCuts, E]
      refine ⟨trivial, ?_⟩
      rw [K.pow_neg_one]
      change 1 + ((2 * Complex.I)⁻¹) ^ 2 ∈ Complex.slitPlane
      rw [inv_pow, h2]
      exact .inl (by norm_num)
  · intro E _ env t ⟨hc, ht⟩
    exact ⟨rubi05_03_06Rule072FunctionTimesExpOfArccotOfLinearRewritingRational, by simp, hc, ht⟩

end OSR.Rubi
