module

public import OSR.Rubi.Chapter05.Section05_03_06.StatedRules072To077AndVersion4_16Rule033WithExpOfArccotOrArccothOfLinear
public import OSR.Toolkit.VariantCoverage
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.ConjugatePowers
import OSR.Toolkit.ErrorIntegrals
import OSR.Toolkit.UndefinedWrittenResult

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

section
open Filter Topology

/-- At `a=2i, b=c=1, n=2i, x=0`, the source arccot argument reduces to
`arctan(-i/2)` and the selector equals `-1`, but the written residual uses `arctan(2i)`. -/
theorem rubi05_03_06Rule072FunctionTimesExpOfArccotOfLinearRewritingAsWritten_not_holds_complex : ¬ rubi05_03_06Rule072FunctionTimesExpOfArccotOfLinearRewritingAsWritten.HoldsForAllExponentsWithHeads rubi05_03_06Rule072FunctionTimesExpOfArccotOfLinearRewritingAsWritten.heads .complex := by
  intro h
  obtain ⟨E', hE'⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let E : HeadInterpretation ℂ := { E' with fnDefined := fun _ _ => True }
  have hE : E.Admits HeadSemantics.complex rubi05_03_06Rule072FunctionTimesExpOfArccotOfLinearRewritingAsWritten.heads := hE'
  have K := PowerDerivativeLaws.complexWithHeads E
  let env : String → ℂ := fun s => if s = "a" ∨ s = "n" then 2 * Complex.I else 1
  have hi := imaginaryUnit_complex (by simp [rubi05_03_06Rule072FunctionTimesExpOfArccotOfLinearRewritingAsWritten.heads, rubi05_03_06Rule072FunctionTimesExpOfArccotOfLinearRewriting.heads]) hE
  have h2 : (2 * Complex.I) ^ 2 = -4 := by rw [mul_pow, Complex.I_sq]; norm_num
  have hc : ∀ c ∈ rubi05_03_06Rule072FunctionTimesExpOfArccotOfLinearRewritingAsWritten.conditions, (CoverageReading.complex E).condition env c := by
    intro c hc
    simp only [rubi05_03_06Rule072FunctionTimesExpOfArccotOfLinearRewritingAsWritten, List.mem_singleton] at hc
    subst c
    have hI : Complex.I * (2 * Complex.I) * (2 : ℂ)⁻¹ = -1 := by
      rw [show Complex.I * (2 * Complex.I) = 2 * Complex.I ^ 2 by ring, Complex.I_sq]
      norm_num
    simp [CoverageReading.complex, ConditionHoldsWithPrincipalValues, ArccotRationalExponential.k,
      ArccotRationalExponential.mul, ArccotRationalExponential.i, ArccotRationalExponential.inv, HasValueOffCuts,
      ArgumentsHaveValuesOffCuts, evalWithPowers, evalArgumentsWithPowers, FieldInterpretation.withHeadInterpretation,
      hi.1, hi.2, K.pow_neg_one, env, hI]
  have hq : ∀ᶠ v : ℂ in 𝓝 0, 2 * Complex.I + v ≠ 0 ∧ 1 + ((2 * Complex.I + v)⁻¹)^2 ∈ Complex.slitPlane := by
    have hz : 2 * Complex.I + (0 : ℂ) ≠ 0 := by simp
    have hp : (1 + ((2 * Complex.I + (0 : ℂ))⁻¹)^2 : ℂ) ∈ Complex.slitPlane := by
      rw [add_zero, inv_pow, h2]
      exact .inl (by norm_num)
    have hC : ContinuousAt (fun v : ℂ => 2 * Complex.I + v) 0 := continuousAt_const.add continuousAt_id
    have hD : ContinuousAt (fun v : ℂ => 1 + ((2 * Complex.I + v)⁻¹)^2) 0 :=
      continuousAt_const.add ((hC.inv₀ hz).pow 2)
    exact (hC.eventually_ne hz).and (hD.eventually (Complex.isOpen_slitPlane.mem_nhds hp))
  have hs : ∀ᶠ v in 𝓝 (0 : ℂ), (CoverageReading.complex E).defined rubi05_03_06Rule072FunctionTimesExpOfArccotOfLinearRewritingAsWritten (Function.update env "x" v) rubi05_03_06Rule072FunctionTimesExpOfArccotOfLinearRewritingAsWritten.body := by
    filter_upwards [hq] with v hv
    simp [CoverageReading.complex, rubi05_03_06Rule072FunctionTimesExpOfArccotOfLinearRewritingAsWritten, rubi05_03_06Rule072FunctionTimesExpOfArccotOfLinearRewriting, HasValueOffCuts, evalWithPowers, env, Expr.variesWith,
      Expr.varList, Expr.closed, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles,
      PrincipalDomain.complex, ArgumentsHaveValuesOffCuts, E, K.pow_neg_one,
      FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation]
    exact ⟨Or.inl ⟨-1, (intValue?_eq_some_iff _ _).2 (by push_cast; rfl), fun _ => hv.1⟩, by simpa only [inv_pow] using hv.2⟩
  have hr := (h.2 E hE).2.2
  change rubi05_03_06Rule072FunctionTimesExpOfArccotOfLinearRewritingAsWritten.HoldsOnDomain _ _ _ _ _ at hr
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := rubi05_03_06Rule072FunctionTimesExpOfArccotOfLinearRewritingAsWritten) rfl env 0 hc hs
    ("I1", rubi05_03_06Rule072FunctionTimesExpOfArccotOfLinearRewritingAsWritten.integrals[0]!.2) (by simp [rubi05_03_06Rule072FunctionTimesExpOfArccotOfLinearRewritingAsWritten, rubi05_03_06Rule072FunctionTimesExpOfArccotOfLinearRewriting]) ?_ hr
  simp [CoverageReading.complex, rubi05_03_06Rule072FunctionTimesExpOfArccotOfLinearRewritingAsWritten, rubi05_03_06Rule072FunctionTimesExpOfArccotOfLinearRewriting, env, E, HasValueOffCuts, evalWithPowers, Expr.variesWith,
    Expr.varList, Expr.closed, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles,
    PrincipalDomain.complex, ArgumentsHaveValuesOffCuts, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
    h2, Complex.mem_slitPlane_iff]

end

end OSR.Rubi
