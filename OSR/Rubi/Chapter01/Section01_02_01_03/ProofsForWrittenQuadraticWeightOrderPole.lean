module

public import OSR.Rubi.Chapter01.Section01_02_01_03.StatedRules043To060WithPowersOfLinear
public import OSR.Toolkit.AffineWeightByQuadraticDegree
public import OSR.Toolkit.VariantCoverage
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section

/-! # The two-affine-weight closed form at its written order pole

At `p = -3/2` the literal order divisor vanishes. Its balance can still
hold on a regular source. Dividing the polynomial weight by the actual
radicand degree covers the written range without dividing by any order.
-/

namespace OSR.Rubi
open OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
open OSR.FractionalPower.RealCounterexample OSR.Toolkit.AffineWeightByQuadraticDegree

/-- Restore the written selectors and retain the literal result. -/
def rubi01_02_01_03Rule043TwoLinearsTimesQuadraticPowerClosedFormAsPrinted : CalculusRule :=
  { rubi01_02_01_03Rule043TwoLinearsTimesQuadraticPowerClosedForm with
    id := "integration.rubi01_02_01_03Rule043TwoLinearsTimesQuadraticPowerClosedFormAsPrinted"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p.m:43"
    conditions := [.eq (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "e")) (.var "g")) (.app2 .add (.var "p") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-2)) (.var "a")) (.var "c")) (.var "e")) (.var "g"))) (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.var "d") (.var "g")))))) (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 3)))) (.int 0),
    .ne (.var "p") (.int (-1))] }

/-- Divide the weight in the radicand coordinate on the quadratic chart. -/
def rubi01_02_01_03Rule043TwoLinearsTimesQuadraticPowerClosedFormAtQuadraticDegree : CalculusRule :=
  { rubi01_02_01_03Rule043TwoLinearsTimesQuadraticPowerClosedForm with
    id := "integration.rubi01_02_01_03Rule043TwoLinearsTimesQuadraticPowerClosedFormAtQuadraticDegree"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p.m:43"
    shape := .antiderivRec
    conditions := quadraticTests
    result := quadraticResult
    integrals := quadraticIntegrals }

theorem rubi01_02_01_03Rule043TwoLinearsTimesQuadraticPowerClosedFormAtQuadraticDegree_holds_real :
    rubi01_02_01_03Rule043TwoLinearsTimesQuadraticPowerClosedFormAtQuadraticDegree.HoldsForAllExponents .real :=
  degree_two InterpretationLaws.real

theorem rubi01_02_01_03Rule043TwoLinearsTimesQuadraticPowerClosedFormAtQuadraticDegree_holds_complex :
    rubi01_02_01_03Rule043TwoLinearsTimesQuadraticPowerClosedFormAtQuadraticDegree.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) (degree_two InterpretationLaws.complex)

/-- Divide the weight in the radicand coordinate on the linear chart. -/
def rubi01_02_01_03Rule043TwoLinearsTimesQuadraticPowerClosedFormAtAffineDegree : CalculusRule :=
  { rubi01_02_01_03Rule043TwoLinearsTimesQuadraticPowerClosedForm with
    id := "integration.rubi01_02_01_03Rule043TwoLinearsTimesQuadraticPowerClosedFormAtAffineDegree"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p.m:43"
    shape := .antiderivRec
    conditions := linearTests
    result := linearResult
    integrals := linearIntegrals }

theorem rubi01_02_01_03Rule043TwoLinearsTimesQuadraticPowerClosedFormAtAffineDegree_holds_real :
    rubi01_02_01_03Rule043TwoLinearsTimesQuadraticPowerClosedFormAtAffineDegree.HoldsForAllExponents .real :=
  degree_one InterpretationLaws.real

theorem rubi01_02_01_03Rule043TwoLinearsTimesQuadraticPowerClosedFormAtAffineDegree_holds_complex :
    rubi01_02_01_03Rule043TwoLinearsTimesQuadraticPowerClosedFormAtAffineDegree.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) (degree_one InterpretationLaws.complex)

/-- Divide the weight in the radicand coordinate on the constant chart. -/
def rubi01_02_01_03Rule043TwoLinearsTimesQuadraticPowerClosedFormAtConstantDegree : CalculusRule :=
  { rubi01_02_01_03Rule043TwoLinearsTimesQuadraticPowerClosedForm with
    id := "integration.rubi01_02_01_03Rule043TwoLinearsTimesQuadraticPowerClosedFormAtConstantDegree"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p.m:43"
    shape := .antiderivRec
    conditions := constantTests
    result := constantResult
    integrals := constantIntegrals }

theorem rubi01_02_01_03Rule043TwoLinearsTimesQuadraticPowerClosedFormAtConstantDegree_holds_real :
    rubi01_02_01_03Rule043TwoLinearsTimesQuadraticPowerClosedFormAtConstantDegree.HoldsForAllExponents .real :=
  degree_zero InterpretationLaws.real

theorem rubi01_02_01_03Rule043TwoLinearsTimesQuadraticPowerClosedFormAtConstantDegree_holds_complex :
    rubi01_02_01_03Rule043TwoLinearsTimesQuadraticPowerClosedFormAtConstantDegree.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) (degree_zero InterpretationLaws.complex)

private noncomputable def witness {K : Type} [Field K] (s : String) : K :=
  if s = "p" then -3/2 else if s = "b" ∨ s = "g" then 0 else 1

private theorem real_witness : ∀ᶠ t : ℝ in 𝓝 1, 0 < 1+t^2 :=
  Filter.Eventually.of_forall fun t => by positivity

private theorem complex_witness : ∀ᶠ t : ℂ in 𝓝 1, 1+t^2 ∈ Complex.slitPlane := by
  have h : ContinuousAt (fun t : ℂ => 1+t^2) 1 := by fun_prop
  exact h.eventually (Complex.isOpen_slitPlane.mem_nhds (Or.inl (by norm_num)))

local macro "read_complex" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| norm_num [$ts,*, ConditionHoldsWithPrincipalValues, HasValueOffCuts, Function.update,
    evalWithPowers, FieldInterpretation.complex, intValue?_eq_some_iff, Expr.variesWith, Expr.varList,
    CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, PrincipalDomain.complex,
    PowerExtension.complex, PowerExtension.complexWithHeads, FieldInterpretation.withHeadInterpretation,
    CoverageReading.complex, Complex.cpow_natCast, Complex.cpow_neg_one])

/-- The printed divisor is zero at a regular real source point of the written rule. -/
theorem rubi01_02_01_03Rule043TwoLinearsTimesQuadraticPowerClosedFormAsPrinted_not_holds_real : ¬ rubi01_02_01_03Rule043TwoLinearsTimesQuadraticPowerClosedFormAsPrinted.HoldsForAllExponents .real := by
  refine not_holdsOnDomain_of_closed_form_undefined (r := rubi01_02_01_03Rule043TwoLinearsTimesQuadraticPowerClosedFormAsPrinted) rfl (witness : String → ℝ) 1 ?_ ?_ ?_
  · real_defined [rubi01_02_01_03Rule043TwoLinearsTimesQuadraticPowerClosedFormAsPrinted, rubi01_02_01_03Rule043TwoLinearsTimesQuadraticPowerClosedForm, witness]
  · filter_upwards [real_witness] with t h
    real_defined [rubi01_02_01_03Rule043TwoLinearsTimesQuadraticPowerClosedFormAsPrinted, rubi01_02_01_03Rule043TwoLinearsTimesQuadraticPowerClosedForm, witness, h, h.ne']
  · real_defined [rubi01_02_01_03Rule043TwoLinearsTimesQuadraticPowerClosedFormAsPrinted, rubi01_02_01_03Rule043TwoLinearsTimesQuadraticPowerClosedForm, witness, Real.rpow_natCast, Real.rpow_neg_one]

/-- The same witness lies off the complex cut of the varying power. -/
theorem rubi01_02_01_03Rule043TwoLinearsTimesQuadraticPowerClosedFormAsPrinted_not_holds_complex : ¬ rubi01_02_01_03Rule043TwoLinearsTimesQuadraticPowerClosedFormAsPrinted.HoldsForAllExponents .complex := by
  refine not_holdsOnDomain_of_closed_form_undefined (r := rubi01_02_01_03Rule043TwoLinearsTimesQuadraticPowerClosedFormAsPrinted) rfl (witness : String → ℂ) 1 ?_ ?_ ?_
  · read_complex [rubi01_02_01_03Rule043TwoLinearsTimesQuadraticPowerClosedFormAsPrinted, rubi01_02_01_03Rule043TwoLinearsTimesQuadraticPowerClosedForm, witness]
  · filter_upwards [complex_witness] with t h
    read_complex [rubi01_02_01_03Rule043TwoLinearsTimesQuadraticPowerClosedFormAsPrinted, rubi01_02_01_03Rule043TwoLinearsTimesQuadraticPowerClosedForm, witness, h, Complex.slitPlane_ne_zero h]
  · read_complex [rubi01_02_01_03Rule043TwoLinearsTimesQuadraticPowerClosedFormAsPrinted, rubi01_02_01_03Rule043TwoLinearsTimesQuadraticPowerClosedForm, witness]

/-- The three degrees exhaust the written source. -/
theorem rubi01_02_01_03Rule043TwoLinearsTimesQuadraticPowerClosedFormAsPrinted_covered_by_variants_real :
    rubi01_02_01_03Rule043TwoLinearsTimesQuadraticPowerClosedFormAsPrinted.CoveredByVariants []
      [rubi01_02_01_03Rule043TwoLinearsTimesQuadraticPowerClosedFormAtQuadraticDegree,
        rubi01_02_01_03Rule043TwoLinearsTimesQuadraticPowerClosedFormAtAffineDegree,
        rubi01_02_01_03Rule043TwoLinearsTimesQuadraticPowerClosedFormAtConstantDegree] .real := by
  refine ⟨by simp, ?_, ⟨.none, (witness : String → ℝ), 1, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
  · real_defined [CoverageReading.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, rubi01_02_01_03Rule043TwoLinearsTimesQuadraticPowerClosedFormAsPrinted, rubi01_02_01_03Rule043TwoLinearsTimesQuadraticPowerClosedForm, witness]
  · filter_upwards [real_witness] with t h
    real_defined [CoverageReading.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, rubi01_02_01_03Rule043TwoLinearsTimesQuadraticPowerClosedFormAsPrinted, rubi01_02_01_03Rule043TwoLinearsTimesQuadraticPowerClosedForm, witness, h, h.ne']
  · intro E _ env t ht
    by_cases hc : env "c" = 0
    · by_cases hb : env "b" = 0
      · refine ⟨rubi01_02_01_03Rule043TwoLinearsTimesQuadraticPowerClosedFormAtConstantDegree, by simp, ?_, ht.2⟩
        real_defined [CoverageReading.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, rubi01_02_01_03Rule043TwoLinearsTimesQuadraticPowerClosedFormAtConstantDegree, constantTests, v, z, hc, hb]
      · refine ⟨rubi01_02_01_03Rule043TwoLinearsTimesQuadraticPowerClosedFormAtAffineDegree, by simp, ?_, ht.2⟩
        real_defined [CoverageReading.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, rubi01_02_01_03Rule043TwoLinearsTimesQuadraticPowerClosedFormAtAffineDegree, linearTests, v, z, hc, hb]
    · refine ⟨rubi01_02_01_03Rule043TwoLinearsTimesQuadraticPowerClosedFormAtQuadraticDegree, by simp, ?_, ht.2⟩
      real_defined [CoverageReading.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, rubi01_02_01_03Rule043TwoLinearsTimesQuadraticPowerClosedFormAtQuadraticDegree, quadraticTests, v, z, hc]

/-- The three degrees exhaust the written source. -/
theorem rubi01_02_01_03Rule043TwoLinearsTimesQuadraticPowerClosedFormAsPrinted_covered_by_variants_complex :
    rubi01_02_01_03Rule043TwoLinearsTimesQuadraticPowerClosedFormAsPrinted.CoveredByVariants []
      [rubi01_02_01_03Rule043TwoLinearsTimesQuadraticPowerClosedFormAtQuadraticDegree,
        rubi01_02_01_03Rule043TwoLinearsTimesQuadraticPowerClosedFormAtAffineDegree,
        rubi01_02_01_03Rule043TwoLinearsTimesQuadraticPowerClosedFormAtConstantDegree] .complex := by
  refine ⟨by simp, ?_, ⟨.none, (witness : String → ℂ), 1, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
  · read_complex [rubi01_02_01_03Rule043TwoLinearsTimesQuadraticPowerClosedFormAsPrinted, rubi01_02_01_03Rule043TwoLinearsTimesQuadraticPowerClosedForm, witness]
  · filter_upwards [complex_witness] with t h
    read_complex [rubi01_02_01_03Rule043TwoLinearsTimesQuadraticPowerClosedFormAsPrinted, rubi01_02_01_03Rule043TwoLinearsTimesQuadraticPowerClosedForm, witness, h, Complex.slitPlane_ne_zero h]
  · intro E _ env t ht
    by_cases hc : env "c" = 0
    · by_cases hb : env "b" = 0
      · refine ⟨rubi01_02_01_03Rule043TwoLinearsTimesQuadraticPowerClosedFormAtConstantDegree, by simp, ?_, ht.2⟩
        read_complex [rubi01_02_01_03Rule043TwoLinearsTimesQuadraticPowerClosedFormAtConstantDegree, constantTests, v, z, hc, hb]
      · refine ⟨rubi01_02_01_03Rule043TwoLinearsTimesQuadraticPowerClosedFormAtAffineDegree, by simp, ?_, ht.2⟩
        read_complex [rubi01_02_01_03Rule043TwoLinearsTimesQuadraticPowerClosedFormAtAffineDegree, linearTests, v, z, hc, hb]
    · refine ⟨rubi01_02_01_03Rule043TwoLinearsTimesQuadraticPowerClosedFormAtQuadraticDegree, by simp, ?_, ht.2⟩
      read_complex [rubi01_02_01_03Rule043TwoLinearsTimesQuadraticPowerClosedFormAtQuadraticDegree, quadraticTests, v, z, hc]

end OSR.Rubi
