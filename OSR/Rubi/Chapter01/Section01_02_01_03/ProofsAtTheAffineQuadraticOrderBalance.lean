module

public import OSR.Rubi.Chapter01.Section01_02_01_03.StatedRules001To024WithPowersOfLinearAndQuadratic
public import OSR.Rubi.Chapter01.Section01_02_01_03.StatedRules043To060WithPowersOfLinear
public import OSR.Toolkit.AffineQuadraticOrderLowering
public import OSR.Toolkit.VariantCoverage
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section

/-! # Full written range of the affine–quadratic order balance

The moving chart lowers the quadratic order; the stationary chart pulls out
an exactly constant power. Neither divides by the written discriminant,
resultant or order-plus-one factors.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
open OSR.FractionalPower.RealCounterexample
open AffineQuadraticOrderLowering
open AffineQuadraticReciprocals (v i add mul)

private def witness {K : Type} [Ring K] (s : String) : K :=
  if s = "b" then 2 else if s = "m" then -5 else 1

private theorem near_real : ∀ᶠ t : ℝ in 𝓝 0, 0 < 1 + t ∧ 0 < 1 + 2*t + t^2 := by
  have hL : ContinuousAt (fun t : ℝ => 1 + t) 0 := by fun_prop
  have hQ : ContinuousAt (fun t : ℝ => 1 + 2*t + t^2) 0 := by fun_prop
  exact (hL.eventually (lt_mem_nhds (by norm_num))).and (hQ.eventually (lt_mem_nhds (by norm_num)))

private theorem near_complex : ∀ᶠ t : ℂ in 𝓝 0,
    1 + t ∈ Complex.slitPlane ∧ 1 + 2*t + t^2 ∈ Complex.slitPlane := by
  have hL : ContinuousAt (fun t : ℂ => 1 + t) 0 := by fun_prop
  have hQ : ContinuousAt (fun t : ℂ => 1 + 2*t + t^2) 0 := by fun_prop
  exact (hL.eventually (Complex.isOpen_slitPlane.mem_nhds (by norm_num))).and
    (hQ.eventually (Complex.isOpen_slitPlane.mem_nhds (by norm_num)))

local macro "read_chart" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" loc:Lean.Parser.Tactic.location : tactic =>
  `(tactic| norm_num [$ts,*, CoverageReading.real, CoverageReading.complex,
    ConditionHoldsWithPrincipalValues, HasValueOffCuts, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.real, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
    PowerExtension.realWithHeads, PowerExtension.real, PowerExtension.complexWithHeads,
    PowerExtension.complex, Expr.closed, Expr.variesWith, Expr.varList, CalculusRule.residualIntegralHoles,
    CalculusRule.varyingVariables, PrincipalDomain.complex, intValue?_eq_some_iff, Function.update,
    Real.rpow_natCast, Complex.cpow_natCast, Real.rpow_intCast, Complex.cpow_intCast, Real.rpow_neg_one,
    Complex.cpow_neg_one, one_div, assignmentWithIntegralValues] $loc)

/-- Keep the written equations and the displayed result, without added guards. -/
def rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedFormAsWritten : CalculusRule :=
  { rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedForm with
    id := rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedForm.id ++ "AsWritten"
    conditions := rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedForm.conditions.take 3 }

/-- Lower the quadratic order, without ignoring the branches of the input powers. -/
def rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedFormByLoweringQuadraticOrder : CalculusRule :=
  lowerRule rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedForm true

/-- Pull out the affine power when its slope is zero. -/
def rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedFormAtStationaryAffine : CalculusRule :=
  stationaryRule rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedForm true

theorem rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedFormByLoweringQuadraticOrder_holds_real :
    rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedFormByLoweringQuadraticOrder.HoldsForAllExponents .real :=
  lower_sound InterpretationLaws.real true

theorem rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedFormAtStationaryAffine_holds_real :
    rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedFormAtStationaryAffine.HoldsForAllExponents .real :=
  stationary_sound InterpretationLaws.real true

/-- At `x = 0`, let `b = 2`, `m = -5`, and all other parameters be one.
    The source has a value near zero but the written determinant divisor vanishes. -/
theorem rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedFormAsWritten_not_holds_real :
    ¬ rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedFormAsWritten.HoldsForAllExponents .real := by
  let r := rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedFormAsWritten
  let env : String → ℝ := witness
  refine not_holdsOnDomain_of_closed_form_undefined (r := r) rfl env (0 : ℝ) ?_ ?_ ?_
  · read_chart [r, rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedFormAsWritten, rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedForm, env, witness] at ⊢
  · filter_upwards [near_real] with t ht
    obtain ⟨hl, hq⟩ := ht
    have hLn := hl.ne'
    have hQn := hq.ne'
    read_chart [r, rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedFormAsWritten, rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedForm, env, witness, hl, hq, hLn, hQn] at ⊢
  · read_chart [r, rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedFormAsWritten, rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedForm, env, witness] at ⊢

/-- The moving and stationary charts cover the unchanged written source. -/
theorem rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedFormAsWritten_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedFormAsWritten [] [rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedFormAtStationaryAffine, rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedFormByLoweringQuadraticOrder] .real := by
  refine ⟨by simp, ?_, ?_, ?_⟩
  · intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩
  · refine ⟨HeadInterpretation.none, witness, (0 : ℝ), by simp [HeadInterpretation.Admits], ?_, ?_⟩
    · read_chart [rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedFormAsWritten, rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedForm, witness] at ⊢
    · filter_upwards [near_real] with t ht
      obtain ⟨hl, hq⟩ := ht
      have hLn := hl.ne'
      have hQn := hq.ne'
      read_chart [rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedFormAsWritten, rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedForm, witness, hl, hq, hLn, hQn] at ⊢
  · intro E _ env t ht
    obtain ⟨hc, hx⟩ := ht
    have h := hc
    read_chart [rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedFormAsWritten, rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedForm] at h
    by_cases he : env "e" = 0
    · refine ⟨_, List.mem_cons_self, ?_, hx⟩
      read_chart [rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedFormAtStationaryAffine, stationaryRule, stationaryTest, v, i, he] at ⊢
    · refine ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), ?_, hx⟩
      have balance : env "m" + 2 * env "p" + 3 = 0 := by tauto
      have hn : env "m" + 2 * env "p" + 1 ≠ 0 := by
        intro hz
        have : (2 : ℝ) = 0 := by linear_combination balance - hz
        norm_num at this
      read_chart [rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedFormByLoweringQuadraticOrder, lowerRule, regularTest, divisor, order, v, i, add, mul, he, hn] at ⊢

theorem rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedFormByLoweringQuadraticOrder_holds_complex :
    rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedFormByLoweringQuadraticOrder.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| lower_sound InterpretationLaws.complex true

theorem rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedFormAtStationaryAffine_holds_complex :
    rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedFormAtStationaryAffine.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| stationary_sound InterpretationLaws.complex true

/-- At `x = 0`, let `b = 2`, `m = -5`, and all other parameters be one.
    The source has a value near zero but the written determinant divisor vanishes. -/
theorem rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedFormAsWritten_not_holds_complex :
    ¬ rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedFormAsWritten.HoldsForAllExponents .complex := by
  let r := rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedFormAsWritten
  let env : String → ℂ := witness
  refine not_holdsOnDomain_of_closed_form_undefined (r := r) rfl env (0 : ℂ) ?_ ?_ ?_
  · read_chart [r, rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedFormAsWritten, rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedForm, env, witness] at ⊢
  · filter_upwards [near_complex] with t ht
    obtain ⟨hl, hq⟩ := ht
    have hLn := Complex.slitPlane_ne_zero hl
    have hQn := Complex.slitPlane_ne_zero hq
    read_chart [r, rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedFormAsWritten, rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedForm, env, witness, hl, hq, hLn, hQn] at ⊢
  · read_chart [r, rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedFormAsWritten, rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedForm, env, witness] at ⊢

/-- The moving and stationary charts cover the unchanged written source. -/
theorem rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedFormAsWritten_covered_by_variants_complex :
    CalculusRule.CoveredByVariants rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedFormAsWritten [] [rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedFormAtStationaryAffine, rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedFormByLoweringQuadraticOrder] .complex := by
  refine ⟨by simp, ?_, ?_, ?_⟩
  · intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩
  · refine ⟨HeadInterpretation.none, witness, (0 : ℂ), by simp [HeadInterpretation.Admits], ?_, ?_⟩
    · read_chart [rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedFormAsWritten, rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedForm, witness] at ⊢
    · filter_upwards [near_complex] with t ht
      obtain ⟨hl, hq⟩ := ht
      have hLn := Complex.slitPlane_ne_zero hl
      have hQn := Complex.slitPlane_ne_zero hq
      read_chart [rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedFormAsWritten, rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedForm, witness, hl, hq, hLn, hQn] at ⊢
  · intro E _ env t ht
    obtain ⟨hc, hx⟩ := ht
    have h := hc
    read_chart [rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedFormAsWritten, rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedForm] at h
    by_cases he : env "e" = 0
    · refine ⟨_, List.mem_cons_self, ?_, hx⟩
      read_chart [rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedFormAtStationaryAffine, stationaryRule, stationaryTest, v, i, he] at ⊢
    · refine ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), ?_, hx⟩
      have balance : env "m" + 2 * env "p" + 3 = 0 := by tauto
      have hn : env "m" + 2 * env "p" + 1 ≠ 0 := by
        intro hz
        have : (2 : ℂ) = 0 := by linear_combination balance - hz
        norm_num at this
      read_chart [rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedFormByLoweringQuadraticOrder, lowerRule, regularTest, divisor, order, v, i, add, mul, he, hn] at ⊢

/-- Keep the written equations and the displayed result, without added guards. -/
def rubi01_02_01_03Rule048LinearPowerTimesLinearTimesQuadraticPowerReductionAsWritten : CalculusRule :=
  { rubi01_02_01_03Rule048LinearPowerTimesLinearTimesQuadraticPowerReduction with
    id := rubi01_02_01_03Rule048LinearPowerTimesLinearTimesQuadraticPowerReduction.id ++ "AsWritten"
    conditions := rubi01_02_01_03Rule048LinearPowerTimesLinearTimesQuadraticPowerReduction.conditions.take 1 }

/-- Lower the quadratic order, without ignoring the branches of the input powers. -/
def rubi01_02_01_03Rule048LinearPowerTimesLinearTimesQuadraticPowerReductionByLoweringQuadraticOrder : CalculusRule :=
  lowerRule rubi01_02_01_03Rule048LinearPowerTimesLinearTimesQuadraticPowerReduction true

/-- Pull out the affine power when its slope is zero. -/
def rubi01_02_01_03Rule048LinearPowerTimesLinearTimesQuadraticPowerReductionAtStationaryAffine : CalculusRule :=
  stationaryRule rubi01_02_01_03Rule048LinearPowerTimesLinearTimesQuadraticPowerReduction true

theorem rubi01_02_01_03Rule048LinearPowerTimesLinearTimesQuadraticPowerReductionByLoweringQuadraticOrder_holds_real :
    rubi01_02_01_03Rule048LinearPowerTimesLinearTimesQuadraticPowerReductionByLoweringQuadraticOrder.HoldsForAllExponents .real :=
  lower_sound InterpretationLaws.real true

theorem rubi01_02_01_03Rule048LinearPowerTimesLinearTimesQuadraticPowerReductionAtStationaryAffine_holds_real :
    rubi01_02_01_03Rule048LinearPowerTimesLinearTimesQuadraticPowerReductionAtStationaryAffine.HoldsForAllExponents .real :=
  stationary_sound InterpretationLaws.real true

/-- At `x = 0`, let `b = 2`, `m = -5`, and all other parameters be one.
    The source has a value near zero but the written resultant divisor vanishes. -/
theorem rubi01_02_01_03Rule048LinearPowerTimesLinearTimesQuadraticPowerReductionAsWritten_not_holds_real :
    ¬ rubi01_02_01_03Rule048LinearPowerTimesLinearTimesQuadraticPowerReductionAsWritten.HoldsForAllExponents .real := by
  let r := rubi01_02_01_03Rule048LinearPowerTimesLinearTimesQuadraticPowerReductionAsWritten
  let env : String → ℝ := witness
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env (0 : ℝ) ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_01_03Rule048LinearPowerTimesLinearTimesQuadraticPowerReductionAsWritten, rubi01_02_01_03Rule048LinearPowerTimesLinearTimesQuadraticPowerReduction] at hi
    subst i
    rfl
  · read_chart [r, rubi01_02_01_03Rule048LinearPowerTimesLinearTimesQuadraticPowerReductionAsWritten, rubi01_02_01_03Rule048LinearPowerTimesLinearTimesQuadraticPowerReduction, env, witness] at ⊢
  · filter_upwards [near_real] with t ht
    obtain ⟨hl, hq⟩ := ht
    have hLn := hl.ne'
    have hQn := hq.ne'
    read_chart [r, rubi01_02_01_03Rule048LinearPowerTimesLinearTimesQuadraticPowerReductionAsWritten, rubi01_02_01_03Rule048LinearPowerTimesLinearTimesQuadraticPowerReduction, env, witness, hl, hq, hLn, hQn] at ⊢
  · intro Φ
    read_chart [r, rubi01_02_01_03Rule048LinearPowerTimesLinearTimesQuadraticPowerReductionAsWritten, rubi01_02_01_03Rule048LinearPowerTimesLinearTimesQuadraticPowerReduction, env, witness] at ⊢

/-- The moving and stationary charts cover the unchanged written source. -/
theorem rubi01_02_01_03Rule048LinearPowerTimesLinearTimesQuadraticPowerReductionAsWritten_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_02_01_03Rule048LinearPowerTimesLinearTimesQuadraticPowerReductionAsWritten [] [rubi01_02_01_03Rule048LinearPowerTimesLinearTimesQuadraticPowerReductionAtStationaryAffine, rubi01_02_01_03Rule048LinearPowerTimesLinearTimesQuadraticPowerReductionByLoweringQuadraticOrder] .real := by
  refine ⟨by simp, ?_, ?_, ?_⟩
  · intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩
  · refine ⟨HeadInterpretation.none, witness, (0 : ℝ), by simp [HeadInterpretation.Admits], ?_, ?_⟩
    · read_chart [rubi01_02_01_03Rule048LinearPowerTimesLinearTimesQuadraticPowerReductionAsWritten, rubi01_02_01_03Rule048LinearPowerTimesLinearTimesQuadraticPowerReduction, witness] at ⊢
    · filter_upwards [near_real] with t ht
      obtain ⟨hl, hq⟩ := ht
      have hLn := hl.ne'
      have hQn := hq.ne'
      read_chart [rubi01_02_01_03Rule048LinearPowerTimesLinearTimesQuadraticPowerReductionAsWritten, rubi01_02_01_03Rule048LinearPowerTimesLinearTimesQuadraticPowerReduction, witness, hl, hq, hLn, hQn] at ⊢
  · intro E _ env t ht
    obtain ⟨hc, hx⟩ := ht
    have h := hc
    read_chart [rubi01_02_01_03Rule048LinearPowerTimesLinearTimesQuadraticPowerReductionAsWritten, rubi01_02_01_03Rule048LinearPowerTimesLinearTimesQuadraticPowerReduction] at h
    by_cases he : env "e" = 0
    · refine ⟨_, List.mem_cons_self, ?_, hx⟩
      read_chart [rubi01_02_01_03Rule048LinearPowerTimesLinearTimesQuadraticPowerReductionAtStationaryAffine, stationaryRule, stationaryTest, v, i, he] at ⊢
    · refine ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), ?_, hx⟩
      have balance : env "m" + 2 * env "p" + 3 = 0 := by tauto
      have hn : env "m" + 2 * env "p" + 1 ≠ 0 := by
        intro hz
        have : (2 : ℝ) = 0 := by linear_combination balance - hz
        norm_num at this
      read_chart [rubi01_02_01_03Rule048LinearPowerTimesLinearTimesQuadraticPowerReductionByLoweringQuadraticOrder, lowerRule, regularTest, divisor, order, v, i, add, mul, he, hn] at ⊢

theorem rubi01_02_01_03Rule048LinearPowerTimesLinearTimesQuadraticPowerReductionByLoweringQuadraticOrder_holds_complex :
    rubi01_02_01_03Rule048LinearPowerTimesLinearTimesQuadraticPowerReductionByLoweringQuadraticOrder.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| lower_sound InterpretationLaws.complex true

theorem rubi01_02_01_03Rule048LinearPowerTimesLinearTimesQuadraticPowerReductionAtStationaryAffine_holds_complex :
    rubi01_02_01_03Rule048LinearPowerTimesLinearTimesQuadraticPowerReductionAtStationaryAffine.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| stationary_sound InterpretationLaws.complex true

/-- At `x = 0`, let `b = 2`, `m = -5`, and all other parameters be one.
    The source has a value near zero but the written resultant divisor vanishes. -/
theorem rubi01_02_01_03Rule048LinearPowerTimesLinearTimesQuadraticPowerReductionAsWritten_not_holds_complex :
    ¬ rubi01_02_01_03Rule048LinearPowerTimesLinearTimesQuadraticPowerReductionAsWritten.HoldsForAllExponents .complex := by
  let r := rubi01_02_01_03Rule048LinearPowerTimesLinearTimesQuadraticPowerReductionAsWritten
  let env : String → ℂ := witness
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env (0 : ℂ) ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_01_03Rule048LinearPowerTimesLinearTimesQuadraticPowerReductionAsWritten, rubi01_02_01_03Rule048LinearPowerTimesLinearTimesQuadraticPowerReduction] at hi
    subst i
    rfl
  · read_chart [r, rubi01_02_01_03Rule048LinearPowerTimesLinearTimesQuadraticPowerReductionAsWritten, rubi01_02_01_03Rule048LinearPowerTimesLinearTimesQuadraticPowerReduction, env, witness] at ⊢
  · filter_upwards [near_complex] with t ht
    obtain ⟨hl, hq⟩ := ht
    have hLn := Complex.slitPlane_ne_zero hl
    have hQn := Complex.slitPlane_ne_zero hq
    read_chart [r, rubi01_02_01_03Rule048LinearPowerTimesLinearTimesQuadraticPowerReductionAsWritten, rubi01_02_01_03Rule048LinearPowerTimesLinearTimesQuadraticPowerReduction, env, witness, hl, hq, hLn, hQn] at ⊢
  · intro Φ
    read_chart [r, rubi01_02_01_03Rule048LinearPowerTimesLinearTimesQuadraticPowerReductionAsWritten, rubi01_02_01_03Rule048LinearPowerTimesLinearTimesQuadraticPowerReduction, env, witness] at ⊢

/-- The moving and stationary charts cover the unchanged written source. -/
theorem rubi01_02_01_03Rule048LinearPowerTimesLinearTimesQuadraticPowerReductionAsWritten_covered_by_variants_complex :
    CalculusRule.CoveredByVariants rubi01_02_01_03Rule048LinearPowerTimesLinearTimesQuadraticPowerReductionAsWritten [] [rubi01_02_01_03Rule048LinearPowerTimesLinearTimesQuadraticPowerReductionAtStationaryAffine, rubi01_02_01_03Rule048LinearPowerTimesLinearTimesQuadraticPowerReductionByLoweringQuadraticOrder] .complex := by
  refine ⟨by simp, ?_, ?_, ?_⟩
  · intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩
  · refine ⟨HeadInterpretation.none, witness, (0 : ℂ), by simp [HeadInterpretation.Admits], ?_, ?_⟩
    · read_chart [rubi01_02_01_03Rule048LinearPowerTimesLinearTimesQuadraticPowerReductionAsWritten, rubi01_02_01_03Rule048LinearPowerTimesLinearTimesQuadraticPowerReduction, witness] at ⊢
    · filter_upwards [near_complex] with t ht
      obtain ⟨hl, hq⟩ := ht
      have hLn := Complex.slitPlane_ne_zero hl
      have hQn := Complex.slitPlane_ne_zero hq
      read_chart [rubi01_02_01_03Rule048LinearPowerTimesLinearTimesQuadraticPowerReductionAsWritten, rubi01_02_01_03Rule048LinearPowerTimesLinearTimesQuadraticPowerReduction, witness, hl, hq, hLn, hQn] at ⊢
  · intro E _ env t ht
    obtain ⟨hc, hx⟩ := ht
    have h := hc
    read_chart [rubi01_02_01_03Rule048LinearPowerTimesLinearTimesQuadraticPowerReductionAsWritten, rubi01_02_01_03Rule048LinearPowerTimesLinearTimesQuadraticPowerReduction] at h
    by_cases he : env "e" = 0
    · refine ⟨_, List.mem_cons_self, ?_, hx⟩
      read_chart [rubi01_02_01_03Rule048LinearPowerTimesLinearTimesQuadraticPowerReductionAtStationaryAffine, stationaryRule, stationaryTest, v, i, he] at ⊢
    · refine ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), ?_, hx⟩
      have balance : env "m" + 2 * env "p" + 3 = 0 := by tauto
      have hn : env "m" + 2 * env "p" + 1 ≠ 0 := by
        intro hz
        have : (2 : ℂ) = 0 := by linear_combination balance - hz
        norm_num at this
      read_chart [rubi01_02_01_03Rule048LinearPowerTimesLinearTimesQuadraticPowerReductionByLoweringQuadraticOrder, lowerRule, regularTest, divisor, order, v, i, add, mul, he, hn] at ⊢

end OSR.Rubi
