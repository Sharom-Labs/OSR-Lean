module

public import OSR.Rubi.Chapter01.Section01_02_01_03.StatedRules025To042WithPowersOfLinearAndQuadratic
public import OSR.Toolkit.AffineQuadraticOrderLowering
public import OSR.Toolkit.VariantCoverage
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section

/-! # Lower the order at the quadratic weight's printed pole

The balanced result divides by `m+2p+2`. The alternative differentiates
one higher affine power without combining its branch with the quadratic
power. Its moving divisor `e(m+2p+1)` is nonzero at resonance when `e`
is nonzero, while the stationary chart needs no order divisor at all.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
open OSR.FractionalPower.RealCounterexample
open AffineQuadraticOrderLowering
open AffineQuadraticReciprocals (v i add mul)

private def witness {K : Type} [Ring K] (s : String) : K :=
  if s = "b" then 2 else if s = "m" then -4 else 1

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
def rubi01_02_01_03Rule037LinearPowerTimesLinearTimesQuadraticPowerClosedFormAsWritten : CalculusRule :=
  { rubi01_02_01_03Rule037LinearPowerTimesLinearTimesQuadraticPowerClosedForm with
    id := rubi01_02_01_03Rule037LinearPowerTimesLinearTimesQuadraticPowerClosedForm.id ++ "AsWritten"
    conditions := rubi01_02_01_03Rule037LinearPowerTimesLinearTimesQuadraticPowerClosedForm.conditions.take 2 }

/-- Lower the quadratic order, without ignoring the branches of the input powers. -/
def rubi01_02_01_03Rule037LinearPowerTimesLinearTimesQuadraticPowerClosedFormByLoweringQuadraticOrder : CalculusRule :=
  lowerRule rubi01_02_01_03Rule037LinearPowerTimesLinearTimesQuadraticPowerClosedForm true

/-- Pull out the affine power when its slope is zero. -/
def rubi01_02_01_03Rule037LinearPowerTimesLinearTimesQuadraticPowerClosedFormAtStationaryAffine : CalculusRule :=
  stationaryRule rubi01_02_01_03Rule037LinearPowerTimesLinearTimesQuadraticPowerClosedForm true

theorem rubi01_02_01_03Rule037LinearPowerTimesLinearTimesQuadraticPowerClosedFormByLoweringQuadraticOrder_holds_real :
    rubi01_02_01_03Rule037LinearPowerTimesLinearTimesQuadraticPowerClosedFormByLoweringQuadraticOrder.HoldsForAllExponents .real :=
  lower_sound InterpretationLaws.real true

theorem rubi01_02_01_03Rule037LinearPowerTimesLinearTimesQuadraticPowerClosedFormAtStationaryAffine_holds_real :
    rubi01_02_01_03Rule037LinearPowerTimesLinearTimesQuadraticPowerClosedFormAtStationaryAffine.HoldsForAllExponents .real :=
  stationary_sound InterpretationLaws.real true

/-- At `x = 0`, let `b = 2`, `m = -4`, and all other parameters be one.
    The source has a value near zero but the written divisor `m+2p+2` vanishes. -/
theorem rubi01_02_01_03Rule037LinearPowerTimesLinearTimesQuadraticPowerClosedFormAsWritten_not_holds_real :
    ¬ rubi01_02_01_03Rule037LinearPowerTimesLinearTimesQuadraticPowerClosedFormAsWritten.HoldsForAllExponents .real := by
  let r := rubi01_02_01_03Rule037LinearPowerTimesLinearTimesQuadraticPowerClosedFormAsWritten
  let env : String → ℝ := witness
  refine not_holdsOnDomain_of_closed_form_undefined (r := r) rfl env (0 : ℝ) ?_ ?_ ?_
  · read_chart [r, rubi01_02_01_03Rule037LinearPowerTimesLinearTimesQuadraticPowerClosedFormAsWritten, rubi01_02_01_03Rule037LinearPowerTimesLinearTimesQuadraticPowerClosedForm, env, witness] at ⊢
  · filter_upwards [near_real] with t ht
    obtain ⟨hl, hq⟩ := ht
    have hLn := hl.ne'
    have hQn := hq.ne'
    read_chart [r, rubi01_02_01_03Rule037LinearPowerTimesLinearTimesQuadraticPowerClosedFormAsWritten, rubi01_02_01_03Rule037LinearPowerTimesLinearTimesQuadraticPowerClosedForm, env, witness, hl, hq, hLn, hQn] at ⊢
  · read_chart [r, rubi01_02_01_03Rule037LinearPowerTimesLinearTimesQuadraticPowerClosedFormAsWritten, rubi01_02_01_03Rule037LinearPowerTimesLinearTimesQuadraticPowerClosedForm, env, witness] at ⊢

theorem rubi01_02_01_03Rule037LinearPowerTimesLinearTimesQuadraticPowerClosedFormByLoweringQuadraticOrder_holds_complex :
    rubi01_02_01_03Rule037LinearPowerTimesLinearTimesQuadraticPowerClosedFormByLoweringQuadraticOrder.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| lower_sound InterpretationLaws.complex true

theorem rubi01_02_01_03Rule037LinearPowerTimesLinearTimesQuadraticPowerClosedFormAtStationaryAffine_holds_complex :
    rubi01_02_01_03Rule037LinearPowerTimesLinearTimesQuadraticPowerClosedFormAtStationaryAffine.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| stationary_sound InterpretationLaws.complex true

/-- At `x = 0`, let `b = 2`, `m = -4`, and all other parameters be one.
    The source has a value near zero but the written divisor `m+2p+2` vanishes. -/
theorem rubi01_02_01_03Rule037LinearPowerTimesLinearTimesQuadraticPowerClosedFormAsWritten_not_holds_complex :
    ¬ rubi01_02_01_03Rule037LinearPowerTimesLinearTimesQuadraticPowerClosedFormAsWritten.HoldsForAllExponents .complex := by
  let r := rubi01_02_01_03Rule037LinearPowerTimesLinearTimesQuadraticPowerClosedFormAsWritten
  let env : String → ℂ := witness
  refine not_holdsOnDomain_of_closed_form_undefined (r := r) rfl env (0 : ℂ) ?_ ?_ ?_
  · read_chart [r, rubi01_02_01_03Rule037LinearPowerTimesLinearTimesQuadraticPowerClosedFormAsWritten, rubi01_02_01_03Rule037LinearPowerTimesLinearTimesQuadraticPowerClosedForm, env, witness] at ⊢
  · filter_upwards [near_complex] with t ht
    obtain ⟨hl, hq⟩ := ht
    have hLn := Complex.slitPlane_ne_zero hl
    have hQn := Complex.slitPlane_ne_zero hq
    read_chart [r, rubi01_02_01_03Rule037LinearPowerTimesLinearTimesQuadraticPowerClosedFormAsWritten, rubi01_02_01_03Rule037LinearPowerTimesLinearTimesQuadraticPowerClosedForm, env, witness, hl, hq, hLn, hQn] at ⊢
  · read_chart [r, rubi01_02_01_03Rule037LinearPowerTimesLinearTimesQuadraticPowerClosedFormAsWritten, rubi01_02_01_03Rule037LinearPowerTimesLinearTimesQuadraticPowerClosedForm, env, witness] at ⊢

end OSR.Rubi
