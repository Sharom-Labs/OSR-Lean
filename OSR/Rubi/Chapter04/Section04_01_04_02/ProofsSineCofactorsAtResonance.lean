module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_04_02.StatedRules015To029WithPowersOfLinearInSin
public import OSR.Toolkit.RationalHalfAngle
public import OSR.Toolkit.SubstitutionDomain
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.ConstantPrimitive
import OSR.Toolkit.LocallyConstantOffCut
import OSR.Toolkit.SubstitutionValues
import OSR.Toolkit.TrigReduction
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.FractionalPower.RealCounterexample Filter Topology

local macro "principal_defined" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| norm_num [$ts,*, ConditionHoldsWithPrincipalValues, HasValueOffCuts, Function.update,
    evalWithPowers, intValue?_eq_some_iff, Expr.variesWith, Expr.varList, PrincipalDomain.complex, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles,
    PowerExtension.complex, Complex.mem_slitPlane_iff])

private def resonanceSample {𝕜 : Type} [Ring 𝕜] (s : String) : 𝕜 :=
  if s = "e" then 0 else if s = "a" then 2 else if s = "c" then 3 else if s = "n" then -3 else 1

/-- Retain the release selectors without the scalar divisor conditions. -/
def rubi04_01_04_02Rule021TwoPowersOfLinearInSinTimesQuadraticInSinReductionAsPrinted : CalculusRule := { rubi04_01_04_02Rule021TwoPowersOfLinearInSinTimesQuadraticInSinReduction with
  id := "integration.rubi04_01_04_02Rule021TwoPowersOfLinearInSinTimesQuadraticInSinReductionAsPrinted"
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2)))) (.int 0),
    .gt (.var "m") (.int 0),
    .or (.or (.nint (.var "n")) (.ge (.int 0) (.var "n"))) (.int (.var "m")),
    .or (.or (.or (.nint (.var "n")) (.ge (.int 0) (.var "n"))) (.ne (.var "a") (.int 0))) (.eq (.var "c") (.int 0))] }

/-- With `m = 1` and `n = -3`, the printed denominator vanishes at a regular source point. -/
theorem rubi04_01_04_02Rule021TwoPowersOfLinearInSinTimesQuadraticInSinReductionAsPrinted_not_holds_real : ¬ rubi04_01_04_02Rule021TwoPowersOfLinearInSinTimesQuadraticInSinReductionAsPrinted.HoldsForAllExponents .real := by
  refine not_holdsOnDomain_of_reduction_result_undefined (r := rubi04_01_04_02Rule021TwoPowersOfLinearInSinTimesQuadraticInSinReductionAsPrinted) rfl ?_ resonanceSample (0 : ℝ) ?_ ?_ ?_
  · intro i hi
    obtain rfl := List.mem_singleton.mp hi
    rfl
  · intro i hi
    simp only [rubi04_01_04_02Rule021TwoPowersOfLinearInSinTimesQuadraticInSinReductionAsPrinted, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      real_defined [rubi04_01_04_02Rule021TwoPowersOfLinearInSinTimesQuadraticInSinReductionAsPrinted, rubi04_01_04_02Rule021TwoPowersOfLinearInSinTimesQuadraticInSinReduction, resonanceSample, FieldInterpretation.real, PowerExtension.real]
  · have hU : Continuous (fun x : ℝ => 2 + Real.sin x) := by fun_prop
    have hV : Continuous (fun x : ℝ => 3 + Real.sin x) := by fun_prop
    filter_upwards [hU.continuousAt.eventually (lt_mem_nhds (show (0 : ℝ) < 2 + Real.sin 0 by norm_num)),
      hV.continuousAt.eventually (lt_mem_nhds (show (0 : ℝ) < 3 + Real.sin 0 by norm_num))] with x hu hv
    real_defined [rubi04_01_04_02Rule021TwoPowersOfLinearInSinTimesQuadraticInSinReductionAsPrinted, rubi04_01_04_02Rule021TwoPowersOfLinearInSinTimesQuadraticInSinReduction, resonanceSample, FieldInterpretation.real, PowerExtension.real, hu, hv]
  · intro Φ
    real_defined [rubi04_01_04_02Rule021TwoPowersOfLinearInSinTimesQuadraticInSinReductionAsPrinted, rubi04_01_04_02Rule021TwoPowersOfLinearInSinTimesQuadraticInSinReduction, resonanceSample, FieldInterpretation.real, PowerExtension.real, assignmentWithIntegralValues, CalculusRule.residualIntegralHoles]

/-- With `m = 1` and `n = -3`, the printed denominator vanishes at a regular source point. -/
theorem rubi04_01_04_02Rule021TwoPowersOfLinearInSinTimesQuadraticInSinReductionAsPrinted_not_holds_complex : ¬ rubi04_01_04_02Rule021TwoPowersOfLinearInSinTimesQuadraticInSinReductionAsPrinted.HoldsForAllExponents .complex := by
  refine not_holdsOnDomain_of_reduction_result_undefined (r := rubi04_01_04_02Rule021TwoPowersOfLinearInSinTimesQuadraticInSinReductionAsPrinted) rfl ?_ resonanceSample (0 : ℂ) ?_ ?_ ?_
  · intro i hi
    obtain rfl := List.mem_singleton.mp hi
    rfl
  · intro i hi
    simp only [rubi04_01_04_02Rule021TwoPowersOfLinearInSinTimesQuadraticInSinReductionAsPrinted, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      principal_defined [rubi04_01_04_02Rule021TwoPowersOfLinearInSinTimesQuadraticInSinReductionAsPrinted, rubi04_01_04_02Rule021TwoPowersOfLinearInSinTimesQuadraticInSinReduction, resonanceSample, FieldInterpretation.complex, PowerExtension.complex]
  · have hU : Continuous (fun x : ℂ => 2 + Complex.sin x) := by fun_prop
    have hV : Continuous (fun x : ℂ => 3 + Complex.sin x) := by fun_prop
    filter_upwards [hU.continuousAt.eventually (Complex.isOpen_slitPlane.mem_nhds (show (2 + Complex.sin 0) ∈ Complex.slitPlane by norm_num [Complex.mem_slitPlane_iff])),
      hV.continuousAt.eventually (Complex.isOpen_slitPlane.mem_nhds (show (3 + Complex.sin 0) ∈ Complex.slitPlane by norm_num [Complex.mem_slitPlane_iff]))] with x hu hv
    principal_defined [rubi04_01_04_02Rule021TwoPowersOfLinearInSinTimesQuadraticInSinReductionAsPrinted, rubi04_01_04_02Rule021TwoPowersOfLinearInSinTimesQuadraticInSinReduction, resonanceSample, FieldInterpretation.complex, PowerExtension.complex, Complex.slitPlane_ne_zero hu, Complex.slitPlane_ne_zero hv, show ∃ k : ℤ, (1 : ℂ) = k from ⟨1, by norm_num⟩,
      show ∃ k : ℤ, (-3 : ℂ) = k from ⟨-3, by norm_num⟩]
  · intro Φ
    principal_defined [rubi04_01_04_02Rule021TwoPowersOfLinearInSinTimesQuadraticInSinReductionAsPrinted, rubi04_01_04_02Rule021TwoPowersOfLinearInSinTimesQuadraticInSinReduction, resonanceSample, FieldInterpretation.complex, PowerExtension.complex, assignmentWithIntegralValues, CalculusRule.residualIntegralHoles]

/-- Multiply the source by x when the source is constant. -/
def rubi04_01_04_02Rule021TwoPowersOfLinearInSinTimesQuadraticInSinReductionConstantPhase : CalculusRule := { rubi04_01_04_02Rule021TwoPowersOfLinearInSinTimesQuadraticInSinReduction with
  id := "integration.rubi04_01_04_02Rule021TwoPowersOfLinearInSinTimesQuadraticInSinReductionConstantPhase"
  shape := .antideriv
  conditions := [.eq (.var "f") (.int 0)]
  result := .app2 .mul (.var "x") rubi04_01_04_02Rule021TwoPowersOfLinearInSinTimesQuadraticInSinReduction.body
  integrals := []
  substs := [] }

theorem rubi04_01_04_02Rule021TwoPowersOfLinearInSinTimesQuadraticInSinReductionConstantPhase_holds_real : rubi04_01_04_02Rule021TwoPowersOfLinearInSinTimesQuadraticInSinReductionConstantPhase.HoldsForAllExponents .real := by
  apply holds_constant_body_primitive (r := rubi04_01_04_02Rule021TwoPowersOfLinearInSinTimesQuadraticInSinReductionConstantPhase) rfl
  · intro env t hD
    simpa [rubi04_01_04_02Rule021TwoPowersOfLinearInSinTimesQuadraticInSinReductionConstantPhase, rubi04_01_04_02Rule021TwoPowersOfLinearInSinTimesQuadraticInSinReduction, HasValueOffCuts, DefinedWithPowers, evalWithPowers, Function.update, FieldInterpretation.real] using hD
  · intro env hc v t
    have z := hc (.eq (.var "f") (.int 0)) (by simp [rubi04_01_04_02Rule021TwoPowersOfLinearInSinTimesQuadraticInSinReductionConstantPhase])
    have hz : env "f" = 0 := by
      simpa [ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, DefinedWithPowers, HasValueOffCuts, evalWithPowers] using z
    simp [rubi04_01_04_02Rule021TwoPowersOfLinearInSinTimesQuadraticInSinReductionConstantPhase, rubi04_01_04_02Rule021TwoPowersOfLinearInSinTimesQuadraticInSinReduction, HasValueOffCuts, DefinedWithPowers, evalWithPowers, Function.update, FieldInterpretation.real, *, ComplexFunctions.sqrt]
  · intro env t
    rfl

theorem rubi04_01_04_02Rule021TwoPowersOfLinearInSinTimesQuadraticInSinReductionConstantPhase_holds_complex : rubi04_01_04_02Rule021TwoPowersOfLinearInSinTimesQuadraticInSinReductionConstantPhase.HoldsForAllExponents .complex := by
  apply holds_constant_body_primitive (r := rubi04_01_04_02Rule021TwoPowersOfLinearInSinTimesQuadraticInSinReductionConstantPhase) rfl
  · intro env t hD
    simpa [rubi04_01_04_02Rule021TwoPowersOfLinearInSinTimesQuadraticInSinReductionConstantPhase, rubi04_01_04_02Rule021TwoPowersOfLinearInSinTimesQuadraticInSinReduction, HasValueOffCuts, DefinedWithPowers, evalWithPowers, Function.update, FieldInterpretation.complex] using hD
  · intro env hc v t
    have z := hc (.eq (.var "f") (.int 0)) (by simp [rubi04_01_04_02Rule021TwoPowersOfLinearInSinTimesQuadraticInSinReductionConstantPhase])
    have hz : env "f" = 0 := by
      simpa [ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, DefinedWithPowers, HasValueOffCuts, evalWithPowers] using z
    simp [rubi04_01_04_02Rule021TwoPowersOfLinearInSinTimesQuadraticInSinReductionConstantPhase, rubi04_01_04_02Rule021TwoPowersOfLinearInSinTimesQuadraticInSinReduction, HasValueOffCuts, DefinedWithPowers, evalWithPowers, Function.update, FieldInterpretation.complex, *, ComplexFunctions.sqrt]
  · intro env t
    rfl

/-- Rationalize the sine without distributing powers across either base. -/
def rubi04_01_04_02Rule021TwoPowersOfLinearInSinTimesQuadraticInSinReductionHalfAngleForm : CalculusRule :=
  { rationalHalfAngleRule rubi04_01_04_02Rule021TwoPowersOfLinearInSinTimesQuadraticInSinReduction (fun _ s => (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") s)) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") s)) (.var "n"))) (.app2 .add (.app2 .add (.var "A") (.app2 .mul (.var "B") s)) (.app2 .mul (.var "C") (.pow s (.int 2)))))) with
    excluded := [.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))] }

def rubi04_01_04_02Rule021TwoPowersOfLinearInSinTimesQuadraticInSinReductionHalfAngleForm.heads : List HeadSemantics := []

theorem rubi04_01_04_02Rule021TwoPowersOfLinearInSinTimesQuadraticInSinReductionHalfAngleForm_excluded_points_isolated {𝕜 : Type} [RCLike 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ExcludedPointsAreIsolatedForAllExponents I P "x" rubi04_01_04_02Rule021TwoPowersOfLinearInSinTimesQuadraticInSinReductionHalfAngleForm.conditions rubi04_01_04_02Rule021TwoPowersOfLinearInSinTimesQuadraticInSinReductionHalfAngleForm.body rubi04_01_04_02Rule021TwoPowersOfLinearInSinTimesQuadraticInSinReductionHalfAngleForm.excluded := by
  intro env hc t _ e he
  have hf := L.allConditionsHold_of_conditions_with_heads hc
  simp only [rubi04_01_04_02Rule021TwoPowersOfLinearInSinTimesQuadraticInSinReductionHalfAngleForm, rationalHalfAngleRule] at hf
  slope_values [rationalHalfAngleRule] at hf
  obtain rfl := List.mem_singleton.mp he
  exact (L.fn.eventually_cos_linear_ne_zero (env "e") hf t).mono fun v hv => by
    simpa [DefinedWithPowers, evalWithPowers, Function.update] using hv

theorem rubi04_01_04_02Rule021TwoPowersOfLinearInSinTimesQuadraticInSinReductionHalfAngleForm_holds_of_laws {𝕜 : Type} [RCLike 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (hM : NonzeroDerivativeMapsAreOpen 𝕜) :
    SubstitutionHoldsForAllExponents I P "x"
      rubi04_01_04_02Rule021TwoPowersOfLinearInSinTimesQuadraticInSinReductionHalfAngleForm.conditions
      (undefinedAtZerosOf rubi04_01_04_02Rule021TwoPowersOfLinearInSinTimesQuadraticInSinReductionHalfAngleForm.body rubi04_01_04_02Rule021TwoPowersOfLinearInSinTimesQuadraticInSinReductionHalfAngleForm.excluded)
      rubi04_01_04_02Rule021TwoPowersOfLinearInSinTimesQuadraticInSinReductionHalfAngleForm.result
      rubi04_01_04_02Rule021TwoPowersOfLinearInSinTimesQuadraticInSinReductionHalfAngleForm.integrals
      rubi04_01_04_02Rule021TwoPowersOfLinearInSinTimesQuadraticInSinReductionHalfAngleForm.substs := by
  refine L.substitution_holds_of_locally_constant_factor hM (zs := [])
    (fun _ _ _ h => ⟨h, rfl, by simp⟩) _ (by rfl) (by decide) fun env hc t ht _ => ?_
  simp only [List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, forall_true_left]
  simp only [rubi04_01_04_02Rule021TwoPowersOfLinearInSinTimesQuadraticInSinReductionHalfAngleForm, rationalHalfAngleRule, undefinedAtZerosOf] at hc ht ⊢
  slope_values [rubi04_01_04_02Rule021TwoPowersOfLinearInSinTimesQuadraticInSinReduction] at hc ht ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env "A" = A, env "B" = B, env "C" = C at *
  have hf : f ≠ 0 := hc
  refine ⟨2*f⁻¹, .of_forall fun x hx => ?_⟩
  let u := 2⁻¹ * (e+f*x)
  have hu : 2*u = e+f*x := by dsimp [u]; ring
  have hcos : I.cos (e+f*x) = I.cos u^2 - I.sin u^2 := by
    rw [← hu, L.fn.cos_two]
    linear_combination -(L.fn.sq u)
  have hsin : I.sin (e+f*x) = 2 * I.sin u * I.cos u := hu ▸ L.fn.sin_two u
  obtain ⟨hx, hC⟩ := hx
  have hC' : I.cos u^2 - I.sin u^2 ≠ 0 := hcos ▸ hC
  have H := rational_half_angle_values (I.sin u) (I.cos u) f (L.fn.sq u) hC' hf
  obtain ⟨hB, hQ, hCeq, hSeq, hDy, hDy0⟩ := H
  dsimp [u] at hCeq hSeq hDy hDy0 hQ hB hcos hsin
  simp only [hSeq, ← hsin, one_mul]
  refine ⟨hB, ⟨hQ, ⟨⟨⟨hQ, hx.1⟩, hQ, hx.2⟩, hQ, hQ⟩⟩, hf, trivial, ?_, hDy0⟩

  rw [hDy]
  generalize 1 + ((I.cos u + I.sin u) * (I.cos u + -I.sin u)⁻¹)^2 = q at hQ ⊢
  field_simp; ring

theorem rubi04_01_04_02Rule021TwoPowersOfLinearInSinTimesQuadraticInSinReductionHalfAngleForm_holds_real : rubi04_01_04_02Rule021TwoPowersOfLinearInSinTimesQuadraticInSinReductionHalfAngleForm.HoldsForAllExponentsWithHeads rubi04_01_04_02Rule021TwoPowersOfLinearInSinTimesQuadraticInSinReductionHalfAngleForm.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_04_02Rule021TwoPowersOfLinearInSinTimesQuadraticInSinReductionHalfAngleForm.heads], fun E _ =>
    ⟨rubi04_01_04_02Rule021TwoPowersOfLinearInSinTimesQuadraticInSinReductionHalfAngleForm_excluded_points_isolated (InterpretationLaws.realWithHeads E),
      rubi04_01_04_02Rule021TwoPowersOfLinearInSinTimesQuadraticInSinReductionHalfAngleForm_holds_of_laws (InterpretationLaws.realWithHeads E) nonzeroDerivativeMapsAreOpen_real⟩⟩

theorem rubi04_01_04_02Rule021TwoPowersOfLinearInSinTimesQuadraticInSinReductionHalfAngleForm_holds_complex : rubi04_01_04_02Rule021TwoPowersOfLinearInSinTimesQuadraticInSinReductionHalfAngleForm.HoldsForAllExponentsWithHeads rubi04_01_04_02Rule021TwoPowersOfLinearInSinTimesQuadraticInSinReductionHalfAngleForm.heads .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_04_02Rule021TwoPowersOfLinearInSinTimesQuadraticInSinReductionHalfAngleForm.heads], fun E _ =>
    ⟨rubi04_01_04_02Rule021TwoPowersOfLinearInSinTimesQuadraticInSinReductionHalfAngleForm_excluded_points_isolated (InterpretationLaws.complexWithHeads E),
      rubi04_01_04_02Rule021TwoPowersOfLinearInSinTimesQuadraticInSinReductionHalfAngleForm_holds_of_laws (InterpretationLaws.complexWithHeads E) nonzeroDerivativeMapsAreOpen_complex⟩⟩

/-- Retain the release selectors without the scalar divisor conditions. -/
def rubi04_01_04_02Rule022TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionAsPrinted : CalculusRule := { rubi04_01_04_02Rule022TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction with
  id := "integration.rubi04_01_04_02Rule022TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionAsPrinted"
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2)))) (.int 0),
    .gt (.var "m") (.int 0),
    .or (.or (.nint (.var "n")) (.ge (.int 0) (.var "n"))) (.int (.var "m")),
    .or (.or (.or (.nint (.var "n")) (.ge (.int 0) (.var "n"))) (.ne (.var "a") (.int 0))) (.eq (.var "c") (.int 0))] }

/-- With `m = 1` and `n = -3`, the printed denominator vanishes at a regular source point. -/
theorem rubi04_01_04_02Rule022TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionAsPrinted_not_holds_real : ¬ rubi04_01_04_02Rule022TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionAsPrinted.HoldsForAllExponents .real := by
  refine not_holdsOnDomain_of_reduction_result_undefined (r := rubi04_01_04_02Rule022TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionAsPrinted) rfl ?_ resonanceSample (0 : ℝ) ?_ ?_ ?_
  · intro i hi
    obtain rfl := List.mem_singleton.mp hi
    rfl
  · intro i hi
    simp only [rubi04_01_04_02Rule022TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionAsPrinted, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      real_defined [rubi04_01_04_02Rule022TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionAsPrinted, rubi04_01_04_02Rule022TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction, resonanceSample, FieldInterpretation.real, PowerExtension.real]
  · have hU : Continuous (fun x : ℝ => 2 + Real.sin x) := by fun_prop
    have hV : Continuous (fun x : ℝ => 3 + Real.sin x) := by fun_prop
    filter_upwards [hU.continuousAt.eventually (lt_mem_nhds (show (0 : ℝ) < 2 + Real.sin 0 by norm_num)),
      hV.continuousAt.eventually (lt_mem_nhds (show (0 : ℝ) < 3 + Real.sin 0 by norm_num))] with x hu hv
    real_defined [rubi04_01_04_02Rule022TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionAsPrinted, rubi04_01_04_02Rule022TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction, resonanceSample, FieldInterpretation.real, PowerExtension.real, hu, hv]
  · intro Φ
    real_defined [rubi04_01_04_02Rule022TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionAsPrinted, rubi04_01_04_02Rule022TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction, resonanceSample, FieldInterpretation.real, PowerExtension.real, assignmentWithIntegralValues, CalculusRule.residualIntegralHoles]

/-- With `m = 1` and `n = -3`, the printed denominator vanishes at a regular source point. -/
theorem rubi04_01_04_02Rule022TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionAsPrinted_not_holds_complex : ¬ rubi04_01_04_02Rule022TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionAsPrinted.HoldsForAllExponents .complex := by
  refine not_holdsOnDomain_of_reduction_result_undefined (r := rubi04_01_04_02Rule022TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionAsPrinted) rfl ?_ resonanceSample (0 : ℂ) ?_ ?_ ?_
  · intro i hi
    obtain rfl := List.mem_singleton.mp hi
    rfl
  · intro i hi
    simp only [rubi04_01_04_02Rule022TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionAsPrinted, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      principal_defined [rubi04_01_04_02Rule022TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionAsPrinted, rubi04_01_04_02Rule022TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction, resonanceSample, FieldInterpretation.complex, PowerExtension.complex]
  · have hU : Continuous (fun x : ℂ => 2 + Complex.sin x) := by fun_prop
    have hV : Continuous (fun x : ℂ => 3 + Complex.sin x) := by fun_prop
    filter_upwards [hU.continuousAt.eventually (Complex.isOpen_slitPlane.mem_nhds (show (2 + Complex.sin 0) ∈ Complex.slitPlane by norm_num [Complex.mem_slitPlane_iff])),
      hV.continuousAt.eventually (Complex.isOpen_slitPlane.mem_nhds (show (3 + Complex.sin 0) ∈ Complex.slitPlane by norm_num [Complex.mem_slitPlane_iff]))] with x hu hv
    principal_defined [rubi04_01_04_02Rule022TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionAsPrinted, rubi04_01_04_02Rule022TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction, resonanceSample, FieldInterpretation.complex, PowerExtension.complex, Complex.slitPlane_ne_zero hu, Complex.slitPlane_ne_zero hv, show ∃ k : ℤ, (1 : ℂ) = k from ⟨1, by norm_num⟩,
      show ∃ k : ℤ, (-3 : ℂ) = k from ⟨-3, by norm_num⟩]
  · intro Φ
    principal_defined [rubi04_01_04_02Rule022TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionAsPrinted, rubi04_01_04_02Rule022TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction, resonanceSample, FieldInterpretation.complex, PowerExtension.complex, assignmentWithIntegralValues, CalculusRule.residualIntegralHoles]

/-- Multiply the source by x when the source is constant. -/
def rubi04_01_04_02Rule022TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionConstantPhase : CalculusRule := { rubi04_01_04_02Rule022TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction with
  id := "integration.rubi04_01_04_02Rule022TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionConstantPhase"
  shape := .antideriv
  conditions := [.eq (.var "f") (.int 0)]
  result := .app2 .mul (.var "x") rubi04_01_04_02Rule022TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction.body
  integrals := []
  substs := [] }

theorem rubi04_01_04_02Rule022TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionConstantPhase_holds_real : rubi04_01_04_02Rule022TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionConstantPhase.HoldsForAllExponents .real := by
  apply holds_constant_body_primitive (r := rubi04_01_04_02Rule022TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionConstantPhase) rfl
  · intro env t hD
    simpa [rubi04_01_04_02Rule022TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionConstantPhase, rubi04_01_04_02Rule022TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction, HasValueOffCuts, DefinedWithPowers, evalWithPowers, Function.update, FieldInterpretation.real] using hD
  · intro env hc v t
    have z := hc (.eq (.var "f") (.int 0)) (by simp [rubi04_01_04_02Rule022TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionConstantPhase])
    have hz : env "f" = 0 := by
      simpa [ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, DefinedWithPowers, HasValueOffCuts, evalWithPowers] using z
    simp [rubi04_01_04_02Rule022TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionConstantPhase, rubi04_01_04_02Rule022TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction, HasValueOffCuts, DefinedWithPowers, evalWithPowers, Function.update, FieldInterpretation.real, *, ComplexFunctions.sqrt]
  · intro env t
    rfl

theorem rubi04_01_04_02Rule022TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionConstantPhase_holds_complex : rubi04_01_04_02Rule022TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionConstantPhase.HoldsForAllExponents .complex := by
  apply holds_constant_body_primitive (r := rubi04_01_04_02Rule022TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionConstantPhase) rfl
  · intro env t hD
    simpa [rubi04_01_04_02Rule022TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionConstantPhase, rubi04_01_04_02Rule022TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction, HasValueOffCuts, DefinedWithPowers, evalWithPowers, Function.update, FieldInterpretation.complex] using hD
  · intro env hc v t
    have z := hc (.eq (.var "f") (.int 0)) (by simp [rubi04_01_04_02Rule022TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionConstantPhase])
    have hz : env "f" = 0 := by
      simpa [ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, DefinedWithPowers, HasValueOffCuts, evalWithPowers] using z
    simp [rubi04_01_04_02Rule022TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionConstantPhase, rubi04_01_04_02Rule022TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction, HasValueOffCuts, DefinedWithPowers, evalWithPowers, Function.update, FieldInterpretation.complex, *, ComplexFunctions.sqrt]
  · intro env t
    rfl

/-- Rationalize the sine without distributing powers across either base. -/
def rubi04_01_04_02Rule022TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionHalfAngleForm : CalculusRule :=
  { rationalHalfAngleRule rubi04_01_04_02Rule022TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction (fun _ s => (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") s)) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") s)) (.var "n"))) (.app2 .add (.var "A") (.app2 .mul (.var "C") (.pow s (.int 2)))))) with
    excluded := [.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))] }

def rubi04_01_04_02Rule022TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionHalfAngleForm.heads : List HeadSemantics := []

theorem rubi04_01_04_02Rule022TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionHalfAngleForm_excluded_points_isolated {𝕜 : Type} [RCLike 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ExcludedPointsAreIsolatedForAllExponents I P "x" rubi04_01_04_02Rule022TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionHalfAngleForm.conditions rubi04_01_04_02Rule022TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionHalfAngleForm.body rubi04_01_04_02Rule022TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionHalfAngleForm.excluded := by
  intro env hc t _ e he
  have hf := L.allConditionsHold_of_conditions_with_heads hc
  simp only [rubi04_01_04_02Rule022TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionHalfAngleForm, rationalHalfAngleRule] at hf
  slope_values [rationalHalfAngleRule] at hf
  obtain rfl := List.mem_singleton.mp he
  exact (L.fn.eventually_cos_linear_ne_zero (env "e") hf t).mono fun v hv => by
    simpa [DefinedWithPowers, evalWithPowers, Function.update] using hv

theorem rubi04_01_04_02Rule022TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionHalfAngleForm_holds_of_laws {𝕜 : Type} [RCLike 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (hM : NonzeroDerivativeMapsAreOpen 𝕜) :
    SubstitutionHoldsForAllExponents I P "x"
      rubi04_01_04_02Rule022TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionHalfAngleForm.conditions
      (undefinedAtZerosOf rubi04_01_04_02Rule022TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionHalfAngleForm.body rubi04_01_04_02Rule022TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionHalfAngleForm.excluded)
      rubi04_01_04_02Rule022TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionHalfAngleForm.result
      rubi04_01_04_02Rule022TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionHalfAngleForm.integrals
      rubi04_01_04_02Rule022TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionHalfAngleForm.substs := by
  refine L.substitution_holds_of_locally_constant_factor hM (zs := [])
    (fun _ _ _ h => ⟨h, rfl, by simp⟩) _ (by rfl) (by decide) fun env hc t ht _ => ?_
  simp only [List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, forall_true_left]
  simp only [rubi04_01_04_02Rule022TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionHalfAngleForm, rationalHalfAngleRule, undefinedAtZerosOf] at hc ht ⊢
  slope_values [rubi04_01_04_02Rule022TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction] at hc ht ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env "A" = A, env "C" = C at *
  have hf : f ≠ 0 := hc
  refine ⟨2*f⁻¹, .of_forall fun x hx => ?_⟩
  let u := 2⁻¹ * (e+f*x)
  have hu : 2*u = e+f*x := by dsimp [u]; ring
  have hcos : I.cos (e+f*x) = I.cos u^2 - I.sin u^2 := by
    rw [← hu, L.fn.cos_two]
    linear_combination -(L.fn.sq u)
  have hsin : I.sin (e+f*x) = 2 * I.sin u * I.cos u := hu ▸ L.fn.sin_two u
  obtain ⟨hx, hC⟩ := hx
  have hC' : I.cos u^2 - I.sin u^2 ≠ 0 := hcos ▸ hC
  have H := rational_half_angle_values (I.sin u) (I.cos u) f (L.fn.sq u) hC' hf
  obtain ⟨hB, hQ, hCeq, hSeq, hDy, hDy0⟩ := H
  dsimp [u] at hCeq hSeq hDy hDy0 hQ hB hcos hsin
  simp only [hSeq, ← hsin, one_mul]
  refine ⟨hB, ⟨hQ, ⟨⟨⟨hQ, hx.1⟩, hQ, hx.2⟩, hQ⟩⟩, hf, trivial, ?_, hDy0⟩

  rw [hDy]
  generalize 1 + ((I.cos u + I.sin u) * (I.cos u + -I.sin u)⁻¹)^2 = q at hQ ⊢
  field_simp; ring

theorem rubi04_01_04_02Rule022TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionHalfAngleForm_holds_real : rubi04_01_04_02Rule022TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionHalfAngleForm.HoldsForAllExponentsWithHeads rubi04_01_04_02Rule022TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionHalfAngleForm.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_04_02Rule022TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionHalfAngleForm.heads], fun E _ =>
    ⟨rubi04_01_04_02Rule022TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionHalfAngleForm_excluded_points_isolated (InterpretationLaws.realWithHeads E),
      rubi04_01_04_02Rule022TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionHalfAngleForm_holds_of_laws (InterpretationLaws.realWithHeads E) nonzeroDerivativeMapsAreOpen_real⟩⟩

theorem rubi04_01_04_02Rule022TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionHalfAngleForm_holds_complex : rubi04_01_04_02Rule022TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionHalfAngleForm.HoldsForAllExponentsWithHeads rubi04_01_04_02Rule022TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionHalfAngleForm.heads .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_04_02Rule022TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionHalfAngleForm.heads], fun E _ =>
    ⟨rubi04_01_04_02Rule022TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionHalfAngleForm_excluded_points_isolated (InterpretationLaws.complexWithHeads E),
      rubi04_01_04_02Rule022TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionHalfAngleForm_holds_of_laws (InterpretationLaws.complexWithHeads E) nonzeroDerivativeMapsAreOpen_complex⟩⟩

end OSR.Rubi
