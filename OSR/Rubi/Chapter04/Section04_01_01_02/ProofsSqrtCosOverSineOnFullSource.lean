module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_01_02.StatedRules001To038
public import OSR.Toolkit.RationalHalfAngle
public import OSR.Toolkit.SubstitutionDomain
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.LocallyConstantOffCut
import OSR.Toolkit.SubstitutionValues
import OSR.Toolkit.TrigReduction
import OSR.Toolkit.UndefinedSubstitutionResult

@[expose] public section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.FractionalPower.RealCounterexample OSR.Rubi.Stated.Common Filter Topology

local macro "principal_defined" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| norm_num [$ts,*, ConditionHoldsWithPrincipalValues, HasValueOffCuts, Function.update,
    evalWithPowers, intValue?_eq_some_iff, Expr.variesWith, Expr.varList, PrincipalDomain.complex, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles,
    PowerExtension.complex, Complex.mem_slitPlane_iff])

private theorem holds_constant_body_primitive {𝕜 : Type} [NontriviallyNormedField 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I}
    {D : (String → 𝕜) → Expr → Prop} {C : (String → 𝕜) → Condition → Prop}
    {r : CalculusRule} (hr : r.shape = .antideriv)
    (hG : ∀ env t, D (Function.update env r.x t) r.body →
      D (Function.update env r.x t) r.result)
    (he : ∀ env, (∀ c ∈ r.conditions, C env c) → ∀ v t,
      evalWithPowers I P (Function.update env r.x v) r.body =
        evalWithPowers I P (Function.update env r.x t) r.body)
    (hR : ∀ env v, evalWithPowers I P (Function.update env r.x v) r.result =
      v * evalWithPowers I P (Function.update env r.x v) r.body) :
    r.HoldsOnDomain I P D C r.body := by
  simp only [CalculusRule.HoldsOnDomain, hr]
  intro env hc t hD
  refine ⟨hD.mono (hG env), ?_⟩
  have h : HasDerivAt (fun v : 𝕜 => v * evalWithPowers I P (Function.update env r.x t) r.body)
      (evalWithPowers I P (Function.update env r.x t) r.body) t := by
    simpa only [one_mul] using (hasDerivAt_id' t).mul_const
      (evalWithPowers I P (Function.update env r.x t) r.body)
  refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun v => ?_)
  exact (hR env v).trans (congrArg (v * ·) (he env hc v t))

private def stationarySample {𝕜 : Type} [Ring 𝕜] (s : String) : 𝕜 :=
  if s = "e" ∨ s = "f" then 0 else if s = "b" then 2 else 1

/-- Keep the release's discriminant test and no extra divisor conditions. -/
def rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionAsPrinted : CalculusRule := { rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitution with
  id := "integration.rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionAsPrinted"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.1.2 (g cos)^p (a+b sin)^m:35"
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)] }

/-- At zero slope the written coefficient divides by zero, but the source is constant and regular. -/
theorem rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionAsPrinted_not_holds_real : ¬ rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionAsPrinted.HoldsForAllExponents .real := by
  refine not_holdsOnDomain_of_substitution_result_undefined (r := rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionAsPrinted) rfl ?_ stationarySample (0 : ℝ) ?_ ?_ ?_
  · intro i hi
    simp only [rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionAsPrinted, rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitution, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl <;> rfl
  · intro i hi
    simp only [rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionAsPrinted, List.mem_singleton] at hi
    subst i
    real_defined [rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionAsPrinted, rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitution, stationarySample, FieldInterpretation.real, PowerExtension.real]
  · filter_upwards [] with x
    real_defined [rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionAsPrinted, rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitution, stationarySample, FieldInterpretation.real, PowerExtension.real, intValue_real_two]
  · intro Φ
    real_defined [rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionAsPrinted, rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitution, stationarySample, FieldInterpretation.real, PowerExtension.real, assignmentWithSubstitutedIntegralValuesWithPowers,
      assignmentWithIntegralValues, CalculusRule.residualIntegralHoles]

/-- At zero slope the written coefficient divides by zero, but the source is constant and regular. -/
theorem rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionAsPrinted_not_holds_complex : ¬ rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionAsPrinted.HoldsForAllExponents .complex := by
  refine not_holdsOnDomain_of_substitution_result_undefined (r := rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionAsPrinted) rfl ?_ stationarySample (0 : ℂ) ?_ ?_ ?_
  · intro i hi
    simp only [rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionAsPrinted, rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitution, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl <;> rfl
  · intro i hi
    simp only [rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionAsPrinted, List.mem_singleton] at hi
    subst i
    principal_defined [rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionAsPrinted, rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitution, stationarySample, FieldInterpretation.complex, PowerExtension.complex]
  · filter_upwards [] with x
    principal_defined [rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionAsPrinted, rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitution, stationarySample, FieldInterpretation.complex, PowerExtension.complex, ComplexFunctions.sqrt]
  · intro Φ
    principal_defined [rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionAsPrinted, rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitution, stationarySample, FieldInterpretation.complex, PowerExtension.complex, assignmentWithSubstitutedIntegralValuesWithPowers,
      assignmentWithIntegralValues, CalculusRule.residualIntegralHoles]

/-- Multiply the source by x when the source is constant. -/
def rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionConstantSource : CalculusRule := { rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitution with
  id := "integration.rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionConstantSource"
  shape := .antideriv
  conditions := [.or (.eq (.var "f") (.int 0)) (.eq (.var "g") (.int 0))]
  result := .app2 .mul (.var "x") rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitution.body
  integrals := []
  substs := [] }

theorem rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionConstantSource_holds_real : rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionConstantSource.HoldsForAllExponents .real := by
  apply holds_constant_body_primitive (r := rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionConstantSource) rfl
  · intro env t hD
    simpa [rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionConstantSource, rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitution, HasValueOffCuts, DefinedWithPowers, evalWithPowers, Function.update, FieldInterpretation.real] using hD
  · intro env hc v t
    have z := hc (.or (.eq (.var "f") (.int 0)) (.eq (.var "g") (.int 0))) (by simp [rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionConstantSource])
    have hz : env "f" = 0 ∨ env "g" = 0 := by
      simpa [ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, DefinedWithPowers, HasValueOffCuts, evalWithPowers] using z
    rcases hz with hf | hg <;> simp [rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionConstantSource, rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitution, HasValueOffCuts, DefinedWithPowers, evalWithPowers, Function.update, FieldInterpretation.real, *, ComplexFunctions.sqrt]
  · intro env t
    rfl

theorem rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionConstantSource_holds_complex : rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionConstantSource.HoldsForAllExponents .complex := by
  apply holds_constant_body_primitive (r := rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionConstantSource) rfl
  · intro env t hD
    simpa [rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionConstantSource, rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitution, HasValueOffCuts, DefinedWithPowers, evalWithPowers, Function.update, FieldInterpretation.complex] using hD
  · intro env hc v t
    have z := hc (.or (.eq (.var "f") (.int 0)) (.eq (.var "g") (.int 0))) (by simp [rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionConstantSource])
    have hz : env "f" = 0 ∨ env "g" = 0 := by
      simpa [ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, DefinedWithPowers, HasValueOffCuts, evalWithPowers] using z
    rcases hz with hf | hg <;> simp [rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionConstantSource, rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitution, HasValueOffCuts, DefinedWithPowers, evalWithPowers, Function.update, FieldInterpretation.complex, *, ComplexFunctions.sqrt]
  · intro env t
    rfl

/-- Rationalize both trigonometric functions without changing the base of the square root. -/
def rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionHalfAngleForm : CalculusRule :=
  { rationalHalfAngleRule rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitution (fun c s => (.app2 .mul (.app2 .root (.app2 .mul (.var "g") c) (.int 2)) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") s)) (.int (-1))))) with
    excluded := [.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))] }

def rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionHalfAngleForm.heads : List HeadSemantics := []

theorem rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionHalfAngleForm_excluded_points_isolated {𝕜 : Type} [RCLike 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ExcludedPointsAreIsolatedForAllExponents I P "x" rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionHalfAngleForm.conditions rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionHalfAngleForm.body rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionHalfAngleForm.excluded := by
  intro env hc t _ e he
  have hf := L.allConditionsHold_of_conditions_with_heads hc
  simp only [rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionHalfAngleForm, rationalHalfAngleRule] at hf
  slope_values [rationalHalfAngleRule] at hf
  obtain rfl := List.mem_singleton.mp he
  exact (L.fn.eventually_cos_linear_ne_zero (env "e") hf t).mono fun v hv => by
    simpa [DefinedWithPowers, evalWithPowers, Function.update] using hv

theorem rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionHalfAngleForm_holds_of_laws {𝕜 : Type} [RCLike 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (hM : NonzeroDerivativeMapsAreOpen 𝕜) :
    SubstitutionHoldsForAllExponents I P "x"
      rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionHalfAngleForm.conditions
      (undefinedAtZerosOf rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionHalfAngleForm.body rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionHalfAngleForm.excluded)
      rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionHalfAngleForm.result
      rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionHalfAngleForm.integrals
      rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionHalfAngleForm.substs := by
  refine L.substitution_holds_of_locally_constant_factor hM (zs := [])
    (fun _ _ _ h => ⟨h, rfl, by simp⟩) _ (by rfl) (by decide) fun env hc t ht _ => ?_
  simp only [List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, forall_true_left]
  simp only [rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionHalfAngleForm, rationalHalfAngleRule, undefinedAtZerosOf] at hc ht ⊢
  slope_values [rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitution] at hc ht ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "g" = g at *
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
  simp only [hCeq, hSeq, ← hcos, ← hsin, one_mul]
  refine ⟨hB, ⟨hQ, ⟨⟨hQ, hx.1⟩, hQ, hx.2⟩⟩, hf, trivial, ?_, hDy0⟩

  rw [hDy]
  generalize 1 + ((I.cos u + I.sin u) * (I.cos u + -I.sin u)⁻¹)^2 = q at hQ ⊢
  field_simp; ring

theorem rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionHalfAngleForm_holds_real : rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionHalfAngleForm.HoldsForAllExponentsWithHeads rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionHalfAngleForm.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionHalfAngleForm.heads], fun E _ =>
    ⟨rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionHalfAngleForm_excluded_points_isolated (InterpretationLaws.realWithHeads E),
      rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionHalfAngleForm_holds_of_laws (InterpretationLaws.realWithHeads E) nonzeroDerivativeMapsAreOpen_real⟩⟩

theorem rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionHalfAngleForm_holds_complex : rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionHalfAngleForm.HoldsForAllExponentsWithHeads rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionHalfAngleForm.heads .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionHalfAngleForm.heads], fun E _ =>
    ⟨rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionHalfAngleForm_excluded_points_isolated (InterpretationLaws.complexWithHeads E),
      rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionHalfAngleForm_holds_of_laws (InterpretationLaws.complexWithHeads E) nonzeroDerivativeMapsAreOpen_complex⟩⟩

/-- Keep the release's discriminant test and no extra divisor conditions. -/
def rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionAsPrinted : CalculusRule := { rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitution with
  id := "integration.rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionAsPrinted"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.1.2 (g cos)^p (a+b sin)^m:36"
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)] }

/-- At zero slope the written coefficient divides by zero, but the source is constant and regular. -/
theorem rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionAsPrinted_not_holds_real : ¬ rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionAsPrinted.HoldsForAllExponents .real := by
  refine not_holdsOnDomain_of_substitution_result_undefined (r := rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionAsPrinted) rfl ?_ stationarySample (0 : ℝ) ?_ ?_ ?_
  · intro i hi
    simp only [rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionAsPrinted, rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitution, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl <;> rfl
  · intro i hi
    simp only [rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionAsPrinted, List.mem_singleton] at hi
    subst i
    real_defined [rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionAsPrinted, rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitution, stationarySample, FieldInterpretation.real, PowerExtension.real]
  · filter_upwards [] with x
    real_defined [rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionAsPrinted, rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitution, stationarySample, FieldInterpretation.real, PowerExtension.real, intValue_real_two]
  · intro Φ
    real_defined [rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionAsPrinted, rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitution, stationarySample, FieldInterpretation.real, PowerExtension.real, assignmentWithSubstitutedIntegralValuesWithPowers,
      assignmentWithIntegralValues, CalculusRule.residualIntegralHoles]

/-- At zero slope the written coefficient divides by zero, but the source is constant and regular. -/
theorem rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionAsPrinted_not_holds_complex : ¬ rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionAsPrinted.HoldsForAllExponents .complex := by
  refine not_holdsOnDomain_of_substitution_result_undefined (r := rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionAsPrinted) rfl ?_ stationarySample (0 : ℂ) ?_ ?_ ?_
  · intro i hi
    simp only [rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionAsPrinted, rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitution, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl <;> rfl
  · intro i hi
    simp only [rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionAsPrinted, List.mem_singleton] at hi
    subst i
    principal_defined [rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionAsPrinted, rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitution, stationarySample, FieldInterpretation.complex, PowerExtension.complex]
  · filter_upwards [] with x
    principal_defined [rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionAsPrinted, rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitution, stationarySample, FieldInterpretation.complex, PowerExtension.complex, ComplexFunctions.sqrt]
  · intro Φ
    principal_defined [rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionAsPrinted, rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitution, stationarySample, FieldInterpretation.complex, PowerExtension.complex, assignmentWithSubstitutedIntegralValuesWithPowers,
      assignmentWithIntegralValues, CalculusRule.residualIntegralHoles]

/-- Multiply the source by x when the source is constant. -/
def rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionConstantSource : CalculusRule := { rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitution with
  id := "integration.rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionConstantSource"
  shape := .antideriv
  conditions := [.eq (.var "f") (.int 0)]
  result := .app2 .mul (.var "x") rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitution.body
  integrals := []
  substs := [] }

theorem rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionConstantSource_holds_real : rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionConstantSource.HoldsForAllExponents .real := by
  apply holds_constant_body_primitive (r := rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionConstantSource) rfl
  · intro env t hD
    simpa [rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionConstantSource, rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitution, HasValueOffCuts, DefinedWithPowers, evalWithPowers, Function.update, FieldInterpretation.real] using hD
  · intro env hc v t
    have z := hc (.eq (.var "f") (.int 0)) (by simp [rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionConstantSource])
    have hz : env "f" = 0 := by
      simpa [ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, DefinedWithPowers, HasValueOffCuts, evalWithPowers] using z
    simp [rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionConstantSource, rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitution, HasValueOffCuts, DefinedWithPowers, evalWithPowers, Function.update, FieldInterpretation.real, *, ComplexFunctions.sqrt]
  · intro env t
    rfl

theorem rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionConstantSource_holds_complex : rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionConstantSource.HoldsForAllExponents .complex := by
  apply holds_constant_body_primitive (r := rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionConstantSource) rfl
  · intro env t hD
    simpa [rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionConstantSource, rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitution, HasValueOffCuts, DefinedWithPowers, evalWithPowers, Function.update, FieldInterpretation.complex] using hD
  · intro env hc v t
    have z := hc (.eq (.var "f") (.int 0)) (by simp [rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionConstantSource])
    have hz : env "f" = 0 := by
      simpa [ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, DefinedWithPowers, HasValueOffCuts, evalWithPowers] using z
    simp [rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionConstantSource, rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitution, HasValueOffCuts, DefinedWithPowers, evalWithPowers, Function.update, FieldInterpretation.complex, *, ComplexFunctions.sqrt]
  · intro env t
    rfl

/-- Rationalize both trigonometric functions without changing the base of the square root. -/
def rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionHalfAngleForm : CalculusRule :=
  { rationalHalfAngleRule rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitution (fun c s => (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .root (.app2 .mul (.var "g") c) (.int 2)) (.app2 .add (.var "a") (.app2 .mul (.var "b") s))) (.int (-1))))) with
    excluded := [.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))] }

def rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionHalfAngleForm.heads : List HeadSemantics := []

theorem rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionHalfAngleForm_excluded_points_isolated {𝕜 : Type} [RCLike 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ExcludedPointsAreIsolatedForAllExponents I P "x" rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionHalfAngleForm.conditions rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionHalfAngleForm.body rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionHalfAngleForm.excluded := by
  intro env hc t _ e he
  have hf := L.allConditionsHold_of_conditions_with_heads hc
  simp only [rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionHalfAngleForm, rationalHalfAngleRule] at hf
  slope_values [rationalHalfAngleRule] at hf
  obtain rfl := List.mem_singleton.mp he
  exact (L.fn.eventually_cos_linear_ne_zero (env "e") hf t).mono fun v hv => by
    simpa [DefinedWithPowers, evalWithPowers, Function.update] using hv

theorem rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionHalfAngleForm_holds_of_laws {𝕜 : Type} [RCLike 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (hM : NonzeroDerivativeMapsAreOpen 𝕜) :
    SubstitutionHoldsForAllExponents I P "x"
      rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionHalfAngleForm.conditions
      (undefinedAtZerosOf rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionHalfAngleForm.body rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionHalfAngleForm.excluded)
      rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionHalfAngleForm.result
      rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionHalfAngleForm.integrals
      rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionHalfAngleForm.substs := by
  refine L.substitution_holds_of_locally_constant_factor hM (zs := [])
    (fun _ _ _ h => ⟨h, rfl, by simp⟩) _ (by rfl) (by decide) fun env hc t ht _ => ?_
  simp only [List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, forall_true_left]
  simp only [rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionHalfAngleForm, rationalHalfAngleRule, undefinedAtZerosOf] at hc ht ⊢
  slope_values [rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitution] at hc ht ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "g" = g at *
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
  simp only [hCeq, hSeq, ← hcos, ← hsin, one_mul]
  refine ⟨hB, ⟨hQ, ⟨⟨hQ, hx.1⟩, hQ⟩, hx.2⟩, hf, trivial, ?_, hDy0⟩

  rw [hDy]
  generalize 1 + ((I.cos u + I.sin u) * (I.cos u + -I.sin u)⁻¹)^2 = q at hQ ⊢
  generalize I.root (g*I.cos (e+f*x)) 2 * (a+b*I.sin (e+f*x)) = r at hx ⊢
  field_simp [hx.2]; ring

theorem rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionHalfAngleForm_holds_real : rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionHalfAngleForm.HoldsForAllExponentsWithHeads rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionHalfAngleForm.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionHalfAngleForm.heads], fun E _ =>
    ⟨rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionHalfAngleForm_excluded_points_isolated (InterpretationLaws.realWithHeads E),
      rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionHalfAngleForm_holds_of_laws (InterpretationLaws.realWithHeads E) nonzeroDerivativeMapsAreOpen_real⟩⟩

theorem rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionHalfAngleForm_holds_complex : rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionHalfAngleForm.HoldsForAllExponentsWithHeads rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionHalfAngleForm.heads .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionHalfAngleForm.heads], fun E _ =>
    ⟨rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionHalfAngleForm_excluded_points_isolated (InterpretationLaws.complexWithHeads E),
      rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionHalfAngleForm_holds_of_laws (InterpretationLaws.complexWithHeads E) nonzeroDerivativeMapsAreOpen_complex⟩⟩

end OSR.Rubi
