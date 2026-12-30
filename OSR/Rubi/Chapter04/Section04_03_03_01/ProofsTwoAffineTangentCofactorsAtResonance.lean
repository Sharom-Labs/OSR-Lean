module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_03_03_01.StatedRules001To031
public import OSR.Toolkit.SubstitutionDomain
public import OSR.Toolkit.TangentCoordinate
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.ConstantPrimitive
import OSR.Toolkit.SubstitutionValues
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.FractionalPower.RealCounterexample Filter Topology

local macro "principal_defined" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| norm_num [$ts,*, ConditionHoldsWithPrincipalValues, HasValueOffCuts, Function.update,
    evalWithPowers, intValue?_eq_some_iff, Expr.variesWith, Expr.varList, PrincipalDomain.complex, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles,
    PowerExtension.complex, Complex.mem_slitPlane_iff])

private def ordinarySample {𝕜 : Type} [Ring 𝕜] (s : String) : 𝕜 :=
  if s = "e" then 0 else if s = "c" ∨ s = "m" then 2 else if s = "n" then -2 else 1

private noncomputable def isotropicSample (s : String) : ℂ :=
  if s = "a" then Complex.I else if s = "m" then -1 else if s = "e" then 0 else 1

/-- With `m = 2` and `n = -2`, the printed denominator vanishes at a regular source point. -/
theorem rubi04_03_03_01Rule021TwoPowersOfLinearInTanTimesLinearInTanReduction_not_holds_real : ¬ rubi04_03_03_01Rule021TwoPowersOfLinearInTanTimesLinearInTanReduction.HoldsForAllExponents .real := by
  refine not_holdsOnDomain_of_reduction_result_undefined (r := rubi04_03_03_01Rule021TwoPowersOfLinearInTanTimesLinearInTanReduction) rfl ?_ ordinarySample (0 : ℝ) ?_ ?_ ?_
  · intro i hi
    obtain rfl := List.mem_singleton.mp hi
    rfl
  · intro i hi
    simp only [rubi04_03_03_01Rule021TwoPowersOfLinearInTanTimesLinearInTanReduction, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      real_defined [rubi04_03_03_01Rule021TwoPowersOfLinearInTanTimesLinearInTanReduction, ordinarySample, FieldInterpretation.real, PowerExtension.real, Real.rpow_two]
  · have hU : ContinuousAt (fun x : ℝ => 1 + Real.sin x / Real.cos x) 0 := by
      exact continuousAt_const.add (Real.continuous_sin.continuousAt.div Real.continuous_cos.continuousAt (by simp))
    have hV : ContinuousAt (fun x : ℝ => 2 + Real.sin x / Real.cos x) 0 := by
      exact continuousAt_const.add (Real.continuous_sin.continuousAt.div Real.continuous_cos.continuousAt (by simp))
    have hcos : ∀ᶠ x in 𝓝 (0 : ℝ), Real.cos x ≠ 0 :=
      Real.continuous_cos.continuousAt.eventually_ne (by simp)
    filter_upwards [hcos, hU.eventually (lt_mem_nhds (show (0 : ℝ) < 1 + Real.sin 0 / Real.cos 0 by norm_num)),
      hV.eventually (lt_mem_nhds (show (0 : ℝ) < 2 + Real.sin 0 / Real.cos 0 by norm_num))] with x hx hu hv
    real_defined [rubi04_03_03_01Rule021TwoPowersOfLinearInTanTimesLinearInTanReduction, ordinarySample, FieldInterpretation.real, Real.tan_eq_sin_div_cos, hx, PowerExtension.real, hu, hv]
  · intro Φ
    real_defined [rubi04_03_03_01Rule021TwoPowersOfLinearInTanTimesLinearInTanReduction, ordinarySample, FieldInterpretation.real, PowerExtension.real, Real.tan_zero, assignmentWithIntegralValues, CalculusRule.residualIntegralHoles]

/-- With `m = 2` and `n = -2`, the printed denominator vanishes at a regular source point. -/
theorem rubi04_03_03_01Rule021TwoPowersOfLinearInTanTimesLinearInTanReduction_not_holds_complex : ¬ rubi04_03_03_01Rule021TwoPowersOfLinearInTanTimesLinearInTanReduction.HoldsForAllExponents .complex := by
  refine not_holdsOnDomain_of_reduction_result_undefined (r := rubi04_03_03_01Rule021TwoPowersOfLinearInTanTimesLinearInTanReduction) rfl ?_ ordinarySample (0 : ℂ) ?_ ?_ ?_
  · intro i hi
    obtain rfl := List.mem_singleton.mp hi
    rfl
  · intro i hi
    simp only [rubi04_03_03_01Rule021TwoPowersOfLinearInTanTimesLinearInTanReduction, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      principal_defined [rubi04_03_03_01Rule021TwoPowersOfLinearInTanTimesLinearInTanReduction, ordinarySample, FieldInterpretation.complex, PowerExtension.complex, Complex.cpow_two, Complex.ext_iff]
  · have hU : ContinuousAt (fun x : ℂ => 1 + Complex.sin x / Complex.cos x) 0 := by
      exact continuousAt_const.add (Complex.continuous_sin.continuousAt.div Complex.continuous_cos.continuousAt (by simp))
    have hV : ContinuousAt (fun x : ℂ => 2 + Complex.sin x / Complex.cos x) 0 := by
      exact continuousAt_const.add (Complex.continuous_sin.continuousAt.div Complex.continuous_cos.continuousAt (by simp))
    have hcos : ∀ᶠ x in 𝓝 (0 : ℂ), Complex.cos x ≠ 0 :=
      Complex.continuous_cos.continuousAt.eventually_ne (by simp)
    filter_upwards [hcos, hU.eventually (Complex.isOpen_slitPlane.mem_nhds (show (1 + Complex.sin 0 / Complex.cos 0) ∈ Complex.slitPlane by norm_num [Complex.mem_slitPlane_iff])),
      hV.eventually (Complex.isOpen_slitPlane.mem_nhds (show (2 + Complex.sin 0 / Complex.cos 0) ∈ Complex.slitPlane by norm_num [Complex.mem_slitPlane_iff]))] with x hx hu hv
    principal_defined [rubi04_03_03_01Rule021TwoPowersOfLinearInTanTimesLinearInTanReduction, ordinarySample, FieldInterpretation.complex, Complex.tan_eq_sin_div_cos, hx, PowerExtension.complex, Complex.slitPlane_ne_zero hu, Complex.slitPlane_ne_zero hv, show ∃ k : ℤ, (2 : ℂ) = k from ⟨2, by norm_num⟩,
      show ∃ k : ℤ, (-2 : ℂ) = k from ⟨-2, by norm_num⟩]
  · intro Φ
    principal_defined [rubi04_03_03_01Rule021TwoPowersOfLinearInTanTimesLinearInTanReduction, ordinarySample, FieldInterpretation.complex, PowerExtension.complex, Complex.tan_eq_sin_div_cos, assignmentWithIntegralValues, CalculusRule.residualIntegralHoles]

/-- With `m = -1` and `n = 1`, the printed denominator vanishes at a regular source point. -/
theorem rubi04_03_03_01Rule010TwoPowersOfLinearInTanTimesLinearInTanReduction_not_holds_complex : ¬ rubi04_03_03_01Rule010TwoPowersOfLinearInTanTimesLinearInTanReduction.HoldsForAllExponents .complex := by
  refine not_holdsOnDomain_of_reduction_result_undefined (r := rubi04_03_03_01Rule010TwoPowersOfLinearInTanTimesLinearInTanReduction) rfl ?_ isotropicSample (0 : ℂ) ?_ ?_ ?_
  · intro i hi
    obtain rfl := List.mem_singleton.mp hi
    rfl
  · intro i hi
    simp only [rubi04_03_03_01Rule010TwoPowersOfLinearInTanTimesLinearInTanReduction, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      principal_defined [rubi04_03_03_01Rule010TwoPowersOfLinearInTanTimesLinearInTanReduction, isotropicSample, FieldInterpretation.complex, PowerExtension.complex, Complex.cpow_two, Complex.ext_iff, Complex.I_sq]
  · have hU : ContinuousAt (fun x : ℂ => Complex.I + Complex.sin x / Complex.cos x) 0 := by
      exact continuousAt_const.add (Complex.continuous_sin.continuousAt.div Complex.continuous_cos.continuousAt (by simp))
    have hV : ContinuousAt (fun x : ℂ => 1 + Complex.sin x / Complex.cos x) 0 := by
      exact continuousAt_const.add (Complex.continuous_sin.continuousAt.div Complex.continuous_cos.continuousAt (by simp))
    have hcos : ∀ᶠ x in 𝓝 (0 : ℂ), Complex.cos x ≠ 0 :=
      Complex.continuous_cos.continuousAt.eventually_ne (by simp)
    filter_upwards [hcos, hU.eventually (Complex.isOpen_slitPlane.mem_nhds (show (Complex.I + Complex.sin 0 / Complex.cos 0) ∈ Complex.slitPlane by norm_num [Complex.mem_slitPlane_iff])),
      hV.eventually (Complex.isOpen_slitPlane.mem_nhds (show (1 + Complex.sin 0 / Complex.cos 0) ∈ Complex.slitPlane by norm_num [Complex.mem_slitPlane_iff]))] with x hx hu hv
    principal_defined [rubi04_03_03_01Rule010TwoPowersOfLinearInTanTimesLinearInTanReduction, isotropicSample, FieldInterpretation.complex, Complex.tan_eq_sin_div_cos, hx, PowerExtension.complex, Complex.slitPlane_ne_zero hu, Complex.slitPlane_ne_zero hv, show ∃ k : ℤ, (-1 : ℂ) = k from ⟨-1, by norm_num⟩,
      show ∃ k : ℤ, (1 : ℂ) = k from ⟨1, by norm_num⟩]
  · intro Φ
    principal_defined [rubi04_03_03_01Rule010TwoPowersOfLinearInTanTimesLinearInTanReduction, isotropicSample, FieldInterpretation.complex, PowerExtension.complex, Complex.tan_eq_sin_div_cos, assignmentWithIntegralValues, CalculusRule.residualIntegralHoles]

/-- Multiply the source by x when the source is constant. -/
def rubi04_03_03_01Rule021TwoPowersOfLinearInTanTimesLinearInTanReductionConstantPhase : CalculusRule := { rubi04_03_03_01Rule021TwoPowersOfLinearInTanTimesLinearInTanReduction with
  id := "integration.rubi04_03_03_01Rule021TwoPowersOfLinearInTanTimesLinearInTanReductionConstantPhase"
  legacyId := none
  shape := .antideriv
  conditions := [.eq (.var "f") (.int 0)]
  result := .app2 .mul (.var "x") rubi04_03_03_01Rule021TwoPowersOfLinearInTanTimesLinearInTanReduction.body
  integrals := []
  substs := [] }

theorem rubi04_03_03_01Rule021TwoPowersOfLinearInTanTimesLinearInTanReductionConstantPhase_holds_real : rubi04_03_03_01Rule021TwoPowersOfLinearInTanTimesLinearInTanReductionConstantPhase.HoldsForAllExponents .real := by
  apply holds_constant_body_primitive (r := rubi04_03_03_01Rule021TwoPowersOfLinearInTanTimesLinearInTanReductionConstantPhase) rfl
  · intro env t hD
    simpa [rubi04_03_03_01Rule021TwoPowersOfLinearInTanTimesLinearInTanReductionConstantPhase, rubi04_03_03_01Rule021TwoPowersOfLinearInTanTimesLinearInTanReduction, HasValueOffCuts, DefinedWithPowers, evalWithPowers, Function.update, FieldInterpretation.real] using hD
  · intro env hc v t
    have z := hc (.eq (.var "f") (.int 0)) (by simp [rubi04_03_03_01Rule021TwoPowersOfLinearInTanTimesLinearInTanReductionConstantPhase])
    have hz : env "f" = 0 := by
      simpa [ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, DefinedWithPowers, HasValueOffCuts, evalWithPowers] using z
    simp [rubi04_03_03_01Rule021TwoPowersOfLinearInTanTimesLinearInTanReductionConstantPhase, rubi04_03_03_01Rule021TwoPowersOfLinearInTanTimesLinearInTanReduction, evalWithPowers, Function.update, FieldInterpretation.real, *]
  · intro env t
    rfl

theorem rubi04_03_03_01Rule021TwoPowersOfLinearInTanTimesLinearInTanReductionConstantPhase_holds_complex : rubi04_03_03_01Rule021TwoPowersOfLinearInTanTimesLinearInTanReductionConstantPhase.HoldsForAllExponents .complex := by
  apply holds_constant_body_primitive (r := rubi04_03_03_01Rule021TwoPowersOfLinearInTanTimesLinearInTanReductionConstantPhase) rfl
  · intro env t hD
    simpa [rubi04_03_03_01Rule021TwoPowersOfLinearInTanTimesLinearInTanReductionConstantPhase, rubi04_03_03_01Rule021TwoPowersOfLinearInTanTimesLinearInTanReduction, HasValueOffCuts, DefinedWithPowers, evalWithPowers, Function.update, FieldInterpretation.complex] using hD
  · intro env hc v t
    have z := hc (.eq (.var "f") (.int 0)) (by simp [rubi04_03_03_01Rule021TwoPowersOfLinearInTanTimesLinearInTanReductionConstantPhase])
    have hz : env "f" = 0 := by
      simpa [ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, DefinedWithPowers, HasValueOffCuts, evalWithPowers] using z
    simp [rubi04_03_03_01Rule021TwoPowersOfLinearInTanTimesLinearInTanReductionConstantPhase, rubi04_03_03_01Rule021TwoPowersOfLinearInTanTimesLinearInTanReduction, evalWithPowers, Function.update, FieldInterpretation.complex, *, ComplexFunctions.sqrt]
  · intro env t
    rfl

/-- Multiply the source by x when the source is constant. -/
def rubi04_03_03_01Rule010TwoPowersOfLinearInTanTimesLinearInTanReductionConstantPhase : CalculusRule := { rubi04_03_03_01Rule010TwoPowersOfLinearInTanTimesLinearInTanReduction with
  id := "integration.rubi04_03_03_01Rule010TwoPowersOfLinearInTanTimesLinearInTanReductionConstantPhase"
  legacyId := none
  shape := .antideriv
  conditions := [.eq (.var "f") (.int 0)]
  result := .app2 .mul (.var "x") rubi04_03_03_01Rule010TwoPowersOfLinearInTanTimesLinearInTanReduction.body
  integrals := []
  substs := [] }

theorem rubi04_03_03_01Rule010TwoPowersOfLinearInTanTimesLinearInTanReductionConstantPhase_holds_complex : rubi04_03_03_01Rule010TwoPowersOfLinearInTanTimesLinearInTanReductionConstantPhase.HoldsForAllExponents .complex :=
  rubi04_03_03_01Rule021TwoPowersOfLinearInTanTimesLinearInTanReductionConstantPhase_holds_complex

/-- Change to the tangent coordinate at nonzero slope. -/
def rubi04_03_03_01Rule021TwoPowersOfLinearInTanTimesLinearInTanReductionTangentCoordinate : CalculusRule :=
  tangentChart rubi04_03_03_01Rule021TwoPowersOfLinearInTanTimesLinearInTanReduction (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.var "x"))))

theorem rubi04_03_03_01Rule021TwoPowersOfLinearInTanTimesLinearInTanReductionTangentCoordinate_holds_of_laws {𝕜 : Type} [RCLike 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (hM : NonzeroDerivativeMapsAreOpen 𝕜) :
    SubstitutionHoldsForAllExponents I P "x" rubi04_03_03_01Rule021TwoPowersOfLinearInTanTimesLinearInTanReductionTangentCoordinate.conditions rubi04_03_03_01Rule021TwoPowersOfLinearInTanTimesLinearInTanReductionTangentCoordinate.body
      rubi04_03_03_01Rule021TwoPowersOfLinearInTanTimesLinearInTanReductionTangentCoordinate.result rubi04_03_03_01Rule021TwoPowersOfLinearInTanTimesLinearInTanReductionTangentCoordinate.integrals rubi04_03_03_01Rule021TwoPowersOfLinearInTanTimesLinearInTanReductionTangentCoordinate.substs := by
  refine L.substitution_holds_of_locally_constant_factor hM (zs := [])
    (fun _ _ _ h => ⟨h, rfl, by simp⟩) _ (by rfl) (by decide) fun env hc t ht _ => ?_
  simp only [List.not_mem_nil, IsEmpty.forall_iff, implies_true, forall_true_left]
  simp only [rubi04_03_03_01Rule021TwoPowersOfLinearInTanTimesLinearInTanReductionTangentCoordinate, tangentChart, tangentCoordinate] at hc ht ⊢
  slope_values [rubi04_03_03_01Rule021TwoPowersOfLinearInTanTimesLinearInTanReduction] at hc ht ⊢
  have hf : env "f" ≠ 0 := hc
  refine ⟨(env "f")⁻¹, .of_forall fun x hx => ?_⟩
  let u := env "e" + env "f" * x
  have htan : I.tanDefined u := hx.1.1.1
  have hj := tangent_jacobian L u htan
  have hq : 1 + I.tan u ^ 2 ≠ 0 := hj ▸ inv_ne_zero (pow_ne_zero 2 (L.fn.tan_ne _ htan))
  refine ⟨?_, ⟨hq, ?_⟩, hf, rfl, ?_, ?_⟩
  · exact ⟨htan, FunctionHasDerivativeAt.tan L.fn htan rfl⟩
  · exact ⟨hx.1.1.2, hx.1.2.2⟩
  · change (env "f")⁻¹ * ((1 + I.tan u^2)⁻¹ * _ * ((1 + I.tan u^2) * env "f")) = _
    field_simp
  · exact mul_ne_zero hq hf

theorem rubi04_03_03_01Rule021TwoPowersOfLinearInTanTimesLinearInTanReductionTangentCoordinate_holds_real : rubi04_03_03_01Rule021TwoPowersOfLinearInTanTimesLinearInTanReductionTangentCoordinate.HoldsForAllExponents .real :=
  rubi04_03_03_01Rule021TwoPowersOfLinearInTanTimesLinearInTanReductionTangentCoordinate_holds_of_laws InterpretationLaws.real nonzeroDerivativeMapsAreOpen_real

theorem rubi04_03_03_01Rule021TwoPowersOfLinearInTanTimesLinearInTanReductionTangentCoordinate_holds_complex : rubi04_03_03_01Rule021TwoPowersOfLinearInTanTimesLinearInTanReductionTangentCoordinate.HoldsForAllExponents .complex :=
  CalculusRule.HoldsForAllExponents.of_off_all_cuts (by decide) <|
    rubi04_03_03_01Rule021TwoPowersOfLinearInTanTimesLinearInTanReductionTangentCoordinate_holds_of_laws InterpretationLaws.complex nonzeroDerivativeMapsAreOpen_complex

/-- Change to the tangent coordinate at nonzero slope. -/
def rubi04_03_03_01Rule010TwoPowersOfLinearInTanTimesLinearInTanReductionTangentCoordinate : CalculusRule :=
  tangentChart rubi04_03_03_01Rule010TwoPowersOfLinearInTanTimesLinearInTanReduction (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.var "x"))))

theorem rubi04_03_03_01Rule010TwoPowersOfLinearInTanTimesLinearInTanReductionTangentCoordinate_holds_complex : rubi04_03_03_01Rule010TwoPowersOfLinearInTanTimesLinearInTanReductionTangentCoordinate.HoldsForAllExponents .complex :=
  rubi04_03_03_01Rule021TwoPowersOfLinearInTanTimesLinearInTanReductionTangentCoordinate_holds_complex

end OSR.Rubi
