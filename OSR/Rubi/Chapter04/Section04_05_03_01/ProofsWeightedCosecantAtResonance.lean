module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_03_01.StatedRules020To033OfLinearInCsc
public import OSR.Toolkit.RationalHalfAngle
public import OSR.Toolkit.SubstitutionDomain
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.ConstantPrimitive
import OSR.Toolkit.CosecantPeak
import OSR.Toolkit.SubstitutionValues
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.FractionalPower.RealCounterexample Filter Topology

local macro "principal_defined" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| norm_num [$ts,*, ConditionHoldsWithPrincipalValues, HasValueOffCuts, Function.update,
    evalWithPowers, intValue?_eq_some_iff, Expr.variesWith, Expr.varList, PrincipalDomain.complex, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles,
    PowerExtension.complex, Complex.mem_slitPlane_iff])

private def resonanceSample {𝕜 : Type} [Ring 𝕜] (θ a M N : 𝕜) (s : String) : 𝕜 :=
  if s = "e" then θ else if s = "a" then a else if s = "A" then 3 else if s = "m" then M else if s = "n" then N else 1

/-- The printed recurrence on its published selector at integer orders. -/
def rubi04_05_03_01Rule023PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionAsPrintedAtIntegerOrders : CalculusRule := { rubi04_05_03_01Rule023PowerOfLinearInCscTimesCscPowerTimesLinearInCscReduction with
  id := "integration.rubi04_05_03_01Rule023PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionAsPrintedAtIntegerOrders"
  legacyId := none
  conditions := [.ne (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B"))) (.int 0),
    .eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .int (.var "m"), .int (.var "n"), .gt (.var "m") (.pow (.int 2) (.int (-1))), .ge (.var "n") (.int (-1))] }

/-- The printed denominator at `m = 1`, `n = -1` vanishes on an open source neighborhood. -/
theorem rubi04_05_03_01Rule023PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionAsPrintedAtIntegerOrders_not_holds_real : ¬ rubi04_05_03_01Rule023PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionAsPrintedAtIntegerOrders.HoldsForAllExponents .real := by
  refine not_holdsOnDomain_of_reduction_result_undefined (r := rubi04_05_03_01Rule023PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionAsPrintedAtIntegerOrders) rfl ?_
    (resonanceSample ((Real.pi : ℝ) / 2) 1 (1) (-1)) (0 : ℝ) ?_ ?_ ?_
  · intro i hi
    obtain rfl := List.mem_singleton.mp hi
    rfl
  · intro i hi
    simp only [rubi04_05_03_01Rule023PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionAsPrintedAtIntegerOrders, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      real_defined [rubi04_05_03_01Rule023PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionAsPrintedAtIntegerOrders, rubi04_05_03_01Rule023PowerOfLinearInCscTimesCscPowerTimesLinearInCscReduction, resonanceSample, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff, show ∃ k : ℤ, (1 : ℝ) = k from ⟨1, by norm_num⟩,
        show ∃ k : ℤ, (-1 : ℝ) = k from ⟨-1, by norm_num⟩]
  · filter_upwards [real_reciprocal_near_peak] with x hs
    have hi := inv_pos.mpr hs
    real_defined [rubi04_05_03_01Rule023PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionAsPrintedAtIntegerOrders, rubi04_05_03_01Rule023PowerOfLinearInCscTimesCscPowerTimesLinearInCscReduction, resonanceSample, FieldInterpretation.real, PowerExtension.real, RealFunctions.csc, hs.ne', hi, show 0 < 1 + (Real.sin (Real.pi / 2 + x))⁻¹ by positivity]
  · intro Φ
    real_defined [rubi04_05_03_01Rule023PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionAsPrintedAtIntegerOrders, rubi04_05_03_01Rule023PowerOfLinearInCscTimesCscPowerTimesLinearInCscReduction, resonanceSample, FieldInterpretation.real, PowerExtension.real, assignmentWithIntegralValues, CalculusRule.residualIntegralHoles]

/-- The printed denominator at `m = 1`, `n = -1` vanishes on an open source neighborhood. -/
theorem rubi04_05_03_01Rule023PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionAsPrintedAtIntegerOrders_not_holds_complex : ¬ rubi04_05_03_01Rule023PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionAsPrintedAtIntegerOrders.HoldsForAllExponents .complex := by
  refine not_holdsOnDomain_of_reduction_result_undefined (r := rubi04_05_03_01Rule023PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionAsPrintedAtIntegerOrders) rfl ?_
    (resonanceSample ((Real.pi : ℂ) / 2) 1 (1) (-1)) (0 : ℂ) ?_ ?_ ?_
  · intro i hi
    obtain rfl := List.mem_singleton.mp hi
    rfl
  · intro i hi
    simp only [rubi04_05_03_01Rule023PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionAsPrintedAtIntegerOrders, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      principal_defined [rubi04_05_03_01Rule023PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionAsPrintedAtIntegerOrders, rubi04_05_03_01Rule023PowerOfLinearInCscTimesCscPowerTimesLinearInCscReduction, resonanceSample, FieldInterpretation.complex, PowerExtension.complex, intValue?_eq_some_iff, Complex.cpow_neg_one, Complex.inv_re, Complex.inv_im, Complex.normSq_apply, show ∃ k : ℤ, (1 : ℂ) = k from ⟨1, by norm_num⟩,
        show ∃ k : ℤ, (-1 : ℂ) = k from ⟨-1, by norm_num⟩]
  · filter_upwards [complex_reciprocal_near_peak 1 (by norm_num [Complex.mem_slitPlane_iff])] with x ⟨hs, hi, hu⟩
    principal_defined [rubi04_05_03_01Rule023PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionAsPrintedAtIntegerOrders, rubi04_05_03_01Rule023PowerOfLinearInCscTimesCscPowerTimesLinearInCscReduction, resonanceSample, FieldInterpretation.complex, PowerExtension.complex, ComplexFunctions.csc, hs, Complex.slitPlane_ne_zero hu, Complex.slitPlane_ne_zero hi,
      show ∃ k : ℤ, (1 : ℂ) = k from ⟨1, by norm_num⟩,
      show ∃ k : ℤ, (-1 : ℂ) = k from ⟨-1, by norm_num⟩]
  · intro Φ
    principal_defined [rubi04_05_03_01Rule023PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionAsPrintedAtIntegerOrders, rubi04_05_03_01Rule023PowerOfLinearInCscTimesCscPowerTimesLinearInCscReduction, resonanceSample, FieldInterpretation.complex, PowerExtension.complex, assignmentWithIntegralValues, CalculusRule.residualIntegralHoles]

/-- Multiply the source by x when the source is constant. -/
def rubi04_05_03_01Rule023PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionConstantPhase : CalculusRule := { rubi04_05_03_01Rule023PowerOfLinearInCscTimesCscPowerTimesLinearInCscReduction with
  id := "integration.rubi04_05_03_01Rule023PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionConstantPhase"
  legacyId := none
  shape := .antideriv
  conditions := [.eq (.var "f") (.int 0)]
  result := .app2 .mul (.var "x") rubi04_05_03_01Rule023PowerOfLinearInCscTimesCscPowerTimesLinearInCscReduction.body
  integrals := []
  substs := [] }

theorem rubi04_05_03_01Rule023PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionConstantPhase_holds_real : rubi04_05_03_01Rule023PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionConstantPhase.HoldsForAllExponents .real := by
  apply holds_constant_body_primitive (r := rubi04_05_03_01Rule023PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionConstantPhase) rfl
  · intro env t hD
    simpa [rubi04_05_03_01Rule023PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionConstantPhase, rubi04_05_03_01Rule023PowerOfLinearInCscTimesCscPowerTimesLinearInCscReduction, HasValueOffCuts, DefinedWithPowers, evalWithPowers, Function.update, FieldInterpretation.real] using hD
  · intro env hc v t
    have z := hc (.eq (.var "f") (.int 0)) (by simp [rubi04_05_03_01Rule023PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionConstantPhase])
    have hz : env "f" = 0 := by
      simpa [ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, DefinedWithPowers, HasValueOffCuts, evalWithPowers] using z
    simp [rubi04_05_03_01Rule023PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionConstantPhase, rubi04_05_03_01Rule023PowerOfLinearInCscTimesCscPowerTimesLinearInCscReduction, HasValueOffCuts, DefinedWithPowers, evalWithPowers, Function.update, FieldInterpretation.real, *, ComplexFunctions.sqrt]
  · intro env t
    rfl

theorem rubi04_05_03_01Rule023PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionConstantPhase_holds_complex : rubi04_05_03_01Rule023PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionConstantPhase.HoldsForAllExponents .complex := by
  apply holds_constant_body_primitive (r := rubi04_05_03_01Rule023PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionConstantPhase) rfl
  · intro env t hD
    simpa [rubi04_05_03_01Rule023PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionConstantPhase, rubi04_05_03_01Rule023PowerOfLinearInCscTimesCscPowerTimesLinearInCscReduction, HasValueOffCuts, DefinedWithPowers, evalWithPowers, Function.update, FieldInterpretation.complex] using hD
  · intro env hc v t
    have z := hc (.eq (.var "f") (.int 0)) (by simp [rubi04_05_03_01Rule023PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionConstantPhase])
    have hz : env "f" = 0 := by
      simpa [ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, DefinedWithPowers, HasValueOffCuts, evalWithPowers] using z
    simp [rubi04_05_03_01Rule023PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionConstantPhase, rubi04_05_03_01Rule023PowerOfLinearInCscTimesCscPowerTimesLinearInCscReduction, HasValueOffCuts, DefinedWithPowers, evalWithPowers, Function.update, FieldInterpretation.complex, *, ComplexFunctions.sqrt]
  · intro env t
    rfl

/-- Rational half-angle substitution without splitting either powered base. -/
def rubi04_05_03_01Rule023PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionHalfAngleForm : CalculusRule :=
  { rationalSineHalfAngleRule rubi04_05_03_01Rule023PowerOfLinearInCscTimesCscPowerTimesLinearInCscReduction (fun s =>
      let csc := .pow s (.int (-1))
      .app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") csc)) (.var "m"))
        (.pow (.app2 .mul (.var "d") csc) (.var "n"))) (.app2 .add (.var "A") (.app2 .mul (.var "B") csc))) with legacyId := none, excluded := [] }

theorem rubi04_05_03_01Rule023PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionHalfAngleForm_holds_of_laws {𝕜 : Type} [RCLike 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (hM : NonzeroDerivativeMapsAreOpen 𝕜) :
    SubstitutionHoldsForAllExponents I P "x"
      rubi04_05_03_01Rule023PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionHalfAngleForm.conditions
      rubi04_05_03_01Rule023PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionHalfAngleForm.body
      rubi04_05_03_01Rule023PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionHalfAngleForm.result
      rubi04_05_03_01Rule023PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionHalfAngleForm.integrals
      rubi04_05_03_01Rule023PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionHalfAngleForm.substs := by
  refine L.substitution_holds_of_locally_constant_factor hM (zs := [])
    (fun _ _ _ h => ⟨h, rfl, by simp⟩) _ (by rfl) (by decide) fun env hc t ht _ => ?_
  simp only [List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, forall_true_left]
  simp only [rubi04_05_03_01Rule023PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionHalfAngleForm, rationalSineHalfAngleRule] at hc ht ⊢
  slope_values [rubi04_05_03_01Rule023PowerOfLinearInCscTimesCscPowerTimesLinearInCscReduction] at hc ht ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "d" = d, env "n" = n, env "m" = m at *
  have hf : f ≠ 0 := hc
  refine ⟨2*f⁻¹, .of_forall fun x hx => ?_⟩
  let u := 2⁻¹ * (e+f*x)
  have hu : 2*u = e+f*x := by dsimp [u]; ring
  have hsin : I.sin (e+f*x) = 2 * I.sin u * I.cos u := hu ▸ L.fn.sin_two u
  have hs : I.sin (e+f*x) ≠ 0 := L.fn.csc_ne _ hx.1.1.1
  obtain ⟨hC, hQ, hSeq, hDy, hDy0⟩ := rational_sine_half_angle_values (I.sin u) (I.cos u) f (L.fn.sq u) (hsin ▸ hs) hf
  dsimp [u] at hSeq hDy hDy0 hQ hC hsin
  simp only [hSeq, ← hsin, ← L.fn.csc_eq, one_mul]
  refine ⟨hC, ⟨hQ, ⟨⟨⟨hQ, hs⟩, hx.1.1.2⟩, ⟨hQ, hs⟩, hx.1.2.2⟩, hQ, hs⟩, hf, trivial, ?_, hDy0⟩

  rw [hDy]
  generalize 1 + (I.sin u * (I.cos u)⁻¹)^2 = q at hQ ⊢
  field_simp

theorem rubi04_05_03_01Rule023PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionHalfAngleForm_holds_real : rubi04_05_03_01Rule023PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionHalfAngleForm.HoldsForAllExponents .real :=
  rubi04_05_03_01Rule023PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionHalfAngleForm_holds_of_laws InterpretationLaws.real nonzeroDerivativeMapsAreOpen_real

theorem rubi04_05_03_01Rule023PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionHalfAngleForm_holds_complex : rubi04_05_03_01Rule023PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionHalfAngleForm.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| rubi04_05_03_01Rule023PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionHalfAngleForm_holds_of_laws InterpretationLaws.complex nonzeroDerivativeMapsAreOpen_complex

/-- The printed recurrence on its published selector at integer orders. -/
def rubi04_05_03_01Rule031PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionAsPrintedAtIntegerOrders : CalculusRule := { rubi04_05_03_01Rule031PowerOfLinearInCscTimesCscPowerTimesLinearInCscReduction with
  id := "integration.rubi04_05_03_01Rule031PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionAsPrintedAtIntegerOrders"
  legacyId := none
  conditions := [.ne (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B"))) (.int 0),
    .ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .int (.var "m"), .int (.var "n"), .gt (.var "m") (.int 1)] }

/-- The printed denominator at `m = 2`, `n = -2` vanishes on an open source neighborhood. -/
theorem rubi04_05_03_01Rule031PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionAsPrintedAtIntegerOrders_not_holds_real : ¬ rubi04_05_03_01Rule031PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionAsPrintedAtIntegerOrders.HoldsForAllExponents .real := by
  refine not_holdsOnDomain_of_reduction_result_undefined (r := rubi04_05_03_01Rule031PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionAsPrintedAtIntegerOrders) rfl ?_
    (resonanceSample ((Real.pi : ℝ) / 2) 2 (2) (-2)) (0 : ℝ) ?_ ?_ ?_
  · intro i hi
    obtain rfl := List.mem_singleton.mp hi
    rfl
  · intro i hi
    simp only [rubi04_05_03_01Rule031PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionAsPrintedAtIntegerOrders, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      real_defined [rubi04_05_03_01Rule031PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionAsPrintedAtIntegerOrders, rubi04_05_03_01Rule031PowerOfLinearInCscTimesCscPowerTimesLinearInCscReduction, resonanceSample, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff, show ∃ k : ℤ, (2 : ℝ) = k from ⟨2, by norm_num⟩,
        show ∃ k : ℤ, (-2 : ℝ) = k from ⟨-2, by norm_num⟩]
  · filter_upwards [real_reciprocal_near_peak] with x hs
    have hi := inv_pos.mpr hs
    real_defined [rubi04_05_03_01Rule031PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionAsPrintedAtIntegerOrders, rubi04_05_03_01Rule031PowerOfLinearInCscTimesCscPowerTimesLinearInCscReduction, resonanceSample, FieldInterpretation.real, PowerExtension.real, RealFunctions.csc, hs.ne', hi, show 0 < 2 + (Real.sin (Real.pi / 2 + x))⁻¹ by positivity]
  · intro Φ
    real_defined [rubi04_05_03_01Rule031PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionAsPrintedAtIntegerOrders, rubi04_05_03_01Rule031PowerOfLinearInCscTimesCscPowerTimesLinearInCscReduction, resonanceSample, FieldInterpretation.real, PowerExtension.real, assignmentWithIntegralValues, CalculusRule.residualIntegralHoles]

/-- The printed denominator at `m = 2`, `n = -2` vanishes on an open source neighborhood. -/
theorem rubi04_05_03_01Rule031PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionAsPrintedAtIntegerOrders_not_holds_complex : ¬ rubi04_05_03_01Rule031PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionAsPrintedAtIntegerOrders.HoldsForAllExponents .complex := by
  refine not_holdsOnDomain_of_reduction_result_undefined (r := rubi04_05_03_01Rule031PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionAsPrintedAtIntegerOrders) rfl ?_
    (resonanceSample ((Real.pi : ℂ) / 2) 2 (2) (-2)) (0 : ℂ) ?_ ?_ ?_
  · intro i hi
    obtain rfl := List.mem_singleton.mp hi
    rfl
  · intro i hi
    simp only [rubi04_05_03_01Rule031PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionAsPrintedAtIntegerOrders, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      principal_defined [rubi04_05_03_01Rule031PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionAsPrintedAtIntegerOrders, rubi04_05_03_01Rule031PowerOfLinearInCscTimesCscPowerTimesLinearInCscReduction, resonanceSample, FieldInterpretation.complex, PowerExtension.complex, intValue?_eq_some_iff, Complex.cpow_neg_one, Complex.inv_re, Complex.inv_im, Complex.normSq_apply, show ∃ k : ℤ, (2 : ℂ) = k from ⟨2, by norm_num⟩,
        show ∃ k : ℤ, (-2 : ℂ) = k from ⟨-2, by norm_num⟩]
  · filter_upwards [complex_reciprocal_near_peak 2 (by norm_num [Complex.mem_slitPlane_iff])] with x ⟨hs, hi, hu⟩
    principal_defined [rubi04_05_03_01Rule031PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionAsPrintedAtIntegerOrders, rubi04_05_03_01Rule031PowerOfLinearInCscTimesCscPowerTimesLinearInCscReduction, resonanceSample, FieldInterpretation.complex, PowerExtension.complex, ComplexFunctions.csc, hs, Complex.slitPlane_ne_zero hu, Complex.slitPlane_ne_zero hi,
      show ∃ k : ℤ, (2 : ℂ) = k from ⟨2, by norm_num⟩,
      show ∃ k : ℤ, (-2 : ℂ) = k from ⟨-2, by norm_num⟩]
  · intro Φ
    principal_defined [rubi04_05_03_01Rule031PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionAsPrintedAtIntegerOrders, rubi04_05_03_01Rule031PowerOfLinearInCscTimesCscPowerTimesLinearInCscReduction, resonanceSample, FieldInterpretation.complex, PowerExtension.complex, assignmentWithIntegralValues, CalculusRule.residualIntegralHoles]

/-- Multiply the source by x when the source is constant. -/
def rubi04_05_03_01Rule031PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionConstantPhase : CalculusRule := { rubi04_05_03_01Rule031PowerOfLinearInCscTimesCscPowerTimesLinearInCscReduction with
  id := "integration.rubi04_05_03_01Rule031PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionConstantPhase"
  legacyId := none
  shape := .antideriv
  conditions := [.eq (.var "f") (.int 0)]
  result := .app2 .mul (.var "x") rubi04_05_03_01Rule031PowerOfLinearInCscTimesCscPowerTimesLinearInCscReduction.body
  integrals := []
  substs := [] }

theorem rubi04_05_03_01Rule031PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionConstantPhase_holds_real : rubi04_05_03_01Rule031PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionConstantPhase.HoldsForAllExponents .real :=
  rubi04_05_03_01Rule023PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionConstantPhase_holds_real

theorem rubi04_05_03_01Rule031PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionConstantPhase_holds_complex : rubi04_05_03_01Rule031PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionConstantPhase.HoldsForAllExponents .complex :=
  rubi04_05_03_01Rule023PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionConstantPhase_holds_complex

/-- Rational half-angle substitution without splitting either powered base. -/
def rubi04_05_03_01Rule031PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionHalfAngleForm : CalculusRule :=
  { rationalSineHalfAngleRule rubi04_05_03_01Rule031PowerOfLinearInCscTimesCscPowerTimesLinearInCscReduction (fun s =>
      let csc := .pow s (.int (-1))
      .app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") csc)) (.var "m"))
        (.pow (.app2 .mul (.var "d") csc) (.var "n"))) (.app2 .add (.var "A") (.app2 .mul (.var "B") csc))) with legacyId := none, excluded := [] }

theorem rubi04_05_03_01Rule031PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionHalfAngleForm_holds_of_laws {𝕜 : Type} [RCLike 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (hM : NonzeroDerivativeMapsAreOpen 𝕜) :
    SubstitutionHoldsForAllExponents I P "x"
      rubi04_05_03_01Rule031PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionHalfAngleForm.conditions
      rubi04_05_03_01Rule031PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionHalfAngleForm.body
      rubi04_05_03_01Rule031PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionHalfAngleForm.result
      rubi04_05_03_01Rule031PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionHalfAngleForm.integrals
      rubi04_05_03_01Rule031PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionHalfAngleForm.substs :=
  rubi04_05_03_01Rule023PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionHalfAngleForm_holds_of_laws L hM

theorem rubi04_05_03_01Rule031PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionHalfAngleForm_holds_real : rubi04_05_03_01Rule031PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionHalfAngleForm.HoldsForAllExponents .real :=
  rubi04_05_03_01Rule031PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionHalfAngleForm_holds_of_laws InterpretationLaws.real nonzeroDerivativeMapsAreOpen_real

theorem rubi04_05_03_01Rule031PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionHalfAngleForm_holds_complex : rubi04_05_03_01Rule031PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionHalfAngleForm.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| rubi04_05_03_01Rule031PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionHalfAngleForm_holds_of_laws InterpretationLaws.complex nonzeroDerivativeMapsAreOpen_complex

end OSR.Rubi
