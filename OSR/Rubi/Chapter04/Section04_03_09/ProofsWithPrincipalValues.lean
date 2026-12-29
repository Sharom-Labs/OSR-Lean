module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_03_09.StatedRules005To034
import OSR.FractionalPower.PrincipalValues.RulesFromTurnedBranch
import OSR.FractionalPower.RealCounterexample
import OSR.Rubi.Chapter04.Section04_03_09.ProofsPartialFractions
import OSR.Toolkit.ComplexSquareRoots
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section

/-!
# Rules of section 04.03.09 with principal values for the roots of constants

Each theorem uses the proof for every interpretation with the laws, for the turned branch
(`holdsForAllExponentsWithHeads_of_turned`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.FractionalPower.RealCounterexample Filter Topology

theorem rubi04_03_09Rule005OneOverTrinomialInTanExpansion_holds_complex :
    rubi04_03_09Rule005OneOverTrinomialInTanExpansion.HoldsForAllExponentsWithHeads rubi04_03_09Rule005OneOverTrinomialInTanExpansion.heads .complex :=
  holdsForAllExponentsWithHeads_of_turned (by decide) rubi04_03_09Rule005OneOverTrinomialInTanExpansion_holds_off_all_cuts.1 (fun h => absurd rfl h) (.inl rfl)
    fun E hE δ h0 h1 => rubi04_03_09Rule005OneOverTrinomialInTanExpansion_holds_of_laws ((InterpretationLaws.turned_of_pos E h0 h1))

theorem rubi04_03_09Rule006OneOverTrinomialInCotExpansion_holds_complex :
    rubi04_03_09Rule006OneOverTrinomialInCotExpansion.HoldsForAllExponentsWithHeads rubi04_03_09Rule006OneOverTrinomialInCotExpansion.heads .complex :=
  holdsForAllExponentsWithHeads_of_turned (by decide) rubi04_03_09Rule006OneOverTrinomialInCotExpansion_holds_off_all_cuts.1 (fun h => absurd rfl h) (.inl rfl)
    fun E hE δ h0 h1 => rubi04_03_09Rule006OneOverTrinomialInCotExpansion_holds_of_laws ((InterpretationLaws.turned_of_pos E h0 h1))

theorem rubi04_03_09Rule031LinearInTanOverQuadraticInTanExpansion_holds_complex :
    rubi04_03_09Rule031LinearInTanOverQuadraticInTanExpansion.HoldsForAllExponentsWithHeads rubi04_03_09Rule031LinearInTanOverQuadraticInTanExpansion.heads .complex :=
  holdsForAllExponentsWithHeads_of_turned (by decide) rubi04_03_09Rule031LinearInTanOverQuadraticInTanExpansion_holds_off_all_cuts.1 (fun h => absurd rfl h) (.inl rfl)
    fun E hE δ h0 h1 => rubi04_03_09Rule031LinearInTanOverQuadraticInTanExpansion_holds_of_laws ((InterpretationLaws.turned_of_pos E h0 h1))

theorem rubi04_03_09Rule032LinearInCotOverQuadraticInCotExpansion_holds_complex :
    rubi04_03_09Rule032LinearInCotOverQuadraticInCotExpansion.HoldsForAllExponentsWithHeads rubi04_03_09Rule032LinearInCotOverQuadraticInCotExpansion.heads .complex :=
  holdsForAllExponentsWithHeads_of_turned (by decide) rubi04_03_09Rule032LinearInCotOverQuadraticInCotExpansion_holds_off_all_cuts.1 (fun h => absurd rfl h) (.inl rfl)
    fun E hE δ h0 h1 => rubi04_03_09Rule032LinearInCotOverQuadraticInCotExpansion_holds_of_laws ((InterpretationLaws.turned_of_pos E h0 h1))

/-- The literal release formula with the source's discriminant test instead of a square-root test. -/
def rubi04_03_09Rule005OneOverTrinomialInTanExpansionAsPrinted : CalculusRule :=
  { rubi04_03_09Rule005OneOverTrinomialInTanExpansion with
    id := rubi04_03_09Rule005OneOverTrinomialInTanExpansion.id ++ "AsPrinted"
    legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.9 trig^m (a+b tan^n+c tan^(2 n))^p:25"
    conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
      .ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "e") (.int 0),
      .ne (.var "n") (.int 0),
      .ne (.var "c") (.int 0)] }

/-- No extra head is needed for the literal release rule. -/
noncomputable def rubi04_03_09Rule005OneOverTrinomialInTanExpansionAsPrinted.heads : List HeadSemantics := []

/-- A nonzero constant discriminant gives a nonzero principal square root over `ℂ`. -/
theorem rubi04_03_09Rule005OneOverTrinomialInTanExpansionAsPrinted_holds_complex :
    rubi04_03_09Rule005OneOverTrinomialInTanExpansionAsPrinted.HoldsForAllExponentsWithHeads rubi04_03_09Rule005OneOverTrinomialInTanExpansionAsPrinted.heads .complex := by
  let h := rubi04_03_09Rule005OneOverTrinomialInTanExpansion_holds_complex
  refine ⟨h.1, fun E hE => ?_⟩
  have h' := (h.2 E hE).2.2
  refine ⟨by simp [rubi04_03_09Rule005OneOverTrinomialInTanExpansionAsPrinted, rubi04_03_09Rule005OneOverTrinomialInTanExpansion], by simp [rubi04_03_09Rule005OneOverTrinomialInTanExpansionAsPrinted, rubi04_03_09Rule005OneOverTrinomialInTanExpansion], ?_⟩
  simp only [CalculusRule.HoldsOnDomain, rubi04_03_09Rule005OneOverTrinomialInTanExpansionAsPrinted, rubi04_03_09Rule005OneOverTrinomialInTanExpansion, undefinedOnBranchCutsOf, undefinedAtZerosOf] at h' ⊢
  intro env hc
  apply h' env
  simp only [List.forall_mem_cons, List.not_mem_nil, and_true,
    ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers, PrincipalDomain.complex,
    Expr.variesWith, List.contains_nil, List.any_eq_false, intValue?_eq_some_iff, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
    complex_sqrt_eq_zero] at hc ⊢
  norm_num [complex_sqrt_eq_zero] at hc ⊢
  tauto

/-- The literal release formula with the source's discriminant test instead of a square-root test. -/
def rubi04_03_09Rule006OneOverTrinomialInCotExpansionAsPrinted : CalculusRule :=
  { rubi04_03_09Rule006OneOverTrinomialInCotExpansion with
    id := rubi04_03_09Rule006OneOverTrinomialInCotExpansion.id ++ "AsPrinted"
    legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.9 trig^m (a+b tan^n+c tan^(2 n))^p:26"
    conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
      .ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "e") (.int 0),
      .ne (.var "n") (.int 0),
      .ne (.var "c") (.int 0)] }

/-- No extra head is needed for the literal release rule. -/
noncomputable def rubi04_03_09Rule006OneOverTrinomialInCotExpansionAsPrinted.heads : List HeadSemantics := []

/-- A nonzero constant discriminant gives a nonzero principal square root over `ℂ`. -/
theorem rubi04_03_09Rule006OneOverTrinomialInCotExpansionAsPrinted_holds_complex :
    rubi04_03_09Rule006OneOverTrinomialInCotExpansionAsPrinted.HoldsForAllExponentsWithHeads rubi04_03_09Rule006OneOverTrinomialInCotExpansionAsPrinted.heads .complex := by
  let h := rubi04_03_09Rule006OneOverTrinomialInCotExpansion_holds_complex
  refine ⟨h.1, fun E hE => ?_⟩
  have h' := (h.2 E hE).2.2
  refine ⟨by simp [rubi04_03_09Rule006OneOverTrinomialInCotExpansionAsPrinted, rubi04_03_09Rule006OneOverTrinomialInCotExpansion], by simp [rubi04_03_09Rule006OneOverTrinomialInCotExpansionAsPrinted, rubi04_03_09Rule006OneOverTrinomialInCotExpansion], ?_⟩
  simp only [CalculusRule.HoldsOnDomain, rubi04_03_09Rule006OneOverTrinomialInCotExpansionAsPrinted, rubi04_03_09Rule006OneOverTrinomialInCotExpansion, undefinedOnBranchCutsOf, undefinedAtZerosOf] at h' ⊢
  intro env hc
  apply h' env
  simp only [List.forall_mem_cons, List.not_mem_nil, and_true,
    ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers, PrincipalDomain.complex,
    Expr.variesWith, List.contains_nil, List.any_eq_false, intValue?_eq_some_iff, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
    complex_sqrt_eq_zero] at hc ⊢
  norm_num [complex_sqrt_eq_zero] at hc ⊢
  tauto

/-- The literal release formula with the source's discriminant test instead of a square-root test. -/
def rubi04_03_09Rule031LinearInTanOverQuadraticInTanExpansionAsPrinted : CalculusRule :=
  { rubi04_03_09Rule031LinearInTanOverQuadraticInTanExpansion with
    id := rubi04_03_09Rule031LinearInTanOverQuadraticInTanExpansion.id ++ "AsPrinted"
    legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.9 trig^m (a+b tan^n+c tan^(2 n))^p:33"
    conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
      .ne (.var "A") (.int 0),
      .ne (.var "B") (.int 0),
      .ne (.var "e") (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "c") (.int 0)] }

/-- No extra head is needed for the literal release rule. -/
noncomputable def rubi04_03_09Rule031LinearInTanOverQuadraticInTanExpansionAsPrinted.heads : List HeadSemantics := []

/-- A nonzero constant discriminant gives a nonzero principal square root over `ℂ`. -/
theorem rubi04_03_09Rule031LinearInTanOverQuadraticInTanExpansionAsPrinted_holds_complex :
    rubi04_03_09Rule031LinearInTanOverQuadraticInTanExpansionAsPrinted.HoldsForAllExponentsWithHeads rubi04_03_09Rule031LinearInTanOverQuadraticInTanExpansionAsPrinted.heads .complex := by
  let h := rubi04_03_09Rule031LinearInTanOverQuadraticInTanExpansion_holds_complex
  refine ⟨h.1, fun E hE => ?_⟩
  have h' := (h.2 E hE).2.2
  refine ⟨by simp [rubi04_03_09Rule031LinearInTanOverQuadraticInTanExpansionAsPrinted, rubi04_03_09Rule031LinearInTanOverQuadraticInTanExpansion], by simp [rubi04_03_09Rule031LinearInTanOverQuadraticInTanExpansionAsPrinted, rubi04_03_09Rule031LinearInTanOverQuadraticInTanExpansion], ?_⟩
  simp only [CalculusRule.HoldsOnDomain, rubi04_03_09Rule031LinearInTanOverQuadraticInTanExpansionAsPrinted, rubi04_03_09Rule031LinearInTanOverQuadraticInTanExpansion, undefinedOnBranchCutsOf, undefinedAtZerosOf] at h' ⊢
  intro env hc
  apply h' env
  simp only [List.forall_mem_cons, List.not_mem_nil, and_true,
    ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers, PrincipalDomain.complex,
    Expr.variesWith, List.contains_nil, List.any_eq_false, intValue?_eq_some_iff, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
    complex_sqrt_eq_zero] at hc ⊢
  norm_num [complex_sqrt_eq_zero] at hc ⊢
  tauto

/-- The literal release formula with the source's discriminant test instead of a square-root test. -/
def rubi04_03_09Rule032LinearInCotOverQuadraticInCotExpansionAsPrinted : CalculusRule :=
  { rubi04_03_09Rule032LinearInCotOverQuadraticInCotExpansion with
    id := rubi04_03_09Rule032LinearInCotOverQuadraticInCotExpansion.id ++ "AsPrinted"
    legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.9 trig^m (a+b tan^n+c tan^(2 n))^p:34"
    conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
      .ne (.var "A") (.int 0),
      .ne (.var "B") (.int 0),
      .ne (.var "e") (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "c") (.int 0)] }

/-- No extra head is needed for the literal release rule. -/
noncomputable def rubi04_03_09Rule032LinearInCotOverQuadraticInCotExpansionAsPrinted.heads : List HeadSemantics := []

/-- A nonzero constant discriminant gives a nonzero principal square root over `ℂ`. -/
theorem rubi04_03_09Rule032LinearInCotOverQuadraticInCotExpansionAsPrinted_holds_complex :
    rubi04_03_09Rule032LinearInCotOverQuadraticInCotExpansionAsPrinted.HoldsForAllExponentsWithHeads rubi04_03_09Rule032LinearInCotOverQuadraticInCotExpansionAsPrinted.heads .complex := by
  let h := rubi04_03_09Rule032LinearInCotOverQuadraticInCotExpansion_holds_complex
  refine ⟨h.1, fun E hE => ?_⟩
  have h' := (h.2 E hE).2.2
  refine ⟨by simp [rubi04_03_09Rule032LinearInCotOverQuadraticInCotExpansionAsPrinted, rubi04_03_09Rule032LinearInCotOverQuadraticInCotExpansion], by simp [rubi04_03_09Rule032LinearInCotOverQuadraticInCotExpansionAsPrinted, rubi04_03_09Rule032LinearInCotOverQuadraticInCotExpansion], ?_⟩
  simp only [CalculusRule.HoldsOnDomain, rubi04_03_09Rule032LinearInCotOverQuadraticInCotExpansionAsPrinted, rubi04_03_09Rule032LinearInCotOverQuadraticInCotExpansion, undefinedOnBranchCutsOf, undefinedAtZerosOf] at h' ⊢
  intro env hc
  apply h' env
  simp only [List.forall_mem_cons, List.not_mem_nil, and_true,
    ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers, PrincipalDomain.complex,
    Expr.variesWith, List.contains_nil, List.any_eq_false, intValue?_eq_some_iff, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
    complex_sqrt_eq_zero] at hc ⊢
  norm_num [complex_sqrt_eq_zero] at hc ⊢
  tauto

/-! ## The release discriminant test over the reals -/

private theorem positive_quadratic (u : ℝ) : (1 + u + u ^ 2) ≠ 0 := by
  have h := sq_nonneg (u + 1 / 2)
  intro hz
  linarith

private theorem regular_trig_near_one : ∀ᶠ v : ℝ in 𝓝 1, 0 < Real.sin v ∧ 0 < Real.cos v :=
  (Real.continuous_sin.continuousAt.eventually (lt_mem_nhds sin_one_pos)).and
    (Real.continuous_cos.continuousAt.eventually (lt_mem_nhds Real.cos_one_pos))

/-- At discriminant `-3`, the source is regular but the printed real square root has no value. -/
theorem rubi04_03_09Rule005OneOverTrinomialInTanExpansionAsPrinted_not_holds_real :
    ¬ rubi04_03_09Rule005OneOverTrinomialInTanExpansionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi04_03_09Rule005OneOverTrinomialInTanExpansionAsPrinted
  let env : String → ℝ := fun s => if s = "d" then 0 else if s = "n2" then 2 else 1
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := r) rfl env 1 ?_ ?_ (r.integrals.head!) ?_ ?_
  · real_defined [r, rubi04_03_09Rule005OneOverTrinomialInTanExpansionAsPrinted, rubi04_03_09Rule005OneOverTrinomialInTanExpansion, env]
  · filter_upwards [regular_trig_near_one] with v hv
    have hp : 0 < Real.tan v := by rw [Real.tan_eq_sin_div_cos]; exact div_pos hv.1 hv.2
    real_defined [r, rubi04_03_09Rule005OneOverTrinomialInTanExpansionAsPrinted, rubi04_03_09Rule005OneOverTrinomialInTanExpansion, env, hv.1.ne', hv.2.ne', hp, positive_quadratic (Real.tan v)]
  · exact List.mem_cons_self ..
  · real_defined [r, rubi04_03_09Rule005OneOverTrinomialInTanExpansionAsPrinted, rubi04_03_09Rule005OneOverTrinomialInTanExpansion, env, List.head!, FieldInterpretation.real, PowerExtension.real]

/-- At discriminant `-3`, the source is regular but the printed real square root has no value. -/
theorem rubi04_03_09Rule006OneOverTrinomialInCotExpansionAsPrinted_not_holds_real :
    ¬ rubi04_03_09Rule006OneOverTrinomialInCotExpansionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi04_03_09Rule006OneOverTrinomialInCotExpansionAsPrinted
  let env : String → ℝ := fun s => if s = "d" then 0 else if s = "n2" then 2 else 1
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := r) rfl env 1 ?_ ?_ (r.integrals.head!) ?_ ?_
  · real_defined [r, rubi04_03_09Rule006OneOverTrinomialInCotExpansionAsPrinted, rubi04_03_09Rule006OneOverTrinomialInCotExpansion, env]
  · filter_upwards [regular_trig_near_one] with v hv
    have hp : 0 < Real.cot v := by rw [Real.cot_eq_cos_div_sin]; exact div_pos hv.2 hv.1
    real_defined [r, rubi04_03_09Rule006OneOverTrinomialInCotExpansionAsPrinted, rubi04_03_09Rule006OneOverTrinomialInCotExpansion, env, hv.1.ne', hv.2.ne', hp, positive_quadratic (Real.cot v)]
  · exact List.mem_cons_self ..
  · real_defined [r, rubi04_03_09Rule006OneOverTrinomialInCotExpansionAsPrinted, rubi04_03_09Rule006OneOverTrinomialInCotExpansion, env, List.head!, FieldInterpretation.real, PowerExtension.real]

/-- At discriminant `-3`, the source is regular but the printed real square root has no value. -/
theorem rubi04_03_09Rule031LinearInTanOverQuadraticInTanExpansionAsPrinted_not_holds_real :
    ¬ rubi04_03_09Rule031LinearInTanOverQuadraticInTanExpansionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi04_03_09Rule031LinearInTanOverQuadraticInTanExpansionAsPrinted
  let env : String → ℝ := fun s => if s = "d" then 0 else if s = "n2" then 2 else 1
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := r) rfl env 1 ?_ ?_ (r.integrals.head!) ?_ ?_
  · real_defined [r, rubi04_03_09Rule031LinearInTanOverQuadraticInTanExpansionAsPrinted, rubi04_03_09Rule031LinearInTanOverQuadraticInTanExpansion, env]
  · filter_upwards [regular_trig_near_one] with v hv
    have hp : 0 < Real.tan v := by rw [Real.tan_eq_sin_div_cos]; exact div_pos hv.1 hv.2
    real_defined [r, rubi04_03_09Rule031LinearInTanOverQuadraticInTanExpansionAsPrinted, rubi04_03_09Rule031LinearInTanOverQuadraticInTanExpansion, env, hv.1.ne', hv.2.ne', hp, positive_quadratic (Real.tan v)]
  · exact List.mem_cons_self ..
  · real_defined [r, rubi04_03_09Rule031LinearInTanOverQuadraticInTanExpansionAsPrinted, rubi04_03_09Rule031LinearInTanOverQuadraticInTanExpansion, env, List.head!, FieldInterpretation.real, PowerExtension.real]

/-- At discriminant `-3`, the source is regular but the printed real square root has no value. -/
theorem rubi04_03_09Rule032LinearInCotOverQuadraticInCotExpansionAsPrinted_not_holds_real :
    ¬ rubi04_03_09Rule032LinearInCotOverQuadraticInCotExpansionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi04_03_09Rule032LinearInCotOverQuadraticInCotExpansionAsPrinted
  let env : String → ℝ := fun s => if s = "d" then 0 else if s = "n2" then 2 else 1
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := r) rfl env 1 ?_ ?_ (r.integrals.head!) ?_ ?_
  · real_defined [r, rubi04_03_09Rule032LinearInCotOverQuadraticInCotExpansionAsPrinted, rubi04_03_09Rule032LinearInCotOverQuadraticInCotExpansion, env]
  · filter_upwards [regular_trig_near_one] with v hv
    have hp : 0 < Real.cot v := by rw [Real.cot_eq_cos_div_sin]; exact div_pos hv.2 hv.1
    real_defined [r, rubi04_03_09Rule032LinearInCotOverQuadraticInCotExpansionAsPrinted, rubi04_03_09Rule032LinearInCotOverQuadraticInCotExpansion, env, hv.1.ne', hv.2.ne', hp, positive_quadratic (Real.cot v)]
  · exact List.mem_cons_self ..
  · real_defined [r, rubi04_03_09Rule032LinearInCotOverQuadraticInCotExpansionAsPrinted, rubi04_03_09Rule032LinearInCotOverQuadraticInCotExpansion, env, List.head!, FieldInterpretation.real, PowerExtension.real]

end OSR.Rubi
