module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_09.StatedRules005To052
import OSR.FractionalPower.PrincipalValues.RulesFromTurnedBranch
import OSR.FractionalPower.RealCounterexample
import OSR.Rubi.Chapter04.Section04_01_09.ProofsPartialFractions
import OSR.Toolkit.ComplexSquareRoots
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section

/-!
# Rules of section 04.01.09 with principal values for the roots of constants

Each theorem uses the proof for every interpretation with the laws, for the turned branch
(`holdsForAllExponentsWithHeads_of_turned`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.FractionalPower.RealCounterexample Filter Topology

theorem rubi04_01_09Rule005OneOverTrinomialInSinExpansion_holds_complex :
    rubi04_01_09Rule005OneOverTrinomialInSinExpansion.HoldsForAllExponentsWithHeads rubi04_01_09Rule005OneOverTrinomialInSinExpansion.heads .complex :=
  holdsForAllExponentsWithHeads_of_turned (by decide) rubi04_01_09Rule005OneOverTrinomialInSinExpansion_holds_off_all_cuts.1 (fun h => absurd rfl h) (.inl rfl)
    fun E hE δ h0 h1 => rubi04_01_09Rule005OneOverTrinomialInSinExpansion_holds_of_laws ((InterpretationLaws.turned_of_pos E h0 h1))

theorem rubi04_01_09Rule006OneOverTrinomialInCosExpansion_holds_complex :
    rubi04_01_09Rule006OneOverTrinomialInCosExpansion.HoldsForAllExponentsWithHeads rubi04_01_09Rule006OneOverTrinomialInCosExpansion.heads .complex :=
  holdsForAllExponentsWithHeads_of_turned (by decide) rubi04_01_09Rule006OneOverTrinomialInCosExpansion_holds_off_all_cuts.1 (fun h => absurd rfl h) (.inl rfl)
    fun E hE δ h0 h1 => rubi04_01_09Rule006OneOverTrinomialInCosExpansion_holds_of_laws ((InterpretationLaws.turned_of_pos E h0 h1))

theorem rubi04_01_09Rule049LinearInSinOverQuadraticInSinExpansion_holds_complex :
    rubi04_01_09Rule049LinearInSinOverQuadraticInSinExpansion.HoldsForAllExponentsWithHeads rubi04_01_09Rule049LinearInSinOverQuadraticInSinExpansion.heads .complex :=
  holdsForAllExponentsWithHeads_of_turned (by decide) rubi04_01_09Rule049LinearInSinOverQuadraticInSinExpansion_holds_off_all_cuts.1 (fun h => absurd rfl h) (.inl rfl)
    fun E hE δ h0 h1 => rubi04_01_09Rule049LinearInSinOverQuadraticInSinExpansion_holds_of_laws ((InterpretationLaws.turned_of_pos E h0 h1))

theorem rubi04_01_09Rule050LinearInCosOverQuadraticInCosExpansion_holds_complex :
    rubi04_01_09Rule050LinearInCosOverQuadraticInCosExpansion.HoldsForAllExponentsWithHeads rubi04_01_09Rule050LinearInCosOverQuadraticInCosExpansion.heads .complex :=
  holdsForAllExponentsWithHeads_of_turned (by decide) rubi04_01_09Rule050LinearInCosOverQuadraticInCosExpansion_holds_off_all_cuts.1 (fun h => absurd rfl h) (.inl rfl)
    fun E hE δ h0 h1 => rubi04_01_09Rule050LinearInCosOverQuadraticInCosExpansion_holds_of_laws ((InterpretationLaws.turned_of_pos E h0 h1))

/-- The literal release formula with the source's discriminant test instead of a square-root test. -/
def rubi04_01_09Rule005OneOverTrinomialInSinExpansionAsPrinted : CalculusRule :=
  { rubi04_01_09Rule005OneOverTrinomialInSinExpansion with
    id := rubi04_01_09Rule005OneOverTrinomialInSinExpansion.id ++ "AsPrinted"
    legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.9 trig^m (a+b sin^n+c sin^(2 n))^p:35"
    conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
      .ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "e") (.int 0),
      .ne (.var "n") (.int 0),
      .ne (.var "c") (.int 0)] }

/-- No extra head is needed for the literal release rule. -/
noncomputable def rubi04_01_09Rule005OneOverTrinomialInSinExpansionAsPrinted.heads : List HeadSemantics := []

/-- A nonzero constant discriminant gives a nonzero principal square root over `ℂ`. -/
theorem rubi04_01_09Rule005OneOverTrinomialInSinExpansionAsPrinted_holds_complex :
    rubi04_01_09Rule005OneOverTrinomialInSinExpansionAsPrinted.HoldsForAllExponentsWithHeads rubi04_01_09Rule005OneOverTrinomialInSinExpansionAsPrinted.heads .complex := by
  let h := rubi04_01_09Rule005OneOverTrinomialInSinExpansion_holds_complex
  refine ⟨h.1, fun E hE => ?_⟩
  have h' := (h.2 E hE).2.2
  refine ⟨by simp [rubi04_01_09Rule005OneOverTrinomialInSinExpansionAsPrinted, rubi04_01_09Rule005OneOverTrinomialInSinExpansion], by simp [rubi04_01_09Rule005OneOverTrinomialInSinExpansionAsPrinted, rubi04_01_09Rule005OneOverTrinomialInSinExpansion], ?_⟩
  simp only [CalculusRule.HoldsOnDomain, rubi04_01_09Rule005OneOverTrinomialInSinExpansionAsPrinted, rubi04_01_09Rule005OneOverTrinomialInSinExpansion, undefinedOnBranchCutsOf, undefinedAtZerosOf] at h' ⊢
  intro env hc
  apply h' env
  simp only [List.forall_mem_cons, List.not_mem_nil, and_true,
    ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers, PrincipalDomain.complex,
    Expr.variesWith, List.contains_nil, List.any_eq_false, intValue?_eq_some_iff, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
    complex_sqrt_eq_zero] at hc ⊢
  norm_num [complex_sqrt_eq_zero] at hc ⊢
  tauto

/-- The literal release formula with the source's discriminant test instead of a square-root test. -/
def rubi04_01_09Rule006OneOverTrinomialInCosExpansionAsPrinted : CalculusRule :=
  { rubi04_01_09Rule006OneOverTrinomialInCosExpansion with
    id := rubi04_01_09Rule006OneOverTrinomialInCosExpansion.id ++ "AsPrinted"
    legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.9 trig^m (a+b sin^n+c sin^(2 n))^p:36"
    conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
      .ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "e") (.int 0),
      .ne (.var "n") (.int 0),
      .ne (.var "c") (.int 0)] }

/-- No extra head is needed for the literal release rule. -/
noncomputable def rubi04_01_09Rule006OneOverTrinomialInCosExpansionAsPrinted.heads : List HeadSemantics := []

/-- A nonzero constant discriminant gives a nonzero principal square root over `ℂ`. -/
theorem rubi04_01_09Rule006OneOverTrinomialInCosExpansionAsPrinted_holds_complex :
    rubi04_01_09Rule006OneOverTrinomialInCosExpansionAsPrinted.HoldsForAllExponentsWithHeads rubi04_01_09Rule006OneOverTrinomialInCosExpansionAsPrinted.heads .complex := by
  let h := rubi04_01_09Rule006OneOverTrinomialInCosExpansion_holds_complex
  refine ⟨h.1, fun E hE => ?_⟩
  have h' := (h.2 E hE).2.2
  refine ⟨by simp [rubi04_01_09Rule006OneOverTrinomialInCosExpansionAsPrinted, rubi04_01_09Rule006OneOverTrinomialInCosExpansion], by simp [rubi04_01_09Rule006OneOverTrinomialInCosExpansionAsPrinted, rubi04_01_09Rule006OneOverTrinomialInCosExpansion], ?_⟩
  simp only [CalculusRule.HoldsOnDomain, rubi04_01_09Rule006OneOverTrinomialInCosExpansionAsPrinted, rubi04_01_09Rule006OneOverTrinomialInCosExpansion, undefinedOnBranchCutsOf, undefinedAtZerosOf] at h' ⊢
  intro env hc
  apply h' env
  simp only [List.forall_mem_cons, List.not_mem_nil, and_true,
    ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers, PrincipalDomain.complex,
    Expr.variesWith, List.contains_nil, List.any_eq_false, intValue?_eq_some_iff, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
    complex_sqrt_eq_zero] at hc ⊢
  norm_num [complex_sqrt_eq_zero] at hc ⊢
  tauto

/-- The literal release formula with the source's discriminant test instead of a square-root test. -/
def rubi04_01_09Rule049LinearInSinOverQuadraticInSinExpansionAsPrinted : CalculusRule :=
  { rubi04_01_09Rule049LinearInSinOverQuadraticInSinExpansion with
    id := rubi04_01_09Rule049LinearInSinOverQuadraticInSinExpansion.id ++ "AsPrinted"
    legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.9 trig^m (a+b sin^n+c sin^(2 n))^p:51"
    conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
      .ne (.var "A") (.int 0),
      .ne (.var "B") (.int 0),
      .ne (.var "e") (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "c") (.int 0)] }

/-- No extra head is needed for the literal release rule. -/
noncomputable def rubi04_01_09Rule049LinearInSinOverQuadraticInSinExpansionAsPrinted.heads : List HeadSemantics := []

/-- A nonzero constant discriminant gives a nonzero principal square root over `ℂ`. -/
theorem rubi04_01_09Rule049LinearInSinOverQuadraticInSinExpansionAsPrinted_holds_complex :
    rubi04_01_09Rule049LinearInSinOverQuadraticInSinExpansionAsPrinted.HoldsForAllExponentsWithHeads rubi04_01_09Rule049LinearInSinOverQuadraticInSinExpansionAsPrinted.heads .complex := by
  let h := rubi04_01_09Rule049LinearInSinOverQuadraticInSinExpansion_holds_complex
  refine ⟨h.1, fun E hE => ?_⟩
  have h' := (h.2 E hE).2.2
  refine ⟨by simp [rubi04_01_09Rule049LinearInSinOverQuadraticInSinExpansionAsPrinted, rubi04_01_09Rule049LinearInSinOverQuadraticInSinExpansion], by simp [rubi04_01_09Rule049LinearInSinOverQuadraticInSinExpansionAsPrinted, rubi04_01_09Rule049LinearInSinOverQuadraticInSinExpansion], ?_⟩
  simp only [CalculusRule.HoldsOnDomain, rubi04_01_09Rule049LinearInSinOverQuadraticInSinExpansionAsPrinted, rubi04_01_09Rule049LinearInSinOverQuadraticInSinExpansion, undefinedOnBranchCutsOf, undefinedAtZerosOf] at h' ⊢
  intro env hc
  apply h' env
  simp only [List.forall_mem_cons, List.not_mem_nil, and_true,
    ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers, PrincipalDomain.complex,
    Expr.variesWith, List.contains_nil, List.any_eq_false, intValue?_eq_some_iff, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
    complex_sqrt_eq_zero] at hc ⊢
  norm_num [complex_sqrt_eq_zero] at hc ⊢
  tauto

/-- The literal release formula with the source's discriminant test instead of a square-root test. -/
def rubi04_01_09Rule050LinearInCosOverQuadraticInCosExpansionAsPrinted : CalculusRule :=
  { rubi04_01_09Rule050LinearInCosOverQuadraticInCosExpansion with
    id := rubi04_01_09Rule050LinearInCosOverQuadraticInCosExpansion.id ++ "AsPrinted"
    legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.9 trig^m (a+b sin^n+c sin^(2 n))^p:52"
    conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
      .ne (.var "A") (.int 0),
      .ne (.var "B") (.int 0),
      .ne (.var "e") (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "c") (.int 0)] }

/-- No extra head is needed for the literal release rule. -/
noncomputable def rubi04_01_09Rule050LinearInCosOverQuadraticInCosExpansionAsPrinted.heads : List HeadSemantics := []

/-- A nonzero constant discriminant gives a nonzero principal square root over `ℂ`. -/
theorem rubi04_01_09Rule050LinearInCosOverQuadraticInCosExpansionAsPrinted_holds_complex :
    rubi04_01_09Rule050LinearInCosOverQuadraticInCosExpansionAsPrinted.HoldsForAllExponentsWithHeads rubi04_01_09Rule050LinearInCosOverQuadraticInCosExpansionAsPrinted.heads .complex := by
  let h := rubi04_01_09Rule050LinearInCosOverQuadraticInCosExpansion_holds_complex
  refine ⟨h.1, fun E hE => ?_⟩
  have h' := (h.2 E hE).2.2
  refine ⟨by simp [rubi04_01_09Rule050LinearInCosOverQuadraticInCosExpansionAsPrinted, rubi04_01_09Rule050LinearInCosOverQuadraticInCosExpansion], by simp [rubi04_01_09Rule050LinearInCosOverQuadraticInCosExpansionAsPrinted, rubi04_01_09Rule050LinearInCosOverQuadraticInCosExpansion], ?_⟩
  simp only [CalculusRule.HoldsOnDomain, rubi04_01_09Rule050LinearInCosOverQuadraticInCosExpansionAsPrinted, rubi04_01_09Rule050LinearInCosOverQuadraticInCosExpansion, undefinedOnBranchCutsOf, undefinedAtZerosOf] at h' ⊢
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
theorem rubi04_01_09Rule005OneOverTrinomialInSinExpansionAsPrinted_not_holds_real :
    ¬ rubi04_01_09Rule005OneOverTrinomialInSinExpansionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi04_01_09Rule005OneOverTrinomialInSinExpansionAsPrinted
  let env : String → ℝ := fun s => if s = "d" then 0 else if s = "n2" then 2 else 1
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := r) rfl env 1 ?_ ?_ (r.integrals.head!) ?_ ?_
  · real_defined [r, rubi04_01_09Rule005OneOverTrinomialInSinExpansionAsPrinted, rubi04_01_09Rule005OneOverTrinomialInSinExpansion, env]
  · filter_upwards [regular_trig_near_one] with v hv
    have hp : 0 < Real.sin v := hv.1
    real_defined [r, rubi04_01_09Rule005OneOverTrinomialInSinExpansionAsPrinted, rubi04_01_09Rule005OneOverTrinomialInSinExpansion, env, hv.1.ne', hv.2.ne', hp, positive_quadratic (Real.sin v)]
  · exact List.mem_cons_self ..
  · real_defined [r, rubi04_01_09Rule005OneOverTrinomialInSinExpansionAsPrinted, rubi04_01_09Rule005OneOverTrinomialInSinExpansion, env, List.head!, FieldInterpretation.real, PowerExtension.real]

/-- At discriminant `-3`, the source is regular but the printed real square root has no value. -/
theorem rubi04_01_09Rule006OneOverTrinomialInCosExpansionAsPrinted_not_holds_real :
    ¬ rubi04_01_09Rule006OneOverTrinomialInCosExpansionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi04_01_09Rule006OneOverTrinomialInCosExpansionAsPrinted
  let env : String → ℝ := fun s => if s = "d" then 0 else if s = "n2" then 2 else 1
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := r) rfl env 1 ?_ ?_ (r.integrals.head!) ?_ ?_
  · real_defined [r, rubi04_01_09Rule006OneOverTrinomialInCosExpansionAsPrinted, rubi04_01_09Rule006OneOverTrinomialInCosExpansion, env]
  · filter_upwards [regular_trig_near_one] with v hv
    have hp : 0 < Real.cos v := hv.2
    real_defined [r, rubi04_01_09Rule006OneOverTrinomialInCosExpansionAsPrinted, rubi04_01_09Rule006OneOverTrinomialInCosExpansion, env, hv.1.ne', hv.2.ne', hp, positive_quadratic (Real.cos v)]
  · exact List.mem_cons_self ..
  · real_defined [r, rubi04_01_09Rule006OneOverTrinomialInCosExpansionAsPrinted, rubi04_01_09Rule006OneOverTrinomialInCosExpansion, env, List.head!, FieldInterpretation.real, PowerExtension.real]

/-- At discriminant `-3`, the source is regular but the printed real square root has no value. -/
theorem rubi04_01_09Rule049LinearInSinOverQuadraticInSinExpansionAsPrinted_not_holds_real :
    ¬ rubi04_01_09Rule049LinearInSinOverQuadraticInSinExpansionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi04_01_09Rule049LinearInSinOverQuadraticInSinExpansionAsPrinted
  let env : String → ℝ := fun s => if s = "d" then 0 else if s = "n2" then 2 else 1
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := r) rfl env 1 ?_ ?_ (r.integrals.head!) ?_ ?_
  · real_defined [r, rubi04_01_09Rule049LinearInSinOverQuadraticInSinExpansionAsPrinted, rubi04_01_09Rule049LinearInSinOverQuadraticInSinExpansion, env]
  · filter_upwards [regular_trig_near_one] with v hv
    have hp : 0 < Real.sin v := hv.1
    real_defined [r, rubi04_01_09Rule049LinearInSinOverQuadraticInSinExpansionAsPrinted, rubi04_01_09Rule049LinearInSinOverQuadraticInSinExpansion, env, hv.1.ne', hv.2.ne', hp, positive_quadratic (Real.sin v)]
  · exact List.mem_cons_self ..
  · real_defined [r, rubi04_01_09Rule049LinearInSinOverQuadraticInSinExpansionAsPrinted, rubi04_01_09Rule049LinearInSinOverQuadraticInSinExpansion, env, List.head!, FieldInterpretation.real, PowerExtension.real]

/-- At discriminant `-3`, the source is regular but the printed real square root has no value. -/
theorem rubi04_01_09Rule050LinearInCosOverQuadraticInCosExpansionAsPrinted_not_holds_real :
    ¬ rubi04_01_09Rule050LinearInCosOverQuadraticInCosExpansionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi04_01_09Rule050LinearInCosOverQuadraticInCosExpansionAsPrinted
  let env : String → ℝ := fun s => if s = "d" then 0 else if s = "n2" then 2 else 1
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := r) rfl env 1 ?_ ?_ (r.integrals.head!) ?_ ?_
  · real_defined [r, rubi04_01_09Rule050LinearInCosOverQuadraticInCosExpansionAsPrinted, rubi04_01_09Rule050LinearInCosOverQuadraticInCosExpansion, env]
  · filter_upwards [regular_trig_near_one] with v hv
    have hp : 0 < Real.cos v := hv.2
    real_defined [r, rubi04_01_09Rule050LinearInCosOverQuadraticInCosExpansionAsPrinted, rubi04_01_09Rule050LinearInCosOverQuadraticInCosExpansion, env, hv.1.ne', hv.2.ne', hp, positive_quadratic (Real.cos v)]
  · exact List.mem_cons_self ..
  · real_defined [r, rubi04_01_09Rule050LinearInCosOverQuadraticInCosExpansionAsPrinted, rubi04_01_09Rule050LinearInCosOverQuadraticInCosExpansion, env, List.head!, FieldInterpretation.real, PowerExtension.real]

end OSR.Rubi
