module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_09.StatedRules005To028
import OSR.FractionalPower.PrincipalValues.RulesFromTurnedBranch
import OSR.FractionalPower.RealCounterexample
import OSR.Rubi.Chapter04.Section04_05_09.ProofsPartialFractions
import OSR.Toolkit.ComplexSquareRoots
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section

/-!
# Rules of section 04.05.09 with principal values for the roots of constants

Each theorem uses the proof for every interpretation with the laws, for the turned branch
(`holdsForAllExponentsWithHeads_of_turned`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.FractionalPower.RealCounterexample Filter Topology

theorem rubi04_05_09Rule005OneOverTrinomialInSecExpansion_holds_complex :
    rubi04_05_09Rule005OneOverTrinomialInSecExpansion.HoldsForAllExponentsWithHeads rubi04_05_09Rule005OneOverTrinomialInSecExpansion.heads .complex :=
  holdsForAllExponentsWithHeads_of_turned (by decide) rubi04_05_09Rule005OneOverTrinomialInSecExpansion_holds_off_all_cuts.1 (fun h => absurd rfl h) (.inl rfl)
    fun E hE δ h0 h1 => rubi04_05_09Rule005OneOverTrinomialInSecExpansion_holds_of_laws ((InterpretationLaws.turned_of_pos E h0 h1))

theorem rubi04_05_09Rule006OneOverTrinomialInCscExpansion_holds_complex :
    rubi04_05_09Rule006OneOverTrinomialInCscExpansion.HoldsForAllExponentsWithHeads rubi04_05_09Rule006OneOverTrinomialInCscExpansion.heads .complex :=
  holdsForAllExponentsWithHeads_of_turned (by decide) rubi04_05_09Rule006OneOverTrinomialInCscExpansion_holds_off_all_cuts.1 (fun h => absurd rfl h) (.inl rfl)
    fun E hE δ h0 h1 => rubi04_05_09Rule006OneOverTrinomialInCscExpansion_holds_of_laws ((InterpretationLaws.turned_of_pos E h0 h1))

theorem rubi04_05_09Rule025LinearInSecOverQuadraticInSecExpansion_holds_complex :
    rubi04_05_09Rule025LinearInSecOverQuadraticInSecExpansion.HoldsForAllExponentsWithHeads rubi04_05_09Rule025LinearInSecOverQuadraticInSecExpansion.heads .complex :=
  holdsForAllExponentsWithHeads_of_turned (by decide) rubi04_05_09Rule025LinearInSecOverQuadraticInSecExpansion_holds_off_all_cuts.1 (fun h => absurd rfl h) (.inl rfl)
    fun E hE δ h0 h1 => rubi04_05_09Rule025LinearInSecOverQuadraticInSecExpansion_holds_of_laws ((InterpretationLaws.turned_of_pos E h0 h1))

theorem rubi04_05_09Rule026LinearInCscOverQuadraticInCscExpansion_holds_complex :
    rubi04_05_09Rule026LinearInCscOverQuadraticInCscExpansion.HoldsForAllExponentsWithHeads rubi04_05_09Rule026LinearInCscOverQuadraticInCscExpansion.heads .complex :=
  holdsForAllExponentsWithHeads_of_turned (by decide) rubi04_05_09Rule026LinearInCscOverQuadraticInCscExpansion_holds_off_all_cuts.1 (fun h => absurd rfl h) (.inl rfl)
    fun E hE δ h0 h1 => rubi04_05_09Rule026LinearInCscOverQuadraticInCscExpansion_holds_of_laws ((InterpretationLaws.turned_of_pos E h0 h1))

/-- The literal release formula with the source's discriminant test instead of a square-root test. -/
def rubi04_05_09Rule005OneOverTrinomialInSecExpansionAsPrinted : CalculusRule :=
  { rubi04_05_09Rule005OneOverTrinomialInSecExpansion with
    id := rubi04_05_09Rule005OneOverTrinomialInSecExpansion.id ++ "AsPrinted"
    legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.9 trig^m (a+b sec^n+c sec^(2 n))^p:17"
    conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
      .ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "e") (.int 0),
      .ne (.var "n") (.int 0),
      .ne (.var "c") (.int 0)] }

/-- No extra head is needed for the literal release rule. -/
noncomputable def rubi04_05_09Rule005OneOverTrinomialInSecExpansionAsPrinted.heads : List HeadSemantics := []

/-- A nonzero constant discriminant gives a nonzero principal square root over `ℂ`. -/
theorem rubi04_05_09Rule005OneOverTrinomialInSecExpansionAsPrinted_holds_complex :
    rubi04_05_09Rule005OneOverTrinomialInSecExpansionAsPrinted.HoldsForAllExponentsWithHeads rubi04_05_09Rule005OneOverTrinomialInSecExpansionAsPrinted.heads .complex := by
  let h := rubi04_05_09Rule005OneOverTrinomialInSecExpansion_holds_complex
  refine ⟨h.1, fun E hE => ?_⟩
  have h' := (h.2 E hE).2.2
  refine ⟨by simp [rubi04_05_09Rule005OneOverTrinomialInSecExpansionAsPrinted, rubi04_05_09Rule005OneOverTrinomialInSecExpansion], by simp [rubi04_05_09Rule005OneOverTrinomialInSecExpansionAsPrinted, rubi04_05_09Rule005OneOverTrinomialInSecExpansion], ?_⟩
  simp only [CalculusRule.HoldsOnDomain, rubi04_05_09Rule005OneOverTrinomialInSecExpansionAsPrinted, rubi04_05_09Rule005OneOverTrinomialInSecExpansion, undefinedOnBranchCutsOf, undefinedAtZerosOf] at h' ⊢
  intro env hc
  apply h' env
  simp only [List.forall_mem_cons, List.not_mem_nil, and_true,
    ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers, PrincipalDomain.complex,
    Expr.variesWith, List.contains_nil, List.any_eq_false, intValue?_eq_some_iff, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
    complex_sqrt_eq_zero] at hc ⊢
  norm_num [complex_sqrt_eq_zero] at hc ⊢
  tauto

/-- The literal release formula with the source's discriminant test instead of a square-root test. -/
def rubi04_05_09Rule006OneOverTrinomialInCscExpansionAsPrinted : CalculusRule :=
  { rubi04_05_09Rule006OneOverTrinomialInCscExpansion with
    id := rubi04_05_09Rule006OneOverTrinomialInCscExpansion.id ++ "AsPrinted"
    legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.9 trig^m (a+b sec^n+c sec^(2 n))^p:18"
    conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
      .ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "e") (.int 0),
      .ne (.var "n") (.int 0),
      .ne (.var "c") (.int 0)] }

/-- No extra head is needed for the literal release rule. -/
noncomputable def rubi04_05_09Rule006OneOverTrinomialInCscExpansionAsPrinted.heads : List HeadSemantics := []

/-- A nonzero constant discriminant gives a nonzero principal square root over `ℂ`. -/
theorem rubi04_05_09Rule006OneOverTrinomialInCscExpansionAsPrinted_holds_complex :
    rubi04_05_09Rule006OneOverTrinomialInCscExpansionAsPrinted.HoldsForAllExponentsWithHeads rubi04_05_09Rule006OneOverTrinomialInCscExpansionAsPrinted.heads .complex := by
  let h := rubi04_05_09Rule006OneOverTrinomialInCscExpansion_holds_complex
  refine ⟨h.1, fun E hE => ?_⟩
  have h' := (h.2 E hE).2.2
  refine ⟨by simp [rubi04_05_09Rule006OneOverTrinomialInCscExpansionAsPrinted, rubi04_05_09Rule006OneOverTrinomialInCscExpansion], by simp [rubi04_05_09Rule006OneOverTrinomialInCscExpansionAsPrinted, rubi04_05_09Rule006OneOverTrinomialInCscExpansion], ?_⟩
  simp only [CalculusRule.HoldsOnDomain, rubi04_05_09Rule006OneOverTrinomialInCscExpansionAsPrinted, rubi04_05_09Rule006OneOverTrinomialInCscExpansion, undefinedOnBranchCutsOf, undefinedAtZerosOf] at h' ⊢
  intro env hc
  apply h' env
  simp only [List.forall_mem_cons, List.not_mem_nil, and_true,
    ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers, PrincipalDomain.complex,
    Expr.variesWith, List.contains_nil, List.any_eq_false, intValue?_eq_some_iff, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
    complex_sqrt_eq_zero] at hc ⊢
  norm_num [complex_sqrt_eq_zero] at hc ⊢
  tauto

/-- The literal release formula with the source's discriminant test instead of a square-root test. -/
def rubi04_05_09Rule025LinearInSecOverQuadraticInSecExpansionAsPrinted : CalculusRule :=
  { rubi04_05_09Rule025LinearInSecOverQuadraticInSecExpansion with
    id := rubi04_05_09Rule025LinearInSecOverQuadraticInSecExpansion.id ++ "AsPrinted"
    legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.9 trig^m (a+b sec^n+c sec^(2 n))^p:27"
    conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
      .ne (.var "A") (.int 0),
      .ne (.var "B") (.int 0),
      .ne (.var "e") (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "c") (.int 0)] }

/-- No extra head is needed for the literal release rule. -/
noncomputable def rubi04_05_09Rule025LinearInSecOverQuadraticInSecExpansionAsPrinted.heads : List HeadSemantics := []

/-- A nonzero constant discriminant gives a nonzero principal square root over `ℂ`. -/
theorem rubi04_05_09Rule025LinearInSecOverQuadraticInSecExpansionAsPrinted_holds_complex :
    rubi04_05_09Rule025LinearInSecOverQuadraticInSecExpansionAsPrinted.HoldsForAllExponentsWithHeads rubi04_05_09Rule025LinearInSecOverQuadraticInSecExpansionAsPrinted.heads .complex := by
  let h := rubi04_05_09Rule025LinearInSecOverQuadraticInSecExpansion_holds_complex
  refine ⟨h.1, fun E hE => ?_⟩
  have h' := (h.2 E hE).2.2
  refine ⟨by simp [rubi04_05_09Rule025LinearInSecOverQuadraticInSecExpansionAsPrinted, rubi04_05_09Rule025LinearInSecOverQuadraticInSecExpansion], by simp [rubi04_05_09Rule025LinearInSecOverQuadraticInSecExpansionAsPrinted, rubi04_05_09Rule025LinearInSecOverQuadraticInSecExpansion], ?_⟩
  simp only [CalculusRule.HoldsOnDomain, rubi04_05_09Rule025LinearInSecOverQuadraticInSecExpansionAsPrinted, rubi04_05_09Rule025LinearInSecOverQuadraticInSecExpansion, undefinedOnBranchCutsOf, undefinedAtZerosOf] at h' ⊢
  intro env hc
  apply h' env
  simp only [List.forall_mem_cons, List.not_mem_nil, and_true,
    ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers, PrincipalDomain.complex,
    Expr.variesWith, List.contains_nil, List.any_eq_false, intValue?_eq_some_iff, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
    complex_sqrt_eq_zero] at hc ⊢
  norm_num [complex_sqrt_eq_zero] at hc ⊢
  tauto

/-- The literal release formula with the source's discriminant test instead of a square-root test. -/
def rubi04_05_09Rule026LinearInCscOverQuadraticInCscExpansionAsPrinted : CalculusRule :=
  { rubi04_05_09Rule026LinearInCscOverQuadraticInCscExpansion with
    id := rubi04_05_09Rule026LinearInCscOverQuadraticInCscExpansion.id ++ "AsPrinted"
    legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.9 trig^m (a+b sec^n+c sec^(2 n))^p:28"
    conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
      .ne (.var "A") (.int 0),
      .ne (.var "B") (.int 0),
      .ne (.var "e") (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "c") (.int 0)] }

/-- No extra head is needed for the literal release rule. -/
noncomputable def rubi04_05_09Rule026LinearInCscOverQuadraticInCscExpansionAsPrinted.heads : List HeadSemantics := []

/-- A nonzero constant discriminant gives a nonzero principal square root over `ℂ`. -/
theorem rubi04_05_09Rule026LinearInCscOverQuadraticInCscExpansionAsPrinted_holds_complex :
    rubi04_05_09Rule026LinearInCscOverQuadraticInCscExpansionAsPrinted.HoldsForAllExponentsWithHeads rubi04_05_09Rule026LinearInCscOverQuadraticInCscExpansionAsPrinted.heads .complex := by
  let h := rubi04_05_09Rule026LinearInCscOverQuadraticInCscExpansion_holds_complex
  refine ⟨h.1, fun E hE => ?_⟩
  have h' := (h.2 E hE).2.2
  refine ⟨by simp [rubi04_05_09Rule026LinearInCscOverQuadraticInCscExpansionAsPrinted, rubi04_05_09Rule026LinearInCscOverQuadraticInCscExpansion], by simp [rubi04_05_09Rule026LinearInCscOverQuadraticInCscExpansionAsPrinted, rubi04_05_09Rule026LinearInCscOverQuadraticInCscExpansion], ?_⟩
  simp only [CalculusRule.HoldsOnDomain, rubi04_05_09Rule026LinearInCscOverQuadraticInCscExpansionAsPrinted, rubi04_05_09Rule026LinearInCscOverQuadraticInCscExpansion, undefinedOnBranchCutsOf, undefinedAtZerosOf] at h' ⊢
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
theorem rubi04_05_09Rule005OneOverTrinomialInSecExpansionAsPrinted_not_holds_real :
    ¬ rubi04_05_09Rule005OneOverTrinomialInSecExpansionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi04_05_09Rule005OneOverTrinomialInSecExpansionAsPrinted
  let env : String → ℝ := fun s => if s = "d" then 0 else if s = "n2" then 2 else 1
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := r) rfl env 1 ?_ ?_ (r.integrals.head!) ?_ ?_
  · real_defined [r, rubi04_05_09Rule005OneOverTrinomialInSecExpansionAsPrinted, rubi04_05_09Rule005OneOverTrinomialInSecExpansion, env]
  · filter_upwards [regular_trig_near_one] with v hv
    have hp : 0 < RealFunctions.sec v := one_div_pos.mpr hv.2
    real_defined [r, rubi04_05_09Rule005OneOverTrinomialInSecExpansionAsPrinted, rubi04_05_09Rule005OneOverTrinomialInSecExpansion, env, hv.1.ne', hv.2.ne', hp, positive_quadratic (RealFunctions.sec v)]
  · exact List.mem_cons_self ..
  · real_defined [r, rubi04_05_09Rule005OneOverTrinomialInSecExpansionAsPrinted, rubi04_05_09Rule005OneOverTrinomialInSecExpansion, env, List.head!, FieldInterpretation.real, PowerExtension.real]

/-- At discriminant `-3`, the source is regular but the printed real square root has no value. -/
theorem rubi04_05_09Rule006OneOverTrinomialInCscExpansionAsPrinted_not_holds_real :
    ¬ rubi04_05_09Rule006OneOverTrinomialInCscExpansionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi04_05_09Rule006OneOverTrinomialInCscExpansionAsPrinted
  let env : String → ℝ := fun s => if s = "d" then 0 else if s = "n2" then 2 else 1
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := r) rfl env 1 ?_ ?_ (r.integrals.head!) ?_ ?_
  · real_defined [r, rubi04_05_09Rule006OneOverTrinomialInCscExpansionAsPrinted, rubi04_05_09Rule006OneOverTrinomialInCscExpansion, env]
  · filter_upwards [regular_trig_near_one] with v hv
    have hp : 0 < RealFunctions.csc v := one_div_pos.mpr hv.1
    real_defined [r, rubi04_05_09Rule006OneOverTrinomialInCscExpansionAsPrinted, rubi04_05_09Rule006OneOverTrinomialInCscExpansion, env, hv.1.ne', hv.2.ne', hp, positive_quadratic (RealFunctions.csc v)]
  · exact List.mem_cons_self ..
  · real_defined [r, rubi04_05_09Rule006OneOverTrinomialInCscExpansionAsPrinted, rubi04_05_09Rule006OneOverTrinomialInCscExpansion, env, List.head!, FieldInterpretation.real, PowerExtension.real]

/-- At discriminant `-3`, the source is regular but the printed real square root has no value. -/
theorem rubi04_05_09Rule025LinearInSecOverQuadraticInSecExpansionAsPrinted_not_holds_real :
    ¬ rubi04_05_09Rule025LinearInSecOverQuadraticInSecExpansionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi04_05_09Rule025LinearInSecOverQuadraticInSecExpansionAsPrinted
  let env : String → ℝ := fun s => if s = "d" then 0 else if s = "n2" then 2 else 1
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := r) rfl env 1 ?_ ?_ (r.integrals.head!) ?_ ?_
  · real_defined [r, rubi04_05_09Rule025LinearInSecOverQuadraticInSecExpansionAsPrinted, rubi04_05_09Rule025LinearInSecOverQuadraticInSecExpansion, env]
  · filter_upwards [regular_trig_near_one] with v hv
    have hp : 0 < RealFunctions.sec v := one_div_pos.mpr hv.2
    real_defined [r, rubi04_05_09Rule025LinearInSecOverQuadraticInSecExpansionAsPrinted, rubi04_05_09Rule025LinearInSecOverQuadraticInSecExpansion, env, hv.1.ne', hv.2.ne', hp, positive_quadratic (RealFunctions.sec v)]
  · exact List.mem_cons_self ..
  · real_defined [r, rubi04_05_09Rule025LinearInSecOverQuadraticInSecExpansionAsPrinted, rubi04_05_09Rule025LinearInSecOverQuadraticInSecExpansion, env, List.head!, FieldInterpretation.real, PowerExtension.real]

/-- At discriminant `-3`, the source is regular but the printed real square root has no value. -/
theorem rubi04_05_09Rule026LinearInCscOverQuadraticInCscExpansionAsPrinted_not_holds_real :
    ¬ rubi04_05_09Rule026LinearInCscOverQuadraticInCscExpansionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi04_05_09Rule026LinearInCscOverQuadraticInCscExpansionAsPrinted
  let env : String → ℝ := fun s => if s = "d" then 0 else if s = "n2" then 2 else 1
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := r) rfl env 1 ?_ ?_ (r.integrals.head!) ?_ ?_
  · real_defined [r, rubi04_05_09Rule026LinearInCscOverQuadraticInCscExpansionAsPrinted, rubi04_05_09Rule026LinearInCscOverQuadraticInCscExpansion, env]
  · filter_upwards [regular_trig_near_one] with v hv
    have hp : 0 < RealFunctions.csc v := one_div_pos.mpr hv.1
    real_defined [r, rubi04_05_09Rule026LinearInCscOverQuadraticInCscExpansionAsPrinted, rubi04_05_09Rule026LinearInCscOverQuadraticInCscExpansion, env, hv.1.ne', hv.2.ne', hp, positive_quadratic (RealFunctions.csc v)]
  · exact List.mem_cons_self ..
  · real_defined [r, rubi04_05_09Rule026LinearInCscOverQuadraticInCscExpansionAsPrinted, rubi04_05_09Rule026LinearInCscOverQuadraticInCscExpansion, env, List.head!, FieldInterpretation.real, PowerExtension.real]

end OSR.Rubi
