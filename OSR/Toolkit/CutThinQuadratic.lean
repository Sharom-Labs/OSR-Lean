module

public import OSR.HeadSemantics
import OSR.FractionalPower.WithExt
import OSR.Toolkit.BranchCuts

@[expose] public section

/-! # The branch cut of `ln (f + g x²)` and `ln (f + g x)`

The cut is a curve for `g ≠ 0`.  For `g = 0` the argument is the constant `f`, and nothing is left out if `f > 0`. -/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {E : HeadInterpretation ℂ} {F : Expr}

/-- `f + g x²` is on the cut only on curves, or never. -/
theorem frequently_quadratic_off_branch_cut {f g x : String} (h : f ≠ x ∧ g ≠ x) {env : String → ℂ}
    (hg : env g ≠ 0 ∨ (FieldInterpretation.complex.withHeadInterpretation E).lt 0 (env f)) {t : ℂ}
    (hF : ∀ᶠ v in 𝓝 t, DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) (Function.update env x v) F) :
    ∃ᶠ s in 𝓝 t, ∀ᶠ v in 𝓝 s, DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) (Function.update env x v)
      (undefinedOnBranchCutsOf F [.app2 .add (.var f) (.app2 .mul (.var g) (.pow (.var x) (.int 2)))]) := by
  by_cases g0 : env g = 0
  · refine (eventually_eventually_nhds.2 (hF.mono fun v hv => (definedWithPowers_undefinedOnBranchCutsOf_complex F _).2 ⟨hv, ?_⟩)).frequently
    have h1 : env f ∈ Complex.slitPlane := .inl (by simpa using (hg.resolve_left (not_not.2 g0)).2.2)
    simp [DefinedWithPowers, evalWithPowers, g0, h.1, h.2, h1]
  · refine branchCutsAreThin_of_hasNonzeroDerivativeNear (cs := [.ne (.var g) (.int 0)]) (fun env' hc' t _ e he => ?_) env
      (by simp [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, g0]) t hF
    obtain rfl := List.mem_singleton.1 he
    have h1 : env' g ≠ 0 := ne_zero_of_conditionHoldsWithPowers hc' g (by simp)
    refine ⟨.of_forall fun v => by simp [DefinedWithPowers, evalWithPowers], (((HasNonzeroDerivativeNear.sq t).const_mul h1).const_add (env' f)).congr fun v => ?_⟩
    simp [evalWithPowers, h.1, h.2, (PowerDerivativeLaws.complexWithHeads E).pow_two]

/-- `f + g x` is on the cut only on a line, or never. -/
theorem frequently_linear_off_branch_cut {f g x : String} (h : f ≠ x ∧ g ≠ x) {env : String → ℂ}
    (hg : env g ≠ 0 ∨ (FieldInterpretation.complex.withHeadInterpretation E).lt 0 (env f)) {t : ℂ}
    (hF : ∀ᶠ v in 𝓝 t, DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) (Function.update env x v) F) :
    ∃ᶠ s in 𝓝 t, ∀ᶠ v in 𝓝 s, DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) (Function.update env x v)
      (undefinedOnBranchCutsOf F [.app2 .add (.var f) (.app2 .mul (.var g) (.var x))]) := by
  by_cases g0 : env g = 0
  · refine (eventually_eventually_nhds.2 (hF.mono fun v hv => (definedWithPowers_undefinedOnBranchCutsOf_complex F _).2 ⟨hv, ?_⟩)).frequently
    have h1 : env f ∈ Complex.slitPlane := .inl (by simpa using (hg.resolve_left (not_not.2 g0)).2.2)
    simp [DefinedWithPowers, evalWithPowers, g0, h.1, h.2, h1]
  · refine branchCutsAreThin_of_hasNonzeroDerivativeNear (cs := [.ne (.var g) (.int 0)]) (fun env' hc' t _ e he => ?_) env
      (by simp [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, g0]) t hF
    obtain rfl := List.mem_singleton.1 he
    have h1 : env' g ≠ 0 := ne_zero_of_conditionHoldsWithPowers hc' g (by simp)
    refine ⟨.of_forall fun v => by simp [DefinedWithPowers, evalWithPowers], fun _ => env' g, .of_forall fun v => ⟨?_, h1⟩⟩
    have h2 := ((hasDerivAt_id' v).const_mul (env' g)).const_add (env' f)
    simpa [evalWithPowers, h.1, h.2] using h2

end OSR.Toolkit
