module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_02_06.StatedRules024To026AndUnreleasedRule026
public import OSR.Toolkit.ArccoshOfFunction
public import OSR.Toolkit.OffCutThin
import OSR.Toolkit.ReductionScale
import OSR.Toolkit.SharedTwoIntegrals

@[expose] public section
noncomputable section

/-! # Rubi section 7.2.6: `∫ v (a + b arccosh(u))` over ℝ, for functions `u` and `v` -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- `rubi07_02_06Rule024FunctionTimesLinearInArccoshOfFunctionByParts` over ℝ, for a differentiable `u` that is constant on no interval, off the points with `u = 1`. -/
def rubi07_02_06Rule024FunctionTimesLinearInArccoshOfFunctionByPartsNonconstantFunction : CalculusRule := {rubi07_02_06Rule024FunctionTimesLinearInArccoshOfFunctionByParts with
  id := rubi07_02_06Rule024FunctionTimesLinearInArccoshOfFunctionByParts.id ++ "NonconstantFunction"
  conditions := rubi07_02_06Rule024FunctionTimesLinearInArccoshOfFunctionByParts.conditions ++ innerFunctionConditions (.app2 .mul (.fn "v" (.args [.var "x"])) (.app1 .arccosh innerU))
  offCutReal := [innerUMinusOne]}

/-- The heads `rubi07_02_06Rule024FunctionTimesLinearInArccoshOfFunctionByPartsNonconstantFunction` uses. -/
noncomputable def rubi07_02_06Rule024FunctionTimesLinearInArccoshOfFunctionByPartsNonconstantFunction.heads : List HeadSemantics := [OSR.Heads.derivative, OSR.Heads.differentiable, OSR.Heads.nonconstant]

theorem rubi07_02_06Rule024FunctionTimesLinearInArccoshOfFunctionByPartsNonconstantFunction_factors_defined_of_integrand_defined {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (env : String → 𝕜) (v : 𝕜)
    (h : DefinedWithPowers I P (Function.update env "x" v) rubi07_02_06Rule024FunctionTimesLinearInArccoshOfFunctionByPartsNonconstantFunction.body) :
    Defined I (Function.update env "x" v) (.app2 .mul (.fn "v" (.args [.var "x"])) (.app1 .arccosh innerU)) := by
  simp [rubi07_02_06Rule024FunctionTimesLinearInArccoshOfFunctionByPartsNonconstantFunction, rubi07_02_06Rule024FunctionTimesLinearInArccoshOfFunctionByParts, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers] at h
  simp [Defined, DefinedArguments, eval, evalArguments]
  tauto

theorem rubi07_02_06Rule024FunctionTimesLinearInArccoshOfFunctionByPartsNonconstantFunction_branch_cuts_thin_real_of_admits {E : HeadInterpretation ℝ} (hE : E.Admits HeadSemantics.real rubi07_02_06Rule024FunctionTimesLinearInArccoshOfFunctionByPartsNonconstantFunction.heads) :
    BranchCutsAreThin (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) "x" rubi07_02_06Rule024FunctionTimesLinearInArccoshOfFunctionByPartsNonconstantFunction.conditions rubi07_02_06Rule024FunctionTimesLinearInArccoshOfFunctionByPartsNonconstantFunction.body [innerUMinusOne] :=
  branchCutsAreThin_arccosh_u_real (by decide) (differentiableHeadHasItsMeaning_real (by simp [rubi07_02_06Rule024FunctionTimesLinearInArccoshOfFunctionByPartsNonconstantFunction.heads]) hE) (nonconstantHeadHasItsMeaning_real (by simp [rubi07_02_06Rule024FunctionTimesLinearInArccoshOfFunctionByPartsNonconstantFunction.heads]) hE)
    rubi07_02_06Rule024FunctionTimesLinearInArccoshOfFunctionByPartsNonconstantFunction_factors_defined_of_integrand_defined fun _ h => List.mem_append_right _ h

theorem rubi07_02_06Rule024FunctionTimesLinearInArccoshOfFunctionByPartsNonconstantFunction_holds_of_laws {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (hc' : ArccoshDerivativeLaws I)
    (rd : DerivativeHeadHasItsMeaning I) (dd : DifferentiableHeadHasItsMeaning I) (dn : NonconstantHeadHasItsMeaning I) {F : Expr}
    (hD : ∀ env, DefinedWithPowers I P env F → DefinedWithPowers I P env rubi07_02_06Rule024FunctionTimesLinearInArccoshOfFunctionByPartsNonconstantFunction.body ∧ -1 + I.ext.fn "u" [env "x"] ≠ 0)
    (hV : ∀ env, evalWithPowers I P env F = evalWithPowers I P env rubi07_02_06Rule024FunctionTimesLinearInArccoshOfFunctionByPartsNonconstantFunction.body) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi07_02_06Rule024FunctionTimesLinearInArccoshOfFunctionByPartsNonconstantFunction.conditions F rubi07_02_06Rule024FunctionTimesLinearInArccoshOfFunctionByPartsNonconstantFunction.result rubi07_02_06Rule024FunctionTimesLinearInArccoshOfFunctionByPartsNonconstantFunction.integrals := by
  refine L.shared_integral_reduction_holds_of_linear_result fun env hc t hF => ?_
  replace hc := L.conditionHoldsWithPowers_of_allConditionsHold hc
  have hS := (hD _ ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hF.self_of_nhds)).2
  replace hF := hF.mono fun v hv => (hD _ ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hv)).1
  have hu := hF.mono fun v hv => innerU_defined_of_arccosh_innerU_defined ((definedWithPowers_of_containsSubterm _ (by decide)).1 hv)
  have ht := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hF.self_of_nhds
  rw [← (L.evalWithPowers_eq_exprValue_and_defined_iff _ F).1, hV, (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
  simp only [Function.update_self] at hS
  obtain ⟨D, -⟩ := differentiableAt_and_not_eventually_const_of_conditions L.pow dd dn (fun c h => hc c (List.mem_append_right _ h)) (hu.mono fun _ h => h.1) (hF.mono fun v hv => rubi07_02_06Rule024FunctionTimesLinearInArccoshOfFunctionByPartsNonconstantFunction_factors_defined_of_integrand_defined env v hv)
  obtain ⟨m1, m2⟩ := rd.derivative_head_defined_and_eq_at (hu.mono fun _ h => h.1) D.self_of_nhds
  obtain ⟨m3, m4⟩ := m1
  obtain ⟨u1, hf⟩ := hu.self_of_nhds
  obtain ⟨r1, r2, r3⟩ := hc'.root _ hf
  have h0 : ¬I.root (-1 + I.ext.fn "u" [t]) 2 * I.root (1 + I.ext.fn "u" [t]) 2 = 0 := mul_ne_zero (L.root_ne_zero r1 hS) (L.root_ne_zero r2 r3)
  have hW : HasDerivAt (fun v => I.fn .arccosh (I.ext.fn "u" [v])) _ t := (hc'.arccosh _ hf hS).comp t m2
  simp only [rubi07_02_06Rule024FunctionTimesLinearInArccoshOfFunctionByPartsNonconstantFunction, rubi07_02_06Rule024FunctionTimesLinearInArccoshOfFunctionByParts] at ht ⊢
  read_rule at ht ⊢
  refine ⟨fun v => env "a" + env "b" * I.fn .arccosh (I.ext.fn "u" [v]), fun _ => -1 * env "b", _, fun v y z => ?_,
    (hW.const_mul (env "b")).const_add (env "a"), hasDerivAt_const _ _, ?_, ?_, ?_, ?_, ?_⟩
  · beta_reduce
    ring
  rotate_right
  · intros
    beta_reduce
    rw [mul_inv]
    ring
  all_goals repeat' first | assumption | apply And.intro | tauto | ring1

theorem rubi07_02_06Rule024FunctionTimesLinearInArccoshOfFunctionByPartsNonconstantFunction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_06Rule024FunctionTimesLinearInArccoshOfFunctionByPartsNonconstantFunction.heads rubi07_02_06Rule024FunctionTimesLinearInArccoshOfFunctionByPartsNonconstantFunction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_06Rule024FunctionTimesLinearInArccoshOfFunctionByPartsNonconstantFunction.heads, Heads.derivative, Heads.differentiable, Heads.nonconstant, Heads.nonconstantSymbol],
    fun E hE => ⟨(rubi07_02_06Rule024FunctionTimesLinearInArccoshOfFunctionByPartsNonconstantFunction_branch_cuts_thin_real_of_admits hE).branchCutsLeaveAPoint,
    rubi07_02_06Rule024FunctionTimesLinearInArccoshOfFunctionByPartsNonconstantFunction_holds_of_laws (.realWithHeads E) (ArccoshDerivativeLaws.real_with_heads E) (derivativeHeadHasItsMeaning_real (by simp [rubi07_02_06Rule024FunctionTimesLinearInArccoshOfFunctionByPartsNonconstantFunction.heads]) hE)
      (differentiableHeadHasItsMeaning_real (by simp [rubi07_02_06Rule024FunctionTimesLinearInArccoshOfFunctionByPartsNonconstantFunction.heads]) hE) (nonconstantHeadHasItsMeaning_real (by simp [rubi07_02_06Rule024FunctionTimesLinearInArccoshOfFunctionByPartsNonconstantFunction.heads]) hE)
      (fun _ h => defined_and_u_ne_one_away_from_arccosh_cut_real h) fun _ => evalWithPowers_undefinedOnBranchCutsOf _ _⟩⟩

/-- No interval is left out. -/
theorem rubi07_02_06Rule024FunctionTimesLinearInArccoshOfFunctionByPartsNonconstantFunction_branch_cuts_thin_real : rubi07_02_06Rule024FunctionTimesLinearInArccoshOfFunctionByPartsNonconstantFunction.OffCutThinReal rubi07_02_06Rule024FunctionTimesLinearInArccoshOfFunctionByPartsNonconstantFunction.heads := fun _ hE => rubi07_02_06Rule024FunctionTimesLinearInArccoshOfFunctionByPartsNonconstantFunction_branch_cuts_thin_real_of_admits hE

/-- `rubi07_02_06UnreleasedRule026FunctionTimesLinearInArccoshOfFunctionByParts` over ℝ, for a differentiable `u` that is constant on no interval, off the points with `u = 1`. -/
def rubi07_02_06UnreleasedRule026FunctionTimesLinearInArccoshOfFunctionByPartsNonconstantFunction : CalculusRule := {rubi07_02_06UnreleasedRule026FunctionTimesLinearInArccoshOfFunctionByParts with
  id := rubi07_02_06UnreleasedRule026FunctionTimesLinearInArccoshOfFunctionByParts.id ++ "NonconstantFunction"
  conditions := rubi07_02_06UnreleasedRule026FunctionTimesLinearInArccoshOfFunctionByParts.conditions ++ innerFunctionConditions (.app2 .mul (.fn "v" (.args [.var "x"])) (.app1 .arccosh innerU))
  offCutReal := [innerUMinusOne]}

/-- The heads `rubi07_02_06UnreleasedRule026FunctionTimesLinearInArccoshOfFunctionByPartsNonconstantFunction` uses. -/
noncomputable def rubi07_02_06UnreleasedRule026FunctionTimesLinearInArccoshOfFunctionByPartsNonconstantFunction.heads : List HeadSemantics := [OSR.Heads.derivative, OSR.Heads.differentiable, OSR.Heads.nonconstant]

theorem rubi07_02_06UnreleasedRule026FunctionTimesLinearInArccoshOfFunctionByPartsNonconstantFunction_factors_defined_of_integrand_defined {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (env : String → 𝕜) (v : 𝕜)
    (h : DefinedWithPowers I P (Function.update env "x" v) rubi07_02_06UnreleasedRule026FunctionTimesLinearInArccoshOfFunctionByPartsNonconstantFunction.body) :
    Defined I (Function.update env "x" v) (.app2 .mul (.fn "v" (.args [.var "x"])) (.app1 .arccosh innerU)) := by
  simp [rubi07_02_06UnreleasedRule026FunctionTimesLinearInArccoshOfFunctionByPartsNonconstantFunction, rubi07_02_06UnreleasedRule026FunctionTimesLinearInArccoshOfFunctionByParts, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers] at h
  simp [Defined, DefinedArguments, eval, evalArguments]
  tauto

theorem rubi07_02_06UnreleasedRule026FunctionTimesLinearInArccoshOfFunctionByPartsNonconstantFunction_branch_cuts_thin_real_of_admits {E : HeadInterpretation ℝ} (hE : E.Admits HeadSemantics.real rubi07_02_06UnreleasedRule026FunctionTimesLinearInArccoshOfFunctionByPartsNonconstantFunction.heads) :
    BranchCutsAreThin (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) "x" rubi07_02_06UnreleasedRule026FunctionTimesLinearInArccoshOfFunctionByPartsNonconstantFunction.conditions rubi07_02_06UnreleasedRule026FunctionTimesLinearInArccoshOfFunctionByPartsNonconstantFunction.body [innerUMinusOne] :=
  branchCutsAreThin_arccosh_u_real (by decide) (differentiableHeadHasItsMeaning_real (by simp [rubi07_02_06UnreleasedRule026FunctionTimesLinearInArccoshOfFunctionByPartsNonconstantFunction.heads]) hE) (nonconstantHeadHasItsMeaning_real (by simp [rubi07_02_06UnreleasedRule026FunctionTimesLinearInArccoshOfFunctionByPartsNonconstantFunction.heads]) hE)
    rubi07_02_06UnreleasedRule026FunctionTimesLinearInArccoshOfFunctionByPartsNonconstantFunction_factors_defined_of_integrand_defined fun _ h => List.mem_append_right _ h

theorem rubi07_02_06UnreleasedRule026FunctionTimesLinearInArccoshOfFunctionByPartsNonconstantFunction_holds_of_laws {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (hc' : ArccoshDerivativeLaws I)
    (rd : DerivativeHeadHasItsMeaning I) (dd : DifferentiableHeadHasItsMeaning I) (dn : NonconstantHeadHasItsMeaning I) {F : Expr}
    (hD : ∀ env, DefinedWithPowers I P env F → DefinedWithPowers I P env rubi07_02_06UnreleasedRule026FunctionTimesLinearInArccoshOfFunctionByPartsNonconstantFunction.body ∧ -1 + I.ext.fn "u" [env "x"] ≠ 0)
    (hV : ∀ env, evalWithPowers I P env F = evalWithPowers I P env rubi07_02_06UnreleasedRule026FunctionTimesLinearInArccoshOfFunctionByPartsNonconstantFunction.body) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi07_02_06UnreleasedRule026FunctionTimesLinearInArccoshOfFunctionByPartsNonconstantFunction.conditions F rubi07_02_06UnreleasedRule026FunctionTimesLinearInArccoshOfFunctionByPartsNonconstantFunction.result rubi07_02_06UnreleasedRule026FunctionTimesLinearInArccoshOfFunctionByPartsNonconstantFunction.integrals := by
  refine L.shared_integral_reduction_holds_of_linear_result fun env hc t hF => ?_
  replace hc := L.conditionHoldsWithPowers_of_allConditionsHold hc
  have hS := (hD _ ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hF.self_of_nhds)).2
  replace hF := hF.mono fun v hv => (hD _ ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hv)).1
  have hu := hF.mono fun v hv => innerU_defined_of_arccosh_innerU_defined ((definedWithPowers_of_containsSubterm _ (by decide)).1 hv)
  have ht := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hF.self_of_nhds
  rw [← (L.evalWithPowers_eq_exprValue_and_defined_iff _ F).1, hV, (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
  simp only [Function.update_self] at hS
  obtain ⟨D, -⟩ := differentiableAt_and_not_eventually_const_of_conditions L.pow dd dn (fun c h => hc c (List.mem_append_right _ h)) (hu.mono fun _ h => h.1) (hF.mono fun v hv => rubi07_02_06UnreleasedRule026FunctionTimesLinearInArccoshOfFunctionByPartsNonconstantFunction_factors_defined_of_integrand_defined env v hv)
  obtain ⟨m1, m2⟩ := rd.derivative_head_defined_and_eq_at (hu.mono fun _ h => h.1) D.self_of_nhds
  obtain ⟨m3, m4⟩ := m1
  obtain ⟨u1, hf⟩ := hu.self_of_nhds
  obtain ⟨r1, r2, r3⟩ := hc'.root _ hf
  have h0 : ¬I.root (-1 + I.ext.fn "u" [t]) 2 * I.root (1 + I.ext.fn "u" [t]) 2 = 0 := mul_ne_zero (L.root_ne_zero r1 hS) (L.root_ne_zero r2 r3)
  have hW : HasDerivAt (fun v => I.fn .arccosh (I.ext.fn "u" [v])) _ t := (hc'.arccosh _ hf hS).comp t m2
  simp only [rubi07_02_06UnreleasedRule026FunctionTimesLinearInArccoshOfFunctionByPartsNonconstantFunction, rubi07_02_06UnreleasedRule026FunctionTimesLinearInArccoshOfFunctionByParts] at ht ⊢
  read_rule at ht ⊢
  refine ⟨fun v => env "a" + env "b" * I.fn .arccosh (I.ext.fn "u" [v]), fun _ => -1 * env "b", _, fun v y z => ?_,
    (hW.const_mul (env "b")).const_add (env "a"), hasDerivAt_const _ _, ?_, ?_, ?_, ?_, ?_⟩
  · beta_reduce
    ring
  rotate_right
  · intros
    beta_reduce
    rw [mul_inv]
    ring
  all_goals repeat' first | assumption | apply And.intro | tauto | ring1

theorem rubi07_02_06UnreleasedRule026FunctionTimesLinearInArccoshOfFunctionByPartsNonconstantFunction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_06UnreleasedRule026FunctionTimesLinearInArccoshOfFunctionByPartsNonconstantFunction.heads rubi07_02_06UnreleasedRule026FunctionTimesLinearInArccoshOfFunctionByPartsNonconstantFunction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_06UnreleasedRule026FunctionTimesLinearInArccoshOfFunctionByPartsNonconstantFunction.heads, Heads.derivative, Heads.differentiable, Heads.nonconstant, Heads.nonconstantSymbol],
    fun E hE => ⟨(rubi07_02_06UnreleasedRule026FunctionTimesLinearInArccoshOfFunctionByPartsNonconstantFunction_branch_cuts_thin_real_of_admits hE).branchCutsLeaveAPoint,
    rubi07_02_06UnreleasedRule026FunctionTimesLinearInArccoshOfFunctionByPartsNonconstantFunction_holds_of_laws (.realWithHeads E) (ArccoshDerivativeLaws.real_with_heads E) (derivativeHeadHasItsMeaning_real (by simp [rubi07_02_06UnreleasedRule026FunctionTimesLinearInArccoshOfFunctionByPartsNonconstantFunction.heads]) hE)
      (differentiableHeadHasItsMeaning_real (by simp [rubi07_02_06UnreleasedRule026FunctionTimesLinearInArccoshOfFunctionByPartsNonconstantFunction.heads]) hE) (nonconstantHeadHasItsMeaning_real (by simp [rubi07_02_06UnreleasedRule026FunctionTimesLinearInArccoshOfFunctionByPartsNonconstantFunction.heads]) hE)
      (fun _ h => defined_and_u_ne_one_away_from_arccosh_cut_real h) fun _ => evalWithPowers_undefinedOnBranchCutsOf _ _⟩⟩

/-- No interval is left out. -/
theorem rubi07_02_06UnreleasedRule026FunctionTimesLinearInArccoshOfFunctionByPartsNonconstantFunction_branch_cuts_thin_real : rubi07_02_06UnreleasedRule026FunctionTimesLinearInArccoshOfFunctionByPartsNonconstantFunction.OffCutThinReal rubi07_02_06UnreleasedRule026FunctionTimesLinearInArccoshOfFunctionByPartsNonconstantFunction.heads := fun _ hE => rubi07_02_06UnreleasedRule026FunctionTimesLinearInArccoshOfFunctionByPartsNonconstantFunction_branch_cuts_thin_real_of_admits hE

end OSR.Rubi
