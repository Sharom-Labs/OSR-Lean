module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_05_02.StatedRules037To038AndUnreleasedRules035To036
public import OSR.Rubi.Chapter07.Section07_05_02.StatedRules033To036
public import OSR.Toolkit.InverseHyperbolicSecantParts
public import OSR.Toolkit.InverseSineFunctions
public import OSR.Toolkit.OffCutThin
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.InverseHyperbolicSecantFunctions
import OSR.Toolkit.ReductionScale
import OSR.Toolkit.ReductionTwoIntegrals
import OSR.Toolkit.SharedTwoIntegrals
import OSR.Toolkit.SubstitutionPowers

@[expose] public section
noncomputable section

/-! # Rubi section 7.5.2: integration by parts of the inverse hyperbolic secant of a function -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- `rubi07_05_02Rule033ArcsechOfFunctionReduction` for a differentiable `u` that is constant on no interval, over ℝ off the points with `u² = 1`. -/
def rubi07_05_02Rule033ArcsechOfFunctionReductionNonconstantFunction : CalculusRule := {rubi07_05_02Rule033ArcsechOfFunctionReduction with
  id := rubi07_05_02Rule033ArcsechOfFunctionReduction.id ++ "NonconstantFunction"
  conditions := rubi07_05_02Rule033ArcsechOfFunctionReduction.conditions ++ innerFunctionConditions (inverseFunctionOfReciprocalU .arccosh)
  offCutReal := [oneMinusUSquared]}

/-- The heads `rubi07_05_02Rule033ArcsechOfFunctionReductionNonconstantFunction` uses. -/
noncomputable def rubi07_05_02Rule033ArcsechOfFunctionReductionNonconstantFunction.heads : List HeadSemantics := [OSR.Heads.derivative,
    OSR.Heads.differentiable, OSR.Heads.nonconstant]

theorem rubi07_05_02Rule033ArcsechOfFunctionReductionNonconstantFunction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (hc' : ArccoshDerivativeLaws I) (R : ReciprocalRoots I) (S : SquareRootsOfConjugatesLaw I)
    (rd : DerivativeHeadHasItsMeaning I) (dd : DifferentiableHeadHasItsMeaning I) (dn : NonconstantHeadHasItsMeaning I) {F : Expr}
    (hD : ∀ env, DefinedWithPowers I P env F → DefinedWithPowers I P env rubi07_05_02Rule033ArcsechOfFunctionReductionNonconstantFunction.body ∧ -1 + (I.ext.fn "u" [env "x"])⁻¹ ≠ 0)
    (hV : ∀ env, evalWithPowers I P env F = evalWithPowers I P env rubi07_05_02Rule033ArcsechOfFunctionReductionNonconstantFunction.body) :
    ReductionHoldsForAllExponents I P "x" rubi07_05_02Rule033ArcsechOfFunctionReductionNonconstantFunction.conditions F rubi07_05_02Rule033ArcsechOfFunctionReductionNonconstantFunction.result rubi07_05_02Rule033ArcsechOfFunctionReductionNonconstantFunction.integrals := by
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  replace hc := L.conditionHoldsWithPowers_of_allConditionsHold hc
  have hS := hF.mono fun v hv => (hD _ ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hv)).2
  replace hF := hF.mono fun v hv => (hD _ ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hv)).1
  have hu := hF.mono fun v hv => hyperbolic_inverseFunctionOfReciprocalU_facts (f := .arccosh) L (by decide) ((definedWithPowers_of_containsSubterm _ (by decide)).1 hv)
  have ht := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hF.self_of_nhds
  rw [← (L.evalWithPowers_eq_exprValue_and_defined_iff _ F).1, hV, (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
  simp only [Function.update_self] at hS
  obtain ⟨D, -⟩ := differentiableAt_and_not_eventually_const_of_conditions L.pow dd dn (fun c h => hc c (List.mem_append_right _ h)) (hu.mono fun _ h => h.1) (hF.mono fun v hv => defined_hyperbolic_inverseFunctionOfReciprocalU L (by decide) (by decide) env v hv)
  have m0 := (D.and hu).mono fun v hv => (⟨hv.1.hasDerivAt, hv.2⟩ : HasDerivAt (fun w => I.ext.fn "u" [w]) _ v ∧ _)
  obtain ⟨m1, m2⟩ := rd.derivative_head_defined_and_eq_at (hu.mono fun _ h => h.1) D.self_of_nhds
  obtain ⟨m3, m4⟩ := m1
  obtain ⟨u1, u0, hf⟩ := hu.self_of_nhds
  obtain ⟨h, hW⟩ := hc'.arcsechRootLawsAt_and_hasDerivAt_arccosh_reciprocal R S m2 u0 hf hS.self_of_nhds
  have hR := (m0.and hS).mono fun v hv => (hc'.arcsechRootLawsAt_and_hasDerivAt_arccosh_reciprocal R S hv.1.1 hv.1.2.2.1 hv.1.2.2.2 hv.2).1.ratio
  have hφ : HasDerivAt (fun v => I.root (1 + -I.ext.fn "u" [v] ^ 2) 2 *
      (I.ext.fn "u" [v] * I.root (-1 + (I.ext.fn "u" [v])⁻¹) 2 * I.root (1 + (I.ext.fn "u" [v])⁻¹) 2)⁻¹) 0 t :=
    (hasDerivAt_const t (1 : 𝕜)).congr_of_eventuallyEq hR
  have hR0 := hR.self_of_nhds
  obtain ⟨r1, r2, -⟩ := hc'.root _ hf
  have k5 := h.sq.1
  have k6 := h.root_sq
  have k7 := h.prod_ne
  have k8 := h.prod
  have k9 : ¬I.ext.fn "u" [t] * I.root (-1 + (I.ext.fn "u" [t])⁻¹) 2 * I.root (1 + (I.ext.fn "u" [t])⁻¹) 2 = 0 := by rw [mul_assoc, ← k8]; exact k7
  have k10 : ¬I.ext.fn "u" [t] * I.root (1 + -I.ext.fn "u" [t] ^ 2) 2 = 0 := by rw [k6]; exact mul_ne_zero u0 k7
  simp only [rubi07_05_02Rule033ArcsechOfFunctionReductionNonconstantFunction, rubi07_05_02Rule033ArcsechOfFunctionReduction] at ht ⊢
  read_rule at ht ⊢
  have hA := (hasDerivAt_id' t).fun_mul hW
  have hψ := hφ
  simp only [neg_one_mul, one_mul]
  refine ⟨fun v => v * I.fn .arccosh (I.ext.fn "u" [v])⁻¹, fun v => (I.root (1 + -I.ext.fn "u" [v] ^ 2) 2 * (I.ext.fn "u" [v] * I.root (-1 + (I.ext.fn "u" [v])⁻¹) 2 * I.root (1 + (I.ext.fn "u" [v])⁻¹) 2)⁻¹), _, fun v z => ?_, hA, hψ, ?_, ?_, ?_⟩
  · beta_reduce
    try simp only [mul_inv]
    try ring
  rotate_right
  · clear hA hψ hφ hW
    beta_reduce
    rw [hR0, k6]
    generalize I.root (1 + -I.ext.fn "u" [t]) 2 * I.root (1 + I.ext.fn "u" [t]) 2 = s at *
    generalize I.fn .arccosh (I.ext.fn "u" [t])⁻¹ = Y
    generalize I.ext.bind _ _ _ = W
    field_simp
    try ring
  all_goals
    repeat' apply And.intro
    all_goals first | assumption | tauto | ring1

theorem rubi07_05_02Rule033ArcsechOfFunctionReductionNonconstantFunction_branch_cuts_thin_real_of_admits {E : HeadInterpretation ℝ} (hE : E.Admits HeadSemantics.real rubi07_05_02Rule033ArcsechOfFunctionReductionNonconstantFunction.heads) :
    BranchCutsAreThin (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) "x" rubi07_05_02Rule033ArcsechOfFunctionReductionNonconstantFunction.conditions rubi07_05_02Rule033ArcsechOfFunctionReductionNonconstantFunction.body [oneMinusUSquared] :=
  branchCutsAreThin_arcsech_real (by decide) (differentiableHeadHasItsMeaning_real (by simp [rubi07_05_02Rule033ArcsechOfFunctionReductionNonconstantFunction.heads]) hE) (nonconstantHeadHasItsMeaning_real (by simp [rubi07_05_02Rule033ArcsechOfFunctionReductionNonconstantFunction.heads]) hE)
    (defined_hyperbolic_inverseFunctionOfReciprocalU (.realWithHeads E) (by decide) (by decide)) fun _ h => List.mem_append_right _ h

theorem rubi07_05_02Rule033ArcsechOfFunctionReductionNonconstantFunction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_05_02Rule033ArcsechOfFunctionReductionNonconstantFunction.heads rubi07_05_02Rule033ArcsechOfFunctionReductionNonconstantFunction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_05_02Rule033ArcsechOfFunctionReductionNonconstantFunction.heads, Heads.derivative, Heads.differentiable, Heads.nonconstant,
      Heads.nonconstantSymbol], fun E hE => ⟨(rubi07_05_02Rule033ArcsechOfFunctionReductionNonconstantFunction_branch_cuts_thin_real_of_admits hE).branchCutsLeaveAPoint,
    rubi07_05_02Rule033ArcsechOfFunctionReductionNonconstantFunction_holds_of_laws (.realWithHeads E) (ArccoshDerivativeLaws.real_with_heads E) (.real E) (.real E)
      (derivativeHeadHasItsMeaning_real (by simp [rubi07_05_02Rule033ArcsechOfFunctionReductionNonconstantFunction.heads]) hE) (differentiableHeadHasItsMeaning_real (by simp [rubi07_05_02Rule033ArcsechOfFunctionReductionNonconstantFunction.heads]) hE) (nonconstantHeadHasItsMeaning_real (by simp [rubi07_05_02Rule033ArcsechOfFunctionReductionNonconstantFunction.heads]) hE)
      (fun _ h => definedWithPowers_and_inv_u_ne_one_of_undefinedOnBranchCutsOf h) fun _ => evalWithPowers_undefinedOnBranchCutsOf _ _⟩⟩

/-- No interval is left out. -/
theorem rubi07_05_02Rule033ArcsechOfFunctionReductionNonconstantFunction_branch_cuts_thin_real : rubi07_05_02Rule033ArcsechOfFunctionReductionNonconstantFunction.OffCutThinReal rubi07_05_02Rule033ArcsechOfFunctionReductionNonconstantFunction.heads := fun _ hE => rubi07_05_02Rule033ArcsechOfFunctionReductionNonconstantFunction_branch_cuts_thin_real_of_admits hE

theorem rubi07_05_02Rule033ArcsechOfFunctionReductionNonconstantFunction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_05_02Rule033ArcsechOfFunctionReductionNonconstantFunction.heads rubi07_05_02Rule033ArcsechOfFunctionReductionNonconstantFunction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_05_02Rule033ArcsechOfFunctionReductionNonconstantFunction.heads, Heads.derivative, Heads.differentiable, Heads.nonconstant,
      Heads.nonconstantSymbol], fun E hE =>
    rubi07_05_02Rule033ArcsechOfFunctionReductionNonconstantFunction_holds_of_laws (.complexWithHeads E) (ArccoshDerivativeLaws.complex_with_heads E) (.complex E) (.complex E)
      (derivativeHeadHasItsMeaning_complex (by simp [rubi07_05_02Rule033ArcsechOfFunctionReductionNonconstantFunction.heads]) hE) (differentiableHeadHasItsMeaning_complex (by simp [rubi07_05_02Rule033ArcsechOfFunctionReductionNonconstantFunction.heads]) hE) (nonconstantHeadHasItsMeaning_complex (by simp [rubi07_05_02Rule033ArcsechOfFunctionReductionNonconstantFunction.heads]) hE)
      (fun env h => ⟨h, neg_one_add_ne_zero_of_arccosh_defined_complex E _ (hyperbolic_inverseFunctionOfReciprocalU_facts (f := .arccosh) (env := env) (v := env "x") (InterpretationLaws.complexWithHeads E) (by decide)
        (by rw [Function.update_eq_self]; exact (definedWithPowers_of_containsSubterm _ (by decide)).1 h)).2.2⟩) fun _ => rfl⟩

/-- `rubi07_05_02Rule035LinearPowerTimesLinearInArcsechOfFunctionReduction` for a differentiable `u` that is constant on no interval, over ℝ off the points with `u² = 1`. -/
def rubi07_05_02Rule035LinearPowerTimesLinearInArcsechOfFunctionReductionNonconstantFunction : CalculusRule := {rubi07_05_02Rule035LinearPowerTimesLinearInArcsechOfFunctionReduction with
  id := rubi07_05_02Rule035LinearPowerTimesLinearInArcsechOfFunctionReduction.id ++ "NonconstantFunction"
  conditions := rubi07_05_02Rule035LinearPowerTimesLinearInArcsechOfFunctionReduction.conditions ++ innerFunctionConditions (inverseFunctionOfReciprocalU .arccosh)
  offCutReal := [oneMinusUSquared]}

/-- The heads `rubi07_05_02Rule035LinearPowerTimesLinearInArcsechOfFunctionReductionNonconstantFunction` uses. -/
noncomputable def rubi07_05_02Rule035LinearPowerTimesLinearInArcsechOfFunctionReductionNonconstantFunction.heads : List HeadSemantics := [OSR.Heads.derivative,
    OSR.Heads.differentiable, OSR.Heads.nonconstant]

theorem rubi07_05_02Rule035LinearPowerTimesLinearInArcsechOfFunctionReductionNonconstantFunction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (hc' : ArccoshDerivativeLaws I) (R : ReciprocalRoots I) (S : SquareRootsOfConjugatesLaw I)
    (rd : DerivativeHeadHasItsMeaning I) (dd : DifferentiableHeadHasItsMeaning I) (dn : NonconstantHeadHasItsMeaning I) {F : Expr}
    (hD : ∀ env, DefinedWithPowers I P env F → DefinedWithPowers I P env rubi07_05_02Rule035LinearPowerTimesLinearInArcsechOfFunctionReductionNonconstantFunction.body ∧ -1 + (I.ext.fn "u" [env "x"])⁻¹ ≠ 0)
    (hV : ∀ env, evalWithPowers I P env F = evalWithPowers I P env rubi07_05_02Rule035LinearPowerTimesLinearInArcsechOfFunctionReductionNonconstantFunction.body) :
    ReductionHoldsForAllExponents I P "x" rubi07_05_02Rule035LinearPowerTimesLinearInArcsechOfFunctionReductionNonconstantFunction.conditions F rubi07_05_02Rule035LinearPowerTimesLinearInArcsechOfFunctionReductionNonconstantFunction.result rubi07_05_02Rule035LinearPowerTimesLinearInArcsechOfFunctionReductionNonconstantFunction.integrals := by
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  replace hc := L.conditionHoldsWithPowers_of_allConditionsHold hc
  have hS := hF.mono fun v hv => (hD _ ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hv)).2
  replace hF := hF.mono fun v hv => (hD _ ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hv)).1
  have hu := hF.mono fun v hv => hyperbolic_inverseFunctionOfReciprocalU_facts (f := .arccosh) L (by decide) ((definedWithPowers_of_containsSubterm _ (by decide)).1 hv)
  have ht := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hF.self_of_nhds
  rw [← (L.evalWithPowers_eq_exprValue_and_defined_iff _ F).1, hV, (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
  simp only [Function.update_self] at hS
  obtain ⟨D, -⟩ := differentiableAt_and_not_eventually_const_of_conditions L.pow dd dn (fun c h => hc c (List.mem_append_right _ h)) (hu.mono fun _ h => h.1) (hF.mono fun v hv => defined_hyperbolic_inverseFunctionOfReciprocalU L (by decide) (by decide) env v hv)
  have m0 := (D.and hu).mono fun v hv => (⟨hv.1.hasDerivAt, hv.2⟩ : HasDerivAt (fun w => I.ext.fn "u" [w]) _ v ∧ _)
  obtain ⟨m1, m2⟩ := rd.derivative_head_defined_and_eq_at (hu.mono fun _ h => h.1) D.self_of_nhds
  obtain ⟨m3, m4⟩ := m1
  obtain ⟨u1, u0, hf⟩ := hu.self_of_nhds
  obtain ⟨h, hW⟩ := hc'.arcsechRootLawsAt_and_hasDerivAt_arccosh_reciprocal R S m2 u0 hf hS.self_of_nhds
  have hR := (m0.and hS).mono fun v hv => (hc'.arcsechRootLawsAt_and_hasDerivAt_arccosh_reciprocal R S hv.1.1 hv.1.2.2.1 hv.1.2.2.2 hv.2).1.ratio
  have hφ : HasDerivAt (fun v => I.root (1 + -I.ext.fn "u" [v] ^ 2) 2 *
      (I.ext.fn "u" [v] * I.root (-1 + (I.ext.fn "u" [v])⁻¹) 2 * I.root (1 + (I.ext.fn "u" [v])⁻¹) 2)⁻¹) 0 t :=
    (hasDerivAt_const t (1 : 𝕜)).congr_of_eventuallyEq hR
  have hR0 := hR.self_of_nhds
  obtain ⟨r1, r2, -⟩ := hc'.root _ hf
  have k5 := h.sq.1
  have k6 := h.root_sq
  have k7 := h.prod_ne
  have k8 := h.prod
  have k9 : ¬I.ext.fn "u" [t] * I.root (-1 + (I.ext.fn "u" [t])⁻¹) 2 * I.root (1 + (I.ext.fn "u" [t])⁻¹) 2 = 0 := by rw [mul_assoc, ← k8]; exact k7
  have k10 : ¬I.ext.fn "u" [t] * I.root (1 + -I.ext.fn "u" [t] ^ 2) 2 = 0 := by rw [k6]; exact mul_ne_zero u0 k7
  simp only [rubi07_05_02Rule035LinearPowerTimesLinearInArcsechOfFunctionReductionNonconstantFunction, rubi07_05_02Rule035LinearPowerTimesLinearInArcsechOfFunctionReduction] at ht ⊢
  read_rule at ht ⊢
  have hU : P.powDefined (env "c" + env "d" * t) (env "m") := by tauto
  obtain ⟨p1, d0⟩ : env "m" + 1 ≠ 0 ∧ env "d" ≠ 0 := by
    have h1 := hc _ List.mem_cons_self
    have h2 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
    simp only [ConditionHoldsWithPowers, evalWithPowers, Int.cast_neg, Int.cast_one, Int.cast_zero, ne_eq] at h1 h2
    exact ⟨fun h => h1.2.2 (by linear_combination h), h2.2.2⟩
  obtain ⟨d1, e1⟩ := L.pow_succ_exponent hU
  have dU : HasDerivAt (fun v => env "c" + env "d" * v) (env "d") t := by
    simpa using ((hasDerivAt_id' t).const_mul (env "d")).const_add (env "c")
  have q6 : ¬env "d" * (env "m" + 1) = 0 := mul_ne_zero d0 p1
  have q7 : ¬env "d" * (env "m" + 1) * I.ext.fn "u" [t] * I.root (-1 + (I.ext.fn "u" [t])⁻¹) 2 * I.root (1 + (I.ext.fn "u" [t])⁻¹) 2 = 0 := by
    rw [mul_assoc, mul_assoc, ← mul_assoc (I.ext.fn "u" [t])]
    exact mul_ne_zero q6 k9
  have hA := ((L.hasDerivAt_pow_comp dU (.inr d1)).fun_mul ((hW.const_mul (env "b")).const_add (env "a"))).mul_const (env "d" * (env "m" + 1))⁻¹
  have hψ := (hφ.const_mul (env "b" * (env "d" * (env "m" + 1))⁻¹)).congr_deriv (mul_zero _)
  simp only [neg_one_mul, one_mul]
  refine ⟨fun v => P.pow (env "c" + env "d" * v) (env "m" + 1) * (env "a" + env "b" * I.fn .arccosh (I.ext.fn "u" [v])⁻¹) * (env "d" * (env "m" + 1))⁻¹, fun v => env "b" * (env "d" * (env "m" + 1))⁻¹ * (I.root (1 + -I.ext.fn "u" [v] ^ 2) 2 * (I.ext.fn "u" [v] * I.root (-1 + (I.ext.fn "u" [v])⁻¹) 2 * I.root (1 + (I.ext.fn "u" [v])⁻¹) 2)⁻¹), _, fun v z => ?_, hA, hψ, ?_, ?_, ?_⟩
  · beta_reduce
    try simp only [mul_inv]
    try ring
  rotate_right
  · clear hA hψ hφ hW
    beta_reduce
    rw [show env "m" + 1 + -1 = env "m" by ring, e1]
    rw [hR0, k6]
    generalize P.pow (env "c" + env "d" * t) (env "m") = X
    generalize env "c" + env "d" * t = Z
    generalize env "m" + 1 = p at *
    generalize I.root (1 + -I.ext.fn "u" [t]) 2 * I.root (1 + I.ext.fn "u" [t]) 2 = s at *
    generalize I.fn .arccosh (I.ext.fn "u" [t])⁻¹ = Y
    generalize I.ext.bind _ _ _ = W
    field_simp
    try ring
  all_goals
    repeat' apply And.intro
    all_goals first | assumption | tauto | ring1

theorem rubi07_05_02Rule035LinearPowerTimesLinearInArcsechOfFunctionReductionNonconstantFunction_branch_cuts_thin_real_of_admits {E : HeadInterpretation ℝ} (hE : E.Admits HeadSemantics.real rubi07_05_02Rule035LinearPowerTimesLinearInArcsechOfFunctionReductionNonconstantFunction.heads) :
    BranchCutsAreThin (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) "x" rubi07_05_02Rule035LinearPowerTimesLinearInArcsechOfFunctionReductionNonconstantFunction.conditions rubi07_05_02Rule035LinearPowerTimesLinearInArcsechOfFunctionReductionNonconstantFunction.body [oneMinusUSquared] :=
  branchCutsAreThin_arcsech_real (by decide) (differentiableHeadHasItsMeaning_real (by simp [rubi07_05_02Rule035LinearPowerTimesLinearInArcsechOfFunctionReductionNonconstantFunction.heads]) hE) (nonconstantHeadHasItsMeaning_real (by simp [rubi07_05_02Rule035LinearPowerTimesLinearInArcsechOfFunctionReductionNonconstantFunction.heads]) hE)
    (defined_hyperbolic_inverseFunctionOfReciprocalU (.realWithHeads E) (by decide) (by decide)) fun _ h => List.mem_append_right _ h

theorem rubi07_05_02Rule035LinearPowerTimesLinearInArcsechOfFunctionReductionNonconstantFunction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_05_02Rule035LinearPowerTimesLinearInArcsechOfFunctionReductionNonconstantFunction.heads rubi07_05_02Rule035LinearPowerTimesLinearInArcsechOfFunctionReductionNonconstantFunction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_05_02Rule035LinearPowerTimesLinearInArcsechOfFunctionReductionNonconstantFunction.heads, Heads.derivative, Heads.differentiable, Heads.nonconstant,
      Heads.nonconstantSymbol], fun E hE => ⟨(rubi07_05_02Rule035LinearPowerTimesLinearInArcsechOfFunctionReductionNonconstantFunction_branch_cuts_thin_real_of_admits hE).branchCutsLeaveAPoint,
    rubi07_05_02Rule035LinearPowerTimesLinearInArcsechOfFunctionReductionNonconstantFunction_holds_of_laws (.realWithHeads E) (ArccoshDerivativeLaws.real_with_heads E) (.real E) (.real E)
      (derivativeHeadHasItsMeaning_real (by simp [rubi07_05_02Rule035LinearPowerTimesLinearInArcsechOfFunctionReductionNonconstantFunction.heads]) hE) (differentiableHeadHasItsMeaning_real (by simp [rubi07_05_02Rule035LinearPowerTimesLinearInArcsechOfFunctionReductionNonconstantFunction.heads]) hE) (nonconstantHeadHasItsMeaning_real (by simp [rubi07_05_02Rule035LinearPowerTimesLinearInArcsechOfFunctionReductionNonconstantFunction.heads]) hE)
      (fun _ h => definedWithPowers_and_inv_u_ne_one_of_undefinedOnBranchCutsOf h) fun _ => evalWithPowers_undefinedOnBranchCutsOf _ _⟩⟩

/-- No interval is left out. -/
theorem rubi07_05_02Rule035LinearPowerTimesLinearInArcsechOfFunctionReductionNonconstantFunction_branch_cuts_thin_real : rubi07_05_02Rule035LinearPowerTimesLinearInArcsechOfFunctionReductionNonconstantFunction.OffCutThinReal rubi07_05_02Rule035LinearPowerTimesLinearInArcsechOfFunctionReductionNonconstantFunction.heads := fun _ hE => rubi07_05_02Rule035LinearPowerTimesLinearInArcsechOfFunctionReductionNonconstantFunction_branch_cuts_thin_real_of_admits hE

theorem rubi07_05_02Rule035LinearPowerTimesLinearInArcsechOfFunctionReductionNonconstantFunction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_05_02Rule035LinearPowerTimesLinearInArcsechOfFunctionReductionNonconstantFunction.heads rubi07_05_02Rule035LinearPowerTimesLinearInArcsechOfFunctionReductionNonconstantFunction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_05_02Rule035LinearPowerTimesLinearInArcsechOfFunctionReductionNonconstantFunction.heads, Heads.derivative, Heads.differentiable, Heads.nonconstant,
      Heads.nonconstantSymbol], fun E hE =>
    rubi07_05_02Rule035LinearPowerTimesLinearInArcsechOfFunctionReductionNonconstantFunction_holds_of_laws (.complexWithHeads E) (ArccoshDerivativeLaws.complex_with_heads E) (.complex E) (.complex E)
      (derivativeHeadHasItsMeaning_complex (by simp [rubi07_05_02Rule035LinearPowerTimesLinearInArcsechOfFunctionReductionNonconstantFunction.heads]) hE) (differentiableHeadHasItsMeaning_complex (by simp [rubi07_05_02Rule035LinearPowerTimesLinearInArcsechOfFunctionReductionNonconstantFunction.heads]) hE) (nonconstantHeadHasItsMeaning_complex (by simp [rubi07_05_02Rule035LinearPowerTimesLinearInArcsechOfFunctionReductionNonconstantFunction.heads]) hE)
      (fun env h => ⟨h, neg_one_add_ne_zero_of_arccosh_defined_complex E _ (hyperbolic_inverseFunctionOfReciprocalU_facts (f := .arccosh) (env := env) (v := env "x") (InterpretationLaws.complexWithHeads E) (by decide)
        (by rw [Function.update_eq_self]; exact (definedWithPowers_of_containsSubterm _ (by decide)).1 h)).2.2⟩) fun _ => rfl⟩

/-- `rubi07_05_02Rule037FunctionTimesLinearInArcsechOfFunctionByParts` for a differentiable `u` that is constant on no interval, over ℝ off the points with `u² = 1`. -/
def rubi07_05_02Rule037FunctionTimesLinearInArcsechOfFunctionByPartsNonconstantFunction : CalculusRule := {rubi07_05_02Rule037FunctionTimesLinearInArcsechOfFunctionByParts with
  id := rubi07_05_02Rule037FunctionTimesLinearInArcsechOfFunctionByParts.id ++ "NonconstantFunction"
  conditions := rubi07_05_02Rule037FunctionTimesLinearInArcsechOfFunctionByParts.conditions ++ innerFunctionConditions (vTimesInverseFunctionOfReciprocalU .arccosh)
  offCutReal := [oneMinusUSquared]}

/-- The heads `rubi07_05_02Rule037FunctionTimesLinearInArcsechOfFunctionByPartsNonconstantFunction` uses. -/
noncomputable def rubi07_05_02Rule037FunctionTimesLinearInArcsechOfFunctionByPartsNonconstantFunction.heads : List HeadSemantics := [OSR.Heads.derivative,
    OSR.Heads.differentiable, OSR.Heads.nonconstant]

theorem rubi07_05_02Rule037FunctionTimesLinearInArcsechOfFunctionByPartsNonconstantFunction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (hc' : ArccoshDerivativeLaws I) (R : ReciprocalRoots I) (S : SquareRootsOfConjugatesLaw I)
    (rd : DerivativeHeadHasItsMeaning I) (dd : DifferentiableHeadHasItsMeaning I) (dn : NonconstantHeadHasItsMeaning I) {F : Expr}
    (hD : ∀ env, DefinedWithPowers I P env F → DefinedWithPowers I P env rubi07_05_02Rule037FunctionTimesLinearInArcsechOfFunctionByPartsNonconstantFunction.body ∧ -1 + (I.ext.fn "u" [env "x"])⁻¹ ≠ 0)
    (hV : ∀ env, evalWithPowers I P env F = evalWithPowers I P env rubi07_05_02Rule037FunctionTimesLinearInArcsechOfFunctionByPartsNonconstantFunction.body) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi07_05_02Rule037FunctionTimesLinearInArcsechOfFunctionByPartsNonconstantFunction.conditions F rubi07_05_02Rule037FunctionTimesLinearInArcsechOfFunctionByPartsNonconstantFunction.result rubi07_05_02Rule037FunctionTimesLinearInArcsechOfFunctionByPartsNonconstantFunction.integrals := by
  refine L.shared_integral_reduction_holds_of_linear_result fun env hc t hF => ?_
  replace hc := L.conditionHoldsWithPowers_of_allConditionsHold hc
  have hS := hF.mono fun v hv => (hD _ ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hv)).2
  replace hF := hF.mono fun v hv => (hD _ ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hv)).1
  have hu := hF.mono fun v hv => hyperbolic_inverseFunctionOfReciprocalU_facts (f := .arccosh) L (by decide) ((definedWithPowers_of_containsSubterm _ (by decide)).1 hv)
  have ht := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hF.self_of_nhds
  rw [← (L.evalWithPowers_eq_exprValue_and_defined_iff _ F).1, hV, (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
  simp only [Function.update_self] at hS
  obtain ⟨D, -⟩ := differentiableAt_and_not_eventually_const_of_conditions L.pow dd dn (fun c h => hc c (List.mem_append_right _ h)) (hu.mono fun _ h => h.1) (hF.mono fun v hv => defined_hyperbolic_vTimesInverseFunctionOfReciprocalU L (by decide) (by decide) (by decide) env v hv)
  have m0 := (D.and hu).mono fun v hv => (⟨hv.1.hasDerivAt, hv.2⟩ : HasDerivAt (fun w => I.ext.fn "u" [w]) _ v ∧ _)
  obtain ⟨m1, m2⟩ := rd.derivative_head_defined_and_eq_at (hu.mono fun _ h => h.1) D.self_of_nhds
  obtain ⟨m3, m4⟩ := m1
  obtain ⟨u1, u0, hf⟩ := hu.self_of_nhds
  obtain ⟨h, hW⟩ := hc'.arcsechRootLawsAt_and_hasDerivAt_arccosh_reciprocal R S m2 u0 hf hS.self_of_nhds
  have hR := (m0.and hS).mono fun v hv => (hc'.arcsechRootLawsAt_and_hasDerivAt_arccosh_reciprocal R S hv.1.1 hv.1.2.2.1 hv.1.2.2.2 hv.2).1.ratio
  have hφ : HasDerivAt (fun v => I.root (1 + -I.ext.fn "u" [v] ^ 2) 2 *
      (I.ext.fn "u" [v] * I.root (-1 + (I.ext.fn "u" [v])⁻¹) 2 * I.root (1 + (I.ext.fn "u" [v])⁻¹) 2)⁻¹) 0 t :=
    (hasDerivAt_const t (1 : 𝕜)).congr_of_eventuallyEq hR
  have hR0 := hR.self_of_nhds
  obtain ⟨r1, r2, -⟩ := hc'.root _ hf
  have k5 := h.sq.1
  have k6 := h.root_sq
  have k7 := h.prod_ne
  have k8 := h.prod
  have k9 : ¬I.ext.fn "u" [t] * I.root (-1 + (I.ext.fn "u" [t])⁻¹) 2 * I.root (1 + (I.ext.fn "u" [t])⁻¹) 2 = 0 := by rw [mul_assoc, ← k8]; exact k7
  have k10 : ¬I.ext.fn "u" [t] * I.root (1 + -I.ext.fn "u" [t] ^ 2) 2 = 0 := by rw [k6]; exact mul_ne_zero u0 k7
  simp only [rubi07_05_02Rule037FunctionTimesLinearInArcsechOfFunctionByPartsNonconstantFunction, rubi07_05_02Rule037FunctionTimesLinearInArcsechOfFunctionByParts] at ht ⊢
  read_rule at ht ⊢
  have hA := (hW.const_mul (env "b")).const_add (env "a")
  have hψ := (hφ.const_mul (env "b")).congr_deriv (mul_zero _)
  simp only [neg_one_mul, one_mul]
  refine ⟨fun v => env "a" + env "b" * I.fn .arccosh (I.ext.fn "u" [v])⁻¹, fun v => env "b" * (I.root (1 + -I.ext.fn "u" [v] ^ 2) 2 * (I.ext.fn "u" [v] * I.root (-1 + (I.ext.fn "u" [v])⁻¹) 2 * I.root (1 + (I.ext.fn "u" [v])⁻¹) 2)⁻¹), _, fun v y z => ?_, hA, hψ, ?_, ?_, ?_, ?_, ?_⟩
  · beta_reduce
    try simp only [mul_inv]
    try ring
  rotate_right
  · clear hA hψ hφ hW
    intros
    beta_reduce
    rw [hR0, k6]
    generalize I.root (1 + -I.ext.fn "u" [t]) 2 * I.root (1 + I.ext.fn "u" [t]) 2 = s at *
    generalize I.fn .arccosh (I.ext.fn "u" [t])⁻¹ = Y
    generalize I.ext.bind _ _ _ = W
    field_simp
    try ring
  all_goals
    intros
    repeat' apply And.intro
    all_goals first | assumption | tauto | ring1

theorem rubi07_05_02Rule037FunctionTimesLinearInArcsechOfFunctionByPartsNonconstantFunction_branch_cuts_thin_real_of_admits {E : HeadInterpretation ℝ} (hE : E.Admits HeadSemantics.real rubi07_05_02Rule037FunctionTimesLinearInArcsechOfFunctionByPartsNonconstantFunction.heads) :
    BranchCutsAreThin (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) "x" rubi07_05_02Rule037FunctionTimesLinearInArcsechOfFunctionByPartsNonconstantFunction.conditions rubi07_05_02Rule037FunctionTimesLinearInArcsechOfFunctionByPartsNonconstantFunction.body [oneMinusUSquared] :=
  branchCutsAreThin_arcsech_real (by decide) (differentiableHeadHasItsMeaning_real (by simp [rubi07_05_02Rule037FunctionTimesLinearInArcsechOfFunctionByPartsNonconstantFunction.heads]) hE) (nonconstantHeadHasItsMeaning_real (by simp [rubi07_05_02Rule037FunctionTimesLinearInArcsechOfFunctionByPartsNonconstantFunction.heads]) hE)
    (defined_hyperbolic_vTimesInverseFunctionOfReciprocalU (.realWithHeads E) (by decide) (by decide) (by decide)) fun _ h => List.mem_append_right _ h

theorem rubi07_05_02Rule037FunctionTimesLinearInArcsechOfFunctionByPartsNonconstantFunction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_05_02Rule037FunctionTimesLinearInArcsechOfFunctionByPartsNonconstantFunction.heads rubi07_05_02Rule037FunctionTimesLinearInArcsechOfFunctionByPartsNonconstantFunction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_05_02Rule037FunctionTimesLinearInArcsechOfFunctionByPartsNonconstantFunction.heads, Heads.derivative, Heads.differentiable, Heads.nonconstant,
      Heads.nonconstantSymbol], fun E hE => ⟨(rubi07_05_02Rule037FunctionTimesLinearInArcsechOfFunctionByPartsNonconstantFunction_branch_cuts_thin_real_of_admits hE).branchCutsLeaveAPoint,
    rubi07_05_02Rule037FunctionTimesLinearInArcsechOfFunctionByPartsNonconstantFunction_holds_of_laws (.realWithHeads E) (ArccoshDerivativeLaws.real_with_heads E) (.real E) (.real E)
      (derivativeHeadHasItsMeaning_real (by simp [rubi07_05_02Rule037FunctionTimesLinearInArcsechOfFunctionByPartsNonconstantFunction.heads]) hE) (differentiableHeadHasItsMeaning_real (by simp [rubi07_05_02Rule037FunctionTimesLinearInArcsechOfFunctionByPartsNonconstantFunction.heads]) hE) (nonconstantHeadHasItsMeaning_real (by simp [rubi07_05_02Rule037FunctionTimesLinearInArcsechOfFunctionByPartsNonconstantFunction.heads]) hE)
      (fun _ h => definedWithPowers_and_inv_u_ne_one_of_undefinedOnBranchCutsOf h) fun _ => evalWithPowers_undefinedOnBranchCutsOf _ _⟩⟩

/-- No interval is left out. -/
theorem rubi07_05_02Rule037FunctionTimesLinearInArcsechOfFunctionByPartsNonconstantFunction_branch_cuts_thin_real : rubi07_05_02Rule037FunctionTimesLinearInArcsechOfFunctionByPartsNonconstantFunction.OffCutThinReal rubi07_05_02Rule037FunctionTimesLinearInArcsechOfFunctionByPartsNonconstantFunction.heads := fun _ hE => rubi07_05_02Rule037FunctionTimesLinearInArcsechOfFunctionByPartsNonconstantFunction_branch_cuts_thin_real_of_admits hE

theorem rubi07_05_02Rule037FunctionTimesLinearInArcsechOfFunctionByPartsNonconstantFunction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_05_02Rule037FunctionTimesLinearInArcsechOfFunctionByPartsNonconstantFunction.heads rubi07_05_02Rule037FunctionTimesLinearInArcsechOfFunctionByPartsNonconstantFunction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_05_02Rule037FunctionTimesLinearInArcsechOfFunctionByPartsNonconstantFunction.heads, Heads.derivative, Heads.differentiable, Heads.nonconstant,
      Heads.nonconstantSymbol], fun E hE =>
    rubi07_05_02Rule037FunctionTimesLinearInArcsechOfFunctionByPartsNonconstantFunction_holds_of_laws (.complexWithHeads E) (ArccoshDerivativeLaws.complex_with_heads E) (.complex E) (.complex E)
      (derivativeHeadHasItsMeaning_complex (by simp [rubi07_05_02Rule037FunctionTimesLinearInArcsechOfFunctionByPartsNonconstantFunction.heads]) hE) (differentiableHeadHasItsMeaning_complex (by simp [rubi07_05_02Rule037FunctionTimesLinearInArcsechOfFunctionByPartsNonconstantFunction.heads]) hE) (nonconstantHeadHasItsMeaning_complex (by simp [rubi07_05_02Rule037FunctionTimesLinearInArcsechOfFunctionByPartsNonconstantFunction.heads]) hE)
      (fun env h => ⟨h, neg_one_add_ne_zero_of_arccosh_defined_complex E _ (hyperbolic_inverseFunctionOfReciprocalU_facts (f := .arccosh) (env := env) (v := env "x") (InterpretationLaws.complexWithHeads E) (by decide)
        (by rw [Function.update_eq_self]; exact (definedWithPowers_of_containsSubterm _ (by decide)).1 h)).2.2⟩) fun _ => rfl⟩

/-- `rubi07_05_02UnreleasedRule035FunctionTimesLinearInArcsechOfFunctionByParts` for a differentiable `u` that is constant on no interval, over ℝ off the points with `u² = 1`. -/
def rubi07_05_02UnreleasedRule035FunctionTimesLinearInArcsechOfFunctionByPartsNonconstantFunction : CalculusRule := {rubi07_05_02UnreleasedRule035FunctionTimesLinearInArcsechOfFunctionByParts with
  id := rubi07_05_02UnreleasedRule035FunctionTimesLinearInArcsechOfFunctionByParts.id ++ "NonconstantFunction"
  conditions := rubi07_05_02UnreleasedRule035FunctionTimesLinearInArcsechOfFunctionByParts.conditions ++ innerFunctionConditions (vTimesInverseFunctionOfReciprocalU .arccosh)
  offCutReal := [oneMinusUSquared]}

/-- The heads `rubi07_05_02UnreleasedRule035FunctionTimesLinearInArcsechOfFunctionByPartsNonconstantFunction` uses. -/
noncomputable def rubi07_05_02UnreleasedRule035FunctionTimesLinearInArcsechOfFunctionByPartsNonconstantFunction.heads : List HeadSemantics := [OSR.Heads.derivative,
    OSR.Heads.differentiable, OSR.Heads.nonconstant]

theorem rubi07_05_02UnreleasedRule035FunctionTimesLinearInArcsechOfFunctionByPartsNonconstantFunction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (hc' : ArccoshDerivativeLaws I) (R : ReciprocalRoots I) (S : SquareRootsOfConjugatesLaw I)
    (rd : DerivativeHeadHasItsMeaning I) (dd : DifferentiableHeadHasItsMeaning I) (dn : NonconstantHeadHasItsMeaning I) {F : Expr}
    (hD : ∀ env, DefinedWithPowers I P env F → DefinedWithPowers I P env rubi07_05_02UnreleasedRule035FunctionTimesLinearInArcsechOfFunctionByPartsNonconstantFunction.body ∧ -1 + (I.ext.fn "u" [env "x"])⁻¹ ≠ 0)
    (hV : ∀ env, evalWithPowers I P env F = evalWithPowers I P env rubi07_05_02UnreleasedRule035FunctionTimesLinearInArcsechOfFunctionByPartsNonconstantFunction.body) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi07_05_02UnreleasedRule035FunctionTimesLinearInArcsechOfFunctionByPartsNonconstantFunction.conditions F rubi07_05_02UnreleasedRule035FunctionTimesLinearInArcsechOfFunctionByPartsNonconstantFunction.result rubi07_05_02UnreleasedRule035FunctionTimesLinearInArcsechOfFunctionByPartsNonconstantFunction.integrals := by
  refine L.shared_integral_reduction_holds_of_linear_result fun env hc t hF => ?_
  replace hc := L.conditionHoldsWithPowers_of_allConditionsHold hc
  have hS := hF.mono fun v hv => (hD _ ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hv)).2
  replace hF := hF.mono fun v hv => (hD _ ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hv)).1
  have hu := hF.mono fun v hv => hyperbolic_inverseFunctionOfReciprocalU_facts (f := .arccosh) L (by decide) ((definedWithPowers_of_containsSubterm _ (by decide)).1 hv)
  have ht := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hF.self_of_nhds
  rw [← (L.evalWithPowers_eq_exprValue_and_defined_iff _ F).1, hV, (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
  simp only [Function.update_self] at hS
  obtain ⟨D, -⟩ := differentiableAt_and_not_eventually_const_of_conditions L.pow dd dn (fun c h => hc c (List.mem_append_right _ h)) (hu.mono fun _ h => h.1) (hF.mono fun v hv => defined_hyperbolic_vTimesInverseFunctionOfReciprocalU L (by decide) (by decide) (by decide) env v hv)
  have m0 := (D.and hu).mono fun v hv => (⟨hv.1.hasDerivAt, hv.2⟩ : HasDerivAt (fun w => I.ext.fn "u" [w]) _ v ∧ _)
  obtain ⟨m1, m2⟩ := rd.derivative_head_defined_and_eq_at (hu.mono fun _ h => h.1) D.self_of_nhds
  obtain ⟨m3, m4⟩ := m1
  obtain ⟨u1, u0, hf⟩ := hu.self_of_nhds
  obtain ⟨h, hW⟩ := hc'.arcsechRootLawsAt_and_hasDerivAt_arccosh_reciprocal R S m2 u0 hf hS.self_of_nhds
  have hR := (m0.and hS).mono fun v hv => (hc'.arcsechRootLawsAt_and_hasDerivAt_arccosh_reciprocal R S hv.1.1 hv.1.2.2.1 hv.1.2.2.2 hv.2).1.ratio
  have hφ : HasDerivAt (fun v => I.root (1 + -I.ext.fn "u" [v] ^ 2) 2 *
      (I.ext.fn "u" [v] * I.root (-1 + (I.ext.fn "u" [v])⁻¹) 2 * I.root (1 + (I.ext.fn "u" [v])⁻¹) 2)⁻¹) 0 t :=
    (hasDerivAt_const t (1 : 𝕜)).congr_of_eventuallyEq hR
  have hR0 := hR.self_of_nhds
  obtain ⟨r1, r2, -⟩ := hc'.root _ hf
  have k5 := h.sq.1
  have k6 := h.root_sq
  have k7 := h.prod_ne
  have k8 := h.prod
  have k9 : ¬I.ext.fn "u" [t] * I.root (-1 + (I.ext.fn "u" [t])⁻¹) 2 * I.root (1 + (I.ext.fn "u" [t])⁻¹) 2 = 0 := by rw [mul_assoc, ← k8]; exact k7
  have k10 : ¬I.ext.fn "u" [t] * I.root (1 + -I.ext.fn "u" [t] ^ 2) 2 = 0 := by rw [k6]; exact mul_ne_zero u0 k7
  simp only [rubi07_05_02UnreleasedRule035FunctionTimesLinearInArcsechOfFunctionByPartsNonconstantFunction, rubi07_05_02UnreleasedRule035FunctionTimesLinearInArcsechOfFunctionByParts] at ht ⊢
  read_rule at ht ⊢
  have hA := (hW.const_mul (env "b")).const_add (env "a")
  have hψ := (hφ.const_mul (env "b")).congr_deriv (mul_zero _)
  simp only [neg_one_mul, one_mul]
  refine ⟨fun v => env "a" + env "b" * I.fn .arccosh (I.ext.fn "u" [v])⁻¹, fun v => env "b" * (I.root (1 + -I.ext.fn "u" [v] ^ 2) 2 * (I.ext.fn "u" [v] * I.root (-1 + (I.ext.fn "u" [v])⁻¹) 2 * I.root (1 + (I.ext.fn "u" [v])⁻¹) 2)⁻¹), _, fun v y z => ?_, hA, hψ, ?_, ?_, ?_, ?_, ?_⟩
  · beta_reduce
    try simp only [mul_inv]
    try ring
  rotate_right
  · clear hA hψ hφ hW
    intros
    beta_reduce
    rw [hR0, k6]
    generalize I.root (1 + -I.ext.fn "u" [t]) 2 * I.root (1 + I.ext.fn "u" [t]) 2 = s at *
    generalize I.fn .arccosh (I.ext.fn "u" [t])⁻¹ = Y
    generalize I.ext.bind _ _ _ = W
    field_simp
    try ring
  all_goals
    intros
    repeat' apply And.intro
    all_goals first | assumption | tauto | ring1

theorem rubi07_05_02UnreleasedRule035FunctionTimesLinearInArcsechOfFunctionByPartsNonconstantFunction_branch_cuts_thin_real_of_admits {E : HeadInterpretation ℝ} (hE : E.Admits HeadSemantics.real rubi07_05_02UnreleasedRule035FunctionTimesLinearInArcsechOfFunctionByPartsNonconstantFunction.heads) :
    BranchCutsAreThin (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) "x" rubi07_05_02UnreleasedRule035FunctionTimesLinearInArcsechOfFunctionByPartsNonconstantFunction.conditions rubi07_05_02UnreleasedRule035FunctionTimesLinearInArcsechOfFunctionByPartsNonconstantFunction.body [oneMinusUSquared] :=
  branchCutsAreThin_arcsech_real (by decide) (differentiableHeadHasItsMeaning_real (by simp [rubi07_05_02UnreleasedRule035FunctionTimesLinearInArcsechOfFunctionByPartsNonconstantFunction.heads]) hE) (nonconstantHeadHasItsMeaning_real (by simp [rubi07_05_02UnreleasedRule035FunctionTimesLinearInArcsechOfFunctionByPartsNonconstantFunction.heads]) hE)
    (defined_hyperbolic_vTimesInverseFunctionOfReciprocalU (.realWithHeads E) (by decide) (by decide) (by decide)) fun _ h => List.mem_append_right _ h

theorem rubi07_05_02UnreleasedRule035FunctionTimesLinearInArcsechOfFunctionByPartsNonconstantFunction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_05_02UnreleasedRule035FunctionTimesLinearInArcsechOfFunctionByPartsNonconstantFunction.heads rubi07_05_02UnreleasedRule035FunctionTimesLinearInArcsechOfFunctionByPartsNonconstantFunction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_05_02UnreleasedRule035FunctionTimesLinearInArcsechOfFunctionByPartsNonconstantFunction.heads, Heads.derivative, Heads.differentiable, Heads.nonconstant,
      Heads.nonconstantSymbol], fun E hE => ⟨(rubi07_05_02UnreleasedRule035FunctionTimesLinearInArcsechOfFunctionByPartsNonconstantFunction_branch_cuts_thin_real_of_admits hE).branchCutsLeaveAPoint,
    rubi07_05_02UnreleasedRule035FunctionTimesLinearInArcsechOfFunctionByPartsNonconstantFunction_holds_of_laws (.realWithHeads E) (ArccoshDerivativeLaws.real_with_heads E) (.real E) (.real E)
      (derivativeHeadHasItsMeaning_real (by simp [rubi07_05_02UnreleasedRule035FunctionTimesLinearInArcsechOfFunctionByPartsNonconstantFunction.heads]) hE) (differentiableHeadHasItsMeaning_real (by simp [rubi07_05_02UnreleasedRule035FunctionTimesLinearInArcsechOfFunctionByPartsNonconstantFunction.heads]) hE) (nonconstantHeadHasItsMeaning_real (by simp [rubi07_05_02UnreleasedRule035FunctionTimesLinearInArcsechOfFunctionByPartsNonconstantFunction.heads]) hE)
      (fun _ h => definedWithPowers_and_inv_u_ne_one_of_undefinedOnBranchCutsOf h) fun _ => evalWithPowers_undefinedOnBranchCutsOf _ _⟩⟩

/-- No interval is left out. -/
theorem rubi07_05_02UnreleasedRule035FunctionTimesLinearInArcsechOfFunctionByPartsNonconstantFunction_branch_cuts_thin_real : rubi07_05_02UnreleasedRule035FunctionTimesLinearInArcsechOfFunctionByPartsNonconstantFunction.OffCutThinReal rubi07_05_02UnreleasedRule035FunctionTimesLinearInArcsechOfFunctionByPartsNonconstantFunction.heads := fun _ hE => rubi07_05_02UnreleasedRule035FunctionTimesLinearInArcsechOfFunctionByPartsNonconstantFunction_branch_cuts_thin_real_of_admits hE

theorem rubi07_05_02UnreleasedRule035FunctionTimesLinearInArcsechOfFunctionByPartsNonconstantFunction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_05_02UnreleasedRule035FunctionTimesLinearInArcsechOfFunctionByPartsNonconstantFunction.heads rubi07_05_02UnreleasedRule035FunctionTimesLinearInArcsechOfFunctionByPartsNonconstantFunction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_05_02UnreleasedRule035FunctionTimesLinearInArcsechOfFunctionByPartsNonconstantFunction.heads, Heads.derivative, Heads.differentiable, Heads.nonconstant,
      Heads.nonconstantSymbol], fun E hE =>
    rubi07_05_02UnreleasedRule035FunctionTimesLinearInArcsechOfFunctionByPartsNonconstantFunction_holds_of_laws (.complexWithHeads E) (ArccoshDerivativeLaws.complex_with_heads E) (.complex E) (.complex E)
      (derivativeHeadHasItsMeaning_complex (by simp [rubi07_05_02UnreleasedRule035FunctionTimesLinearInArcsechOfFunctionByPartsNonconstantFunction.heads]) hE) (differentiableHeadHasItsMeaning_complex (by simp [rubi07_05_02UnreleasedRule035FunctionTimesLinearInArcsechOfFunctionByPartsNonconstantFunction.heads]) hE) (nonconstantHeadHasItsMeaning_complex (by simp [rubi07_05_02UnreleasedRule035FunctionTimesLinearInArcsechOfFunctionByPartsNonconstantFunction.heads]) hE)
      (fun env h => ⟨h, neg_one_add_ne_zero_of_arccosh_defined_complex E _ (hyperbolic_inverseFunctionOfReciprocalU_facts (f := .arccosh) (env := env) (v := env "x") (InterpretationLaws.complexWithHeads E) (by decide)
        (by rw [Function.update_eq_self]; exact (definedWithPowers_of_containsSubterm _ (by decide)).1 h)).2.2⟩) fun _ => rfl⟩

end OSR.Rubi
