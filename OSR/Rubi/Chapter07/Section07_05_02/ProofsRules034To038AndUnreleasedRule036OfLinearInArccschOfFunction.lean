module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_05_02.StatedRules037To038AndUnreleasedRules035To036
public import OSR.Rubi.Chapter07.Section07_05_02.StatedRules033To036
public import OSR.Toolkit.InverseHyperbolicSecantFunctions
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionTwoIntegrals
import OSR.Toolkit.SharedTwoIntegrals
import OSR.Toolkit.SubstitutionPowers

@[expose] public section
noncomputable section

/-! # Rubi section 7.5.2: integration by parts of the inverse hyperbolic cosecant of a function -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- `rubi07_05_02Rule034ArccschOfFunctionReduction` for a differentiable `u` that is constant on no interval, off the branch cut of `√(-u²)` over ℂ. -/
def rubi07_05_02Rule034ArccschOfFunctionReductionNonconstantFunction : CalculusRule := {rubi07_05_02Rule034ArccschOfFunctionReduction with
  id := rubi07_05_02Rule034ArccschOfFunctionReduction.id ++ "NonconstantFunction"
  conditions := rubi07_05_02Rule034ArccschOfFunctionReduction.conditions ++ innerFunctionConditions (inverseFunctionOfReciprocalU .arcsinh)
  offCutComplex := [negativeUSquared]}

/-- The heads `rubi07_05_02Rule034ArccschOfFunctionReductionNonconstantFunction` uses. -/
noncomputable def rubi07_05_02Rule034ArccschOfFunctionReductionNonconstantFunction.heads : List HeadSemantics := [OSR.Heads.derivative,
    OSR.Heads.differentiable, OSR.Heads.nonconstant]

theorem rubi07_05_02Rule034ArccschOfFunctionReductionNonconstantFunction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (R : ReciprocalRoots I)
    (rd : DerivativeHeadHasItsMeaning I) (dd : DifferentiableHeadHasItsMeaning I) (dn : NonconstantHeadHasItsMeaning I) {F : Expr}
    (hD : ∀ env, DefinedWithPowers I P env F → DefinedWithPowers I P env rubi07_05_02Rule034ArccschOfFunctionReductionNonconstantFunction.body ∧ SquareRootDefinedAndNonzero I (-1 * I.ext.fn "u" [env "x"] ^ 2))
    (hV : ∀ env, evalWithPowers I P env F = evalWithPowers I P env rubi07_05_02Rule034ArccschOfFunctionReductionNonconstantFunction.body) :
    ReductionHoldsForAllExponents I P "x" rubi07_05_02Rule034ArccschOfFunctionReductionNonconstantFunction.conditions F rubi07_05_02Rule034ArccschOfFunctionReductionNonconstantFunction.result rubi07_05_02Rule034ArccschOfFunctionReductionNonconstantFunction.integrals := by
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  replace hc := L.conditionHoldsWithPowers_of_allConditionsHold hc
  have hS := hF.mono fun v hv => (hD _ ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hv)).2
  replace hF := hF.mono fun v hv => (hD _ ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hv)).1
  have hu := hF.mono fun v hv => hyperbolic_inverseFunctionOfReciprocalU_facts (f := .arcsinh) L (by decide) ((definedWithPowers_of_containsSubterm _ (by decide)).1 hv)
  have ht := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hF.self_of_nhds
  rw [← (L.evalWithPowers_eq_exprValue_and_defined_iff _ F).1, hV, (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
  simp only [Function.update_self] at hS
  obtain ⟨D, -⟩ := differentiableAt_and_not_eventually_const_of_conditions L.pow dd dn (fun c h => hc c (List.mem_append_right _ h)) (hu.mono fun _ h => h.1) (hF.mono fun v hv => defined_hyperbolic_inverseFunctionOfReciprocalU L (by decide) (by decide) env v hv)
  have m0 := (D.and hu).mono fun v hv => (⟨hv.1.hasDerivAt, hv.2⟩ : HasDerivAt (fun w => I.ext.fn "u" [w]) _ v ∧ _)
  obtain ⟨m1, m2⟩ := rd.derivative_head_defined_and_eq_at (hu.mono fun _ h => h.1) D.self_of_nhds
  obtain ⟨m3, m4⟩ := m1
  obtain ⟨u1, u0, hf⟩ := hu.self_of_nhds
  have k0 := hS.self_of_nhds
  have hφ := L.hasDerivAt_div_root_neg_sq_zero m2 k0
  obtain ⟨s1, s2⟩ := ic.arcsinh_root _ hf
  have hW : HasDerivAt (fun v => I.fn .arcsinh (I.ext.fn "u" [v])⁻¹) _ t := (ic.arcsinh _ hf).comp t (m2.fun_inv u0)
  have z1 : 1 + (I.ext.fn "u" [t])⁻¹ ^ 2 = 1 + -(-1 * I.ext.fn "u" [t] ^ 2)⁻¹ := by
    field_simp
  rw [z1] at s1 s2 hW
  obtain ⟨k2, k3⟩ := R.root_sub_one_eq_root_mul_root_one_sub_inv k0 ⟨s1, s2⟩
  have v0 : -1 + -1 * I.ext.fn "u" [t] ^ 2 = -1 * I.ext.fn "u" [t] ^ 2 + -1 := by ring
  have w0 := R.ne _ k0
  have w1 := R.ne _ ⟨s1, s2⟩
  have w2 := R.sq _ k0
  have w3 : ¬I.ext.fn "u" [t] * (I.root (-1 * I.ext.fn "u" [t] ^ 2) 2 * I.root (1 + -(-1 * I.ext.fn "u" [t] ^ 2)⁻¹) 2) = 0 := mul_ne_zero u0 (mul_ne_zero w0 w1)
  have w4 := k0.1
  have w6 := k2.1
  simp only [rubi07_05_02Rule034ArccschOfFunctionReductionNonconstantFunction, rubi07_05_02Rule034ArccschOfFunctionReduction] at ht ⊢
  read_rule at ht ⊢
  have hA := (hasDerivAt_id' t).fun_mul hW
  have hψ := (hφ.const_mul (-1)).congr_deriv (mul_zero _)
  simp only [one_mul, v0, k3]
  refine ⟨fun v => v * I.fn .arcsinh (I.ext.fn "u" [v])⁻¹, fun v => -1 * (I.ext.fn "u" [v] * (I.root (-1 * I.ext.fn "u" [v] ^ 2) 2)⁻¹), _, fun v z => ?_, hA, hψ, ?_, ?_, ?_⟩
  · beta_reduce
    try simp only [mul_inv]
    try ring
  rotate_right
  · clear hA hψ hφ hW
    beta_reduce
    generalize I.root (1 + -(-1 * I.ext.fn "u" [t] ^ 2)⁻¹) 2 = s at *
    generalize I.root (-1 * I.ext.fn "u" [t] ^ 2) 2 = q at *
    generalize I.fn .arcsinh (I.ext.fn "u" [t])⁻¹ = Y
    generalize I.ext.bind _ _ _ = W
    have w5 : I.ext.fn "u" [t] ^ 2 = -q ^ 2 := by linear_combination w2
    generalize I.ext.fn "u" [t] = u at *
    field_simp
    try simp only [w5]
    try ring
  all_goals
    repeat' apply And.intro
    all_goals first | assumption | tauto | ring1

/-- Off the branch cut of `√(-u²)`. -/
theorem rubi07_05_02Rule034ArccschOfFunctionReductionNonconstantFunction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_05_02Rule034ArccschOfFunctionReductionNonconstantFunction.heads rubi07_05_02Rule034ArccschOfFunctionReductionNonconstantFunction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_05_02Rule034ArccschOfFunctionReductionNonconstantFunction.heads, Heads.derivative, Heads.differentiable, Heads.nonconstant,
      Heads.nonconstantSymbol], fun E hE => ⟨branchCutsAreThin_arccsch_complex (by decide)
        (differentiableHeadHasItsMeaning_complex (by simp [rubi07_05_02Rule034ArccschOfFunctionReductionNonconstantFunction.heads]) hE) (nonconstantHeadHasItsMeaning_complex (by simp [rubi07_05_02Rule034ArccschOfFunctionReductionNonconstantFunction.heads]) hE) (defined_hyperbolic_inverseFunctionOfReciprocalU (.complexWithHeads E) (by decide) (by decide)) fun _ h => List.mem_append_right _ h,
    rubi07_05_02Rule034ArccschOfFunctionReductionNonconstantFunction_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E) (.complex E)
      (derivativeHeadHasItsMeaning_complex (by simp [rubi07_05_02Rule034ArccschOfFunctionReductionNonconstantFunction.heads]) hE) (differentiableHeadHasItsMeaning_complex (by simp [rubi07_05_02Rule034ArccschOfFunctionReductionNonconstantFunction.heads]) hE) (nonconstantHeadHasItsMeaning_complex (by simp [rubi07_05_02Rule034ArccschOfFunctionReductionNonconstantFunction.heads]) hE)
      (fun _ h => definedWithPowers_and_neg_u_sq_root_defined_of_undefinedOnBranchCutsOf h) fun _ => evalWithPowers_undefinedOnBranchCutsOf _ _⟩⟩

/-- `rubi07_05_02Rule036LinearPowerTimesLinearInArccschOfFunctionReduction` for a differentiable `u` that is constant on no interval, off the branch cut of `√(-u²)` over ℂ. -/
def rubi07_05_02Rule036LinearPowerTimesLinearInArccschOfFunctionReductionNonconstantFunction : CalculusRule := {rubi07_05_02Rule036LinearPowerTimesLinearInArccschOfFunctionReduction with
  id := rubi07_05_02Rule036LinearPowerTimesLinearInArccschOfFunctionReduction.id ++ "NonconstantFunction"
  conditions := rubi07_05_02Rule036LinearPowerTimesLinearInArccschOfFunctionReduction.conditions ++ innerFunctionConditions (inverseFunctionOfReciprocalU .arcsinh)
  offCutComplex := [negativeUSquared]}

/-- The heads `rubi07_05_02Rule036LinearPowerTimesLinearInArccschOfFunctionReductionNonconstantFunction` uses. -/
noncomputable def rubi07_05_02Rule036LinearPowerTimesLinearInArccschOfFunctionReductionNonconstantFunction.heads : List HeadSemantics := [OSR.Heads.derivative,
    OSR.Heads.differentiable, OSR.Heads.nonconstant]

theorem rubi07_05_02Rule036LinearPowerTimesLinearInArccschOfFunctionReductionNonconstantFunction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (R : ReciprocalRoots I)
    (rd : DerivativeHeadHasItsMeaning I) (dd : DifferentiableHeadHasItsMeaning I) (dn : NonconstantHeadHasItsMeaning I) {F : Expr}
    (hD : ∀ env, DefinedWithPowers I P env F → DefinedWithPowers I P env rubi07_05_02Rule036LinearPowerTimesLinearInArccschOfFunctionReductionNonconstantFunction.body ∧ SquareRootDefinedAndNonzero I (-1 * I.ext.fn "u" [env "x"] ^ 2))
    (hV : ∀ env, evalWithPowers I P env F = evalWithPowers I P env rubi07_05_02Rule036LinearPowerTimesLinearInArccschOfFunctionReductionNonconstantFunction.body) :
    ReductionHoldsForAllExponents I P "x" rubi07_05_02Rule036LinearPowerTimesLinearInArccschOfFunctionReductionNonconstantFunction.conditions F rubi07_05_02Rule036LinearPowerTimesLinearInArccschOfFunctionReductionNonconstantFunction.result rubi07_05_02Rule036LinearPowerTimesLinearInArccschOfFunctionReductionNonconstantFunction.integrals := by
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  replace hc := L.conditionHoldsWithPowers_of_allConditionsHold hc
  have hS := hF.mono fun v hv => (hD _ ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hv)).2
  replace hF := hF.mono fun v hv => (hD _ ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hv)).1
  have hu := hF.mono fun v hv => hyperbolic_inverseFunctionOfReciprocalU_facts (f := .arcsinh) L (by decide) ((definedWithPowers_of_containsSubterm _ (by decide)).1 hv)
  have ht := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hF.self_of_nhds
  rw [← (L.evalWithPowers_eq_exprValue_and_defined_iff _ F).1, hV, (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
  simp only [Function.update_self] at hS
  obtain ⟨D, -⟩ := differentiableAt_and_not_eventually_const_of_conditions L.pow dd dn (fun c h => hc c (List.mem_append_right _ h)) (hu.mono fun _ h => h.1) (hF.mono fun v hv => defined_hyperbolic_inverseFunctionOfReciprocalU L (by decide) (by decide) env v hv)
  have m0 := (D.and hu).mono fun v hv => (⟨hv.1.hasDerivAt, hv.2⟩ : HasDerivAt (fun w => I.ext.fn "u" [w]) _ v ∧ _)
  obtain ⟨m1, m2⟩ := rd.derivative_head_defined_and_eq_at (hu.mono fun _ h => h.1) D.self_of_nhds
  obtain ⟨m3, m4⟩ := m1
  obtain ⟨u1, u0, hf⟩ := hu.self_of_nhds
  have k0 := hS.self_of_nhds
  have hφ := L.hasDerivAt_div_root_neg_sq_zero m2 k0
  obtain ⟨s1, s2⟩ := ic.arcsinh_root _ hf
  have hW : HasDerivAt (fun v => I.fn .arcsinh (I.ext.fn "u" [v])⁻¹) _ t := (ic.arcsinh _ hf).comp t (m2.fun_inv u0)
  have z1 : 1 + (I.ext.fn "u" [t])⁻¹ ^ 2 = 1 + -(-1 * I.ext.fn "u" [t] ^ 2)⁻¹ := by
    field_simp
  rw [z1] at s1 s2 hW
  obtain ⟨k2, k3⟩ := R.root_sub_one_eq_root_mul_root_one_sub_inv k0 ⟨s1, s2⟩
  have v0 : -1 + -1 * I.ext.fn "u" [t] ^ 2 = -1 * I.ext.fn "u" [t] ^ 2 + -1 := by ring
  have w0 := R.ne _ k0
  have w1 := R.ne _ ⟨s1, s2⟩
  have w2 := R.sq _ k0
  have w3 : ¬I.ext.fn "u" [t] * (I.root (-1 * I.ext.fn "u" [t] ^ 2) 2 * I.root (1 + -(-1 * I.ext.fn "u" [t] ^ 2)⁻¹) 2) = 0 := mul_ne_zero u0 (mul_ne_zero w0 w1)
  have w4 := k0.1
  have w6 := k2.1
  simp only [rubi07_05_02Rule036LinearPowerTimesLinearInArccschOfFunctionReductionNonconstantFunction, rubi07_05_02Rule036LinearPowerTimesLinearInArccschOfFunctionReduction] at ht ⊢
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
  have q7 : ¬env "d" * (env "m" + 1) * I.root (-1 * I.ext.fn "u" [t] ^ 2) 2 = 0 := mul_ne_zero q6 w0
  have hA := ((L.hasDerivAt_pow_comp dU (.inr d1)).fun_mul ((hW.const_mul (env "b")).const_add (env "a"))).mul_const (env "d" * (env "m" + 1))⁻¹
  have hψ := (hφ.const_mul (-1 * env "b" * (env "d" * (env "m" + 1))⁻¹)).congr_deriv (mul_zero _)
  simp only [one_mul, v0, k3]
  refine ⟨fun v => P.pow (env "c" + env "d" * v) (env "m" + 1) * (env "a" + env "b" * I.fn .arcsinh (I.ext.fn "u" [v])⁻¹) * (env "d" * (env "m" + 1))⁻¹, fun v => -1 * env "b" * (env "d" * (env "m" + 1))⁻¹ * (I.ext.fn "u" [v] * (I.root (-1 * I.ext.fn "u" [v] ^ 2) 2)⁻¹), _, fun v z => ?_, hA, hψ, ?_, ?_, ?_⟩
  · beta_reduce
    try simp only [mul_inv]
    try ring
  rotate_right
  · clear hA hψ hφ hW
    beta_reduce
    rw [show env "m" + 1 + -1 = env "m" by ring, e1]
    generalize P.pow (env "c" + env "d" * t) (env "m") = X
    generalize env "c" + env "d" * t = Z
    generalize env "m" + 1 = p at *
    generalize I.root (1 + -(-1 * I.ext.fn "u" [t] ^ 2)⁻¹) 2 = s at *
    generalize I.root (-1 * I.ext.fn "u" [t] ^ 2) 2 = q at *
    generalize I.fn .arcsinh (I.ext.fn "u" [t])⁻¹ = Y
    generalize I.ext.bind _ _ _ = W
    have w5 : I.ext.fn "u" [t] ^ 2 = -q ^ 2 := by linear_combination w2
    generalize I.ext.fn "u" [t] = u at *
    field_simp
    try simp only [w5]
    try ring
  all_goals
    repeat' apply And.intro
    all_goals first | assumption | tauto | ring1

/-- Off the branch cut of `√(-u²)`. -/
theorem rubi07_05_02Rule036LinearPowerTimesLinearInArccschOfFunctionReductionNonconstantFunction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_05_02Rule036LinearPowerTimesLinearInArccschOfFunctionReductionNonconstantFunction.heads rubi07_05_02Rule036LinearPowerTimesLinearInArccschOfFunctionReductionNonconstantFunction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_05_02Rule036LinearPowerTimesLinearInArccschOfFunctionReductionNonconstantFunction.heads, Heads.derivative, Heads.differentiable, Heads.nonconstant,
      Heads.nonconstantSymbol], fun E hE => ⟨branchCutsAreThin_arccsch_complex (by decide)
        (differentiableHeadHasItsMeaning_complex (by simp [rubi07_05_02Rule036LinearPowerTimesLinearInArccschOfFunctionReductionNonconstantFunction.heads]) hE) (nonconstantHeadHasItsMeaning_complex (by simp [rubi07_05_02Rule036LinearPowerTimesLinearInArccschOfFunctionReductionNonconstantFunction.heads]) hE) (defined_hyperbolic_inverseFunctionOfReciprocalU (.complexWithHeads E) (by decide) (by decide)) fun _ h => List.mem_append_right _ h,
    rubi07_05_02Rule036LinearPowerTimesLinearInArccschOfFunctionReductionNonconstantFunction_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E) (.complex E)
      (derivativeHeadHasItsMeaning_complex (by simp [rubi07_05_02Rule036LinearPowerTimesLinearInArccschOfFunctionReductionNonconstantFunction.heads]) hE) (differentiableHeadHasItsMeaning_complex (by simp [rubi07_05_02Rule036LinearPowerTimesLinearInArccschOfFunctionReductionNonconstantFunction.heads]) hE) (nonconstantHeadHasItsMeaning_complex (by simp [rubi07_05_02Rule036LinearPowerTimesLinearInArccschOfFunctionReductionNonconstantFunction.heads]) hE)
      (fun _ h => definedWithPowers_and_neg_u_sq_root_defined_of_undefinedOnBranchCutsOf h) fun _ => evalWithPowers_undefinedOnBranchCutsOf _ _⟩⟩

/-- `rubi07_05_02Rule038FunctionTimesLinearInArccschOfFunctionByParts` for a differentiable `u` that is constant on no interval, off the branch cut of `√(-u²)` over ℂ. -/
def rubi07_05_02Rule038FunctionTimesLinearInArccschOfFunctionByPartsNonconstantFunction : CalculusRule := {rubi07_05_02Rule038FunctionTimesLinearInArccschOfFunctionByParts with
  id := rubi07_05_02Rule038FunctionTimesLinearInArccschOfFunctionByParts.id ++ "NonconstantFunction"
  conditions := rubi07_05_02Rule038FunctionTimesLinearInArccschOfFunctionByParts.conditions ++ innerFunctionConditions (vTimesInverseFunctionOfReciprocalU .arcsinh)
  offCutComplex := [negativeUSquared]}

/-- The heads `rubi07_05_02Rule038FunctionTimesLinearInArccschOfFunctionByPartsNonconstantFunction` uses. -/
noncomputable def rubi07_05_02Rule038FunctionTimesLinearInArccschOfFunctionByPartsNonconstantFunction.heads : List HeadSemantics := [OSR.Heads.derivative,
    OSR.Heads.differentiable, OSR.Heads.nonconstant]

theorem rubi07_05_02Rule038FunctionTimesLinearInArccschOfFunctionByPartsNonconstantFunction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (R : ReciprocalRoots I)
    (rd : DerivativeHeadHasItsMeaning I) (dd : DifferentiableHeadHasItsMeaning I) (dn : NonconstantHeadHasItsMeaning I) {F : Expr}
    (hD : ∀ env, DefinedWithPowers I P env F → DefinedWithPowers I P env rubi07_05_02Rule038FunctionTimesLinearInArccschOfFunctionByPartsNonconstantFunction.body ∧ SquareRootDefinedAndNonzero I (-1 * I.ext.fn "u" [env "x"] ^ 2))
    (hV : ∀ env, evalWithPowers I P env F = evalWithPowers I P env rubi07_05_02Rule038FunctionTimesLinearInArccschOfFunctionByPartsNonconstantFunction.body) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi07_05_02Rule038FunctionTimesLinearInArccschOfFunctionByPartsNonconstantFunction.conditions F rubi07_05_02Rule038FunctionTimesLinearInArccschOfFunctionByPartsNonconstantFunction.result rubi07_05_02Rule038FunctionTimesLinearInArccschOfFunctionByPartsNonconstantFunction.integrals := by
  refine L.shared_integral_reduction_holds_of_linear_result fun env hc t hF => ?_
  replace hc := L.conditionHoldsWithPowers_of_allConditionsHold hc
  have hS := hF.mono fun v hv => (hD _ ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hv)).2
  replace hF := hF.mono fun v hv => (hD _ ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hv)).1
  have hu := hF.mono fun v hv => hyperbolic_inverseFunctionOfReciprocalU_facts (f := .arcsinh) L (by decide) ((definedWithPowers_of_containsSubterm _ (by decide)).1 hv)
  have ht := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hF.self_of_nhds
  rw [← (L.evalWithPowers_eq_exprValue_and_defined_iff _ F).1, hV, (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
  simp only [Function.update_self] at hS
  obtain ⟨D, -⟩ := differentiableAt_and_not_eventually_const_of_conditions L.pow dd dn (fun c h => hc c (List.mem_append_right _ h)) (hu.mono fun _ h => h.1) (hF.mono fun v hv => defined_hyperbolic_vTimesInverseFunctionOfReciprocalU L (by decide) (by decide) (by decide) env v hv)
  have m0 := (D.and hu).mono fun v hv => (⟨hv.1.hasDerivAt, hv.2⟩ : HasDerivAt (fun w => I.ext.fn "u" [w]) _ v ∧ _)
  obtain ⟨m1, m2⟩ := rd.derivative_head_defined_and_eq_at (hu.mono fun _ h => h.1) D.self_of_nhds
  obtain ⟨m3, m4⟩ := m1
  obtain ⟨u1, u0, hf⟩ := hu.self_of_nhds
  have k0 := hS.self_of_nhds
  have hφ := L.hasDerivAt_div_root_neg_sq_zero m2 k0
  obtain ⟨s1, s2⟩ := ic.arcsinh_root _ hf
  have hW : HasDerivAt (fun v => I.fn .arcsinh (I.ext.fn "u" [v])⁻¹) _ t := (ic.arcsinh _ hf).comp t (m2.fun_inv u0)
  have z1 : 1 + (I.ext.fn "u" [t])⁻¹ ^ 2 = 1 + -(-1 * I.ext.fn "u" [t] ^ 2)⁻¹ := by
    field_simp
  rw [z1] at s1 s2 hW
  obtain ⟨k2, k3⟩ := R.root_sub_one_eq_root_mul_root_one_sub_inv k0 ⟨s1, s2⟩
  have v0 : -1 + -1 * I.ext.fn "u" [t] ^ 2 = -1 * I.ext.fn "u" [t] ^ 2 + -1 := by ring
  have w0 := R.ne _ k0
  have w1 := R.ne _ ⟨s1, s2⟩
  have w2 := R.sq _ k0
  have w3 : ¬I.ext.fn "u" [t] * (I.root (-1 * I.ext.fn "u" [t] ^ 2) 2 * I.root (1 + -(-1 * I.ext.fn "u" [t] ^ 2)⁻¹) 2) = 0 := mul_ne_zero u0 (mul_ne_zero w0 w1)
  have w4 := k0.1
  have w6 := k2.1
  simp only [rubi07_05_02Rule038FunctionTimesLinearInArccschOfFunctionByPartsNonconstantFunction, rubi07_05_02Rule038FunctionTimesLinearInArccschOfFunctionByParts] at ht ⊢
  read_rule at ht ⊢
  have hA := (hW.const_mul (env "b")).const_add (env "a")
  have hψ := (hφ.const_mul (-1 * env "b")).congr_deriv (mul_zero _)
  simp only [one_mul, v0, k3]
  refine ⟨fun v => env "a" + env "b" * I.fn .arcsinh (I.ext.fn "u" [v])⁻¹, fun v => -1 * env "b" * (I.ext.fn "u" [v] * (I.root (-1 * I.ext.fn "u" [v] ^ 2) 2)⁻¹), _, fun v y z => ?_, hA, hψ, ?_, ?_, ?_, ?_, ?_⟩
  · beta_reduce
    try simp only [mul_inv]
    try ring
  rotate_right
  · clear hA hψ hφ hW
    intros
    beta_reduce
    generalize I.root (1 + -(-1 * I.ext.fn "u" [t] ^ 2)⁻¹) 2 = s at *
    generalize I.root (-1 * I.ext.fn "u" [t] ^ 2) 2 = q at *
    generalize I.fn .arcsinh (I.ext.fn "u" [t])⁻¹ = Y
    generalize I.ext.bind _ _ _ = W
    have w5 : I.ext.fn "u" [t] ^ 2 = -q ^ 2 := by linear_combination w2
    generalize I.ext.fn "u" [t] = u at *
    field_simp
    try simp only [w5]
    try ring
  all_goals
    intros
    repeat' apply And.intro
    all_goals first | assumption | tauto | ring1

/-- Off the branch cut of `√(-u²)`. -/
theorem rubi07_05_02Rule038FunctionTimesLinearInArccschOfFunctionByPartsNonconstantFunction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_05_02Rule038FunctionTimesLinearInArccschOfFunctionByPartsNonconstantFunction.heads rubi07_05_02Rule038FunctionTimesLinearInArccschOfFunctionByPartsNonconstantFunction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_05_02Rule038FunctionTimesLinearInArccschOfFunctionByPartsNonconstantFunction.heads, Heads.derivative, Heads.differentiable, Heads.nonconstant,
      Heads.nonconstantSymbol], fun E hE => ⟨branchCutsAreThin_arccsch_complex (by decide)
        (differentiableHeadHasItsMeaning_complex (by simp [rubi07_05_02Rule038FunctionTimesLinearInArccschOfFunctionByPartsNonconstantFunction.heads]) hE) (nonconstantHeadHasItsMeaning_complex (by simp [rubi07_05_02Rule038FunctionTimesLinearInArccschOfFunctionByPartsNonconstantFunction.heads]) hE) (defined_hyperbolic_vTimesInverseFunctionOfReciprocalU (.complexWithHeads E) (by decide) (by decide) (by decide)) fun _ h => List.mem_append_right _ h,
    rubi07_05_02Rule038FunctionTimesLinearInArccschOfFunctionByPartsNonconstantFunction_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E) (.complex E)
      (derivativeHeadHasItsMeaning_complex (by simp [rubi07_05_02Rule038FunctionTimesLinearInArccschOfFunctionByPartsNonconstantFunction.heads]) hE) (differentiableHeadHasItsMeaning_complex (by simp [rubi07_05_02Rule038FunctionTimesLinearInArccschOfFunctionByPartsNonconstantFunction.heads]) hE) (nonconstantHeadHasItsMeaning_complex (by simp [rubi07_05_02Rule038FunctionTimesLinearInArccschOfFunctionByPartsNonconstantFunction.heads]) hE)
      (fun _ h => definedWithPowers_and_neg_u_sq_root_defined_of_undefinedOnBranchCutsOf h) fun _ => evalWithPowers_undefinedOnBranchCutsOf _ _⟩⟩

/-- `rubi07_05_02UnreleasedRule036FunctionTimesLinearInArccschOfFunctionByParts` for a differentiable `u` that is constant on no interval, off the branch cut of `√(-u²)` over ℂ. -/
def rubi07_05_02UnreleasedRule036FunctionTimesLinearInArccschOfFunctionByPartsNonconstantFunction : CalculusRule := {rubi07_05_02UnreleasedRule036FunctionTimesLinearInArccschOfFunctionByParts with
  id := rubi07_05_02UnreleasedRule036FunctionTimesLinearInArccschOfFunctionByParts.id ++ "NonconstantFunction"
  conditions := rubi07_05_02UnreleasedRule036FunctionTimesLinearInArccschOfFunctionByParts.conditions ++ innerFunctionConditions (vTimesInverseFunctionOfReciprocalU .arcsinh)
  offCutComplex := [negativeUSquared]}

/-- The heads `rubi07_05_02UnreleasedRule036FunctionTimesLinearInArccschOfFunctionByPartsNonconstantFunction` uses. -/
noncomputable def rubi07_05_02UnreleasedRule036FunctionTimesLinearInArccschOfFunctionByPartsNonconstantFunction.heads : List HeadSemantics := [OSR.Heads.derivative,
    OSR.Heads.differentiable, OSR.Heads.nonconstant]

theorem rubi07_05_02UnreleasedRule036FunctionTimesLinearInArccschOfFunctionByPartsNonconstantFunction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (R : ReciprocalRoots I)
    (rd : DerivativeHeadHasItsMeaning I) (dd : DifferentiableHeadHasItsMeaning I) (dn : NonconstantHeadHasItsMeaning I) {F : Expr}
    (hD : ∀ env, DefinedWithPowers I P env F → DefinedWithPowers I P env rubi07_05_02UnreleasedRule036FunctionTimesLinearInArccschOfFunctionByPartsNonconstantFunction.body ∧ SquareRootDefinedAndNonzero I (-1 * I.ext.fn "u" [env "x"] ^ 2))
    (hV : ∀ env, evalWithPowers I P env F = evalWithPowers I P env rubi07_05_02UnreleasedRule036FunctionTimesLinearInArccschOfFunctionByPartsNonconstantFunction.body) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi07_05_02UnreleasedRule036FunctionTimesLinearInArccschOfFunctionByPartsNonconstantFunction.conditions F rubi07_05_02UnreleasedRule036FunctionTimesLinearInArccschOfFunctionByPartsNonconstantFunction.result rubi07_05_02UnreleasedRule036FunctionTimesLinearInArccschOfFunctionByPartsNonconstantFunction.integrals := by
  refine L.shared_integral_reduction_holds_of_linear_result fun env hc t hF => ?_
  replace hc := L.conditionHoldsWithPowers_of_allConditionsHold hc
  have hS := hF.mono fun v hv => (hD _ ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hv)).2
  replace hF := hF.mono fun v hv => (hD _ ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hv)).1
  have hu := hF.mono fun v hv => hyperbolic_inverseFunctionOfReciprocalU_facts (f := .arcsinh) L (by decide) ((definedWithPowers_of_containsSubterm _ (by decide)).1 hv)
  have ht := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hF.self_of_nhds
  rw [← (L.evalWithPowers_eq_exprValue_and_defined_iff _ F).1, hV, (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
  simp only [Function.update_self] at hS
  obtain ⟨D, -⟩ := differentiableAt_and_not_eventually_const_of_conditions L.pow dd dn (fun c h => hc c (List.mem_append_right _ h)) (hu.mono fun _ h => h.1) (hF.mono fun v hv => defined_hyperbolic_vTimesInverseFunctionOfReciprocalU L (by decide) (by decide) (by decide) env v hv)
  have m0 := (D.and hu).mono fun v hv => (⟨hv.1.hasDerivAt, hv.2⟩ : HasDerivAt (fun w => I.ext.fn "u" [w]) _ v ∧ _)
  obtain ⟨m1, m2⟩ := rd.derivative_head_defined_and_eq_at (hu.mono fun _ h => h.1) D.self_of_nhds
  obtain ⟨m3, m4⟩ := m1
  obtain ⟨u1, u0, hf⟩ := hu.self_of_nhds
  have k0 := hS.self_of_nhds
  have hφ := L.hasDerivAt_div_root_neg_sq_zero m2 k0
  obtain ⟨s1, s2⟩ := ic.arcsinh_root _ hf
  have hW : HasDerivAt (fun v => I.fn .arcsinh (I.ext.fn "u" [v])⁻¹) _ t := (ic.arcsinh _ hf).comp t (m2.fun_inv u0)
  have z1 : 1 + (I.ext.fn "u" [t])⁻¹ ^ 2 = 1 + -(-1 * I.ext.fn "u" [t] ^ 2)⁻¹ := by
    field_simp
  rw [z1] at s1 s2 hW
  obtain ⟨k2, k3⟩ := R.root_sub_one_eq_root_mul_root_one_sub_inv k0 ⟨s1, s2⟩
  have v0 : -1 + -1 * I.ext.fn "u" [t] ^ 2 = -1 * I.ext.fn "u" [t] ^ 2 + -1 := by ring
  have w0 := R.ne _ k0
  have w1 := R.ne _ ⟨s1, s2⟩
  have w2 := R.sq _ k0
  have w3 : ¬I.ext.fn "u" [t] * (I.root (-1 * I.ext.fn "u" [t] ^ 2) 2 * I.root (1 + -(-1 * I.ext.fn "u" [t] ^ 2)⁻¹) 2) = 0 := mul_ne_zero u0 (mul_ne_zero w0 w1)
  have w4 := k0.1
  have w6 := k2.1
  simp only [rubi07_05_02UnreleasedRule036FunctionTimesLinearInArccschOfFunctionByPartsNonconstantFunction, rubi07_05_02UnreleasedRule036FunctionTimesLinearInArccschOfFunctionByParts] at ht ⊢
  read_rule at ht ⊢
  have hA := (hW.const_mul (env "b")).const_add (env "a")
  have hψ := (hφ.const_mul (-1 * env "b")).congr_deriv (mul_zero _)
  simp only [one_mul, v0, k3]
  refine ⟨fun v => env "a" + env "b" * I.fn .arcsinh (I.ext.fn "u" [v])⁻¹, fun v => -1 * env "b" * (I.ext.fn "u" [v] * (I.root (-1 * I.ext.fn "u" [v] ^ 2) 2)⁻¹), _, fun v y z => ?_, hA, hψ, ?_, ?_, ?_, ?_, ?_⟩
  · beta_reduce
    try simp only [mul_inv]
    try ring
  rotate_right
  · clear hA hψ hφ hW
    intros
    beta_reduce
    generalize I.root (1 + -(-1 * I.ext.fn "u" [t] ^ 2)⁻¹) 2 = s at *
    generalize I.root (-1 * I.ext.fn "u" [t] ^ 2) 2 = q at *
    generalize I.fn .arcsinh (I.ext.fn "u" [t])⁻¹ = Y
    generalize I.ext.bind _ _ _ = W
    have w5 : I.ext.fn "u" [t] ^ 2 = -q ^ 2 := by linear_combination w2
    generalize I.ext.fn "u" [t] = u at *
    field_simp
    try simp only [w5]
    try ring
  all_goals
    intros
    repeat' apply And.intro
    all_goals first | assumption | tauto | ring1

/-- Off the branch cut of `√(-u²)`. -/
theorem rubi07_05_02UnreleasedRule036FunctionTimesLinearInArccschOfFunctionByPartsNonconstantFunction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_05_02UnreleasedRule036FunctionTimesLinearInArccschOfFunctionByPartsNonconstantFunction.heads rubi07_05_02UnreleasedRule036FunctionTimesLinearInArccschOfFunctionByPartsNonconstantFunction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_05_02UnreleasedRule036FunctionTimesLinearInArccschOfFunctionByPartsNonconstantFunction.heads, Heads.derivative, Heads.differentiable, Heads.nonconstant,
      Heads.nonconstantSymbol], fun E hE => ⟨branchCutsAreThin_arccsch_complex (by decide)
        (differentiableHeadHasItsMeaning_complex (by simp [rubi07_05_02UnreleasedRule036FunctionTimesLinearInArccschOfFunctionByPartsNonconstantFunction.heads]) hE) (nonconstantHeadHasItsMeaning_complex (by simp [rubi07_05_02UnreleasedRule036FunctionTimesLinearInArccschOfFunctionByPartsNonconstantFunction.heads]) hE) (defined_hyperbolic_vTimesInverseFunctionOfReciprocalU (.complexWithHeads E) (by decide) (by decide) (by decide)) fun _ h => List.mem_append_right _ h,
    rubi07_05_02UnreleasedRule036FunctionTimesLinearInArccschOfFunctionByPartsNonconstantFunction_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E) (.complex E)
      (derivativeHeadHasItsMeaning_complex (by simp [rubi07_05_02UnreleasedRule036FunctionTimesLinearInArccschOfFunctionByPartsNonconstantFunction.heads]) hE) (differentiableHeadHasItsMeaning_complex (by simp [rubi07_05_02UnreleasedRule036FunctionTimesLinearInArccschOfFunctionByPartsNonconstantFunction.heads]) hE) (nonconstantHeadHasItsMeaning_complex (by simp [rubi07_05_02UnreleasedRule036FunctionTimesLinearInArccschOfFunctionByPartsNonconstantFunction.heads]) hE)
      (fun _ h => definedWithPowers_and_neg_u_sq_root_defined_of_undefinedOnBranchCutsOf h) fun _ => evalWithPowers_undefinedOnBranchCutsOf _ _⟩⟩

/-- `√(1 + 1/y²) = √(1 + y²)/√(y²)` over ℝ. -/
theorem Section07_05_02.sqrt_one_add_inv_sq_real (E : HeadInterpretation ℝ) (y : ℝ) (h : y ≠ 0) : (FieldInterpretation.real.withHeadInterpretation E).root (1 + y⁻¹ ^ 2) 2 =
    (FieldInterpretation.real.withHeadInterpretation E).root (1 + y ^ 2) 2 * ((FieldInterpretation.real.withHeadInterpretation E).root (y ^ 2) 2)⁻¹ := by
  change √(1 + y⁻¹ ^ 2) = √(1 + y ^ 2) * (√(y ^ 2))⁻¹
  rw [← Real.sqrt_inv, ← Real.sqrt_mul (by positivity)]
  congr 1
  field_simp
  try ring

/-- `rubi07_05_02Rule034ArccschOfFunctionReduction` over ℝ, for a differentiable `u`: neither root of the printed result is ever real, and with the opposite signs under both
roots their product changes its sign. -/
def rubi07_05_02Rule034ArccschOfFunctionReductionRealForm : CalculusRule := {rubi07_05_02Rule034ArccschOfFunctionReduction with
  id := rubi07_05_02Rule034ArccschOfFunctionReduction.id ++ "RealForm"
  conditions := rubi07_05_02Rule034ArccschOfFunctionReduction.conditions ++ differentiabilityConditionsOnU (inverseFunctionOfReciprocalU .arcsinh)
  result := (.app2 .add (.app2 .mul (.var "x") (.app1 .arcsinh (.pow (.fn "u" (.args [(.var "x")])) (.int (-1))))) (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .root (.pow (.fn "u" (.args [(.var "x")])) (.int 2)) (.int 2)) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.var "x") (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.pow (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app2 .root (.app2 .add (.int 1) (.pow (.fn "u" (.args [(.var "x")])) (.int 2))) (.int 2))) (.int (-1)))))]}

/-- The heads `rubi07_05_02Rule034ArccschOfFunctionReductionRealForm` uses. -/
noncomputable def rubi07_05_02Rule034ArccschOfFunctionReductionRealForm.heads : List HeadSemantics := [OSR.Heads.derivative, OSR.Heads.differentiable]

theorem rubi07_05_02Rule034ArccschOfFunctionReductionRealForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_05_02Rule034ArccschOfFunctionReductionRealForm.heads rubi07_05_02Rule034ArccschOfFunctionReductionRealForm .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi07_05_02Rule034ArccschOfFunctionReductionRealForm.heads, Heads.derivative, Heads.differentiable], fun E hE => ?_⟩
  have rd := derivativeHeadHasItsMeaning_real (by simp [rubi07_05_02Rule034ArccschOfFunctionReductionRealForm.heads]) hE
  have dd := differentiableHeadHasItsMeaning_real (by simp [rubi07_05_02Rule034ArccschOfFunctionReductionRealForm.heads]) hE
  have L := InterpretationLaws.realWithHeads E
  have R := ReciprocalRoots.real E
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  replace hc := L.conditionHoldsWithPowers_of_allConditionsHold hc
  replace hF := hF.mono fun v hv => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hv
  have hu := hF.mono fun v hv => hyperbolic_inverseFunctionOfReciprocalU_facts (f := .arcsinh) L (by decide) ((definedWithPowers_of_containsSubterm _ (by decide)).1 hv)
  have ht := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hF.self_of_nhds
  have D := eventually_differentiableAt_of_conditions_on_u L.pow dd (fun c h => hc c (List.mem_append_right _ h)) (hu.mono fun _ h => h.1) (hF.mono fun v hv => defined_hyperbolic_inverseFunctionOfReciprocalU L (by decide) (by decide) env v hv)
  obtain ⟨m1, m2⟩ := rd.derivative_head_defined_and_eq_at (hu.mono fun _ h => h.1) D.self_of_nhds
  obtain ⟨m3, m4⟩ := m1
  obtain ⟨u1, u0, hf⟩ := hu.self_of_nhds
  have k0 : SquareRootDefinedAndNonzero (FieldInterpretation.real.withHeadInterpretation E) ((FieldInterpretation.real.withHeadInterpretation E).ext.fn "u" [t] ^ 2) := squareRootDefinedAndNonzero_real_iff_pos.2 (by positivity)
  have k1 : SquareRootDefinedAndNonzero (FieldInterpretation.real.withHeadInterpretation E) (1 + (FieldInterpretation.real.withHeadInterpretation E).ext.fn "u" [t] ^ 2) := squareRootDefinedAndNonzero_real_iff_pos.2 (by positivity)
  have hφ := L.hasDerivAt_div_sqrt_sq_eq_zero m2 k0
  have hW : HasDerivAt (fun v => (FieldInterpretation.real.withHeadInterpretation E).fn .arcsinh ((FieldInterpretation.real.withHeadInterpretation E).ext.fn "u" [v])⁻¹) _ t := ((InverseFunctionDerivativeLaws.real_with_heads E).arcsinh _ hf).comp t (m2.fun_inv u0)
  rw [Section07_05_02.sqrt_one_add_inv_sq_real E _ u0] at hW
  have w0 := R.ne _ k0
  have w1 := R.ne _ k1
  have w2 := R.sq _ k0
  have w3 : ¬(FieldInterpretation.real.withHeadInterpretation E).ext.fn "u" [t] * (FieldInterpretation.real.withHeadInterpretation E).root (1 + (FieldInterpretation.real.withHeadInterpretation E).ext.fn "u" [t] ^ 2) 2 = 0 := mul_ne_zero u0 w1
  have w4 := k0.1
  have w6 := k1.1
  simp only [rubi07_05_02Rule034ArccschOfFunctionReductionRealForm, rubi07_05_02Rule034ArccschOfFunctionReduction] at ht ⊢
  read_rule at ht ⊢
  have hA := (hasDerivAt_id' t).fun_mul hW
  have hψ := hφ
  refine ⟨fun v => v * (FieldInterpretation.real.withHeadInterpretation E).fn .arcsinh ((FieldInterpretation.real.withHeadInterpretation E).ext.fn "u" [v])⁻¹, fun v => ((FieldInterpretation.real.withHeadInterpretation E).ext.fn "u" [v] * ((FieldInterpretation.real.withHeadInterpretation E).root ((FieldInterpretation.real.withHeadInterpretation E).ext.fn "u" [v] ^ 2) 2)⁻¹), _, fun v z => ?_, hA, hψ, ?_, ?_, ?_⟩
  · beta_reduce
    try simp only [mul_inv]
    try ring
  rotate_right
  · clear hA hψ hφ hW
    beta_reduce
    generalize (FieldInterpretation.real.withHeadInterpretation E).root (1 + (FieldInterpretation.real.withHeadInterpretation E).ext.fn "u" [t] ^ 2) 2 = s at *
    generalize (FieldInterpretation.real.withHeadInterpretation E).root ((FieldInterpretation.real.withHeadInterpretation E).ext.fn "u" [t] ^ 2) 2 = q at *
    generalize (FieldInterpretation.real.withHeadInterpretation E).fn .arcsinh ((FieldInterpretation.real.withHeadInterpretation E).ext.fn "u" [t])⁻¹ = Y
    generalize (FieldInterpretation.real.withHeadInterpretation E).ext.bind _ _ _ = W
    have w5 : (FieldInterpretation.real.withHeadInterpretation E).ext.fn "u" [t] ^ 2 = q ^ 2 := w2.symm
    generalize (FieldInterpretation.real.withHeadInterpretation E).ext.fn "u" [t] = u at *
    field_simp
    try simp only [w5]
    try ring
  all_goals
    repeat' first | assumption | apply And.intro
    all_goals first | assumption | tauto | ring1

/-- `rubi07_05_02Rule036LinearPowerTimesLinearInArccschOfFunctionReduction` over ℝ, for a differentiable `u`: neither root of the printed result is ever real, and with the opposite signs under both
roots their product changes its sign. -/
def rubi07_05_02Rule036LinearPowerTimesLinearInArccschOfFunctionReductionRealForm : CalculusRule := {rubi07_05_02Rule036LinearPowerTimesLinearInArccschOfFunctionReduction with
  id := rubi07_05_02Rule036LinearPowerTimesLinearInArccschOfFunctionReduction.id ++ "RealForm"
  conditions := rubi07_05_02Rule036LinearPowerTimesLinearInArccschOfFunctionReduction.conditions ++ differentiabilityConditionsOnU (inverseFunctionOfReciprocalU .arcsinh)
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.pow (.fn "u" (.args [(.var "x")])) (.int (-1))))))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.fn "u" (.args [(.var "x")]))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.app2 .root (.pow (.fn "u" (.args [(.var "x")])) (.int 2)) (.int 2))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.pow (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app2 .root (.app2 .add (.int 1) (.pow (.fn "u" (.args [(.var "x")])) (.int 2))) (.int 2))) (.int (-1)))))]}

/-- The heads `rubi07_05_02Rule036LinearPowerTimesLinearInArccschOfFunctionReductionRealForm` uses. -/
noncomputable def rubi07_05_02Rule036LinearPowerTimesLinearInArccschOfFunctionReductionRealForm.heads : List HeadSemantics := [OSR.Heads.derivative, OSR.Heads.differentiable]

theorem rubi07_05_02Rule036LinearPowerTimesLinearInArccschOfFunctionReductionRealForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_05_02Rule036LinearPowerTimesLinearInArccschOfFunctionReductionRealForm.heads rubi07_05_02Rule036LinearPowerTimesLinearInArccschOfFunctionReductionRealForm .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi07_05_02Rule036LinearPowerTimesLinearInArccschOfFunctionReductionRealForm.heads, Heads.derivative, Heads.differentiable], fun E hE => ?_⟩
  have rd := derivativeHeadHasItsMeaning_real (by simp [rubi07_05_02Rule036LinearPowerTimesLinearInArccschOfFunctionReductionRealForm.heads]) hE
  have dd := differentiableHeadHasItsMeaning_real (by simp [rubi07_05_02Rule036LinearPowerTimesLinearInArccschOfFunctionReductionRealForm.heads]) hE
  have L := InterpretationLaws.realWithHeads E
  have R := ReciprocalRoots.real E
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  replace hc := L.conditionHoldsWithPowers_of_allConditionsHold hc
  replace hF := hF.mono fun v hv => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hv
  have hu := hF.mono fun v hv => hyperbolic_inverseFunctionOfReciprocalU_facts (f := .arcsinh) L (by decide) ((definedWithPowers_of_containsSubterm _ (by decide)).1 hv)
  have ht := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hF.self_of_nhds
  have D := eventually_differentiableAt_of_conditions_on_u L.pow dd (fun c h => hc c (List.mem_append_right _ h)) (hu.mono fun _ h => h.1) (hF.mono fun v hv => defined_hyperbolic_inverseFunctionOfReciprocalU L (by decide) (by decide) env v hv)
  obtain ⟨m1, m2⟩ := rd.derivative_head_defined_and_eq_at (hu.mono fun _ h => h.1) D.self_of_nhds
  obtain ⟨m3, m4⟩ := m1
  obtain ⟨u1, u0, hf⟩ := hu.self_of_nhds
  have k0 : SquareRootDefinedAndNonzero (FieldInterpretation.real.withHeadInterpretation E) ((FieldInterpretation.real.withHeadInterpretation E).ext.fn "u" [t] ^ 2) := squareRootDefinedAndNonzero_real_iff_pos.2 (by positivity)
  have k1 : SquareRootDefinedAndNonzero (FieldInterpretation.real.withHeadInterpretation E) (1 + (FieldInterpretation.real.withHeadInterpretation E).ext.fn "u" [t] ^ 2) := squareRootDefinedAndNonzero_real_iff_pos.2 (by positivity)
  have hφ := L.hasDerivAt_div_sqrt_sq_eq_zero m2 k0
  have hW : HasDerivAt (fun v => (FieldInterpretation.real.withHeadInterpretation E).fn .arcsinh ((FieldInterpretation.real.withHeadInterpretation E).ext.fn "u" [v])⁻¹) _ t := ((InverseFunctionDerivativeLaws.real_with_heads E).arcsinh _ hf).comp t (m2.fun_inv u0)
  rw [Section07_05_02.sqrt_one_add_inv_sq_real E _ u0] at hW
  have w0 := R.ne _ k0
  have w1 := R.ne _ k1
  have w2 := R.sq _ k0
  have w3 : ¬(FieldInterpretation.real.withHeadInterpretation E).ext.fn "u" [t] * (FieldInterpretation.real.withHeadInterpretation E).root (1 + (FieldInterpretation.real.withHeadInterpretation E).ext.fn "u" [t] ^ 2) 2 = 0 := mul_ne_zero u0 w1
  have w4 := k0.1
  have w6 := k1.1
  simp only [rubi07_05_02Rule036LinearPowerTimesLinearInArccschOfFunctionReductionRealForm, rubi07_05_02Rule036LinearPowerTimesLinearInArccschOfFunctionReduction] at ht ⊢
  read_rule at ht ⊢
  have hU : (PowerExtension.realWithHeads E).powDefined (env "c" + env "d" * t) (env "m") := by first | exact ht.1 | tauto
  obtain ⟨p1, d0⟩ : env "m" + 1 ≠ 0 ∧ env "d" ≠ 0 := by
    have h1 := hc _ List.mem_cons_self
    have h2 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
    simp only [ConditionHoldsWithPowers, evalWithPowers, Int.cast_neg, Int.cast_one, Int.cast_zero, ne_eq] at h1 h2
    exact ⟨fun h => h1.2.2 (by linear_combination h), h2.2.2⟩
  obtain ⟨d1, e1⟩ := L.pow_succ_exponent hU
  have dU : HasDerivAt (fun v => env "c" + env "d" * v) (env "d") t := by
    simpa using ((hasDerivAt_id' t).const_mul (env "d")).const_add (env "c")
  have q6 : ¬env "d" * (env "m" + 1) = 0 := mul_ne_zero d0 p1
  have q7 : ¬env "d" * (env "m" + 1) * (FieldInterpretation.real.withHeadInterpretation E).root ((FieldInterpretation.real.withHeadInterpretation E).ext.fn "u" [t] ^ 2) 2 = 0 := mul_ne_zero q6 w0
  have hA := ((L.hasDerivAt_pow_comp dU (.inr d1)).fun_mul ((hW.const_mul (env "b")).const_add (env "a"))).mul_const (env "d" * (env "m" + 1))⁻¹
  have hψ := (hφ.const_mul (env "b" * (env "d" * (env "m" + 1))⁻¹)).congr_deriv (mul_zero _)
  refine ⟨fun v => (PowerExtension.realWithHeads E).pow (env "c" + env "d" * v) (env "m" + 1) * (env "a" + env "b" * (FieldInterpretation.real.withHeadInterpretation E).fn .arcsinh ((FieldInterpretation.real.withHeadInterpretation E).ext.fn "u" [v])⁻¹) * (env "d" * (env "m" + 1))⁻¹, fun v => env "b" * (env "d" * (env "m" + 1))⁻¹ * ((FieldInterpretation.real.withHeadInterpretation E).ext.fn "u" [v] * ((FieldInterpretation.real.withHeadInterpretation E).root ((FieldInterpretation.real.withHeadInterpretation E).ext.fn "u" [v] ^ 2) 2)⁻¹), _, fun v z => ?_, hA, hψ, ?_, ?_, ?_⟩
  · beta_reduce
    try simp only [mul_inv]
    try ring
  rotate_right
  · clear hA hψ hφ hW
    beta_reduce
    rw [show env "m" + 1 + -1 = env "m" by ring, e1]
    generalize (PowerExtension.realWithHeads E).pow (env "c" + env "d" * t) (env "m") = X
    generalize env "c" + env "d" * t = Z
    generalize env "m" + 1 = p at *
    generalize (FieldInterpretation.real.withHeadInterpretation E).root (1 + (FieldInterpretation.real.withHeadInterpretation E).ext.fn "u" [t] ^ 2) 2 = s at *
    generalize (FieldInterpretation.real.withHeadInterpretation E).root ((FieldInterpretation.real.withHeadInterpretation E).ext.fn "u" [t] ^ 2) 2 = q at *
    generalize (FieldInterpretation.real.withHeadInterpretation E).fn .arcsinh ((FieldInterpretation.real.withHeadInterpretation E).ext.fn "u" [t])⁻¹ = Y
    generalize (FieldInterpretation.real.withHeadInterpretation E).ext.bind _ _ _ = W
    have w5 : (FieldInterpretation.real.withHeadInterpretation E).ext.fn "u" [t] ^ 2 = q ^ 2 := w2.symm
    generalize (FieldInterpretation.real.withHeadInterpretation E).ext.fn "u" [t] = u at *
    field_simp
    try simp only [w5]
    try ring
  all_goals
    repeat' first | assumption | apply And.intro
    all_goals first | assumption | tauto | ring1

/-- `rubi07_05_02Rule038FunctionTimesLinearInArccschOfFunctionByParts` over ℝ, for a differentiable `u`: neither root of the printed result is ever real, and with the opposite signs under both
roots their product changes its sign. -/
def rubi07_05_02Rule038FunctionTimesLinearInArccschOfFunctionByPartsRealForm : CalculusRule := {rubi07_05_02Rule038FunctionTimesLinearInArccschOfFunctionByParts with
  id := rubi07_05_02Rule038FunctionTimesLinearInArccschOfFunctionByParts.id ++ "RealForm"
  conditions := rubi07_05_02Rule038FunctionTimesLinearInArccschOfFunctionByParts.conditions ++ differentiabilityConditionsOnU (vTimesInverseFunctionOfReciprocalU .arcsinh)
  result := (.app2 .add (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.pow (.fn "u" (.args [(.var "x")])) (.int (-1)))))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.fn "u" (.args [(.var "x")]))) (.pow (.app2 .root (.pow (.fn "u" (.args [(.var "x")])) (.int 2)) (.int 2)) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.fn "v" (.args [(.var "x")]))),
    ("I2", (.app2 .mul (.app2 .mul (.var "I1") (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.pow (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app2 .root (.app2 .add (.int 1) (.pow (.fn "u" (.args [(.var "x")])) (.int 2))) (.int 2))) (.int (-1)))))]}

/-- The heads `rubi07_05_02Rule038FunctionTimesLinearInArccschOfFunctionByPartsRealForm` uses. -/
noncomputable def rubi07_05_02Rule038FunctionTimesLinearInArccschOfFunctionByPartsRealForm.heads : List HeadSemantics := [OSR.Heads.derivative, OSR.Heads.differentiable]

theorem rubi07_05_02Rule038FunctionTimesLinearInArccschOfFunctionByPartsRealForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_05_02Rule038FunctionTimesLinearInArccschOfFunctionByPartsRealForm.heads rubi07_05_02Rule038FunctionTimesLinearInArccschOfFunctionByPartsRealForm .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi07_05_02Rule038FunctionTimesLinearInArccschOfFunctionByPartsRealForm.heads, Heads.derivative, Heads.differentiable], fun E hE => ?_⟩
  have rd := derivativeHeadHasItsMeaning_real (by simp [rubi07_05_02Rule038FunctionTimesLinearInArccschOfFunctionByPartsRealForm.heads]) hE
  have dd := differentiableHeadHasItsMeaning_real (by simp [rubi07_05_02Rule038FunctionTimesLinearInArccschOfFunctionByPartsRealForm.heads]) hE
  have L := InterpretationLaws.realWithHeads E
  have R := ReciprocalRoots.real E
  refine L.shared_integral_reduction_holds_of_linear_result fun env hc t hF => ?_
  replace hc := L.conditionHoldsWithPowers_of_allConditionsHold hc
  replace hF := hF.mono fun v hv => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hv
  have hu := hF.mono fun v hv => hyperbolic_inverseFunctionOfReciprocalU_facts (f := .arcsinh) L (by decide) ((definedWithPowers_of_containsSubterm _ (by decide)).1 hv)
  have ht := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hF.self_of_nhds
  have D := eventually_differentiableAt_of_conditions_on_u L.pow dd (fun c h => hc c (List.mem_append_right _ h)) (hu.mono fun _ h => h.1) (hF.mono fun v hv => defined_hyperbolic_vTimesInverseFunctionOfReciprocalU L (by decide) (by decide) (by decide) env v hv)
  obtain ⟨m1, m2⟩ := rd.derivative_head_defined_and_eq_at (hu.mono fun _ h => h.1) D.self_of_nhds
  obtain ⟨m3, m4⟩ := m1
  obtain ⟨u1, u0, hf⟩ := hu.self_of_nhds
  have k0 : SquareRootDefinedAndNonzero (FieldInterpretation.real.withHeadInterpretation E) ((FieldInterpretation.real.withHeadInterpretation E).ext.fn "u" [t] ^ 2) := squareRootDefinedAndNonzero_real_iff_pos.2 (by positivity)
  have k1 : SquareRootDefinedAndNonzero (FieldInterpretation.real.withHeadInterpretation E) (1 + (FieldInterpretation.real.withHeadInterpretation E).ext.fn "u" [t] ^ 2) := squareRootDefinedAndNonzero_real_iff_pos.2 (by positivity)
  have hφ := L.hasDerivAt_div_sqrt_sq_eq_zero m2 k0
  have hW : HasDerivAt (fun v => (FieldInterpretation.real.withHeadInterpretation E).fn .arcsinh ((FieldInterpretation.real.withHeadInterpretation E).ext.fn "u" [v])⁻¹) _ t := ((InverseFunctionDerivativeLaws.real_with_heads E).arcsinh _ hf).comp t (m2.fun_inv u0)
  rw [Section07_05_02.sqrt_one_add_inv_sq_real E _ u0] at hW
  have w0 := R.ne _ k0
  have w1 := R.ne _ k1
  have w2 := R.sq _ k0
  have w3 : ¬(FieldInterpretation.real.withHeadInterpretation E).ext.fn "u" [t] * (FieldInterpretation.real.withHeadInterpretation E).root (1 + (FieldInterpretation.real.withHeadInterpretation E).ext.fn "u" [t] ^ 2) 2 = 0 := mul_ne_zero u0 w1
  have w4 := k0.1
  have w6 := k1.1
  simp only [rubi07_05_02Rule038FunctionTimesLinearInArccschOfFunctionByPartsRealForm, rubi07_05_02Rule038FunctionTimesLinearInArccschOfFunctionByParts] at ht ⊢
  read_rule at ht ⊢
  have hA := (hW.const_mul (env "b")).const_add (env "a")
  have hψ := (hφ.const_mul (env "b")).congr_deriv (mul_zero _)
  refine ⟨fun v => env "a" + env "b" * (FieldInterpretation.real.withHeadInterpretation E).fn .arcsinh ((FieldInterpretation.real.withHeadInterpretation E).ext.fn "u" [v])⁻¹, fun v => env "b" * ((FieldInterpretation.real.withHeadInterpretation E).ext.fn "u" [v] * ((FieldInterpretation.real.withHeadInterpretation E).root ((FieldInterpretation.real.withHeadInterpretation E).ext.fn "u" [v] ^ 2) 2)⁻¹), _, fun v y z => ?_, hA, hψ, ?_, ?_, ?_, ?_, ?_⟩
  · beta_reduce
    try simp only [mul_inv]
    try ring
  rotate_right
  · clear hA hψ hφ hW
    intros
    beta_reduce
    generalize (FieldInterpretation.real.withHeadInterpretation E).root (1 + (FieldInterpretation.real.withHeadInterpretation E).ext.fn "u" [t] ^ 2) 2 = s at *
    generalize (FieldInterpretation.real.withHeadInterpretation E).root ((FieldInterpretation.real.withHeadInterpretation E).ext.fn "u" [t] ^ 2) 2 = q at *
    generalize (FieldInterpretation.real.withHeadInterpretation E).fn .arcsinh ((FieldInterpretation.real.withHeadInterpretation E).ext.fn "u" [t])⁻¹ = Y
    generalize (FieldInterpretation.real.withHeadInterpretation E).ext.bind _ _ _ = W
    have w5 : (FieldInterpretation.real.withHeadInterpretation E).ext.fn "u" [t] ^ 2 = q ^ 2 := w2.symm
    generalize (FieldInterpretation.real.withHeadInterpretation E).ext.fn "u" [t] = u at *
    field_simp
    try simp only [w5]
    try ring
  all_goals
    intros
    repeat' first | assumption | apply And.intro
    all_goals first | assumption | tauto | ring1

/-- `rubi07_05_02UnreleasedRule036FunctionTimesLinearInArccschOfFunctionByParts` over ℝ, for a differentiable `u`: neither root of the printed result is ever real, and with the opposite signs under both
roots their product changes its sign. -/
def rubi07_05_02UnreleasedRule036FunctionTimesLinearInArccschOfFunctionByPartsRealForm : CalculusRule := {rubi07_05_02UnreleasedRule036FunctionTimesLinearInArccschOfFunctionByParts with
  id := rubi07_05_02UnreleasedRule036FunctionTimesLinearInArccschOfFunctionByParts.id ++ "RealForm"
  conditions := rubi07_05_02UnreleasedRule036FunctionTimesLinearInArccschOfFunctionByParts.conditions ++ differentiabilityConditionsOnU (vTimesInverseFunctionOfReciprocalU .arcsinh)
  result := (.app2 .add (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.pow (.fn "u" (.args [(.var "x")])) (.int (-1)))))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.fn "u" (.args [(.var "x")]))) (.pow (.app2 .root (.pow (.fn "u" (.args [(.var "x")])) (.int 2)) (.int 2)) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.fn "v" (.args [(.var "x")]))),
    ("I2", (.app2 .mul (.app2 .mul (.var "I1") (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.pow (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app2 .root (.app2 .add (.int 1) (.pow (.fn "u" (.args [(.var "x")])) (.int 2))) (.int 2))) (.int (-1)))))]}

/-- The heads `rubi07_05_02UnreleasedRule036FunctionTimesLinearInArccschOfFunctionByPartsRealForm` uses. -/
noncomputable def rubi07_05_02UnreleasedRule036FunctionTimesLinearInArccschOfFunctionByPartsRealForm.heads : List HeadSemantics := [OSR.Heads.derivative, OSR.Heads.differentiable]

theorem rubi07_05_02UnreleasedRule036FunctionTimesLinearInArccschOfFunctionByPartsRealForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_05_02UnreleasedRule036FunctionTimesLinearInArccschOfFunctionByPartsRealForm.heads rubi07_05_02UnreleasedRule036FunctionTimesLinearInArccschOfFunctionByPartsRealForm .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi07_05_02UnreleasedRule036FunctionTimesLinearInArccschOfFunctionByPartsRealForm.heads, Heads.derivative, Heads.differentiable], fun E hE => ?_⟩
  have rd := derivativeHeadHasItsMeaning_real (by simp [rubi07_05_02UnreleasedRule036FunctionTimesLinearInArccschOfFunctionByPartsRealForm.heads]) hE
  have dd := differentiableHeadHasItsMeaning_real (by simp [rubi07_05_02UnreleasedRule036FunctionTimesLinearInArccschOfFunctionByPartsRealForm.heads]) hE
  have L := InterpretationLaws.realWithHeads E
  have R := ReciprocalRoots.real E
  refine L.shared_integral_reduction_holds_of_linear_result fun env hc t hF => ?_
  replace hc := L.conditionHoldsWithPowers_of_allConditionsHold hc
  replace hF := hF.mono fun v hv => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hv
  have hu := hF.mono fun v hv => hyperbolic_inverseFunctionOfReciprocalU_facts (f := .arcsinh) L (by decide) ((definedWithPowers_of_containsSubterm _ (by decide)).1 hv)
  have ht := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hF.self_of_nhds
  have D := eventually_differentiableAt_of_conditions_on_u L.pow dd (fun c h => hc c (List.mem_append_right _ h)) (hu.mono fun _ h => h.1) (hF.mono fun v hv => defined_hyperbolic_vTimesInverseFunctionOfReciprocalU L (by decide) (by decide) (by decide) env v hv)
  obtain ⟨m1, m2⟩ := rd.derivative_head_defined_and_eq_at (hu.mono fun _ h => h.1) D.self_of_nhds
  obtain ⟨m3, m4⟩ := m1
  obtain ⟨u1, u0, hf⟩ := hu.self_of_nhds
  have k0 : SquareRootDefinedAndNonzero (FieldInterpretation.real.withHeadInterpretation E) ((FieldInterpretation.real.withHeadInterpretation E).ext.fn "u" [t] ^ 2) := squareRootDefinedAndNonzero_real_iff_pos.2 (by positivity)
  have k1 : SquareRootDefinedAndNonzero (FieldInterpretation.real.withHeadInterpretation E) (1 + (FieldInterpretation.real.withHeadInterpretation E).ext.fn "u" [t] ^ 2) := squareRootDefinedAndNonzero_real_iff_pos.2 (by positivity)
  have hφ := L.hasDerivAt_div_sqrt_sq_eq_zero m2 k0
  have hW : HasDerivAt (fun v => (FieldInterpretation.real.withHeadInterpretation E).fn .arcsinh ((FieldInterpretation.real.withHeadInterpretation E).ext.fn "u" [v])⁻¹) _ t := ((InverseFunctionDerivativeLaws.real_with_heads E).arcsinh _ hf).comp t (m2.fun_inv u0)
  rw [Section07_05_02.sqrt_one_add_inv_sq_real E _ u0] at hW
  have w0 := R.ne _ k0
  have w1 := R.ne _ k1
  have w2 := R.sq _ k0
  have w3 : ¬(FieldInterpretation.real.withHeadInterpretation E).ext.fn "u" [t] * (FieldInterpretation.real.withHeadInterpretation E).root (1 + (FieldInterpretation.real.withHeadInterpretation E).ext.fn "u" [t] ^ 2) 2 = 0 := mul_ne_zero u0 w1
  have w4 := k0.1
  have w6 := k1.1
  simp only [rubi07_05_02UnreleasedRule036FunctionTimesLinearInArccschOfFunctionByPartsRealForm, rubi07_05_02UnreleasedRule036FunctionTimesLinearInArccschOfFunctionByParts] at ht ⊢
  read_rule at ht ⊢
  have hA := (hW.const_mul (env "b")).const_add (env "a")
  have hψ := (hφ.const_mul (env "b")).congr_deriv (mul_zero _)
  refine ⟨fun v => env "a" + env "b" * (FieldInterpretation.real.withHeadInterpretation E).fn .arcsinh ((FieldInterpretation.real.withHeadInterpretation E).ext.fn "u" [v])⁻¹, fun v => env "b" * ((FieldInterpretation.real.withHeadInterpretation E).ext.fn "u" [v] * ((FieldInterpretation.real.withHeadInterpretation E).root ((FieldInterpretation.real.withHeadInterpretation E).ext.fn "u" [v] ^ 2) 2)⁻¹), _, fun v y z => ?_, hA, hψ, ?_, ?_, ?_, ?_, ?_⟩
  · beta_reduce
    try simp only [mul_inv]
    try ring
  rotate_right
  · clear hA hψ hφ hW
    intros
    beta_reduce
    generalize (FieldInterpretation.real.withHeadInterpretation E).root (1 + (FieldInterpretation.real.withHeadInterpretation E).ext.fn "u" [t] ^ 2) 2 = s at *
    generalize (FieldInterpretation.real.withHeadInterpretation E).root ((FieldInterpretation.real.withHeadInterpretation E).ext.fn "u" [t] ^ 2) 2 = q at *
    generalize (FieldInterpretation.real.withHeadInterpretation E).fn .arcsinh ((FieldInterpretation.real.withHeadInterpretation E).ext.fn "u" [t])⁻¹ = Y
    generalize (FieldInterpretation.real.withHeadInterpretation E).ext.bind _ _ _ = W
    have w5 : (FieldInterpretation.real.withHeadInterpretation E).ext.fn "u" [t] ^ 2 = q ^ 2 := w2.symm
    generalize (FieldInterpretation.real.withHeadInterpretation E).ext.fn "u" [t] = u at *
    field_simp
    try simp only [w5]
    try ring
  all_goals
    intros
    repeat' first | assumption | apply And.intro
    all_goals first | assumption | tauto | ring1

end OSR.Rubi
