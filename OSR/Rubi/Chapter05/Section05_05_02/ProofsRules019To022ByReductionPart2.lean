module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_05_02.StatedRules019To022
public import OSR.Toolkit.InverseSecantFunctions
public import OSR.Toolkit.OffCutThin
public import OSR.Toolkit.ReciprocalRoots
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionTwoIntegrals
import OSR.Toolkit.SubstitutionPowers

@[expose] public section
noncomputable section

/-! # Rubi section 5.5.2: integration by parts of the inverse secant of a function

`u` is differentiable and constant on no interval, `Toolkit/InverseSecantFunctions.lean`. -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- `rubi05_05_02Rule019ArcsecOfFunctionReduction` for a differentiable `u` that is constant on no interval, off the points with `u² = 1` over ℝ
and off the branch cut of `√(u²)` over ℂ. -/
def rubi05_05_02Rule019ArcsecOfFunctionReductionNonconstantFunction : CalculusRule := {rubi05_05_02Rule019ArcsecOfFunctionReduction with
  id := rubi05_05_02Rule019ArcsecOfFunctionReduction.id ++ "NonconstantFunction"
  conditions := rubi05_05_02Rule019ArcsecOfFunctionReduction.conditions ++ innerFunctionConditions (inverseFunctionOfReciprocalU .arccos)
  offCutReal := [uSquaredMinusOne]
  offCutComplex := [uSquared]}

noncomputable def rubi05_05_02Rule019ArcsecOfFunctionReductionNonconstantFunction.heads : List HeadSemantics := [OSR.Heads.derivative,
    OSR.Heads.differentiable, OSR.Heads.nonconstant]

theorem rubi05_05_02Rule019ArcsecOfFunctionReductionNonconstantFunction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (R : ReciprocalRoots I)
    (rd : DerivativeHeadHasItsMeaning I) (dd : DifferentiableHeadHasItsMeaning I) (dn : NonconstantHeadHasItsMeaning I) {F : Expr}
    (hD : ∀ env, DefinedWithPowers I P env F → DefinedWithPowers I P env rubi05_05_02Rule019ArcsecOfFunctionReductionNonconstantFunction.body ∧
      (I.ext.fn "u" [env "x"] ≠ 0 → SquareRootDefinedAndNonzero I (I.ext.fn "u" [env "x"] ^ 2) ∧ 1 - (I.ext.fn "u" [env "x"])⁻¹ ^ 2 ≠ 0))
    (hV : ∀ env, evalWithPowers I P env F = evalWithPowers I P env rubi05_05_02Rule019ArcsecOfFunctionReductionNonconstantFunction.body) :
    ReductionHoldsForAllExponents I P "x" rubi05_05_02Rule019ArcsecOfFunctionReductionNonconstantFunction.conditions F rubi05_05_02Rule019ArcsecOfFunctionReductionNonconstantFunction.result rubi05_05_02Rule019ArcsecOfFunctionReductionNonconstantFunction.integrals := by
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  replace hc := L.conditionHoldsWithPowers_of_allConditionsHold hc
  have hS := (hD _ ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hF.self_of_nhds)).2
  replace hF := hF.mono fun v hv => (hD _ ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hv)).1
  have hu := hF.mono fun v hv => trigonometric_inverseFunctionOfReciprocalU_facts (f := .arccos) L (by decide) ((definedWithPowers_of_containsSubterm _ (by decide)).1 hv)
  have ht := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hF.self_of_nhds
  rw [← (L.evalWithPowers_eq_exprValue_and_defined_iff _ F).1, hV, (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
  simp only [Function.update_self] at hS
  obtain ⟨D, N⟩ := differentiableAt_and_not_eventually_const_of_conditions L.pow dd dn (fun c h => hc c (List.mem_append_right _ h)) (hu.mono fun _ h => h.1) (hF.mono fun v hv => defined_trigonometric_inverseFunctionOfReciprocalU L (by decide) (by decide) env v hv)
  obtain ⟨m1, m2⟩ := rd.derivative_head_defined_and_eq_at (hu.mono fun _ h => h.1) D.self_of_nhds
  obtain ⟨m3, m4⟩ := m1
  obtain ⟨u1, u0, hf⟩ := hu.self_of_nhds
  obtain ⟨k0, z0⟩ := hS u0
  obtain ⟨s0, hW⟩ := ic.hasDerivAt_arccos_reciprocal_of_ne_zero m2 u0 hf z0
  have hφ := L.hasDerivAt_div_sqrt_sq_eq_zero m2 k0
  have z1 : 1 - (I.ext.fn "u" [t])⁻¹ ^ 2 = 1 + -(I.ext.fn "u" [t] ^ 2)⁻¹ := by rw [inv_pow, sub_eq_add_neg]
  have k1 : SquareRootDefinedAndNonzero I (1 + -(I.ext.fn "u" [t] ^ 2)⁻¹) :=
    z1 ▸ ⟨ic.arcsin_root _ ((ic.arccos_iff _).1 hf), z0⟩
  obtain ⟨k2, k3⟩ := R.root_sub_one_eq_root_mul_root_one_sub_inv k0 k1
  have v0 : I.ext.fn "u" [t] ^ 2 + -1 * 1 = I.ext.fn "u" [t] ^ 2 + -1 := by ring
  have w0 := R.ne _ k0
  have w1 := R.ne _ k1
  have w2 := R.sq _ k0
  have w3 : ¬I.ext.fn "u" [t] * (I.root (I.ext.fn "u" [t] ^ 2) 2 * I.root (1 + -(I.ext.fn "u" [t] ^ 2)⁻¹) 2) = 0 :=
    mul_ne_zero u0 (mul_ne_zero w0 w1)
  have w4 := k0.1
  have w6 := k2.1
  rw [z1] at hW
  simp only [rubi05_05_02Rule019ArcsecOfFunctionReductionNonconstantFunction, rubi05_05_02Rule019ArcsecOfFunctionReduction] at ht ⊢
  read_rule at ht ⊢
  have hA := (hasDerivAt_id' t).fun_mul hW
  have hψ : HasDerivAt (fun v => -1 * (I.ext.fn "u" [v] * (I.root (I.ext.fn "u" [v] ^ 2) 2)⁻¹)) 0 t := (hφ.const_mul (-1)).congr_deriv (mul_zero _)
  simp only [v0, k3]
  refine ⟨fun v => v * I.fn .arccos (I.ext.fn "u" [v])⁻¹, fun v => -1 * (I.ext.fn "u" [v] * (I.root (I.ext.fn "u" [v] ^ 2) 2)⁻¹), _, fun v z => ?_, hA, hψ, ?_, ?_, ?_⟩
  · beta_reduce
    try simp only [mul_inv]
    try ring
  rotate_right
  · clear hA hψ hφ hW
    beta_reduce
    generalize I.root (1 + -(I.ext.fn "u" [t] ^ 2)⁻¹) 2 = s at *
    generalize I.root (I.ext.fn "u" [t] ^ 2) 2 = q at *
    generalize I.fn .arccos (I.ext.fn "u" [t])⁻¹ = Y
    rw [← w2]
    field_simp
    try ring
  all_goals
    repeat' apply And.intro
    all_goals tauto

theorem rubi05_05_02Rule019ArcsecOfFunctionReductionNonconstantFunction_branch_cuts_thin_real_of_admits {E : HeadInterpretation ℝ} (hE : E.Admits HeadSemantics.real rubi05_05_02Rule019ArcsecOfFunctionReductionNonconstantFunction.heads) :
    BranchCutsAreThin (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) "x" rubi05_05_02Rule019ArcsecOfFunctionReductionNonconstantFunction.conditions rubi05_05_02Rule019ArcsecOfFunctionReductionNonconstantFunction.body [uSquaredMinusOne] :=
  branchCutsAreThin_inverseFunctionOfReciprocalU_real (f := .arccos) (by decide) (by decide) (differentiableHeadHasItsMeaning_real (by simp [rubi05_05_02Rule019ArcsecOfFunctionReductionNonconstantFunction.heads]) hE) (nonconstantHeadHasItsMeaning_real (by simp [rubi05_05_02Rule019ArcsecOfFunctionReductionNonconstantFunction.heads]) hE)
    (fun _ h => h) (defined_trigonometric_inverseFunctionOfReciprocalU (.realWithHeads E) (by decide) (by decide)) fun _ h => List.mem_append_right _ h

theorem rubi05_05_02Rule019ArcsecOfFunctionReductionNonconstantFunction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_05_02Rule019ArcsecOfFunctionReductionNonconstantFunction.heads rubi05_05_02Rule019ArcsecOfFunctionReductionNonconstantFunction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_05_02Rule019ArcsecOfFunctionReductionNonconstantFunction.heads, Heads.derivative, Heads.differentiable, Heads.nonconstant,
      Heads.nonconstantSymbol], fun E hE => ⟨(rubi05_05_02Rule019ArcsecOfFunctionReductionNonconstantFunction_branch_cuts_thin_real_of_admits hE).branchCutsLeaveAPoint,
    rubi05_05_02Rule019ArcsecOfFunctionReductionNonconstantFunction_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) (.real E)
      (derivativeHeadHasItsMeaning_real (by simp [rubi05_05_02Rule019ArcsecOfFunctionReductionNonconstantFunction.heads]) hE) (differentiableHeadHasItsMeaning_real (by simp [rubi05_05_02Rule019ArcsecOfFunctionReductionNonconstantFunction.heads]) hE) (nonconstantHeadHasItsMeaning_real (by simp [rubi05_05_02Rule019ArcsecOfFunctionReductionNonconstantFunction.heads]) hE)
      (fun _ h => definedWithPowers_and_one_sub_inv_u_sq_ne_zero_real h) fun _ => evalWithPowers_undefinedOnBranchCutsOf _ _⟩⟩

/-- No interval is left out. -/
theorem rubi05_05_02Rule019ArcsecOfFunctionReductionNonconstantFunction_branch_cuts_thin_real : rubi05_05_02Rule019ArcsecOfFunctionReductionNonconstantFunction.OffCutThinReal rubi05_05_02Rule019ArcsecOfFunctionReductionNonconstantFunction.heads := fun _ hE => rubi05_05_02Rule019ArcsecOfFunctionReductionNonconstantFunction_branch_cuts_thin_real_of_admits hE

/-- Off the branch cut of `√(u²)`. -/
theorem rubi05_05_02Rule019ArcsecOfFunctionReductionNonconstantFunction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_05_02Rule019ArcsecOfFunctionReductionNonconstantFunction.heads rubi05_05_02Rule019ArcsecOfFunctionReductionNonconstantFunction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_05_02Rule019ArcsecOfFunctionReductionNonconstantFunction.heads, Heads.derivative, Heads.differentiable, Heads.nonconstant,
      Heads.nonconstantSymbol], fun E hE => ⟨branchCutsAreThin_inverseFunctionOfReciprocalU_complex (f := .arccos) (by decide) (by decide)
        (differentiableHeadHasItsMeaning_complex (by simp [rubi05_05_02Rule019ArcsecOfFunctionReductionNonconstantFunction.heads]) hE) (nonconstantHeadHasItsMeaning_complex (by simp [rubi05_05_02Rule019ArcsecOfFunctionReductionNonconstantFunction.heads]) hE) (defined_trigonometric_inverseFunctionOfReciprocalU (.complexWithHeads E) (by decide) (by decide)) fun _ h => List.mem_append_right _ h,
    rubi05_05_02Rule019ArcsecOfFunctionReductionNonconstantFunction_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E) (.complex E)
      (derivativeHeadHasItsMeaning_complex (by simp [rubi05_05_02Rule019ArcsecOfFunctionReductionNonconstantFunction.heads]) hE) (differentiableHeadHasItsMeaning_complex (by simp [rubi05_05_02Rule019ArcsecOfFunctionReductionNonconstantFunction.heads]) hE) (nonconstantHeadHasItsMeaning_complex (by simp [rubi05_05_02Rule019ArcsecOfFunctionReductionNonconstantFunction.heads]) hE)
      (fun _ h => definedWithPowers_and_one_sub_inv_u_sq_ne_zero_complex (f := .arccos) (by decide) (by decide) (fun _ h => h) h) fun _ => evalWithPowers_undefinedOnBranchCutsOf _ _⟩⟩

/-- `rubi05_05_02Rule020ArccscOfFunctionReduction` for a differentiable `u` that is constant on no interval, off the points with `u² = 1` over ℝ
and off the branch cut of `√(u²)` over ℂ. -/
def rubi05_05_02Rule020ArccscOfFunctionReductionNonconstantFunction : CalculusRule := {rubi05_05_02Rule020ArccscOfFunctionReduction with
  id := rubi05_05_02Rule020ArccscOfFunctionReduction.id ++ "NonconstantFunction"
  conditions := rubi05_05_02Rule020ArccscOfFunctionReduction.conditions ++ innerFunctionConditions (inverseFunctionOfReciprocalU .arcsin)
  offCutReal := [uSquaredMinusOne]
  offCutComplex := [uSquared]}

noncomputable def rubi05_05_02Rule020ArccscOfFunctionReductionNonconstantFunction.heads : List HeadSemantics := [OSR.Heads.derivative,
    OSR.Heads.differentiable, OSR.Heads.nonconstant]

theorem rubi05_05_02Rule020ArccscOfFunctionReductionNonconstantFunction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (R : ReciprocalRoots I)
    (rd : DerivativeHeadHasItsMeaning I) (dd : DifferentiableHeadHasItsMeaning I) (dn : NonconstantHeadHasItsMeaning I) {F : Expr}
    (hD : ∀ env, DefinedWithPowers I P env F → DefinedWithPowers I P env rubi05_05_02Rule020ArccscOfFunctionReductionNonconstantFunction.body ∧
      (I.ext.fn "u" [env "x"] ≠ 0 → SquareRootDefinedAndNonzero I (I.ext.fn "u" [env "x"] ^ 2) ∧ 1 - (I.ext.fn "u" [env "x"])⁻¹ ^ 2 ≠ 0))
    (hV : ∀ env, evalWithPowers I P env F = evalWithPowers I P env rubi05_05_02Rule020ArccscOfFunctionReductionNonconstantFunction.body) :
    ReductionHoldsForAllExponents I P "x" rubi05_05_02Rule020ArccscOfFunctionReductionNonconstantFunction.conditions F rubi05_05_02Rule020ArccscOfFunctionReductionNonconstantFunction.result rubi05_05_02Rule020ArccscOfFunctionReductionNonconstantFunction.integrals := by
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  replace hc := L.conditionHoldsWithPowers_of_allConditionsHold hc
  have hS := (hD _ ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hF.self_of_nhds)).2
  replace hF := hF.mono fun v hv => (hD _ ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hv)).1
  have hu := hF.mono fun v hv => trigonometric_inverseFunctionOfReciprocalU_facts (f := .arcsin) L (by decide) ((definedWithPowers_of_containsSubterm _ (by decide)).1 hv)
  have ht := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hF.self_of_nhds
  rw [← (L.evalWithPowers_eq_exprValue_and_defined_iff _ F).1, hV, (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
  simp only [Function.update_self] at hS
  obtain ⟨D, N⟩ := differentiableAt_and_not_eventually_const_of_conditions L.pow dd dn (fun c h => hc c (List.mem_append_right _ h)) (hu.mono fun _ h => h.1) (hF.mono fun v hv => defined_trigonometric_inverseFunctionOfReciprocalU L (by decide) (by decide) env v hv)
  obtain ⟨m1, m2⟩ := rd.derivative_head_defined_and_eq_at (hu.mono fun _ h => h.1) D.self_of_nhds
  obtain ⟨m3, m4⟩ := m1
  obtain ⟨u1, u0, hf⟩ := hu.self_of_nhds
  obtain ⟨k0, z0⟩ := hS u0
  obtain ⟨s0, hW⟩ := ic.hasDerivAt_arcsin_reciprocal_of_ne_zero m2 u0 hf z0
  have hφ := L.hasDerivAt_div_sqrt_sq_eq_zero m2 k0
  have z1 : 1 - (I.ext.fn "u" [t])⁻¹ ^ 2 = 1 + -(I.ext.fn "u" [t] ^ 2)⁻¹ := by rw [inv_pow, sub_eq_add_neg]
  have k1 : SquareRootDefinedAndNonzero I (1 + -(I.ext.fn "u" [t] ^ 2)⁻¹) :=
    z1 ▸ ⟨ic.arcsin_root _ hf, z0⟩
  obtain ⟨k2, k3⟩ := R.root_sub_one_eq_root_mul_root_one_sub_inv k0 k1
  have v0 : I.ext.fn "u" [t] ^ 2 + -1 * 1 = I.ext.fn "u" [t] ^ 2 + -1 := by ring
  have w0 := R.ne _ k0
  have w1 := R.ne _ k1
  have w2 := R.sq _ k0
  have w3 : ¬I.ext.fn "u" [t] * (I.root (I.ext.fn "u" [t] ^ 2) 2 * I.root (1 + -(I.ext.fn "u" [t] ^ 2)⁻¹) 2) = 0 :=
    mul_ne_zero u0 (mul_ne_zero w0 w1)
  have w4 := k0.1
  have w6 := k2.1
  rw [z1] at hW
  simp only [rubi05_05_02Rule020ArccscOfFunctionReductionNonconstantFunction, rubi05_05_02Rule020ArccscOfFunctionReduction] at ht ⊢
  read_rule at ht ⊢
  have hA := (hasDerivAt_id' t).fun_mul hW
  have hψ : HasDerivAt (fun v => (I.ext.fn "u" [v] * (I.root (I.ext.fn "u" [v] ^ 2) 2)⁻¹)) 0 t := hφ
  simp only [v0, k3]
  refine ⟨fun v => v * I.fn .arcsin (I.ext.fn "u" [v])⁻¹, fun v => (I.ext.fn "u" [v] * (I.root (I.ext.fn "u" [v] ^ 2) 2)⁻¹), _, fun v z => ?_, hA, hψ, ?_, ?_, ?_⟩
  · beta_reduce
    try simp only [mul_inv]
    try ring
  rotate_right
  · clear hA hψ hφ hW
    beta_reduce
    generalize I.root (1 + -(I.ext.fn "u" [t] ^ 2)⁻¹) 2 = s at *
    generalize I.root (I.ext.fn "u" [t] ^ 2) 2 = q at *
    generalize I.fn .arcsin (I.ext.fn "u" [t])⁻¹ = Y
    rw [← w2]
    field_simp
    try ring
  all_goals
    repeat' apply And.intro
    all_goals tauto

theorem rubi05_05_02Rule020ArccscOfFunctionReductionNonconstantFunction_branch_cuts_thin_real_of_admits {E : HeadInterpretation ℝ} (hE : E.Admits HeadSemantics.real rubi05_05_02Rule020ArccscOfFunctionReductionNonconstantFunction.heads) :
    BranchCutsAreThin (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) "x" rubi05_05_02Rule020ArccscOfFunctionReductionNonconstantFunction.conditions rubi05_05_02Rule020ArccscOfFunctionReductionNonconstantFunction.body [uSquaredMinusOne] :=
  branchCutsAreThin_inverseFunctionOfReciprocalU_real (f := .arcsin) (by decide) (by decide) (differentiableHeadHasItsMeaning_real (by simp [rubi05_05_02Rule020ArccscOfFunctionReductionNonconstantFunction.heads]) hE) (nonconstantHeadHasItsMeaning_real (by simp [rubi05_05_02Rule020ArccscOfFunctionReductionNonconstantFunction.heads]) hE)
    (fun _ h => h) (defined_trigonometric_inverseFunctionOfReciprocalU (.realWithHeads E) (by decide) (by decide)) fun _ h => List.mem_append_right _ h

theorem rubi05_05_02Rule020ArccscOfFunctionReductionNonconstantFunction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_05_02Rule020ArccscOfFunctionReductionNonconstantFunction.heads rubi05_05_02Rule020ArccscOfFunctionReductionNonconstantFunction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_05_02Rule020ArccscOfFunctionReductionNonconstantFunction.heads, Heads.derivative, Heads.differentiable, Heads.nonconstant,
      Heads.nonconstantSymbol], fun E hE => ⟨(rubi05_05_02Rule020ArccscOfFunctionReductionNonconstantFunction_branch_cuts_thin_real_of_admits hE).branchCutsLeaveAPoint,
    rubi05_05_02Rule020ArccscOfFunctionReductionNonconstantFunction_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) (.real E)
      (derivativeHeadHasItsMeaning_real (by simp [rubi05_05_02Rule020ArccscOfFunctionReductionNonconstantFunction.heads]) hE) (differentiableHeadHasItsMeaning_real (by simp [rubi05_05_02Rule020ArccscOfFunctionReductionNonconstantFunction.heads]) hE) (nonconstantHeadHasItsMeaning_real (by simp [rubi05_05_02Rule020ArccscOfFunctionReductionNonconstantFunction.heads]) hE)
      (fun _ h => definedWithPowers_and_one_sub_inv_u_sq_ne_zero_real h) fun _ => evalWithPowers_undefinedOnBranchCutsOf _ _⟩⟩

/-- No interval is left out. -/
theorem rubi05_05_02Rule020ArccscOfFunctionReductionNonconstantFunction_branch_cuts_thin_real : rubi05_05_02Rule020ArccscOfFunctionReductionNonconstantFunction.OffCutThinReal rubi05_05_02Rule020ArccscOfFunctionReductionNonconstantFunction.heads := fun _ hE => rubi05_05_02Rule020ArccscOfFunctionReductionNonconstantFunction_branch_cuts_thin_real_of_admits hE

/-- Off the branch cut of `√(u²)`. -/
theorem rubi05_05_02Rule020ArccscOfFunctionReductionNonconstantFunction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_05_02Rule020ArccscOfFunctionReductionNonconstantFunction.heads rubi05_05_02Rule020ArccscOfFunctionReductionNonconstantFunction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_05_02Rule020ArccscOfFunctionReductionNonconstantFunction.heads, Heads.derivative, Heads.differentiable, Heads.nonconstant,
      Heads.nonconstantSymbol], fun E hE => ⟨branchCutsAreThin_inverseFunctionOfReciprocalU_complex (f := .arcsin) (by decide) (by decide)
        (differentiableHeadHasItsMeaning_complex (by simp [rubi05_05_02Rule020ArccscOfFunctionReductionNonconstantFunction.heads]) hE) (nonconstantHeadHasItsMeaning_complex (by simp [rubi05_05_02Rule020ArccscOfFunctionReductionNonconstantFunction.heads]) hE) (defined_trigonometric_inverseFunctionOfReciprocalU (.complexWithHeads E) (by decide) (by decide)) fun _ h => List.mem_append_right _ h,
    rubi05_05_02Rule020ArccscOfFunctionReductionNonconstantFunction_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E) (.complex E)
      (derivativeHeadHasItsMeaning_complex (by simp [rubi05_05_02Rule020ArccscOfFunctionReductionNonconstantFunction.heads]) hE) (differentiableHeadHasItsMeaning_complex (by simp [rubi05_05_02Rule020ArccscOfFunctionReductionNonconstantFunction.heads]) hE) (nonconstantHeadHasItsMeaning_complex (by simp [rubi05_05_02Rule020ArccscOfFunctionReductionNonconstantFunction.heads]) hE)
      (fun _ h => definedWithPowers_and_one_sub_inv_u_sq_ne_zero_complex (f := .arcsin) (by decide) (by decide) (fun _ h => h) h) fun _ => evalWithPowers_undefinedOnBranchCutsOf _ _⟩⟩

/-- `rubi05_05_02Rule021LinearPowerTimesLinearInArcsecOfFunctionReduction` for a differentiable `u` that is constant on no interval, off the points with `u² = 1` over ℝ
and off the branch cut of `√(u²)` over ℂ. -/
def rubi05_05_02Rule021LinearPowerTimesLinearInArcsecOfFunctionReductionNonconstantFunction : CalculusRule := {rubi05_05_02Rule021LinearPowerTimesLinearInArcsecOfFunctionReduction with
  id := rubi05_05_02Rule021LinearPowerTimesLinearInArcsecOfFunctionReduction.id ++ "NonconstantFunction"
  conditions := rubi05_05_02Rule021LinearPowerTimesLinearInArcsecOfFunctionReduction.conditions ++ innerFunctionConditions (inverseFunctionOfReciprocalU .arccos)
  offCutReal := [uSquaredMinusOne]
  offCutComplex := [uSquared]}

noncomputable def rubi05_05_02Rule021LinearPowerTimesLinearInArcsecOfFunctionReductionNonconstantFunction.heads : List HeadSemantics := [OSR.Heads.derivative,
    OSR.Heads.differentiable, OSR.Heads.nonconstant]

theorem rubi05_05_02Rule021LinearPowerTimesLinearInArcsecOfFunctionReductionNonconstantFunction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (R : ReciprocalRoots I)
    (rd : DerivativeHeadHasItsMeaning I) (dd : DifferentiableHeadHasItsMeaning I) (dn : NonconstantHeadHasItsMeaning I) {F : Expr}
    (hD : ∀ env, DefinedWithPowers I P env F → DefinedWithPowers I P env rubi05_05_02Rule021LinearPowerTimesLinearInArcsecOfFunctionReductionNonconstantFunction.body ∧
      (I.ext.fn "u" [env "x"] ≠ 0 → SquareRootDefinedAndNonzero I (I.ext.fn "u" [env "x"] ^ 2) ∧ 1 - (I.ext.fn "u" [env "x"])⁻¹ ^ 2 ≠ 0))
    (hV : ∀ env, evalWithPowers I P env F = evalWithPowers I P env rubi05_05_02Rule021LinearPowerTimesLinearInArcsecOfFunctionReductionNonconstantFunction.body) :
    ReductionHoldsForAllExponents I P "x" rubi05_05_02Rule021LinearPowerTimesLinearInArcsecOfFunctionReductionNonconstantFunction.conditions F rubi05_05_02Rule021LinearPowerTimesLinearInArcsecOfFunctionReductionNonconstantFunction.result rubi05_05_02Rule021LinearPowerTimesLinearInArcsecOfFunctionReductionNonconstantFunction.integrals := by
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  replace hc := L.conditionHoldsWithPowers_of_allConditionsHold hc
  have hS := (hD _ ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hF.self_of_nhds)).2
  replace hF := hF.mono fun v hv => (hD _ ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hv)).1
  have hu := hF.mono fun v hv => trigonometric_inverseFunctionOfReciprocalU_facts (f := .arccos) L (by decide) ((definedWithPowers_of_containsSubterm _ (by decide)).1 hv)
  have ht := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hF.self_of_nhds
  rw [← (L.evalWithPowers_eq_exprValue_and_defined_iff _ F).1, hV, (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
  simp only [Function.update_self] at hS
  obtain ⟨D, N⟩ := differentiableAt_and_not_eventually_const_of_conditions L.pow dd dn (fun c h => hc c (List.mem_append_right _ h)) (hu.mono fun _ h => h.1) (hF.mono fun v hv => defined_trigonometric_inverseFunctionOfReciprocalU L (by decide) (by decide) env v hv)
  obtain ⟨m1, m2⟩ := rd.derivative_head_defined_and_eq_at (hu.mono fun _ h => h.1) D.self_of_nhds
  obtain ⟨m3, m4⟩ := m1
  obtain ⟨u1, u0, hf⟩ := hu.self_of_nhds
  obtain ⟨k0, z0⟩ := hS u0
  obtain ⟨s0, hW⟩ := ic.hasDerivAt_arccos_reciprocal_of_ne_zero m2 u0 hf z0
  have hφ := L.hasDerivAt_div_sqrt_sq_eq_zero m2 k0
  have z1 : 1 - (I.ext.fn "u" [t])⁻¹ ^ 2 = 1 + -(I.ext.fn "u" [t] ^ 2)⁻¹ := by rw [inv_pow, sub_eq_add_neg]
  have k1 : SquareRootDefinedAndNonzero I (1 + -(I.ext.fn "u" [t] ^ 2)⁻¹) :=
    z1 ▸ ⟨ic.arcsin_root _ ((ic.arccos_iff _).1 hf), z0⟩
  obtain ⟨k2, k3⟩ := R.root_sub_one_eq_root_mul_root_one_sub_inv k0 k1
  have v0 : I.ext.fn "u" [t] ^ 2 + -1 * 1 = I.ext.fn "u" [t] ^ 2 + -1 := by ring
  have w0 := R.ne _ k0
  have w1 := R.ne _ k1
  have w2 := R.sq _ k0
  have w3 : ¬I.ext.fn "u" [t] * (I.root (I.ext.fn "u" [t] ^ 2) 2 * I.root (1 + -(I.ext.fn "u" [t] ^ 2)⁻¹) 2) = 0 :=
    mul_ne_zero u0 (mul_ne_zero w0 w1)
  have w4 := k0.1
  have w6 := k2.1
  rw [z1] at hW
  simp only [rubi05_05_02Rule021LinearPowerTimesLinearInArcsecOfFunctionReductionNonconstantFunction, rubi05_05_02Rule021LinearPowerTimesLinearInArcsecOfFunctionReduction] at ht ⊢
  read_rule at ht ⊢
  have hU : P.powDefined (env "c" + env "d" * t) (env "m") := by tauto
  obtain ⟨m0, d0⟩ : env "m" + 1 ≠ 0 ∧ env "d" ≠ 0 := by
    have h1 := hc _ List.mem_cons_self
    have h2 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
    simp only [ConditionHoldsWithPowers, evalWithPowers, Int.cast_neg, Int.cast_one, Int.cast_zero, ne_eq] at h1 h2
    exact ⟨h1.2.2, h2.2.2⟩
  obtain ⟨d1, e1⟩ := L.pow_succ_exponent hU
  have dU : HasDerivAt (fun v => env "c" + env "d" * v) (env "d") t := by
    simpa using ((hasDerivAt_id' t).const_mul (env "d")).const_add (env "c")
  have q6 : ¬env "d" * (env "m" + 1) = 0 := mul_ne_zero d0 m0
  have q7 : ¬env "d" * (env "m" + 1) * I.root (I.ext.fn "u" [t] ^ 2) 2 = 0 := mul_ne_zero q6 w0
  have hA := ((L.hasDerivAt_pow_comp dU (.inr d1)).fun_mul ((hW.const_mul (env "b")).const_add (env "a"))).mul_const (env "d" * (env "m" + 1))⁻¹
  have hψ : HasDerivAt (fun v => -1 * env "b" * (env "d" * (env "m" + 1))⁻¹ * (I.ext.fn "u" [v] * (I.root (I.ext.fn "u" [v] ^ 2) 2)⁻¹)) 0 t := (hφ.const_mul (-1 * env "b" * (env "d" * (env "m" + 1))⁻¹)).congr_deriv (mul_zero _)
  simp only [v0, k3]
  refine ⟨fun v => P.pow (env "c" + env "d" * v) (env "m" + 1) * (env "a" + env "b" * I.fn .arccos (I.ext.fn "u" [v])⁻¹) * (env "d" * (env "m" + 1))⁻¹, fun v => -1 * env "b" * (env "d" * (env "m" + 1))⁻¹ * (I.ext.fn "u" [v] * (I.root (I.ext.fn "u" [v] ^ 2) 2)⁻¹), _, fun v z => ?_, hA, hψ, ?_, ?_, ?_⟩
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
    generalize I.root (1 + -(I.ext.fn "u" [t] ^ 2)⁻¹) 2 = s at *
    generalize I.root (I.ext.fn "u" [t] ^ 2) 2 = q at *
    generalize I.fn .arccos (I.ext.fn "u" [t])⁻¹ = Y
    rw [← w2]
    field_simp
    try ring
  all_goals
    repeat' apply And.intro
    all_goals tauto

theorem rubi05_05_02Rule021LinearPowerTimesLinearInArcsecOfFunctionReductionNonconstantFunction_branch_cuts_thin_real_of_admits {E : HeadInterpretation ℝ} (hE : E.Admits HeadSemantics.real rubi05_05_02Rule021LinearPowerTimesLinearInArcsecOfFunctionReductionNonconstantFunction.heads) :
    BranchCutsAreThin (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) "x" rubi05_05_02Rule021LinearPowerTimesLinearInArcsecOfFunctionReductionNonconstantFunction.conditions rubi05_05_02Rule021LinearPowerTimesLinearInArcsecOfFunctionReductionNonconstantFunction.body [uSquaredMinusOne] :=
  branchCutsAreThin_inverseFunctionOfReciprocalU_real (f := .arccos) (by decide) (by decide) (differentiableHeadHasItsMeaning_real (by simp [rubi05_05_02Rule021LinearPowerTimesLinearInArcsecOfFunctionReductionNonconstantFunction.heads]) hE) (nonconstantHeadHasItsMeaning_real (by simp [rubi05_05_02Rule021LinearPowerTimesLinearInArcsecOfFunctionReductionNonconstantFunction.heads]) hE)
    (fun _ h => h) (defined_trigonometric_inverseFunctionOfReciprocalU (.realWithHeads E) (by decide) (by decide)) fun _ h => List.mem_append_right _ h

theorem rubi05_05_02Rule021LinearPowerTimesLinearInArcsecOfFunctionReductionNonconstantFunction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_05_02Rule021LinearPowerTimesLinearInArcsecOfFunctionReductionNonconstantFunction.heads rubi05_05_02Rule021LinearPowerTimesLinearInArcsecOfFunctionReductionNonconstantFunction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_05_02Rule021LinearPowerTimesLinearInArcsecOfFunctionReductionNonconstantFunction.heads, Heads.derivative, Heads.differentiable, Heads.nonconstant,
      Heads.nonconstantSymbol], fun E hE => ⟨(rubi05_05_02Rule021LinearPowerTimesLinearInArcsecOfFunctionReductionNonconstantFunction_branch_cuts_thin_real_of_admits hE).branchCutsLeaveAPoint,
    rubi05_05_02Rule021LinearPowerTimesLinearInArcsecOfFunctionReductionNonconstantFunction_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) (.real E)
      (derivativeHeadHasItsMeaning_real (by simp [rubi05_05_02Rule021LinearPowerTimesLinearInArcsecOfFunctionReductionNonconstantFunction.heads]) hE) (differentiableHeadHasItsMeaning_real (by simp [rubi05_05_02Rule021LinearPowerTimesLinearInArcsecOfFunctionReductionNonconstantFunction.heads]) hE) (nonconstantHeadHasItsMeaning_real (by simp [rubi05_05_02Rule021LinearPowerTimesLinearInArcsecOfFunctionReductionNonconstantFunction.heads]) hE)
      (fun _ h => definedWithPowers_and_one_sub_inv_u_sq_ne_zero_real h) fun _ => evalWithPowers_undefinedOnBranchCutsOf _ _⟩⟩

/-- No interval is left out. -/
theorem rubi05_05_02Rule021LinearPowerTimesLinearInArcsecOfFunctionReductionNonconstantFunction_branch_cuts_thin_real : rubi05_05_02Rule021LinearPowerTimesLinearInArcsecOfFunctionReductionNonconstantFunction.OffCutThinReal rubi05_05_02Rule021LinearPowerTimesLinearInArcsecOfFunctionReductionNonconstantFunction.heads := fun _ hE => rubi05_05_02Rule021LinearPowerTimesLinearInArcsecOfFunctionReductionNonconstantFunction_branch_cuts_thin_real_of_admits hE

/-- Off the branch cut of `√(u²)`. -/
theorem rubi05_05_02Rule021LinearPowerTimesLinearInArcsecOfFunctionReductionNonconstantFunction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_05_02Rule021LinearPowerTimesLinearInArcsecOfFunctionReductionNonconstantFunction.heads rubi05_05_02Rule021LinearPowerTimesLinearInArcsecOfFunctionReductionNonconstantFunction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_05_02Rule021LinearPowerTimesLinearInArcsecOfFunctionReductionNonconstantFunction.heads, Heads.derivative, Heads.differentiable, Heads.nonconstant,
      Heads.nonconstantSymbol], fun E hE => ⟨branchCutsAreThin_inverseFunctionOfReciprocalU_complex (f := .arccos) (by decide) (by decide)
        (differentiableHeadHasItsMeaning_complex (by simp [rubi05_05_02Rule021LinearPowerTimesLinearInArcsecOfFunctionReductionNonconstantFunction.heads]) hE) (nonconstantHeadHasItsMeaning_complex (by simp [rubi05_05_02Rule021LinearPowerTimesLinearInArcsecOfFunctionReductionNonconstantFunction.heads]) hE) (defined_trigonometric_inverseFunctionOfReciprocalU (.complexWithHeads E) (by decide) (by decide)) fun _ h => List.mem_append_right _ h,
    rubi05_05_02Rule021LinearPowerTimesLinearInArcsecOfFunctionReductionNonconstantFunction_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E) (.complex E)
      (derivativeHeadHasItsMeaning_complex (by simp [rubi05_05_02Rule021LinearPowerTimesLinearInArcsecOfFunctionReductionNonconstantFunction.heads]) hE) (differentiableHeadHasItsMeaning_complex (by simp [rubi05_05_02Rule021LinearPowerTimesLinearInArcsecOfFunctionReductionNonconstantFunction.heads]) hE) (nonconstantHeadHasItsMeaning_complex (by simp [rubi05_05_02Rule021LinearPowerTimesLinearInArcsecOfFunctionReductionNonconstantFunction.heads]) hE)
      (fun _ h => definedWithPowers_and_one_sub_inv_u_sq_ne_zero_complex (f := .arccos) (by decide) (by decide) (fun _ h => h) h) fun _ => evalWithPowers_undefinedOnBranchCutsOf _ _⟩⟩

/-- `rubi05_05_02Rule022LinearPowerTimesLinearInArccscOfFunctionReduction` for a differentiable `u` that is constant on no interval, off the points with `u² = 1` over ℝ
and off the branch cut of `√(u²)` over ℂ. -/
def rubi05_05_02Rule022LinearPowerTimesLinearInArccscOfFunctionReductionNonconstantFunction : CalculusRule := {rubi05_05_02Rule022LinearPowerTimesLinearInArccscOfFunctionReduction with
  id := rubi05_05_02Rule022LinearPowerTimesLinearInArccscOfFunctionReduction.id ++ "NonconstantFunction"
  conditions := rubi05_05_02Rule022LinearPowerTimesLinearInArccscOfFunctionReduction.conditions ++ innerFunctionConditions (inverseFunctionOfReciprocalU .arcsin)
  offCutReal := [uSquaredMinusOne]
  offCutComplex := [uSquared]}

noncomputable def rubi05_05_02Rule022LinearPowerTimesLinearInArccscOfFunctionReductionNonconstantFunction.heads : List HeadSemantics := [OSR.Heads.derivative,
    OSR.Heads.differentiable, OSR.Heads.nonconstant]

theorem rubi05_05_02Rule022LinearPowerTimesLinearInArccscOfFunctionReductionNonconstantFunction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (R : ReciprocalRoots I)
    (rd : DerivativeHeadHasItsMeaning I) (dd : DifferentiableHeadHasItsMeaning I) (dn : NonconstantHeadHasItsMeaning I) {F : Expr}
    (hD : ∀ env, DefinedWithPowers I P env F → DefinedWithPowers I P env rubi05_05_02Rule022LinearPowerTimesLinearInArccscOfFunctionReductionNonconstantFunction.body ∧
      (I.ext.fn "u" [env "x"] ≠ 0 → SquareRootDefinedAndNonzero I (I.ext.fn "u" [env "x"] ^ 2) ∧ 1 - (I.ext.fn "u" [env "x"])⁻¹ ^ 2 ≠ 0))
    (hV : ∀ env, evalWithPowers I P env F = evalWithPowers I P env rubi05_05_02Rule022LinearPowerTimesLinearInArccscOfFunctionReductionNonconstantFunction.body) :
    ReductionHoldsForAllExponents I P "x" rubi05_05_02Rule022LinearPowerTimesLinearInArccscOfFunctionReductionNonconstantFunction.conditions F rubi05_05_02Rule022LinearPowerTimesLinearInArccscOfFunctionReductionNonconstantFunction.result rubi05_05_02Rule022LinearPowerTimesLinearInArccscOfFunctionReductionNonconstantFunction.integrals := by
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  replace hc := L.conditionHoldsWithPowers_of_allConditionsHold hc
  have hS := (hD _ ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hF.self_of_nhds)).2
  replace hF := hF.mono fun v hv => (hD _ ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hv)).1
  have hu := hF.mono fun v hv => trigonometric_inverseFunctionOfReciprocalU_facts (f := .arcsin) L (by decide) ((definedWithPowers_of_containsSubterm _ (by decide)).1 hv)
  have ht := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hF.self_of_nhds
  rw [← (L.evalWithPowers_eq_exprValue_and_defined_iff _ F).1, hV, (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
  simp only [Function.update_self] at hS
  obtain ⟨D, N⟩ := differentiableAt_and_not_eventually_const_of_conditions L.pow dd dn (fun c h => hc c (List.mem_append_right _ h)) (hu.mono fun _ h => h.1) (hF.mono fun v hv => defined_trigonometric_inverseFunctionOfReciprocalU L (by decide) (by decide) env v hv)
  obtain ⟨m1, m2⟩ := rd.derivative_head_defined_and_eq_at (hu.mono fun _ h => h.1) D.self_of_nhds
  obtain ⟨m3, m4⟩ := m1
  obtain ⟨u1, u0, hf⟩ := hu.self_of_nhds
  obtain ⟨k0, z0⟩ := hS u0
  obtain ⟨s0, hW⟩ := ic.hasDerivAt_arcsin_reciprocal_of_ne_zero m2 u0 hf z0
  have hφ := L.hasDerivAt_div_sqrt_sq_eq_zero m2 k0
  have z1 : 1 - (I.ext.fn "u" [t])⁻¹ ^ 2 = 1 + -(I.ext.fn "u" [t] ^ 2)⁻¹ := by rw [inv_pow, sub_eq_add_neg]
  have k1 : SquareRootDefinedAndNonzero I (1 + -(I.ext.fn "u" [t] ^ 2)⁻¹) :=
    z1 ▸ ⟨ic.arcsin_root _ hf, z0⟩
  obtain ⟨k2, k3⟩ := R.root_sub_one_eq_root_mul_root_one_sub_inv k0 k1
  have v0 : I.ext.fn "u" [t] ^ 2 + -1 * 1 = I.ext.fn "u" [t] ^ 2 + -1 := by ring
  have w0 := R.ne _ k0
  have w1 := R.ne _ k1
  have w2 := R.sq _ k0
  have w3 : ¬I.ext.fn "u" [t] * (I.root (I.ext.fn "u" [t] ^ 2) 2 * I.root (1 + -(I.ext.fn "u" [t] ^ 2)⁻¹) 2) = 0 :=
    mul_ne_zero u0 (mul_ne_zero w0 w1)
  have w4 := k0.1
  have w6 := k2.1
  rw [z1] at hW
  simp only [rubi05_05_02Rule022LinearPowerTimesLinearInArccscOfFunctionReductionNonconstantFunction, rubi05_05_02Rule022LinearPowerTimesLinearInArccscOfFunctionReduction] at ht ⊢
  read_rule at ht ⊢
  have hU : P.powDefined (env "c" + env "d" * t) (env "m") := by tauto
  obtain ⟨m0, d0⟩ : env "m" + 1 ≠ 0 ∧ env "d" ≠ 0 := by
    have h1 := hc _ List.mem_cons_self
    have h2 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
    simp only [ConditionHoldsWithPowers, evalWithPowers, Int.cast_neg, Int.cast_one, Int.cast_zero, ne_eq] at h1 h2
    exact ⟨h1.2.2, h2.2.2⟩
  obtain ⟨d1, e1⟩ := L.pow_succ_exponent hU
  have dU : HasDerivAt (fun v => env "c" + env "d" * v) (env "d") t := by
    simpa using ((hasDerivAt_id' t).const_mul (env "d")).const_add (env "c")
  have q6 : ¬env "d" * (env "m" + 1) = 0 := mul_ne_zero d0 m0
  have q7 : ¬env "d" * (env "m" + 1) * I.root (I.ext.fn "u" [t] ^ 2) 2 = 0 := mul_ne_zero q6 w0
  have hA := ((L.hasDerivAt_pow_comp dU (.inr d1)).fun_mul ((hW.const_mul (env "b")).const_add (env "a"))).mul_const (env "d" * (env "m" + 1))⁻¹
  have hψ : HasDerivAt (fun v => env "b" * (env "d" * (env "m" + 1))⁻¹ * (I.ext.fn "u" [v] * (I.root (I.ext.fn "u" [v] ^ 2) 2)⁻¹)) 0 t := (hφ.const_mul (env "b" * (env "d" * (env "m" + 1))⁻¹)).congr_deriv (mul_zero _)
  simp only [v0, k3]
  refine ⟨fun v => P.pow (env "c" + env "d" * v) (env "m" + 1) * (env "a" + env "b" * I.fn .arcsin (I.ext.fn "u" [v])⁻¹) * (env "d" * (env "m" + 1))⁻¹, fun v => env "b" * (env "d" * (env "m" + 1))⁻¹ * (I.ext.fn "u" [v] * (I.root (I.ext.fn "u" [v] ^ 2) 2)⁻¹), _, fun v z => ?_, hA, hψ, ?_, ?_, ?_⟩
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
    generalize I.root (1 + -(I.ext.fn "u" [t] ^ 2)⁻¹) 2 = s at *
    generalize I.root (I.ext.fn "u" [t] ^ 2) 2 = q at *
    generalize I.fn .arcsin (I.ext.fn "u" [t])⁻¹ = Y
    rw [← w2]
    field_simp
    try ring
  all_goals
    repeat' apply And.intro
    all_goals tauto

theorem rubi05_05_02Rule022LinearPowerTimesLinearInArccscOfFunctionReductionNonconstantFunction_branch_cuts_thin_real_of_admits {E : HeadInterpretation ℝ} (hE : E.Admits HeadSemantics.real rubi05_05_02Rule022LinearPowerTimesLinearInArccscOfFunctionReductionNonconstantFunction.heads) :
    BranchCutsAreThin (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) "x" rubi05_05_02Rule022LinearPowerTimesLinearInArccscOfFunctionReductionNonconstantFunction.conditions rubi05_05_02Rule022LinearPowerTimesLinearInArccscOfFunctionReductionNonconstantFunction.body [uSquaredMinusOne] :=
  branchCutsAreThin_inverseFunctionOfReciprocalU_real (f := .arcsin) (by decide) (by decide) (differentiableHeadHasItsMeaning_real (by simp [rubi05_05_02Rule022LinearPowerTimesLinearInArccscOfFunctionReductionNonconstantFunction.heads]) hE) (nonconstantHeadHasItsMeaning_real (by simp [rubi05_05_02Rule022LinearPowerTimesLinearInArccscOfFunctionReductionNonconstantFunction.heads]) hE)
    (fun _ h => h) (defined_trigonometric_inverseFunctionOfReciprocalU (.realWithHeads E) (by decide) (by decide)) fun _ h => List.mem_append_right _ h

theorem rubi05_05_02Rule022LinearPowerTimesLinearInArccscOfFunctionReductionNonconstantFunction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_05_02Rule022LinearPowerTimesLinearInArccscOfFunctionReductionNonconstantFunction.heads rubi05_05_02Rule022LinearPowerTimesLinearInArccscOfFunctionReductionNonconstantFunction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_05_02Rule022LinearPowerTimesLinearInArccscOfFunctionReductionNonconstantFunction.heads, Heads.derivative, Heads.differentiable, Heads.nonconstant,
      Heads.nonconstantSymbol], fun E hE => ⟨(rubi05_05_02Rule022LinearPowerTimesLinearInArccscOfFunctionReductionNonconstantFunction_branch_cuts_thin_real_of_admits hE).branchCutsLeaveAPoint,
    rubi05_05_02Rule022LinearPowerTimesLinearInArccscOfFunctionReductionNonconstantFunction_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) (.real E)
      (derivativeHeadHasItsMeaning_real (by simp [rubi05_05_02Rule022LinearPowerTimesLinearInArccscOfFunctionReductionNonconstantFunction.heads]) hE) (differentiableHeadHasItsMeaning_real (by simp [rubi05_05_02Rule022LinearPowerTimesLinearInArccscOfFunctionReductionNonconstantFunction.heads]) hE) (nonconstantHeadHasItsMeaning_real (by simp [rubi05_05_02Rule022LinearPowerTimesLinearInArccscOfFunctionReductionNonconstantFunction.heads]) hE)
      (fun _ h => definedWithPowers_and_one_sub_inv_u_sq_ne_zero_real h) fun _ => evalWithPowers_undefinedOnBranchCutsOf _ _⟩⟩

/-- No interval is left out. -/
theorem rubi05_05_02Rule022LinearPowerTimesLinearInArccscOfFunctionReductionNonconstantFunction_branch_cuts_thin_real : rubi05_05_02Rule022LinearPowerTimesLinearInArccscOfFunctionReductionNonconstantFunction.OffCutThinReal rubi05_05_02Rule022LinearPowerTimesLinearInArccscOfFunctionReductionNonconstantFunction.heads := fun _ hE => rubi05_05_02Rule022LinearPowerTimesLinearInArccscOfFunctionReductionNonconstantFunction_branch_cuts_thin_real_of_admits hE

/-- Off the branch cut of `√(u²)`. -/
theorem rubi05_05_02Rule022LinearPowerTimesLinearInArccscOfFunctionReductionNonconstantFunction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_05_02Rule022LinearPowerTimesLinearInArccscOfFunctionReductionNonconstantFunction.heads rubi05_05_02Rule022LinearPowerTimesLinearInArccscOfFunctionReductionNonconstantFunction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_05_02Rule022LinearPowerTimesLinearInArccscOfFunctionReductionNonconstantFunction.heads, Heads.derivative, Heads.differentiable, Heads.nonconstant,
      Heads.nonconstantSymbol], fun E hE => ⟨branchCutsAreThin_inverseFunctionOfReciprocalU_complex (f := .arcsin) (by decide) (by decide)
        (differentiableHeadHasItsMeaning_complex (by simp [rubi05_05_02Rule022LinearPowerTimesLinearInArccscOfFunctionReductionNonconstantFunction.heads]) hE) (nonconstantHeadHasItsMeaning_complex (by simp [rubi05_05_02Rule022LinearPowerTimesLinearInArccscOfFunctionReductionNonconstantFunction.heads]) hE) (defined_trigonometric_inverseFunctionOfReciprocalU (.complexWithHeads E) (by decide) (by decide)) fun _ h => List.mem_append_right _ h,
    rubi05_05_02Rule022LinearPowerTimesLinearInArccscOfFunctionReductionNonconstantFunction_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E) (.complex E)
      (derivativeHeadHasItsMeaning_complex (by simp [rubi05_05_02Rule022LinearPowerTimesLinearInArccscOfFunctionReductionNonconstantFunction.heads]) hE) (differentiableHeadHasItsMeaning_complex (by simp [rubi05_05_02Rule022LinearPowerTimesLinearInArccscOfFunctionReductionNonconstantFunction.heads]) hE) (nonconstantHeadHasItsMeaning_complex (by simp [rubi05_05_02Rule022LinearPowerTimesLinearInArccscOfFunctionReductionNonconstantFunction.heads]) hE)
      (fun _ h => definedWithPowers_and_one_sub_inv_u_sq_ne_zero_complex (f := .arcsin) (by decide) (by decide) (fun _ h => h) h) fun _ => evalWithPowers_undefinedOnBranchCutsOf _ _⟩⟩


end

end OSR.Rubi
