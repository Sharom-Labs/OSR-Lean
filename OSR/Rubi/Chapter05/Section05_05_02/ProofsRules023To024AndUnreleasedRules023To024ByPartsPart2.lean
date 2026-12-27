module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_05_02.StatedRules023To024AndUnreleasedRules023To024
public import OSR.Toolkit.InverseSecantFunctions
public import OSR.Toolkit.OffCutThin
public import OSR.Toolkit.ReciprocalRoots
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.SharedIntegrals

@[expose] public section
noncomputable section

/-! # Rubi section 5.5.2: integration by parts of a product with the inverse secant of a function

`u` is differentiable and constant on no interval, `Toolkit/InverseSecantFunctions.lean`. -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- `rubi05_05_02Rule023FunctionTimesLinearInArcsecOfFunctionByParts` for a differentiable `u` that is constant on no interval, off the points with `u² = 1` over ℝ
and off the branch cut of `√(u²)` over ℂ. -/
def rubi05_05_02Rule023FunctionTimesLinearInArcsecOfFunctionByPartsNonconstantFunction : CalculusRule := {rubi05_05_02Rule023FunctionTimesLinearInArcsecOfFunctionByParts with
  id := rubi05_05_02Rule023FunctionTimesLinearInArcsecOfFunctionByParts.id ++ "NonconstantFunction"
  conditions := rubi05_05_02Rule023FunctionTimesLinearInArcsecOfFunctionByParts.conditions ++ innerFunctionConditions (vTimesInverseFunctionOfReciprocalU .arccos)
  offCutReal := [uSquaredMinusOne]
  offCutComplex := [uSquared]}

noncomputable def rubi05_05_02Rule023FunctionTimesLinearInArcsecOfFunctionByPartsNonconstantFunction.heads : List HeadSemantics := [OSR.Heads.derivative,
    OSR.Heads.differentiable, OSR.Heads.nonconstant]

theorem rubi05_05_02Rule023FunctionTimesLinearInArcsecOfFunctionByPartsNonconstantFunction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (R : ReciprocalRoots I)
    (rd : DerivativeHeadHasItsMeaning I) (dd : DifferentiableHeadHasItsMeaning I) (dn : NonconstantHeadHasItsMeaning I) {F : Expr}
    (hD : ∀ env, DefinedWithPowers I P env F → DefinedWithPowers I P env rubi05_05_02Rule023FunctionTimesLinearInArcsecOfFunctionByPartsNonconstantFunction.body ∧
      (I.ext.fn "u" [env "x"] ≠ 0 → SquareRootDefinedAndNonzero I (I.ext.fn "u" [env "x"] ^ 2) ∧ 1 - (I.ext.fn "u" [env "x"])⁻¹ ^ 2 ≠ 0))
    (hV : ∀ env, evalWithPowers I P env F = evalWithPowers I P env rubi05_05_02Rule023FunctionTimesLinearInArcsecOfFunctionByPartsNonconstantFunction.body) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi05_05_02Rule023FunctionTimesLinearInArcsecOfFunctionByPartsNonconstantFunction.conditions F rubi05_05_02Rule023FunctionTimesLinearInArcsecOfFunctionByPartsNonconstantFunction.result rubi05_05_02Rule023FunctionTimesLinearInArcsecOfFunctionByPartsNonconstantFunction.integrals := by
  refine L.shared_integral_rewriting_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.pow (.fn "u" (.args [(.var "x")])) (.int (-1)))))))
    (V' := derivative% {rubi05_05_02Rule023FunctionTimesLinearInArcsecOfFunctionByParts with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.pow (.fn "u" (.args [(.var "x")])) (.int (-1))))))
      integrals := []})
    (C := (.app2 .mul (.app2 .mul (.var "b") (.fn "u" (.args [(.var "x")]))) (.pow (.app2 .root (.pow (.fn "u" (.args [(.var "x")])) (.int 2)) (.int 2)) (.int (-1)))))
    (C' := derivative% {rubi05_05_02Rule023FunctionTimesLinearInArcsecOfFunctionByParts with
      result := (.app2 .mul (.app2 .mul (.var "b") (.fn "u" (.args [(.var "x")]))) (.pow (.app2 .root (.pow (.fn "u" (.args [(.var "x")])) (.int 2)) (.int 2)) (.int (-1))))
      integrals := []})
    (.inl rfl) rfl rfl (by decide) (-1) (.inr ⟨rfl, rfl⟩) fun env hc t hF hN y z hz => ?_
  replace hc := L.conditionHoldsWithPowers_of_allConditionsHold hc
  have hS := (hD _ ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hF)).2
  replace hN := hN.mono fun v hv => (hD _ ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hv)).1
  have hu := hN.mono fun v hv => trigonometric_inverseFunctionOfReciprocalU_facts (f := .arccos) L (by decide) ((definedWithPowers_of_containsSubterm _ (by decide)).1 hv)
  have ht := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hN.self_of_nhds
  rw [← (L.evalWithPowers_eq_exprValue_and_defined_iff _ F).1, hV, (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
  simp only [Function.update_self] at hS
  obtain ⟨D, N⟩ := differentiableAt_and_not_eventually_const_of_conditions L.pow dd dn (fun c h => hc c (List.mem_append_right _ h)) (hu.mono fun _ h => h.1) (hN.mono fun v hv => defined_trigonometric_vTimesInverseFunctionOfReciprocalU L (by decide) (by decide) (by decide) env v hv)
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
  simp only [rubi05_05_02Rule023FunctionTimesLinearInArcsecOfFunctionByPartsNonconstantFunction, rubi05_05_02Rule023FunctionTimesLinearInArcsecOfFunctionByParts, TermIsDefined, exprValue, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, evalWithPowers, evalArgumentsWithPowers, DefinedWithPowers,
    DefinedArgumentsWithPowers, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere, DefinedSomewhereWithPowers,
    Int.cast_neg, Int.cast_one, IsEmpty.forall_iff, IsDifferentiableTerm, Expr.varList, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false] at ht hz ⊢
  have o0 := FunctionHasDerivativeAt.arccos ic hf z0 rfl
  obtain ⟨o1, o2⟩ := o0
  have v1 : 1 + -(I.ext.fn "u" [t])⁻¹ ^ 2 = 1 + -(I.ext.fn "u" [t] ^ 2)⁻¹ := by rw [inv_pow]
  have m5 : ∀ᶠ v in 𝓝 t, I.ext.fnDefined "u" [v] := hu.mono fun _ h => h.1
  have w5 := k0.2
  subst hz
  simp only [Int.cast_ofNat, v0, v1, k3]
  repeat' apply And.intro
  all_goals first
    | assumption
    | tauto
    | ring1
    | (generalize I.root (I.ext.fn "u" [t] ^ 2) 2 = r at *
       generalize I.root (1 + -(I.ext.fn "u" [t] ^ 2)⁻¹) 2 = q at *
       try simp only [← w2]
       field_simp
       try simp only [← w2]
       try ring1)

theorem rubi05_05_02Rule023FunctionTimesLinearInArcsecOfFunctionByPartsNonconstantFunction_branch_cuts_thin_real_of_admits {E : HeadInterpretation ℝ} (hE : E.Admits HeadSemantics.real rubi05_05_02Rule023FunctionTimesLinearInArcsecOfFunctionByPartsNonconstantFunction.heads) :
    BranchCutsAreThin (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) "x" rubi05_05_02Rule023FunctionTimesLinearInArcsecOfFunctionByPartsNonconstantFunction.conditions rubi05_05_02Rule023FunctionTimesLinearInArcsecOfFunctionByPartsNonconstantFunction.body [uSquaredMinusOne] :=
  branchCutsAreThin_inverseFunctionOfReciprocalU_real (f := .arccos) (by decide) (by decide) (differentiableHeadHasItsMeaning_real (by simp [rubi05_05_02Rule023FunctionTimesLinearInArcsecOfFunctionByPartsNonconstantFunction.heads]) hE) (nonconstantHeadHasItsMeaning_real (by simp [rubi05_05_02Rule023FunctionTimesLinearInArcsecOfFunctionByPartsNonconstantFunction.heads]) hE)
    (fun _ h => h) (defined_trigonometric_vTimesInverseFunctionOfReciprocalU (.realWithHeads E) (by decide) (by decide) (by decide)) fun _ h => List.mem_append_right _ h

theorem rubi05_05_02Rule023FunctionTimesLinearInArcsecOfFunctionByPartsNonconstantFunction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_05_02Rule023FunctionTimesLinearInArcsecOfFunctionByPartsNonconstantFunction.heads rubi05_05_02Rule023FunctionTimesLinearInArcsecOfFunctionByPartsNonconstantFunction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_05_02Rule023FunctionTimesLinearInArcsecOfFunctionByPartsNonconstantFunction.heads, Heads.derivative, Heads.differentiable, Heads.nonconstant,
      Heads.nonconstantSymbol], fun E hE => ⟨(rubi05_05_02Rule023FunctionTimesLinearInArcsecOfFunctionByPartsNonconstantFunction_branch_cuts_thin_real_of_admits hE).branchCutsLeaveAPoint,
    rubi05_05_02Rule023FunctionTimesLinearInArcsecOfFunctionByPartsNonconstantFunction_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) (.real E)
      (derivativeHeadHasItsMeaning_real (by simp [rubi05_05_02Rule023FunctionTimesLinearInArcsecOfFunctionByPartsNonconstantFunction.heads]) hE) (differentiableHeadHasItsMeaning_real (by simp [rubi05_05_02Rule023FunctionTimesLinearInArcsecOfFunctionByPartsNonconstantFunction.heads]) hE) (nonconstantHeadHasItsMeaning_real (by simp [rubi05_05_02Rule023FunctionTimesLinearInArcsecOfFunctionByPartsNonconstantFunction.heads]) hE)
      (fun _ h => definedWithPowers_and_one_sub_inv_u_sq_ne_zero_real h) fun _ => evalWithPowers_undefinedOnBranchCutsOf _ _⟩⟩

/-- No interval is left out. -/
theorem rubi05_05_02Rule023FunctionTimesLinearInArcsecOfFunctionByPartsNonconstantFunction_branch_cuts_thin_real : rubi05_05_02Rule023FunctionTimesLinearInArcsecOfFunctionByPartsNonconstantFunction.OffCutThinReal rubi05_05_02Rule023FunctionTimesLinearInArcsecOfFunctionByPartsNonconstantFunction.heads := fun _ hE => rubi05_05_02Rule023FunctionTimesLinearInArcsecOfFunctionByPartsNonconstantFunction_branch_cuts_thin_real_of_admits hE

/-- Off the branch cut of `√(u²)`. -/
theorem rubi05_05_02Rule023FunctionTimesLinearInArcsecOfFunctionByPartsNonconstantFunction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_05_02Rule023FunctionTimesLinearInArcsecOfFunctionByPartsNonconstantFunction.heads rubi05_05_02Rule023FunctionTimesLinearInArcsecOfFunctionByPartsNonconstantFunction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_05_02Rule023FunctionTimesLinearInArcsecOfFunctionByPartsNonconstantFunction.heads, Heads.derivative, Heads.differentiable, Heads.nonconstant,
      Heads.nonconstantSymbol], fun E hE => ⟨branchCutsAreThin_inverseFunctionOfReciprocalU_complex (f := .arccos) (by decide) (by decide)
        (differentiableHeadHasItsMeaning_complex (by simp [rubi05_05_02Rule023FunctionTimesLinearInArcsecOfFunctionByPartsNonconstantFunction.heads]) hE) (nonconstantHeadHasItsMeaning_complex (by simp [rubi05_05_02Rule023FunctionTimesLinearInArcsecOfFunctionByPartsNonconstantFunction.heads]) hE) (defined_trigonometric_vTimesInverseFunctionOfReciprocalU (.complexWithHeads E) (by decide) (by decide) (by decide)) fun _ h => List.mem_append_right _ h,
    rubi05_05_02Rule023FunctionTimesLinearInArcsecOfFunctionByPartsNonconstantFunction_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E) (.complex E)
      (derivativeHeadHasItsMeaning_complex (by simp [rubi05_05_02Rule023FunctionTimesLinearInArcsecOfFunctionByPartsNonconstantFunction.heads]) hE) (differentiableHeadHasItsMeaning_complex (by simp [rubi05_05_02Rule023FunctionTimesLinearInArcsecOfFunctionByPartsNonconstantFunction.heads]) hE) (nonconstantHeadHasItsMeaning_complex (by simp [rubi05_05_02Rule023FunctionTimesLinearInArcsecOfFunctionByPartsNonconstantFunction.heads]) hE)
      (fun _ h => definedWithPowers_and_one_sub_inv_u_sq_ne_zero_complex (f := .arccos) (by decide) (by decide) (fun _ h => h) h) fun _ => evalWithPowers_undefinedOnBranchCutsOf _ _⟩⟩

/-- `rubi05_05_02Rule024FunctionTimesLinearInArccscOfFunctionByParts` for a differentiable `u` that is constant on no interval, off the points with `u² = 1` over ℝ
and off the branch cut of `√(u²)` over ℂ. -/
def rubi05_05_02Rule024FunctionTimesLinearInArccscOfFunctionByPartsNonconstantFunction : CalculusRule := {rubi05_05_02Rule024FunctionTimesLinearInArccscOfFunctionByParts with
  id := rubi05_05_02Rule024FunctionTimesLinearInArccscOfFunctionByParts.id ++ "NonconstantFunction"
  conditions := rubi05_05_02Rule024FunctionTimesLinearInArccscOfFunctionByParts.conditions ++ innerFunctionConditions (vTimesInverseFunctionOfReciprocalU .arcsin)
  offCutReal := [uSquaredMinusOne]
  offCutComplex := [uSquared]}

noncomputable def rubi05_05_02Rule024FunctionTimesLinearInArccscOfFunctionByPartsNonconstantFunction.heads : List HeadSemantics := [OSR.Heads.derivative,
    OSR.Heads.differentiable, OSR.Heads.nonconstant]

theorem rubi05_05_02Rule024FunctionTimesLinearInArccscOfFunctionByPartsNonconstantFunction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (R : ReciprocalRoots I)
    (rd : DerivativeHeadHasItsMeaning I) (dd : DifferentiableHeadHasItsMeaning I) (dn : NonconstantHeadHasItsMeaning I) {F : Expr}
    (hD : ∀ env, DefinedWithPowers I P env F → DefinedWithPowers I P env rubi05_05_02Rule024FunctionTimesLinearInArccscOfFunctionByPartsNonconstantFunction.body ∧
      (I.ext.fn "u" [env "x"] ≠ 0 → SquareRootDefinedAndNonzero I (I.ext.fn "u" [env "x"] ^ 2) ∧ 1 - (I.ext.fn "u" [env "x"])⁻¹ ^ 2 ≠ 0))
    (hV : ∀ env, evalWithPowers I P env F = evalWithPowers I P env rubi05_05_02Rule024FunctionTimesLinearInArccscOfFunctionByPartsNonconstantFunction.body) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi05_05_02Rule024FunctionTimesLinearInArccscOfFunctionByPartsNonconstantFunction.conditions F rubi05_05_02Rule024FunctionTimesLinearInArccscOfFunctionByPartsNonconstantFunction.result rubi05_05_02Rule024FunctionTimesLinearInArccscOfFunctionByPartsNonconstantFunction.integrals := by
  refine L.shared_integral_rewriting_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.pow (.fn "u" (.args [(.var "x")])) (.int (-1)))))))
    (V' := derivative% {rubi05_05_02Rule024FunctionTimesLinearInArccscOfFunctionByParts with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.pow (.fn "u" (.args [(.var "x")])) (.int (-1))))))
      integrals := []})
    (C := (.app2 .mul (.app2 .mul (.var "b") (.fn "u" (.args [(.var "x")]))) (.pow (.app2 .root (.pow (.fn "u" (.args [(.var "x")])) (.int 2)) (.int 2)) (.int (-1)))))
    (C' := derivative% {rubi05_05_02Rule024FunctionTimesLinearInArccscOfFunctionByParts with
      result := (.app2 .mul (.app2 .mul (.var "b") (.fn "u" (.args [(.var "x")]))) (.pow (.app2 .root (.pow (.fn "u" (.args [(.var "x")])) (.int 2)) (.int 2)) (.int (-1))))
      integrals := []})
    (.inl rfl) rfl rfl (by decide) 1 (.inl ⟨rfl, rfl⟩) fun env hc t hF hN y z hz => ?_
  replace hc := L.conditionHoldsWithPowers_of_allConditionsHold hc
  have hS := (hD _ ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hF)).2
  replace hN := hN.mono fun v hv => (hD _ ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hv)).1
  have hu := hN.mono fun v hv => trigonometric_inverseFunctionOfReciprocalU_facts (f := .arcsin) L (by decide) ((definedWithPowers_of_containsSubterm _ (by decide)).1 hv)
  have ht := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hN.self_of_nhds
  rw [← (L.evalWithPowers_eq_exprValue_and_defined_iff _ F).1, hV, (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
  simp only [Function.update_self] at hS
  obtain ⟨D, N⟩ := differentiableAt_and_not_eventually_const_of_conditions L.pow dd dn (fun c h => hc c (List.mem_append_right _ h)) (hu.mono fun _ h => h.1) (hN.mono fun v hv => defined_trigonometric_vTimesInverseFunctionOfReciprocalU L (by decide) (by decide) (by decide) env v hv)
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
  simp only [rubi05_05_02Rule024FunctionTimesLinearInArccscOfFunctionByPartsNonconstantFunction, rubi05_05_02Rule024FunctionTimesLinearInArccscOfFunctionByParts, TermIsDefined, exprValue, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, evalWithPowers, evalArgumentsWithPowers, DefinedWithPowers,
    DefinedArgumentsWithPowers, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere, DefinedSomewhereWithPowers,
    Int.cast_neg, Int.cast_one, IsEmpty.forall_iff, IsDifferentiableTerm, Expr.varList, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false] at ht hz ⊢
  have o0 := FunctionHasDerivativeAt.arcsin ic hf z0 rfl
  obtain ⟨o1, o2⟩ := o0
  have v1 : 1 + -(I.ext.fn "u" [t])⁻¹ ^ 2 = 1 + -(I.ext.fn "u" [t] ^ 2)⁻¹ := by rw [inv_pow]
  have m5 : ∀ᶠ v in 𝓝 t, I.ext.fnDefined "u" [v] := hu.mono fun _ h => h.1
  have w5 := k0.2
  subst hz
  simp only [Int.cast_ofNat, v0, v1, k3]
  repeat' apply And.intro
  all_goals first
    | assumption
    | tauto
    | ring1
    | (generalize I.root (I.ext.fn "u" [t] ^ 2) 2 = r at *
       generalize I.root (1 + -(I.ext.fn "u" [t] ^ 2)⁻¹) 2 = q at *
       try simp only [← w2]
       field_simp
       try simp only [← w2]
       try ring1)

theorem rubi05_05_02Rule024FunctionTimesLinearInArccscOfFunctionByPartsNonconstantFunction_branch_cuts_thin_real_of_admits {E : HeadInterpretation ℝ} (hE : E.Admits HeadSemantics.real rubi05_05_02Rule024FunctionTimesLinearInArccscOfFunctionByPartsNonconstantFunction.heads) :
    BranchCutsAreThin (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) "x" rubi05_05_02Rule024FunctionTimesLinearInArccscOfFunctionByPartsNonconstantFunction.conditions rubi05_05_02Rule024FunctionTimesLinearInArccscOfFunctionByPartsNonconstantFunction.body [uSquaredMinusOne] :=
  branchCutsAreThin_inverseFunctionOfReciprocalU_real (f := .arcsin) (by decide) (by decide) (differentiableHeadHasItsMeaning_real (by simp [rubi05_05_02Rule024FunctionTimesLinearInArccscOfFunctionByPartsNonconstantFunction.heads]) hE) (nonconstantHeadHasItsMeaning_real (by simp [rubi05_05_02Rule024FunctionTimesLinearInArccscOfFunctionByPartsNonconstantFunction.heads]) hE)
    (fun _ h => h) (defined_trigonometric_vTimesInverseFunctionOfReciprocalU (.realWithHeads E) (by decide) (by decide) (by decide)) fun _ h => List.mem_append_right _ h

theorem rubi05_05_02Rule024FunctionTimesLinearInArccscOfFunctionByPartsNonconstantFunction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_05_02Rule024FunctionTimesLinearInArccscOfFunctionByPartsNonconstantFunction.heads rubi05_05_02Rule024FunctionTimesLinearInArccscOfFunctionByPartsNonconstantFunction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_05_02Rule024FunctionTimesLinearInArccscOfFunctionByPartsNonconstantFunction.heads, Heads.derivative, Heads.differentiable, Heads.nonconstant,
      Heads.nonconstantSymbol], fun E hE => ⟨(rubi05_05_02Rule024FunctionTimesLinearInArccscOfFunctionByPartsNonconstantFunction_branch_cuts_thin_real_of_admits hE).branchCutsLeaveAPoint,
    rubi05_05_02Rule024FunctionTimesLinearInArccscOfFunctionByPartsNonconstantFunction_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) (.real E)
      (derivativeHeadHasItsMeaning_real (by simp [rubi05_05_02Rule024FunctionTimesLinearInArccscOfFunctionByPartsNonconstantFunction.heads]) hE) (differentiableHeadHasItsMeaning_real (by simp [rubi05_05_02Rule024FunctionTimesLinearInArccscOfFunctionByPartsNonconstantFunction.heads]) hE) (nonconstantHeadHasItsMeaning_real (by simp [rubi05_05_02Rule024FunctionTimesLinearInArccscOfFunctionByPartsNonconstantFunction.heads]) hE)
      (fun _ h => definedWithPowers_and_one_sub_inv_u_sq_ne_zero_real h) fun _ => evalWithPowers_undefinedOnBranchCutsOf _ _⟩⟩

/-- No interval is left out. -/
theorem rubi05_05_02Rule024FunctionTimesLinearInArccscOfFunctionByPartsNonconstantFunction_branch_cuts_thin_real : rubi05_05_02Rule024FunctionTimesLinearInArccscOfFunctionByPartsNonconstantFunction.OffCutThinReal rubi05_05_02Rule024FunctionTimesLinearInArccscOfFunctionByPartsNonconstantFunction.heads := fun _ hE => rubi05_05_02Rule024FunctionTimesLinearInArccscOfFunctionByPartsNonconstantFunction_branch_cuts_thin_real_of_admits hE

/-- Off the branch cut of `√(u²)`. -/
theorem rubi05_05_02Rule024FunctionTimesLinearInArccscOfFunctionByPartsNonconstantFunction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_05_02Rule024FunctionTimesLinearInArccscOfFunctionByPartsNonconstantFunction.heads rubi05_05_02Rule024FunctionTimesLinearInArccscOfFunctionByPartsNonconstantFunction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_05_02Rule024FunctionTimesLinearInArccscOfFunctionByPartsNonconstantFunction.heads, Heads.derivative, Heads.differentiable, Heads.nonconstant,
      Heads.nonconstantSymbol], fun E hE => ⟨branchCutsAreThin_inverseFunctionOfReciprocalU_complex (f := .arcsin) (by decide) (by decide)
        (differentiableHeadHasItsMeaning_complex (by simp [rubi05_05_02Rule024FunctionTimesLinearInArccscOfFunctionByPartsNonconstantFunction.heads]) hE) (nonconstantHeadHasItsMeaning_complex (by simp [rubi05_05_02Rule024FunctionTimesLinearInArccscOfFunctionByPartsNonconstantFunction.heads]) hE) (defined_trigonometric_vTimesInverseFunctionOfReciprocalU (.complexWithHeads E) (by decide) (by decide) (by decide)) fun _ h => List.mem_append_right _ h,
    rubi05_05_02Rule024FunctionTimesLinearInArccscOfFunctionByPartsNonconstantFunction_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E) (.complex E)
      (derivativeHeadHasItsMeaning_complex (by simp [rubi05_05_02Rule024FunctionTimesLinearInArccscOfFunctionByPartsNonconstantFunction.heads]) hE) (differentiableHeadHasItsMeaning_complex (by simp [rubi05_05_02Rule024FunctionTimesLinearInArccscOfFunctionByPartsNonconstantFunction.heads]) hE) (nonconstantHeadHasItsMeaning_complex (by simp [rubi05_05_02Rule024FunctionTimesLinearInArccscOfFunctionByPartsNonconstantFunction.heads]) hE)
      (fun _ h => definedWithPowers_and_one_sub_inv_u_sq_ne_zero_complex (f := .arcsin) (by decide) (by decide) (fun _ h => h) h) fun _ => evalWithPowers_undefinedOnBranchCutsOf _ _⟩⟩

/-- `rubi05_05_02UnreleasedRule023FunctionTimesLinearInArcsecOfFunctionByParts` for a differentiable `u` that is constant on no interval, off the points with `u² = 1` over ℝ
and off the branch cut of `√(u²)` over ℂ. -/
def rubi05_05_02UnreleasedRule023FunctionTimesLinearInArcsecOfFunctionByPartsNonconstantFunction : CalculusRule := {rubi05_05_02UnreleasedRule023FunctionTimesLinearInArcsecOfFunctionByParts with
  id := rubi05_05_02UnreleasedRule023FunctionTimesLinearInArcsecOfFunctionByParts.id ++ "NonconstantFunction"
  conditions := rubi05_05_02UnreleasedRule023FunctionTimesLinearInArcsecOfFunctionByParts.conditions ++ innerFunctionConditions (vTimesInverseFunctionOfReciprocalU .arccos)
  offCutReal := [uSquaredMinusOne]
  offCutComplex := [uSquared]}

noncomputable def rubi05_05_02UnreleasedRule023FunctionTimesLinearInArcsecOfFunctionByPartsNonconstantFunction.heads : List HeadSemantics := [OSR.Heads.derivative,
    OSR.Heads.differentiable, OSR.Heads.nonconstant]

theorem rubi05_05_02UnreleasedRule023FunctionTimesLinearInArcsecOfFunctionByPartsNonconstantFunction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (R : ReciprocalRoots I)
    (rd : DerivativeHeadHasItsMeaning I) (dd : DifferentiableHeadHasItsMeaning I) (dn : NonconstantHeadHasItsMeaning I) {F : Expr}
    (hD : ∀ env, DefinedWithPowers I P env F → DefinedWithPowers I P env rubi05_05_02UnreleasedRule023FunctionTimesLinearInArcsecOfFunctionByPartsNonconstantFunction.body ∧
      (I.ext.fn "u" [env "x"] ≠ 0 → SquareRootDefinedAndNonzero I (I.ext.fn "u" [env "x"] ^ 2) ∧ 1 - (I.ext.fn "u" [env "x"])⁻¹ ^ 2 ≠ 0))
    (hV : ∀ env, evalWithPowers I P env F = evalWithPowers I P env rubi05_05_02UnreleasedRule023FunctionTimesLinearInArcsecOfFunctionByPartsNonconstantFunction.body) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi05_05_02UnreleasedRule023FunctionTimesLinearInArcsecOfFunctionByPartsNonconstantFunction.conditions F rubi05_05_02UnreleasedRule023FunctionTimesLinearInArcsecOfFunctionByPartsNonconstantFunction.result rubi05_05_02UnreleasedRule023FunctionTimesLinearInArcsecOfFunctionByPartsNonconstantFunction.integrals := by
  refine L.shared_integral_rewriting_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.pow (.fn "u" (.args [(.var "x")])) (.int (-1)))))))
    (V' := derivative% {rubi05_05_02UnreleasedRule023FunctionTimesLinearInArcsecOfFunctionByParts with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.pow (.fn "u" (.args [(.var "x")])) (.int (-1))))))
      integrals := []})
    (C := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.fn "u" (.args [(.var "x")]))) (.pow (.app2 .root (.pow (.fn "u" (.args [(.var "x")])) (.int 2)) (.int 2)) (.int (-1)))))
    (C' := derivative% {rubi05_05_02UnreleasedRule023FunctionTimesLinearInArcsecOfFunctionByParts with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.fn "u" (.args [(.var "x")]))) (.pow (.app2 .root (.pow (.fn "u" (.args [(.var "x")])) (.int 2)) (.int 2)) (.int (-1))))
      integrals := []})
    (.inl rfl) rfl rfl (by decide) 1 (.inl ⟨rfl, rfl⟩) fun env hc t hF hN y z hz => ?_
  replace hc := L.conditionHoldsWithPowers_of_allConditionsHold hc
  have hS := (hD _ ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hF)).2
  replace hN := hN.mono fun v hv => (hD _ ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hv)).1
  have hu := hN.mono fun v hv => trigonometric_inverseFunctionOfReciprocalU_facts (f := .arccos) L (by decide) ((definedWithPowers_of_containsSubterm _ (by decide)).1 hv)
  have ht := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hN.self_of_nhds
  rw [← (L.evalWithPowers_eq_exprValue_and_defined_iff _ F).1, hV, (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
  simp only [Function.update_self] at hS
  obtain ⟨D, N⟩ := differentiableAt_and_not_eventually_const_of_conditions L.pow dd dn (fun c h => hc c (List.mem_append_right _ h)) (hu.mono fun _ h => h.1) (hN.mono fun v hv => defined_trigonometric_vTimesInverseFunctionOfReciprocalU L (by decide) (by decide) (by decide) env v hv)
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
  simp only [rubi05_05_02UnreleasedRule023FunctionTimesLinearInArcsecOfFunctionByPartsNonconstantFunction, rubi05_05_02UnreleasedRule023FunctionTimesLinearInArcsecOfFunctionByParts, TermIsDefined, exprValue, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, evalWithPowers, evalArgumentsWithPowers, DefinedWithPowers,
    DefinedArgumentsWithPowers, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere, DefinedSomewhereWithPowers,
    Int.cast_neg, Int.cast_one, IsEmpty.forall_iff, IsDifferentiableTerm, Expr.varList, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false] at ht hz ⊢
  have o0 := FunctionHasDerivativeAt.arccos ic hf z0 rfl
  obtain ⟨o1, o2⟩ := o0
  have v1 : 1 + -(I.ext.fn "u" [t])⁻¹ ^ 2 = 1 + -(I.ext.fn "u" [t] ^ 2)⁻¹ := by rw [inv_pow]
  have m5 : ∀ᶠ v in 𝓝 t, I.ext.fnDefined "u" [v] := hu.mono fun _ h => h.1
  have w5 := k0.2
  subst hz
  simp only [Int.cast_ofNat, v0, v1, k3]
  repeat' apply And.intro
  all_goals first
    | assumption
    | tauto
    | ring1
    | (generalize I.root (I.ext.fn "u" [t] ^ 2) 2 = r at *
       generalize I.root (1 + -(I.ext.fn "u" [t] ^ 2)⁻¹) 2 = q at *
       try simp only [← w2]
       field_simp
       try simp only [← w2]
       try ring1)

theorem rubi05_05_02UnreleasedRule023FunctionTimesLinearInArcsecOfFunctionByPartsNonconstantFunction_branch_cuts_thin_real_of_admits {E : HeadInterpretation ℝ} (hE : E.Admits HeadSemantics.real rubi05_05_02UnreleasedRule023FunctionTimesLinearInArcsecOfFunctionByPartsNonconstantFunction.heads) :
    BranchCutsAreThin (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) "x" rubi05_05_02UnreleasedRule023FunctionTimesLinearInArcsecOfFunctionByPartsNonconstantFunction.conditions rubi05_05_02UnreleasedRule023FunctionTimesLinearInArcsecOfFunctionByPartsNonconstantFunction.body [uSquaredMinusOne] :=
  branchCutsAreThin_inverseFunctionOfReciprocalU_real (f := .arccos) (by decide) (by decide) (differentiableHeadHasItsMeaning_real (by simp [rubi05_05_02UnreleasedRule023FunctionTimesLinearInArcsecOfFunctionByPartsNonconstantFunction.heads]) hE) (nonconstantHeadHasItsMeaning_real (by simp [rubi05_05_02UnreleasedRule023FunctionTimesLinearInArcsecOfFunctionByPartsNonconstantFunction.heads]) hE)
    (fun _ h => h) (defined_trigonometric_vTimesInverseFunctionOfReciprocalU (.realWithHeads E) (by decide) (by decide) (by decide)) fun _ h => List.mem_append_right _ h

theorem rubi05_05_02UnreleasedRule023FunctionTimesLinearInArcsecOfFunctionByPartsNonconstantFunction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_05_02UnreleasedRule023FunctionTimesLinearInArcsecOfFunctionByPartsNonconstantFunction.heads rubi05_05_02UnreleasedRule023FunctionTimesLinearInArcsecOfFunctionByPartsNonconstantFunction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_05_02UnreleasedRule023FunctionTimesLinearInArcsecOfFunctionByPartsNonconstantFunction.heads, Heads.derivative, Heads.differentiable, Heads.nonconstant,
      Heads.nonconstantSymbol], fun E hE => ⟨(rubi05_05_02UnreleasedRule023FunctionTimesLinearInArcsecOfFunctionByPartsNonconstantFunction_branch_cuts_thin_real_of_admits hE).branchCutsLeaveAPoint,
    rubi05_05_02UnreleasedRule023FunctionTimesLinearInArcsecOfFunctionByPartsNonconstantFunction_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) (.real E)
      (derivativeHeadHasItsMeaning_real (by simp [rubi05_05_02UnreleasedRule023FunctionTimesLinearInArcsecOfFunctionByPartsNonconstantFunction.heads]) hE) (differentiableHeadHasItsMeaning_real (by simp [rubi05_05_02UnreleasedRule023FunctionTimesLinearInArcsecOfFunctionByPartsNonconstantFunction.heads]) hE) (nonconstantHeadHasItsMeaning_real (by simp [rubi05_05_02UnreleasedRule023FunctionTimesLinearInArcsecOfFunctionByPartsNonconstantFunction.heads]) hE)
      (fun _ h => definedWithPowers_and_one_sub_inv_u_sq_ne_zero_real h) fun _ => evalWithPowers_undefinedOnBranchCutsOf _ _⟩⟩

/-- No interval is left out. -/
theorem rubi05_05_02UnreleasedRule023FunctionTimesLinearInArcsecOfFunctionByPartsNonconstantFunction_branch_cuts_thin_real : rubi05_05_02UnreleasedRule023FunctionTimesLinearInArcsecOfFunctionByPartsNonconstantFunction.OffCutThinReal rubi05_05_02UnreleasedRule023FunctionTimesLinearInArcsecOfFunctionByPartsNonconstantFunction.heads := fun _ hE => rubi05_05_02UnreleasedRule023FunctionTimesLinearInArcsecOfFunctionByPartsNonconstantFunction_branch_cuts_thin_real_of_admits hE

/-- Off the branch cut of `√(u²)`. -/
theorem rubi05_05_02UnreleasedRule023FunctionTimesLinearInArcsecOfFunctionByPartsNonconstantFunction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_05_02UnreleasedRule023FunctionTimesLinearInArcsecOfFunctionByPartsNonconstantFunction.heads rubi05_05_02UnreleasedRule023FunctionTimesLinearInArcsecOfFunctionByPartsNonconstantFunction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_05_02UnreleasedRule023FunctionTimesLinearInArcsecOfFunctionByPartsNonconstantFunction.heads, Heads.derivative, Heads.differentiable, Heads.nonconstant,
      Heads.nonconstantSymbol], fun E hE => ⟨branchCutsAreThin_inverseFunctionOfReciprocalU_complex (f := .arccos) (by decide) (by decide)
        (differentiableHeadHasItsMeaning_complex (by simp [rubi05_05_02UnreleasedRule023FunctionTimesLinearInArcsecOfFunctionByPartsNonconstantFunction.heads]) hE) (nonconstantHeadHasItsMeaning_complex (by simp [rubi05_05_02UnreleasedRule023FunctionTimesLinearInArcsecOfFunctionByPartsNonconstantFunction.heads]) hE) (defined_trigonometric_vTimesInverseFunctionOfReciprocalU (.complexWithHeads E) (by decide) (by decide) (by decide)) fun _ h => List.mem_append_right _ h,
    rubi05_05_02UnreleasedRule023FunctionTimesLinearInArcsecOfFunctionByPartsNonconstantFunction_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E) (.complex E)
      (derivativeHeadHasItsMeaning_complex (by simp [rubi05_05_02UnreleasedRule023FunctionTimesLinearInArcsecOfFunctionByPartsNonconstantFunction.heads]) hE) (differentiableHeadHasItsMeaning_complex (by simp [rubi05_05_02UnreleasedRule023FunctionTimesLinearInArcsecOfFunctionByPartsNonconstantFunction.heads]) hE) (nonconstantHeadHasItsMeaning_complex (by simp [rubi05_05_02UnreleasedRule023FunctionTimesLinearInArcsecOfFunctionByPartsNonconstantFunction.heads]) hE)
      (fun _ h => definedWithPowers_and_one_sub_inv_u_sq_ne_zero_complex (f := .arccos) (by decide) (by decide) (fun _ h => h) h) fun _ => evalWithPowers_undefinedOnBranchCutsOf _ _⟩⟩

/-- `rubi05_05_02UnreleasedRule024FunctionTimesLinearInArccscOfFunctionByParts` for a differentiable `u` that is constant on no interval, off the points with `u² = 1` over ℝ
and off the branch cut of `√(u²)` over ℂ. -/
def rubi05_05_02UnreleasedRule024FunctionTimesLinearInArccscOfFunctionByPartsNonconstantFunction : CalculusRule := {rubi05_05_02UnreleasedRule024FunctionTimesLinearInArccscOfFunctionByParts with
  id := rubi05_05_02UnreleasedRule024FunctionTimesLinearInArccscOfFunctionByParts.id ++ "NonconstantFunction"
  conditions := rubi05_05_02UnreleasedRule024FunctionTimesLinearInArccscOfFunctionByParts.conditions ++ innerFunctionConditions (vTimesInverseFunctionOfReciprocalU .arcsin)
  offCutReal := [uSquaredMinusOne]
  offCutComplex := [uSquared]}

noncomputable def rubi05_05_02UnreleasedRule024FunctionTimesLinearInArccscOfFunctionByPartsNonconstantFunction.heads : List HeadSemantics := [OSR.Heads.derivative,
    OSR.Heads.differentiable, OSR.Heads.nonconstant]

theorem rubi05_05_02UnreleasedRule024FunctionTimesLinearInArccscOfFunctionByPartsNonconstantFunction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (R : ReciprocalRoots I)
    (rd : DerivativeHeadHasItsMeaning I) (dd : DifferentiableHeadHasItsMeaning I) (dn : NonconstantHeadHasItsMeaning I) {F : Expr}
    (hD : ∀ env, DefinedWithPowers I P env F → DefinedWithPowers I P env rubi05_05_02UnreleasedRule024FunctionTimesLinearInArccscOfFunctionByPartsNonconstantFunction.body ∧
      (I.ext.fn "u" [env "x"] ≠ 0 → SquareRootDefinedAndNonzero I (I.ext.fn "u" [env "x"] ^ 2) ∧ 1 - (I.ext.fn "u" [env "x"])⁻¹ ^ 2 ≠ 0))
    (hV : ∀ env, evalWithPowers I P env F = evalWithPowers I P env rubi05_05_02UnreleasedRule024FunctionTimesLinearInArccscOfFunctionByPartsNonconstantFunction.body) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi05_05_02UnreleasedRule024FunctionTimesLinearInArccscOfFunctionByPartsNonconstantFunction.conditions F rubi05_05_02UnreleasedRule024FunctionTimesLinearInArccscOfFunctionByPartsNonconstantFunction.result rubi05_05_02UnreleasedRule024FunctionTimesLinearInArccscOfFunctionByPartsNonconstantFunction.integrals := by
  refine L.shared_integral_rewriting_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.pow (.fn "u" (.args [(.var "x")])) (.int (-1)))))))
    (V' := derivative% {rubi05_05_02UnreleasedRule024FunctionTimesLinearInArccscOfFunctionByParts with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.pow (.fn "u" (.args [(.var "x")])) (.int (-1))))))
      integrals := []})
    (C := (.app2 .mul (.app2 .mul (.var "b") (.fn "u" (.args [(.var "x")]))) (.pow (.app2 .root (.pow (.fn "u" (.args [(.var "x")])) (.int 2)) (.int 2)) (.int (-1)))))
    (C' := derivative% {rubi05_05_02UnreleasedRule024FunctionTimesLinearInArccscOfFunctionByParts with
      result := (.app2 .mul (.app2 .mul (.var "b") (.fn "u" (.args [(.var "x")]))) (.pow (.app2 .root (.pow (.fn "u" (.args [(.var "x")])) (.int 2)) (.int 2)) (.int (-1))))
      integrals := []})
    (.inl rfl) rfl rfl (by decide) 1 (.inl ⟨rfl, rfl⟩) fun env hc t hF hN y z hz => ?_
  replace hc := L.conditionHoldsWithPowers_of_allConditionsHold hc
  have hS := (hD _ ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hF)).2
  replace hN := hN.mono fun v hv => (hD _ ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hv)).1
  have hu := hN.mono fun v hv => trigonometric_inverseFunctionOfReciprocalU_facts (f := .arcsin) L (by decide) ((definedWithPowers_of_containsSubterm _ (by decide)).1 hv)
  have ht := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hN.self_of_nhds
  rw [← (L.evalWithPowers_eq_exprValue_and_defined_iff _ F).1, hV, (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
  simp only [Function.update_self] at hS
  obtain ⟨D, N⟩ := differentiableAt_and_not_eventually_const_of_conditions L.pow dd dn (fun c h => hc c (List.mem_append_right _ h)) (hu.mono fun _ h => h.1) (hN.mono fun v hv => defined_trigonometric_vTimesInverseFunctionOfReciprocalU L (by decide) (by decide) (by decide) env v hv)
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
  simp only [rubi05_05_02UnreleasedRule024FunctionTimesLinearInArccscOfFunctionByPartsNonconstantFunction, rubi05_05_02UnreleasedRule024FunctionTimesLinearInArccscOfFunctionByParts, TermIsDefined, exprValue, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, evalWithPowers, evalArgumentsWithPowers, DefinedWithPowers,
    DefinedArgumentsWithPowers, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere, DefinedSomewhereWithPowers,
    Int.cast_neg, Int.cast_one, IsEmpty.forall_iff, IsDifferentiableTerm, Expr.varList, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false] at ht hz ⊢
  have o0 := FunctionHasDerivativeAt.arcsin ic hf z0 rfl
  obtain ⟨o1, o2⟩ := o0
  have v1 : 1 + -(I.ext.fn "u" [t])⁻¹ ^ 2 = 1 + -(I.ext.fn "u" [t] ^ 2)⁻¹ := by rw [inv_pow]
  have m5 : ∀ᶠ v in 𝓝 t, I.ext.fnDefined "u" [v] := hu.mono fun _ h => h.1
  have w5 := k0.2
  subst hz
  simp only [Int.cast_ofNat, v0, v1, k3]
  repeat' apply And.intro
  all_goals first
    | assumption
    | tauto
    | ring1
    | (generalize I.root (I.ext.fn "u" [t] ^ 2) 2 = r at *
       generalize I.root (1 + -(I.ext.fn "u" [t] ^ 2)⁻¹) 2 = q at *
       try simp only [← w2]
       field_simp
       try simp only [← w2]
       try ring1)

theorem rubi05_05_02UnreleasedRule024FunctionTimesLinearInArccscOfFunctionByPartsNonconstantFunction_branch_cuts_thin_real_of_admits {E : HeadInterpretation ℝ} (hE : E.Admits HeadSemantics.real rubi05_05_02UnreleasedRule024FunctionTimesLinearInArccscOfFunctionByPartsNonconstantFunction.heads) :
    BranchCutsAreThin (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) "x" rubi05_05_02UnreleasedRule024FunctionTimesLinearInArccscOfFunctionByPartsNonconstantFunction.conditions rubi05_05_02UnreleasedRule024FunctionTimesLinearInArccscOfFunctionByPartsNonconstantFunction.body [uSquaredMinusOne] :=
  branchCutsAreThin_inverseFunctionOfReciprocalU_real (f := .arcsin) (by decide) (by decide) (differentiableHeadHasItsMeaning_real (by simp [rubi05_05_02UnreleasedRule024FunctionTimesLinearInArccscOfFunctionByPartsNonconstantFunction.heads]) hE) (nonconstantHeadHasItsMeaning_real (by simp [rubi05_05_02UnreleasedRule024FunctionTimesLinearInArccscOfFunctionByPartsNonconstantFunction.heads]) hE)
    (fun _ h => h) (defined_trigonometric_vTimesInverseFunctionOfReciprocalU (.realWithHeads E) (by decide) (by decide) (by decide)) fun _ h => List.mem_append_right _ h

theorem rubi05_05_02UnreleasedRule024FunctionTimesLinearInArccscOfFunctionByPartsNonconstantFunction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_05_02UnreleasedRule024FunctionTimesLinearInArccscOfFunctionByPartsNonconstantFunction.heads rubi05_05_02UnreleasedRule024FunctionTimesLinearInArccscOfFunctionByPartsNonconstantFunction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_05_02UnreleasedRule024FunctionTimesLinearInArccscOfFunctionByPartsNonconstantFunction.heads, Heads.derivative, Heads.differentiable, Heads.nonconstant,
      Heads.nonconstantSymbol], fun E hE => ⟨(rubi05_05_02UnreleasedRule024FunctionTimesLinearInArccscOfFunctionByPartsNonconstantFunction_branch_cuts_thin_real_of_admits hE).branchCutsLeaveAPoint,
    rubi05_05_02UnreleasedRule024FunctionTimesLinearInArccscOfFunctionByPartsNonconstantFunction_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) (.real E)
      (derivativeHeadHasItsMeaning_real (by simp [rubi05_05_02UnreleasedRule024FunctionTimesLinearInArccscOfFunctionByPartsNonconstantFunction.heads]) hE) (differentiableHeadHasItsMeaning_real (by simp [rubi05_05_02UnreleasedRule024FunctionTimesLinearInArccscOfFunctionByPartsNonconstantFunction.heads]) hE) (nonconstantHeadHasItsMeaning_real (by simp [rubi05_05_02UnreleasedRule024FunctionTimesLinearInArccscOfFunctionByPartsNonconstantFunction.heads]) hE)
      (fun _ h => definedWithPowers_and_one_sub_inv_u_sq_ne_zero_real h) fun _ => evalWithPowers_undefinedOnBranchCutsOf _ _⟩⟩

/-- No interval is left out. -/
theorem rubi05_05_02UnreleasedRule024FunctionTimesLinearInArccscOfFunctionByPartsNonconstantFunction_branch_cuts_thin_real : rubi05_05_02UnreleasedRule024FunctionTimesLinearInArccscOfFunctionByPartsNonconstantFunction.OffCutThinReal rubi05_05_02UnreleasedRule024FunctionTimesLinearInArccscOfFunctionByPartsNonconstantFunction.heads := fun _ hE => rubi05_05_02UnreleasedRule024FunctionTimesLinearInArccscOfFunctionByPartsNonconstantFunction_branch_cuts_thin_real_of_admits hE

/-- Off the branch cut of `√(u²)`. -/
theorem rubi05_05_02UnreleasedRule024FunctionTimesLinearInArccscOfFunctionByPartsNonconstantFunction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_05_02UnreleasedRule024FunctionTimesLinearInArccscOfFunctionByPartsNonconstantFunction.heads rubi05_05_02UnreleasedRule024FunctionTimesLinearInArccscOfFunctionByPartsNonconstantFunction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_05_02UnreleasedRule024FunctionTimesLinearInArccscOfFunctionByPartsNonconstantFunction.heads, Heads.derivative, Heads.differentiable, Heads.nonconstant,
      Heads.nonconstantSymbol], fun E hE => ⟨branchCutsAreThin_inverseFunctionOfReciprocalU_complex (f := .arcsin) (by decide) (by decide)
        (differentiableHeadHasItsMeaning_complex (by simp [rubi05_05_02UnreleasedRule024FunctionTimesLinearInArccscOfFunctionByPartsNonconstantFunction.heads]) hE) (nonconstantHeadHasItsMeaning_complex (by simp [rubi05_05_02UnreleasedRule024FunctionTimesLinearInArccscOfFunctionByPartsNonconstantFunction.heads]) hE) (defined_trigonometric_vTimesInverseFunctionOfReciprocalU (.complexWithHeads E) (by decide) (by decide) (by decide)) fun _ h => List.mem_append_right _ h,
    rubi05_05_02UnreleasedRule024FunctionTimesLinearInArccscOfFunctionByPartsNonconstantFunction_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E) (.complex E)
      (derivativeHeadHasItsMeaning_complex (by simp [rubi05_05_02UnreleasedRule024FunctionTimesLinearInArccscOfFunctionByPartsNonconstantFunction.heads]) hE) (differentiableHeadHasItsMeaning_complex (by simp [rubi05_05_02UnreleasedRule024FunctionTimesLinearInArccscOfFunctionByPartsNonconstantFunction.heads]) hE) (nonconstantHeadHasItsMeaning_complex (by simp [rubi05_05_02UnreleasedRule024FunctionTimesLinearInArccscOfFunctionByPartsNonconstantFunction.heads]) hE)
      (fun _ h => definedWithPowers_and_one_sub_inv_u_sq_ne_zero_complex (f := .arcsin) (by decide) (by decide) (fun _ h => h) h) fun _ => evalWithPowers_undefinedOnBranchCutsOf _ _⟩⟩


end

end OSR.Rubi
