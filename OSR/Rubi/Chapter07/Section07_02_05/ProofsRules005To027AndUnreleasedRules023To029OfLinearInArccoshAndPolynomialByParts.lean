module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_02_05.StatedRules005To029AndUnreleasedRules023To029
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.BranchCuts
import OSR.Toolkit.ReductionScale
import OSR.Toolkit.SharedIntegrals

@[expose] public section
noncomputable section

/-! # Rubi section 7.2.5: integration by parts with an integral of a general function

`√(1 - c² x²)/(√(-1 + c x) √(1 + c x))` is locally constant off the cut of `√(1 - c² x²)`. Over ℝ this root has no value
where `arccosh(c x)` has one, so the rules are proved over ℂ only, off the cut. -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem Section07_02_05.branchCutsAreThin_one_sub_sq {E : HeadInterpretation ℂ} {cs : List Condition} {F : Expr}
    (h : ∀ (env : String → ℂ) (v : ℂ), DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      (Function.update env "x" v) F → (FieldInterpretation.complex.withHeadInterpretation E).fnDefined .arccosh (env "c" * v)) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x" cs F
      [(.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2))))] := by
  refine branchCutsAreThin_of_hasNonzeroDerivativeNear fun env _ t ht e he => ?_
  obtain rfl := List.mem_singleton.1 he
  have K := PowerDerivativeLaws.complexWithHeads E
  have hc : env "c" ≠ 0 := fun h0 => by
    have h1 := h env t ht.self_of_nhds
    simp [h0, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex] at h1
    exact absurd h1 (by simp [Complex.slitPlane])
  refine ⟨.of_forall fun v => by simp [DefinedWithPowers, evalWithPowers], ?_⟩
  refine (((HasNonzeroDerivativeNear.sq t).const_mul (c := -env "c" ^ 2) (neg_ne_zero.2 (pow_ne_zero 2 hc))).const_add 1).congr
    fun v => ?_
  simp [evalWithPowers, K.pow_two]

theorem rubi07_02_05Rule005PolynomialTimesLinearInArccoshByParts_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (hc : ArccoshDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi07_02_05Rule005PolynomialTimesLinearInArccoshByParts.conditions (undefinedOnBranchCutsOf rubi07_02_05Rule005PolynomialTimesLinearInArccoshByParts.body rubi07_02_05Rule005PolynomialTimesLinearInArccoshByParts.offCutComplex) rubi07_02_05Rule005PolynomialTimesLinearInArccoshByParts.result rubi07_02_05Rule005PolynomialTimesLinearInArccoshByParts.integrals := by
  refine L.shared_integral_rewriting_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "c") (.var "x"))))))
    (V' := derivative% {rubi07_02_05Rule005PolynomialTimesLinearInArccoshByParts with result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "c") (.var "x"))))), integrals := []})
    (T := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int 2))) (.pow (.app2 .mul (.app2 .root (.app2 .add (.int (-1)) (.app2 .mul (.var "c") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int 2))) (.int (-1)))) (.var "I2"))))
    (C := (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int 2))) (.pow (.app2 .mul (.app2 .root (.app2 .add (.int (-1)) (.app2 .mul (.var "c") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int 2))) (.int (-1)))))
    (C' := derivative% {rubi07_02_05Rule005PolynomialTimesLinearInArccoshByParts with result := (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int 2))) (.pow (.app2 .mul (.app2 .root (.app2 .add (.int (-1)) (.app2 .mul (.var "c") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int 2))) (.int (-1)))), integrals := []})
    (.inl rfl) rfl rfl (by decide) (-1) (.inr ⟨rfl, rfl⟩) fun env _ x hF hN y z hz => ?_
  simp only [rubi07_02_05Rule005PolynomialTimesLinearInArccoshByParts, undefinedOnBranchCutsOf, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, true_and, and_true,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    IsEmpty.forall_iff, IsDifferentiableTerm, evalWithPowers,
    evalArgumentsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, Expr.varList, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.fnDefined .arccosh (env "c" * x) := by tauto
  have hR : P.powDefined (1 + -1 * env "c" ^ 2 * x ^ 2) (1 / 2) := hF.2.2.elim (fun h => (one_half_ne_int h.2.choose h.2.choose_spec.1).elim) id
  obtain ⟨g1, g2⟩ := hc.eventually_sqrt_factors_defined_ne_zero ic (c := env "c") (hN.mono fun v hv => by tauto)
  obtain ⟨g5, g6⟩ := g1.self_of_nhds
  obtain ⟨g3, g4⟩ := g2.self_of_nhds
  have g7 := mul_ne_zero g3 g4
  have z0 : -1 + (env "c" * x) ≠ 0 := fun h => pow_ne_zero 2 g3 ((ic.root_sq _ g5).trans h)
  have z1 : 1 + (env "c" * x) ≠ 0 := fun h => pow_ne_zero 2 g4 ((ic.root_sq _ g6).trans h)
  obtain ⟨s0, o0⟩ := FunctionHasDerivativeAt.arccosh hc l0 z0 rfl
  have w0 := L.pow.ne_zero _ _ hR
  have w1 : (1 + -1 * env "c" ^ 2 * x ^ 2)⁻¹ =
      -((1 + (env "c" * x))⁻¹ * (-1 + (env "c" * x))⁻¹) := by
    rw [← mul_inv, ← inv_neg]
    congr 1
    ring
  have j0 : I.rootDefined (1 + -1 * env "c" ^ 2 * x ^ 2) 2 := L.root_of_half _ _ 1 hR (by push_cast; norm_num)
  have q0 := ic.root_ne_zero j0 w0
  have u0 := ic.root_sq _ j0
  have u1 := ic.root_sq _ g6
  have u2 := ic.root_sq _ g5
  subst hz
  repeat' apply And.intro
  all_goals first
    | assumption
    | tauto
    | ring1
    | (try rw [w1]
       clear hF hN g1 g2 hR s0 o0
       generalize I.root (1 + env "c" * x) 2 = A at *
       generalize I.root (-1 + env "c" * x) 2 = B at *
       generalize I.root (1 + -1 * env "c" ^ 2 * x ^ 2) 2 = S at *
       field_simp
       ring)

theorem rubi07_02_05Rule005PolynomialTimesLinearInArccoshByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_05Rule005PolynomialTimesLinearInArccoshByParts.heads rubi07_02_05Rule005PolynomialTimesLinearInArccoshByParts .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_05Rule005PolynomialTimesLinearInArccoshByParts.heads], fun E _ => ⟨Section07_02_05.branchCutsAreThin_one_sub_sq fun env v hv => by
      simp [rubi07_02_05Rule005PolynomialTimesLinearInArccoshByParts, DefinedWithPowers, evalWithPowers] at hv
      exact hv.2,
    rubi07_02_05Rule005PolynomialTimesLinearInArccoshByParts_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E) (ArccoshDerivativeLaws.complex_with_heads E)⟩⟩

theorem rubi07_02_05Rule008PolynomialTimesLinearPowerTimesLinearInArccoshByParts_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (hc : ArccoshDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi07_02_05Rule008PolynomialTimesLinearPowerTimesLinearInArccoshByParts.conditions (undefinedOnBranchCutsOf rubi07_02_05Rule008PolynomialTimesLinearPowerTimesLinearInArccoshByParts.body rubi07_02_05Rule008PolynomialTimesLinearPowerTimesLinearInArccoshByParts.offCutComplex) rubi07_02_05Rule008PolynomialTimesLinearPowerTimesLinearInArccoshByParts.result rubi07_02_05Rule008PolynomialTimesLinearPowerTimesLinearInArccoshByParts.integrals := by
  refine L.shared_integral_rewriting_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "c") (.var "x"))))))
    (V' := derivative% {rubi07_02_05Rule008PolynomialTimesLinearPowerTimesLinearInArccoshByParts with result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "c") (.var "x"))))), integrals := []})
    (T := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int 2))) (.pow (.app2 .mul (.app2 .root (.app2 .add (.int (-1)) (.app2 .mul (.var "c") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int 2))) (.int (-1)))) (.var "I2"))))
    (C := (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int 2))) (.pow (.app2 .mul (.app2 .root (.app2 .add (.int (-1)) (.app2 .mul (.var "c") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int 2))) (.int (-1)))))
    (C' := derivative% {rubi07_02_05Rule008PolynomialTimesLinearPowerTimesLinearInArccoshByParts with result := (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int 2))) (.pow (.app2 .mul (.app2 .root (.app2 .add (.int (-1)) (.app2 .mul (.var "c") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int 2))) (.int (-1)))), integrals := []})
    (.inl rfl) rfl rfl (by decide) (-1) (.inr ⟨rfl, rfl⟩) fun env _ x hF hN y z hz => ?_
  simp only [rubi07_02_05Rule008PolynomialTimesLinearPowerTimesLinearInArccoshByParts, undefinedOnBranchCutsOf, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, true_and, and_true,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    IsEmpty.forall_iff, IsDifferentiableTerm, evalWithPowers,
    evalArgumentsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, Expr.varList, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.fnDefined .arccosh (env "c" * x) := by tauto
  have hR : P.powDefined (1 + -1 * env "c" ^ 2 * x ^ 2) (1 / 2) := hF.2.2.elim (fun h => (one_half_ne_int h.2.choose h.2.choose_spec.1).elim) id
  obtain ⟨g1, g2⟩ := hc.eventually_sqrt_factors_defined_ne_zero ic (c := env "c") (hN.mono fun v hv => by tauto)
  obtain ⟨g5, g6⟩ := g1.self_of_nhds
  obtain ⟨g3, g4⟩ := g2.self_of_nhds
  have g7 := mul_ne_zero g3 g4
  have z0 : -1 + (env "c" * x) ≠ 0 := fun h => pow_ne_zero 2 g3 ((ic.root_sq _ g5).trans h)
  have z1 : 1 + (env "c" * x) ≠ 0 := fun h => pow_ne_zero 2 g4 ((ic.root_sq _ g6).trans h)
  obtain ⟨s0, o0⟩ := FunctionHasDerivativeAt.arccosh hc l0 z0 rfl
  have w0 := L.pow.ne_zero _ _ hR
  have w1 : (1 + -1 * env "c" ^ 2 * x ^ 2)⁻¹ =
      -((1 + (env "c" * x))⁻¹ * (-1 + (env "c" * x))⁻¹) := by
    rw [← mul_inv, ← inv_neg]
    congr 1
    ring
  have j0 : I.rootDefined (1 + -1 * env "c" ^ 2 * x ^ 2) 2 := L.root_of_half _ _ 1 hR (by push_cast; norm_num)
  have q0 := ic.root_ne_zero j0 w0
  have u0 := ic.root_sq _ j0
  have u1 := ic.root_sq _ g6
  have u2 := ic.root_sq _ g5
  subst hz
  repeat' apply And.intro
  all_goals first
    | assumption
    | tauto
    | ring1
    | (try rw [w1]
       clear hF hN g1 g2 hR s0 o0
       generalize I.root (1 + env "c" * x) 2 = A at *
       generalize I.root (-1 + env "c" * x) 2 = B at *
       generalize I.root (1 + -1 * env "c" ^ 2 * x ^ 2) 2 = S at *
       field_simp
       ring)

theorem rubi07_02_05Rule008PolynomialTimesLinearPowerTimesLinearInArccoshByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_05Rule008PolynomialTimesLinearPowerTimesLinearInArccoshByParts.heads rubi07_02_05Rule008PolynomialTimesLinearPowerTimesLinearInArccoshByParts .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_05Rule008PolynomialTimesLinearPowerTimesLinearInArccoshByParts.heads], fun E _ => ⟨Section07_02_05.branchCutsAreThin_one_sub_sq fun env v hv => by
      simp [rubi07_02_05Rule008PolynomialTimesLinearPowerTimesLinearInArccoshByParts, DefinedWithPowers, evalWithPowers] at hv
      exact hv.2,
    rubi07_02_05Rule008PolynomialTimesLinearPowerTimesLinearInArccoshByParts_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E) (ArccoshDerivativeLaws.complex_with_heads E)⟩⟩

theorem rubi07_02_05Rule027FunctionTimesLinearInArccoshByParts_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (hc : ArccoshDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi07_02_05Rule027FunctionTimesLinearInArccoshByParts.conditions (undefinedOnBranchCutsOf rubi07_02_05Rule027FunctionTimesLinearInArccoshByParts.body rubi07_02_05Rule027FunctionTimesLinearInArccoshByParts.offCutComplex) rubi07_02_05Rule027FunctionTimesLinearInArccoshByParts.result rubi07_02_05Rule027FunctionTimesLinearInArccoshByParts.integrals := by
  refine L.shared_integral_rewriting_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "c") (.var "x"))))))
    (V' := derivative% {rubi07_02_05Rule027FunctionTimesLinearInArccoshByParts with result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "c") (.var "x"))))), integrals := []})
    (T := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int 2))) (.pow (.app2 .mul (.app2 .root (.app2 .add (.int (-1)) (.app2 .mul (.var "c") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int 2))) (.int (-1)))) (.var "I2"))))
    (C := (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int 2))) (.pow (.app2 .mul (.app2 .root (.app2 .add (.int (-1)) (.app2 .mul (.var "c") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int 2))) (.int (-1)))))
    (C' := derivative% {rubi07_02_05Rule027FunctionTimesLinearInArccoshByParts with result := (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int 2))) (.pow (.app2 .mul (.app2 .root (.app2 .add (.int (-1)) (.app2 .mul (.var "c") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int 2))) (.int (-1)))), integrals := []})
    (.inl rfl) rfl rfl (by decide) (-1) (.inr ⟨rfl, rfl⟩) fun env _ x hF hN y z hz => ?_
  simp only [rubi07_02_05Rule027FunctionTimesLinearInArccoshByParts, undefinedOnBranchCutsOf, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, true_and, and_true,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    IsEmpty.forall_iff, IsDifferentiableTerm, evalWithPowers,
    evalArgumentsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, Expr.varList, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.fnDefined .arccosh (env "c" * x) := by tauto
  have hR : P.powDefined (1 + -1 * env "c" ^ 2 * x ^ 2) (1 / 2) := hF.2.2.elim (fun h => (one_half_ne_int h.2.choose h.2.choose_spec.1).elim) id
  obtain ⟨g1, g2⟩ := hc.eventually_sqrt_factors_defined_ne_zero ic (c := env "c") (hN.mono fun v hv => by tauto)
  obtain ⟨g5, g6⟩ := g1.self_of_nhds
  obtain ⟨g3, g4⟩ := g2.self_of_nhds
  have g7 := mul_ne_zero g3 g4
  have z0 : -1 + (env "c" * x) ≠ 0 := fun h => pow_ne_zero 2 g3 ((ic.root_sq _ g5).trans h)
  have z1 : 1 + (env "c" * x) ≠ 0 := fun h => pow_ne_zero 2 g4 ((ic.root_sq _ g6).trans h)
  obtain ⟨s0, o0⟩ := FunctionHasDerivativeAt.arccosh hc l0 z0 rfl
  have w0 := L.pow.ne_zero _ _ hR
  have w1 : (1 + -1 * env "c" ^ 2 * x ^ 2)⁻¹ =
      -((1 + (env "c" * x))⁻¹ * (-1 + (env "c" * x))⁻¹) := by
    rw [← mul_inv, ← inv_neg]
    congr 1
    ring
  have j0 : I.rootDefined (1 + -1 * env "c" ^ 2 * x ^ 2) 2 := L.root_of_half _ _ 1 hR (by push_cast; norm_num)
  have q0 := ic.root_ne_zero j0 w0
  have u0 := ic.root_sq _ j0
  have u1 := ic.root_sq _ g6
  have u2 := ic.root_sq _ g5
  subst hz
  repeat' apply And.intro
  all_goals first
    | assumption
    | tauto
    | ring1
    | (try rw [w1]
       clear hF hN g1 g2 hR s0 o0
       generalize I.root (1 + env "c" * x) 2 = A at *
       generalize I.root (-1 + env "c" * x) 2 = B at *
       generalize I.root (1 + -1 * env "c" ^ 2 * x ^ 2) 2 = S at *
       field_simp
       ring)

theorem rubi07_02_05Rule027FunctionTimesLinearInArccoshByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_05Rule027FunctionTimesLinearInArccoshByParts.heads rubi07_02_05Rule027FunctionTimesLinearInArccoshByParts .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_05Rule027FunctionTimesLinearInArccoshByParts.heads], fun E _ => ⟨Section07_02_05.branchCutsAreThin_one_sub_sq fun env v hv => by
      simp [rubi07_02_05Rule027FunctionTimesLinearInArccoshByParts, DefinedWithPowers, evalWithPowers] at hv
      exact hv.2,
    rubi07_02_05Rule027FunctionTimesLinearInArccoshByParts_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E) (ArccoshDerivativeLaws.complex_with_heads E)⟩⟩

theorem rubi07_02_05UnreleasedRule023PolynomialTimesLinearInArccoshByParts_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (hc : ArccoshDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi07_02_05UnreleasedRule023PolynomialTimesLinearInArccoshByParts.conditions (undefinedOnBranchCutsOf rubi07_02_05UnreleasedRule023PolynomialTimesLinearInArccoshByParts.body rubi07_02_05UnreleasedRule023PolynomialTimesLinearInArccoshByParts.offCutComplex) rubi07_02_05UnreleasedRule023PolynomialTimesLinearInArccoshByParts.result rubi07_02_05UnreleasedRule023PolynomialTimesLinearInArccoshByParts.integrals := by
  refine L.shared_integral_rewriting_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "c") (.var "x"))))))
    (V' := derivative% {rubi07_02_05UnreleasedRule023PolynomialTimesLinearInArccoshByParts with result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "c") (.var "x"))))), integrals := []})
    (T := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int 2))) (.pow (.app2 .mul (.app2 .root (.app2 .add (.int (-1)) (.app2 .mul (.var "c") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int 2))) (.int (-1)))) (.var "I2")))
    (C := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int 2))) (.pow (.app2 .mul (.app2 .root (.app2 .add (.int (-1)) (.app2 .mul (.var "c") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int 2))) (.int (-1)))))
    (C' := derivative% {rubi07_02_05UnreleasedRule023PolynomialTimesLinearInArccoshByParts with result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int 2))) (.pow (.app2 .mul (.app2 .root (.app2 .add (.int (-1)) (.app2 .mul (.var "c") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int 2))) (.int (-1)))), integrals := []})
    (.inl rfl) rfl rfl (by decide) 1 (.inl ⟨rfl, rfl⟩) fun env _ x hF hN y z hz => ?_
  simp only [rubi07_02_05UnreleasedRule023PolynomialTimesLinearInArccoshByParts, undefinedOnBranchCutsOf, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, true_and, and_true,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    IsEmpty.forall_iff, IsDifferentiableTerm, evalWithPowers,
    evalArgumentsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, Expr.varList, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.fnDefined .arccosh (env "c" * x) := by tauto
  have hR : P.powDefined (1 + -1 * env "c" ^ 2 * x ^ 2) (1 / 2) := hF.2.2.elim (fun h => (one_half_ne_int h.2.choose h.2.choose_spec.1).elim) id
  obtain ⟨g1, g2⟩ := hc.eventually_sqrt_factors_defined_ne_zero ic (c := env "c") (hN.mono fun v hv => by tauto)
  obtain ⟨g5, g6⟩ := g1.self_of_nhds
  obtain ⟨g3, g4⟩ := g2.self_of_nhds
  have g7 := mul_ne_zero g3 g4
  have z0 : -1 + (env "c" * x) ≠ 0 := fun h => pow_ne_zero 2 g3 ((ic.root_sq _ g5).trans h)
  have z1 : 1 + (env "c" * x) ≠ 0 := fun h => pow_ne_zero 2 g4 ((ic.root_sq _ g6).trans h)
  obtain ⟨s0, o0⟩ := FunctionHasDerivativeAt.arccosh hc l0 z0 rfl
  have w0 := L.pow.ne_zero _ _ hR
  have w1 : (1 + -1 * env "c" ^ 2 * x ^ 2)⁻¹ =
      -((1 + (env "c" * x))⁻¹ * (-1 + (env "c" * x))⁻¹) := by
    rw [← mul_inv, ← inv_neg]
    congr 1
    ring
  have j0 : I.rootDefined (1 + -1 * env "c" ^ 2 * x ^ 2) 2 := L.root_of_half _ _ 1 hR (by push_cast; norm_num)
  have q0 := ic.root_ne_zero j0 w0
  have u0 := ic.root_sq _ j0
  have u1 := ic.root_sq _ g6
  have u2 := ic.root_sq _ g5
  subst hz
  repeat' apply And.intro
  all_goals first
    | assumption
    | tauto
    | ring1
    | (try rw [w1]
       clear hF hN g1 g2 hR s0 o0
       generalize I.root (1 + env "c" * x) 2 = A at *
       generalize I.root (-1 + env "c" * x) 2 = B at *
       generalize I.root (1 + -1 * env "c" ^ 2 * x ^ 2) 2 = S at *
       field_simp
       ring)

theorem rubi07_02_05UnreleasedRule023PolynomialTimesLinearInArccoshByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_05UnreleasedRule023PolynomialTimesLinearInArccoshByParts.heads rubi07_02_05UnreleasedRule023PolynomialTimesLinearInArccoshByParts .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_05UnreleasedRule023PolynomialTimesLinearInArccoshByParts.heads], fun E _ => ⟨Section07_02_05.branchCutsAreThin_one_sub_sq fun env v hv => by
      simp [rubi07_02_05UnreleasedRule023PolynomialTimesLinearInArccoshByParts, DefinedWithPowers, evalWithPowers] at hv
      exact hv.2,
    rubi07_02_05UnreleasedRule023PolynomialTimesLinearInArccoshByParts_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E) (ArccoshDerivativeLaws.complex_with_heads E)⟩⟩

theorem rubi07_02_05UnreleasedRule024PolynomialTimesLinearPowerTimesLinearInArccoshByParts_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (hc : ArccoshDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi07_02_05UnreleasedRule024PolynomialTimesLinearPowerTimesLinearInArccoshByParts.conditions (undefinedOnBranchCutsOf rubi07_02_05UnreleasedRule024PolynomialTimesLinearPowerTimesLinearInArccoshByParts.body rubi07_02_05UnreleasedRule024PolynomialTimesLinearPowerTimesLinearInArccoshByParts.offCutComplex) rubi07_02_05UnreleasedRule024PolynomialTimesLinearPowerTimesLinearInArccoshByParts.result rubi07_02_05UnreleasedRule024PolynomialTimesLinearPowerTimesLinearInArccoshByParts.integrals := by
  refine L.shared_integral_rewriting_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "c") (.var "x"))))))
    (V' := derivative% {rubi07_02_05UnreleasedRule024PolynomialTimesLinearPowerTimesLinearInArccoshByParts with result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "c") (.var "x"))))), integrals := []})
    (T := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int 2))) (.pow (.app2 .mul (.app2 .root (.app2 .add (.int (-1)) (.app2 .mul (.var "c") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int 2))) (.int (-1)))) (.var "I2")))
    (C := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int 2))) (.pow (.app2 .mul (.app2 .root (.app2 .add (.int (-1)) (.app2 .mul (.var "c") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int 2))) (.int (-1)))))
    (C' := derivative% {rubi07_02_05UnreleasedRule024PolynomialTimesLinearPowerTimesLinearInArccoshByParts with result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int 2))) (.pow (.app2 .mul (.app2 .root (.app2 .add (.int (-1)) (.app2 .mul (.var "c") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int 2))) (.int (-1)))), integrals := []})
    (.inl rfl) rfl rfl (by decide) 1 (.inl ⟨rfl, rfl⟩) fun env _ x hF hN y z hz => ?_
  simp only [rubi07_02_05UnreleasedRule024PolynomialTimesLinearPowerTimesLinearInArccoshByParts, undefinedOnBranchCutsOf, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, true_and, and_true,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    IsEmpty.forall_iff, IsDifferentiableTerm, evalWithPowers,
    evalArgumentsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, Expr.varList, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.fnDefined .arccosh (env "c" * x) := by tauto
  have hR : P.powDefined (1 + -1 * env "c" ^ 2 * x ^ 2) (1 / 2) := hF.2.2.elim (fun h => (one_half_ne_int h.2.choose h.2.choose_spec.1).elim) id
  obtain ⟨g1, g2⟩ := hc.eventually_sqrt_factors_defined_ne_zero ic (c := env "c") (hN.mono fun v hv => by tauto)
  obtain ⟨g5, g6⟩ := g1.self_of_nhds
  obtain ⟨g3, g4⟩ := g2.self_of_nhds
  have g7 := mul_ne_zero g3 g4
  have z0 : -1 + (env "c" * x) ≠ 0 := fun h => pow_ne_zero 2 g3 ((ic.root_sq _ g5).trans h)
  have z1 : 1 + (env "c" * x) ≠ 0 := fun h => pow_ne_zero 2 g4 ((ic.root_sq _ g6).trans h)
  obtain ⟨s0, o0⟩ := FunctionHasDerivativeAt.arccosh hc l0 z0 rfl
  have w0 := L.pow.ne_zero _ _ hR
  have w1 : (1 + -1 * env "c" ^ 2 * x ^ 2)⁻¹ =
      -((1 + (env "c" * x))⁻¹ * (-1 + (env "c" * x))⁻¹) := by
    rw [← mul_inv, ← inv_neg]
    congr 1
    ring
  have j0 : I.rootDefined (1 + -1 * env "c" ^ 2 * x ^ 2) 2 := L.root_of_half _ _ 1 hR (by push_cast; norm_num)
  have q0 := ic.root_ne_zero j0 w0
  have u0 := ic.root_sq _ j0
  have u1 := ic.root_sq _ g6
  have u2 := ic.root_sq _ g5
  subst hz
  repeat' apply And.intro
  all_goals first
    | assumption
    | tauto
    | ring1
    | (try rw [w1]
       clear hF hN g1 g2 hR s0 o0
       generalize I.root (1 + env "c" * x) 2 = A at *
       generalize I.root (-1 + env "c" * x) 2 = B at *
       generalize I.root (1 + -1 * env "c" ^ 2 * x ^ 2) 2 = S at *
       field_simp
       ring)

theorem rubi07_02_05UnreleasedRule024PolynomialTimesLinearPowerTimesLinearInArccoshByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_05UnreleasedRule024PolynomialTimesLinearPowerTimesLinearInArccoshByParts.heads rubi07_02_05UnreleasedRule024PolynomialTimesLinearPowerTimesLinearInArccoshByParts .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_05UnreleasedRule024PolynomialTimesLinearPowerTimesLinearInArccoshByParts.heads], fun E _ => ⟨Section07_02_05.branchCutsAreThin_one_sub_sq fun env v hv => by
      simp [rubi07_02_05UnreleasedRule024PolynomialTimesLinearPowerTimesLinearInArccoshByParts, DefinedWithPowers, evalWithPowers] at hv
      exact hv.2,
    rubi07_02_05UnreleasedRule024PolynomialTimesLinearPowerTimesLinearInArccoshByParts_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E) (ArccoshDerivativeLaws.complex_with_heads E)⟩⟩

theorem rubi07_02_05UnreleasedRule029FunctionTimesLinearInArccoshByParts_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (hc : ArccoshDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi07_02_05UnreleasedRule029FunctionTimesLinearInArccoshByParts.conditions (undefinedOnBranchCutsOf rubi07_02_05UnreleasedRule029FunctionTimesLinearInArccoshByParts.body rubi07_02_05UnreleasedRule029FunctionTimesLinearInArccoshByParts.offCutComplex) rubi07_02_05UnreleasedRule029FunctionTimesLinearInArccoshByParts.result rubi07_02_05UnreleasedRule029FunctionTimesLinearInArccoshByParts.integrals := by
  refine L.shared_integral_rewriting_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "c") (.var "x"))))))
    (V' := derivative% {rubi07_02_05UnreleasedRule029FunctionTimesLinearInArccoshByParts with result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "c") (.var "x"))))), integrals := []})
    (T := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int 2))) (.pow (.app2 .mul (.app2 .root (.app2 .add (.int (-1)) (.app2 .mul (.var "c") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int 2))) (.int (-1)))) (.var "I2")))
    (C := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int 2))) (.pow (.app2 .mul (.app2 .root (.app2 .add (.int (-1)) (.app2 .mul (.var "c") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int 2))) (.int (-1)))))
    (C' := derivative% {rubi07_02_05UnreleasedRule029FunctionTimesLinearInArccoshByParts with result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int 2))) (.pow (.app2 .mul (.app2 .root (.app2 .add (.int (-1)) (.app2 .mul (.var "c") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int 2))) (.int (-1)))), integrals := []})
    (.inl rfl) rfl rfl (by decide) 1 (.inl ⟨rfl, rfl⟩) fun env _ x hF hN y z hz => ?_
  simp only [rubi07_02_05UnreleasedRule029FunctionTimesLinearInArccoshByParts, undefinedOnBranchCutsOf, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, true_and, and_true,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    IsEmpty.forall_iff, IsDifferentiableTerm, evalWithPowers,
    evalArgumentsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, Expr.varList, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.fnDefined .arccosh (env "c" * x) := by tauto
  have hR : P.powDefined (1 + -1 * env "c" ^ 2 * x ^ 2) (1 / 2) := hF.2.2.elim (fun h => (one_half_ne_int h.2.choose h.2.choose_spec.1).elim) id
  obtain ⟨g1, g2⟩ := hc.eventually_sqrt_factors_defined_ne_zero ic (c := env "c") (hN.mono fun v hv => by tauto)
  obtain ⟨g5, g6⟩ := g1.self_of_nhds
  obtain ⟨g3, g4⟩ := g2.self_of_nhds
  have g7 := mul_ne_zero g3 g4
  have z0 : -1 + (env "c" * x) ≠ 0 := fun h => pow_ne_zero 2 g3 ((ic.root_sq _ g5).trans h)
  have z1 : 1 + (env "c" * x) ≠ 0 := fun h => pow_ne_zero 2 g4 ((ic.root_sq _ g6).trans h)
  obtain ⟨s0, o0⟩ := FunctionHasDerivativeAt.arccosh hc l0 z0 rfl
  have w0 := L.pow.ne_zero _ _ hR
  have w1 : (1 + -1 * env "c" ^ 2 * x ^ 2)⁻¹ =
      -((1 + (env "c" * x))⁻¹ * (-1 + (env "c" * x))⁻¹) := by
    rw [← mul_inv, ← inv_neg]
    congr 1
    ring
  have j0 : I.rootDefined (1 + -1 * env "c" ^ 2 * x ^ 2) 2 := L.root_of_half _ _ 1 hR (by push_cast; norm_num)
  have q0 := ic.root_ne_zero j0 w0
  have u0 := ic.root_sq _ j0
  have u1 := ic.root_sq _ g6
  have u2 := ic.root_sq _ g5
  subst hz
  repeat' apply And.intro
  all_goals first
    | assumption
    | tauto
    | ring1
    | (try rw [w1]
       clear hF hN g1 g2 hR s0 o0
       generalize I.root (1 + env "c" * x) 2 = A at *
       generalize I.root (-1 + env "c" * x) 2 = B at *
       generalize I.root (1 + -1 * env "c" ^ 2 * x ^ 2) 2 = S at *
       field_simp
       ring)

theorem rubi07_02_05UnreleasedRule029FunctionTimesLinearInArccoshByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_05UnreleasedRule029FunctionTimesLinearInArccoshByParts.heads rubi07_02_05UnreleasedRule029FunctionTimesLinearInArccoshByParts .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_05UnreleasedRule029FunctionTimesLinearInArccoshByParts.heads], fun E _ => ⟨Section07_02_05.branchCutsAreThin_one_sub_sq fun env v hv => by
      simp [rubi07_02_05UnreleasedRule029FunctionTimesLinearInArccoshByParts, DefinedWithPowers, evalWithPowers] at hv
      exact hv.2,
    rubi07_02_05UnreleasedRule029FunctionTimesLinearInArccoshByParts_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E) (ArccoshDerivativeLaws.complex_with_heads E)⟩⟩

end

end OSR.Rubi
