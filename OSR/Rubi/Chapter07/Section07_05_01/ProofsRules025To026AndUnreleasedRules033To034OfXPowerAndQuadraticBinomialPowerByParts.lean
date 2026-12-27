module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_05_01.StatedRules025To026AndUnreleasedRules033To034
public import OSR.Toolkit.BranchCuts
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.ReciprocalRoots
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionScale
import OSR.Toolkit.SharedIntegrals
import OSR.Toolkit.SlitRoots

@[expose] public section
noncomputable section

/-! # Rubi section 7.5.1: proofs by parts with any first integral -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The cut is a curve where `1/(c x)` has a value. -/
theorem Section07_05_01.branchCutsAreThin_neg_sq {E : HeadInterpretation ℂ} {F : Expr}
    (hF : containsSubterm (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))) F = true) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x" [] F
      [.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2))] := by
  refine branchCutsAreThin_of_hasNonzeroDerivativeNear fun env _ t ht e he => ?_
  obtain rfl := List.mem_singleton.1 he
  have h0 : env "c" * t ≠ 0 := by
    have h : (¬env "c" = 0 ∧ ¬t = 0) ∨ (PowerExtension.complexWithHeads E).powDefined (env "c" * t) (-1) := by
      simpa [DefinedWithPowers, evalWithPowers] using ((definedWithPowers_of_containsSubterm F hF).1 ht.self_of_nhds)
    exact h.elim (fun h => mul_ne_zero h.1 h.2) ((InterpretationLaws.complexWithHeads E).pow.ne_zero _ _)
  refine ⟨.of_forall fun v => by simp [DefinedWithPowers, evalWithPowers], ((HasNonzeroDerivativeNear.sq t).const_mul
    (c := -1 * env "c" ^ 2) (by simpa using left_ne_zero_of_mul h0)).congr fun v => ?_⟩
  simp [evalWithPowers, (InterpretationLaws.complexWithHeads E).pow.pow_two]

theorem rubi07_05_01Rule025XPowerTimesQuadraticBinomialPowerTimesLinearInArcsechByParts_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (hc : ArccoshDerivativeLaws I) (R : ReciprocalRoots I) {F : Expr}
    (hD : ∀ env, DefinedWithPowers I P env F → DefinedWithPowers I P env rubi07_05_01Rule025XPowerTimesQuadraticBinomialPowerTimesLinearInArcsechByParts.body)
    (hV : ∀ env, evalWithPowers I P env F = evalWithPowers I P env rubi07_05_01Rule025XPowerTimesQuadraticBinomialPowerTimesLinearInArcsechByParts.body) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi07_05_01Rule025XPowerTimesQuadraticBinomialPowerTimesLinearInArcsechByParts.conditions F rubi07_05_01Rule025XPowerTimesQuadraticBinomialPowerTimesLinearInArcsechByParts.result rubi07_05_01Rule025XPowerTimesQuadraticBinomialPowerTimesLinearInArcsechByParts.integrals := by
  refine L.shared_integral_rewriting_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.pow
      (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))))
    (V' := derivative% {rubi07_05_01Rule025XPowerTimesQuadraticBinomialPowerTimesLinearInArcsechByParts with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.pow (.app2 .mul
          (.var "c") (.var "x")) (.int (-1))))))
      integrals := []})
    (C := (.app2 .mul (.app2 .mul (.var "b") (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.var
        "c") (.var "x"))) (.int 2))) (.app2 .root (.app2 .mul (.int 1) (.pow (.app2 .add (.int 1)
        (.app2 .mul (.var "c") (.var "x"))) (.int (-1)))) (.int 2))))
    (C' := derivative% {rubi07_05_01Rule025XPowerTimesQuadraticBinomialPowerTimesLinearInArcsechByParts with
      result := (.app2 .mul (.app2 .mul (.var "b") (.app2 .root (.app2 .add (.int 1) (.app2 .mul
          (.var "c") (.var "x"))) (.int 2))) (.app2 .root (.app2 .mul (.int 1) (.pow (.app2 .add
          (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int (-1)))) (.int 2)))
      integrals := []})
    (.inl rfl) rfl (by decide +kernel) (by decide) 1 (.inl ⟨rfl, rfl⟩) fun env hb x hF hN y z hz => ?_
  rw [← (L.evalWithPowers_eq_exprValue_and_defined_iff _ F).1, hV, (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
  replace hF := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 (hD _ ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hF))
  replace hN := hN.mono fun v hv => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 (hD _ ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hv))
  simp only [rubi07_05_01Rule025XPowerTimesQuadraticBinomialPowerTimesLinearInArcsechByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, IsEmpty.forall_iff, IsDifferentiableTerm, Expr.varList, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.fnDefined .arccosh ((env "c" * x)⁻¹) := by tauto
  have q0 : env "c" * x ≠ 0 := by tauto
  have q1 : env "c" ≠ 0 := left_ne_zero_of_mul q0
  have q2 : x ≠ 0 := right_ne_zero_of_mul q0
  have z0 : -1 + (env "c" * x)⁻¹ ≠ 0 := by
    have h1 : HasDerivAt (fun v => (env "c" * v)⁻¹) (-env "c" / (env "c" * x) ^ 2) x := by
      exact (((hasDerivAt_id' x).const_mul (env "c")).fun_inv q0).congr_deriv (by rw [mul_one])
    exact hc.ne _ _ x (hN.mono fun v hv => by tauto) h1
      (div_ne_zero (neg_ne_zero.2 q1) (pow_ne_zero 2 q0))
  have o0 := FunctionHasDerivativeAt.arccosh hc l0 z0 rfl
  obtain ⟨r1, r2, r3⟩ := hc.root _ l0
  obtain ⟨k1, k2, k3, k4⟩ := R.arccosh_reciprocal_radicands q0 ⟨r1, z0⟩ ⟨r2, r3⟩
  have e1 : 1 + -1 * env "c" * x = 1 + -(env "c" * x) := by ring
  have w1 := R.ne _ k1
  have w2 := R.ne _ k2
  have w3 := R.ne _ ⟨r1, z0⟩
  have w4 := R.ne _ ⟨r2, r3⟩
  have w5 : ¬x * I.root (1 + -(env "c" * x)) 2 * I.root (1 + env "c" * x) 2 = 0 :=
    mul_ne_zero (mul_ne_zero q2 w1) w2
  have k5 : (x * I.root (1 + -(env "c" * x)) 2 * I.root (1 + env "c" * x) 2)⁻¹ =
      (x * (env "c" * x * (I.root (-1 + (env "c" * x)⁻¹) 2 * I.root (1 + (env "c" * x)⁻¹) 2)))⁻¹ := by
    rw [mul_assoc, k4]
  have k6 := k2.1
  have k7 := k2.2
  have k8 := k3.1.1
  have k9 := k3.1.2
  have l1 := k1.1
  obtain ⟨o1, o2⟩ := o0
  subst hz
  simp only [Int.cast_ofNat, e1, one_mul, k3.2]
  repeat' apply And.intro
  all_goals first
    | assumption
    | tauto
    | ring1
    | (rw [k5]
       generalize I.root (-1 + (env "c" * x)⁻¹) 2 = p, I.root (1 + (env "c" * x)⁻¹) 2 = q at *
       field_simp
       ring1)
    | (field_simp
       ring1)

theorem rubi07_05_01Rule025XPowerTimesQuadraticBinomialPowerTimesLinearInArcsechByParts_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_05_01Rule025XPowerTimesQuadraticBinomialPowerTimesLinearInArcsechByParts.heads rubi07_05_01Rule025XPowerTimesQuadraticBinomialPowerTimesLinearInArcsechByParts .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_05_01Rule025XPowerTimesQuadraticBinomialPowerTimesLinearInArcsechByParts.heads], fun E _ => rubi07_05_01Rule025XPowerTimesQuadraticBinomialPowerTimesLinearInArcsechByParts_holds_of_laws (.realWithHeads E) (ArccoshDerivativeLaws.real_with_heads E)
    (.real E) (fun _ h => h) fun _ => rfl⟩

theorem rubi07_05_01Rule025XPowerTimesQuadraticBinomialPowerTimesLinearInArcsechByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_05_01Rule025XPowerTimesQuadraticBinomialPowerTimesLinearInArcsechByParts.heads rubi07_05_01Rule025XPowerTimesQuadraticBinomialPowerTimesLinearInArcsechByParts .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_05_01Rule025XPowerTimesQuadraticBinomialPowerTimesLinearInArcsechByParts.heads], fun E _ => rubi07_05_01Rule025XPowerTimesQuadraticBinomialPowerTimesLinearInArcsechByParts_holds_of_laws (.complexWithHeads E) (ArccoshDerivativeLaws.complex_with_heads E)
    (.complex E) (fun _ h => h) fun _ => rfl⟩

theorem rubi07_05_01Rule026XPowerTimesQuadraticBinomialPowerTimesLinearInArccschByParts_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (R : ReciprocalRoots I) {F : Expr}
    (hD : ∀ env, DefinedWithPowers I P env F → DefinedWithPowers I P env rubi07_05_01Rule026XPowerTimesQuadraticBinomialPowerTimesLinearInArccschByParts.body ∧
      (env "c" * env "x" ≠ 0 → SquareRootDefinedAndNonzero I (-1 * env "c" ^ 2 * env "x" ^ 2)))
    (hV : ∀ env, evalWithPowers I P env F = evalWithPowers I P env rubi07_05_01Rule026XPowerTimesQuadraticBinomialPowerTimesLinearInArccschByParts.body) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi07_05_01Rule026XPowerTimesQuadraticBinomialPowerTimesLinearInArccschByParts.conditions F rubi07_05_01Rule026XPowerTimesQuadraticBinomialPowerTimesLinearInArccschByParts.result rubi07_05_01Rule026XPowerTimesQuadraticBinomialPowerTimesLinearInArccschByParts.integrals := by
  refine L.shared_integral_rewriting_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.pow
      (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))))
    (V' := derivative% {rubi07_05_01Rule026XPowerTimesQuadraticBinomialPowerTimesLinearInArccschByParts with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.pow (.app2 .mul
          (.var "c") (.var "x")) (.int (-1))))))
      integrals := []})
    (C := (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "x")) (.pow (.app2 .root
        (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))
        (.int 2)) (.int (-1)))))
    (C' := derivative% {rubi07_05_01Rule026XPowerTimesQuadraticBinomialPowerTimesLinearInArccschByParts with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "x")) (.pow (.app2
          .root (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x")
          (.int 2))) (.int 2)) (.int (-1))))
      integrals := []})
    (.inl rfl) rfl rfl (by decide) (-1) (.inr ⟨rfl, rfl⟩) fun env hb x hF hN y z hz => ?_
  rw [← (L.evalWithPowers_eq_exprValue_and_defined_iff _ F).1, hV, (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
  have hS := (hD _ ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hF)).2
  replace hF := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 (hD _ ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hF)).1
  replace hN := hN.mono fun v hv => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 (hD _ ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hv)).1
  simp only [rubi07_05_01Rule026XPowerTimesQuadraticBinomialPowerTimesLinearInArccschByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, IsEmpty.forall_iff, IsDifferentiableTerm, Expr.varList, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false, or_true] at hF hN hz hS ⊢
  have l0 : I.fnDefined .arcsinh ((env "c" * x)⁻¹) := by tauto
  have q0 : env "c" * x ≠ 0 := by tauto
  have q1 : env "c" ≠ 0 := left_ne_zero_of_mul q0
  have q2 : x ≠ 0 := right_ne_zero_of_mul q0
  have o0 := FunctionHasDerivativeAt.arcsinh ic l0 rfl
  have k0 : SquareRootDefinedAndNonzero I (-1 * env "c" ^ 2 * x ^ 2) := hS q0
  have u0 : 1 + (env "c" * x)⁻¹ ^ 2 = 1 + -(-1 * env "c" ^ 2 * x ^ 2)⁻¹ := by
    field_simp
  have k1 : SquareRootDefinedAndNonzero I (1 + -(-1 * env "c" ^ 2 * x ^ 2)⁻¹) := u0 ▸ ic.arcsinh_root _ l0
  obtain ⟨k2, k3⟩ := R.root_sub_one_eq_root_mul_root_one_sub_inv k0 k1
  have v0 : -1 + -1 * env "c" ^ 2 * x ^ 2 = -1 * env "c" ^ 2 * x ^ 2 + -1 := by ring
  have v1 := u0
  obtain ⟨o1, o2⟩ := o0
  have w0 := R.ne _ k0
  have w1 := R.ne _ k1
  have w2 := R.sq _ k0
  have w3 : ¬x * (I.root (-1 * env "c" ^ 2 * x ^ 2) 2 * I.root (1 + -(-1 * env "c" ^ 2 * x ^ 2)⁻¹) 2) = 0 := mul_ne_zero q2 (mul_ne_zero w0 w1)
  have w4 := k0.1
  have w5 := k0.2
  have w6 := k2.1
  subst hz
  simp only [Int.cast_ofNat, v0, v1, k3]
  repeat' apply And.intro
  all_goals first
    | assumption
    | tauto
    | ring1
    | (generalize I.root (-1 * env "c" ^ 2 * x ^ 2) 2 = r at *
       generalize I.root (1 + -(-1 * env "c" ^ 2 * x ^ 2)⁻¹) 2 = q at *
       have w8 : (env "c" * x) ^ 2 = -r ^ 2 := by linear_combination 1 * w2
       try simp only [w8]
       field_simp
       try ring1)

/-- Off the branch cut of `√(c² x²)`, which is the one of `√(-c² x²)`. -/
theorem rubi07_05_01Rule026XPowerTimesQuadraticBinomialPowerTimesLinearInArccschByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_05_01Rule026XPowerTimesQuadraticBinomialPowerTimesLinearInArccschByParts.heads rubi07_05_01Rule026XPowerTimesQuadraticBinomialPowerTimesLinearInArccschByParts .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_05_01Rule026XPowerTimesQuadraticBinomialPowerTimesLinearInArccschByParts.heads], fun E _ => ⟨Section07_05_01.branchCutsAreThin_neg_sq (by decide),
    rubi07_05_01Rule026XPowerTimesQuadraticBinomialPowerTimesLinearInArccschByParts_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E) (.complex E)
      (fun _ h => ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 h).imp id fun h _ => squareRootDefinedAndNonzero_complex_iff_mem_slitPlane.2 (by
        simpa [evalWithPowers, (InterpretationLaws.complexWithHeads E).pow.pow_two] using (h _ (List.mem_singleton_self _)).2)) fun _ => evalWithPowers_undefinedOnBranchCutsOf _ _⟩⟩

theorem rubi07_05_01UnreleasedRule033XPowerTimesQuadraticBinomialPowerTimesLinearInArcsechByParts_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (hc : ArccoshDerivativeLaws I) (R : ReciprocalRoots I) {F : Expr}
    (hD : ∀ env, DefinedWithPowers I P env F → DefinedWithPowers I P env rubi07_05_01UnreleasedRule033XPowerTimesQuadraticBinomialPowerTimesLinearInArcsechByParts.body)
    (hV : ∀ env, evalWithPowers I P env F = evalWithPowers I P env rubi07_05_01UnreleasedRule033XPowerTimesQuadraticBinomialPowerTimesLinearInArcsechByParts.body) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi07_05_01UnreleasedRule033XPowerTimesQuadraticBinomialPowerTimesLinearInArcsechByParts.conditions F rubi07_05_01UnreleasedRule033XPowerTimesQuadraticBinomialPowerTimesLinearInArcsechByParts.result rubi07_05_01UnreleasedRule033XPowerTimesQuadraticBinomialPowerTimesLinearInArcsechByParts.integrals := by
  refine L.shared_integral_rewriting_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.pow
      (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))))
    (V' := derivative% {rubi07_05_01UnreleasedRule033XPowerTimesQuadraticBinomialPowerTimesLinearInArcsechByParts with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.pow (.app2 .mul
          (.var "c") (.var "x")) (.int (-1))))))
      integrals := []})
    (C := (.app2 .mul (.app2 .mul (.var "b") (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.var
        "c") (.var "x"))) (.int 2))) (.app2 .root (.app2 .mul (.int 1) (.pow (.app2 .add (.int 1)
        (.app2 .mul (.var "c") (.var "x"))) (.int (-1)))) (.int 2))))
    (C' := derivative% {rubi07_05_01UnreleasedRule033XPowerTimesQuadraticBinomialPowerTimesLinearInArcsechByParts with
      result := (.app2 .mul (.app2 .mul (.var "b") (.app2 .root (.app2 .add (.int 1) (.app2 .mul
          (.var "c") (.var "x"))) (.int 2))) (.app2 .root (.app2 .mul (.int 1) (.pow (.app2 .add
          (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int (-1)))) (.int 2)))
      integrals := []})
    (.inl rfl) rfl (by decide +kernel) (by decide) 1 (.inl ⟨rfl, rfl⟩) fun env hb x hF hN y z hz => ?_
  rw [← (L.evalWithPowers_eq_exprValue_and_defined_iff _ F).1, hV, (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
  replace hF := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 (hD _ ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hF))
  replace hN := hN.mono fun v hv => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 (hD _ ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hv))
  simp only [rubi07_05_01UnreleasedRule033XPowerTimesQuadraticBinomialPowerTimesLinearInArcsechByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, IsEmpty.forall_iff, IsDifferentiableTerm, Expr.varList, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.fnDefined .arccosh ((env "c" * x)⁻¹) := by tauto
  have q0 : env "c" * x ≠ 0 := by tauto
  have q1 : env "c" ≠ 0 := left_ne_zero_of_mul q0
  have q2 : x ≠ 0 := right_ne_zero_of_mul q0
  have z0 : -1 + (env "c" * x)⁻¹ ≠ 0 := by
    have h1 : HasDerivAt (fun v => (env "c" * v)⁻¹) (-env "c" / (env "c" * x) ^ 2) x := by
      exact (((hasDerivAt_id' x).const_mul (env "c")).fun_inv q0).congr_deriv (by rw [mul_one])
    exact hc.ne _ _ x (hN.mono fun v hv => by tauto) h1
      (div_ne_zero (neg_ne_zero.2 q1) (pow_ne_zero 2 q0))
  have o0 := FunctionHasDerivativeAt.arccosh hc l0 z0 rfl
  obtain ⟨r1, r2, r3⟩ := hc.root _ l0
  obtain ⟨k1, k2, k3, k4⟩ := R.arccosh_reciprocal_radicands q0 ⟨r1, z0⟩ ⟨r2, r3⟩
  have e1 : 1 + -1 * env "c" * x = 1 + -(env "c" * x) := by ring
  have w1 := R.ne _ k1
  have w2 := R.ne _ k2
  have w3 := R.ne _ ⟨r1, z0⟩
  have w4 := R.ne _ ⟨r2, r3⟩
  have w5 : ¬x * I.root (1 + -(env "c" * x)) 2 * I.root (1 + env "c" * x) 2 = 0 :=
    mul_ne_zero (mul_ne_zero q2 w1) w2
  have k5 : (x * I.root (1 + -(env "c" * x)) 2 * I.root (1 + env "c" * x) 2)⁻¹ =
      (x * (env "c" * x * (I.root (-1 + (env "c" * x)⁻¹) 2 * I.root (1 + (env "c" * x)⁻¹) 2)))⁻¹ := by
    rw [mul_assoc, k4]
  have k6 := k2.1
  have k7 := k2.2
  have k8 := k3.1.1
  have k9 := k3.1.2
  have l1 := k1.1
  obtain ⟨o1, o2⟩ := o0
  subst hz
  simp only [Int.cast_ofNat, e1, one_mul, k3.2]
  repeat' apply And.intro
  all_goals first
    | assumption
    | tauto
    | ring1
    | (rw [k5]
       generalize I.root (-1 + (env "c" * x)⁻¹) 2 = p, I.root (1 + (env "c" * x)⁻¹) 2 = q at *
       field_simp
       ring1)
    | (field_simp
       ring1)

theorem rubi07_05_01UnreleasedRule033XPowerTimesQuadraticBinomialPowerTimesLinearInArcsechByParts_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_05_01UnreleasedRule033XPowerTimesQuadraticBinomialPowerTimesLinearInArcsechByParts.heads rubi07_05_01UnreleasedRule033XPowerTimesQuadraticBinomialPowerTimesLinearInArcsechByParts .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_05_01UnreleasedRule033XPowerTimesQuadraticBinomialPowerTimesLinearInArcsechByParts.heads], fun E _ => rubi07_05_01UnreleasedRule033XPowerTimesQuadraticBinomialPowerTimesLinearInArcsechByParts_holds_of_laws (.realWithHeads E) (ArccoshDerivativeLaws.real_with_heads E)
    (.real E) (fun _ h => h) fun _ => rfl⟩

theorem rubi07_05_01UnreleasedRule033XPowerTimesQuadraticBinomialPowerTimesLinearInArcsechByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_05_01UnreleasedRule033XPowerTimesQuadraticBinomialPowerTimesLinearInArcsechByParts.heads rubi07_05_01UnreleasedRule033XPowerTimesQuadraticBinomialPowerTimesLinearInArcsechByParts .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_05_01UnreleasedRule033XPowerTimesQuadraticBinomialPowerTimesLinearInArcsechByParts.heads], fun E _ => rubi07_05_01UnreleasedRule033XPowerTimesQuadraticBinomialPowerTimesLinearInArcsechByParts_holds_of_laws (.complexWithHeads E) (ArccoshDerivativeLaws.complex_with_heads E)
    (.complex E) (fun _ h => h) fun _ => rfl⟩

theorem rubi07_05_01UnreleasedRule034XPowerTimesQuadraticBinomialPowerTimesLinearInArccschByParts_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (R : ReciprocalRoots I) {F : Expr}
    (hD : ∀ env, DefinedWithPowers I P env F → DefinedWithPowers I P env rubi07_05_01UnreleasedRule034XPowerTimesQuadraticBinomialPowerTimesLinearInArccschByParts.body ∧
      (env "c" * env "x" ≠ 0 → SquareRootDefinedAndNonzero I (-1 * env "c" ^ 2 * env "x" ^ 2)))
    (hV : ∀ env, evalWithPowers I P env F = evalWithPowers I P env rubi07_05_01UnreleasedRule034XPowerTimesQuadraticBinomialPowerTimesLinearInArccschByParts.body) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi07_05_01UnreleasedRule034XPowerTimesQuadraticBinomialPowerTimesLinearInArccschByParts.conditions F rubi07_05_01UnreleasedRule034XPowerTimesQuadraticBinomialPowerTimesLinearInArccschByParts.result rubi07_05_01UnreleasedRule034XPowerTimesQuadraticBinomialPowerTimesLinearInArccschByParts.integrals := by
  refine L.shared_integral_rewriting_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.pow
      (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))))
    (V' := derivative% {rubi07_05_01UnreleasedRule034XPowerTimesQuadraticBinomialPowerTimesLinearInArccschByParts with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.pow (.app2 .mul
          (.var "c") (.var "x")) (.int (-1))))))
      integrals := []})
    (C := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var
        "x")) (.pow (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2)))
        (.pow (.var "x") (.int 2))) (.int 2)) (.int (-1)))))
    (C' := derivative% {rubi07_05_01UnreleasedRule034XPowerTimesQuadraticBinomialPowerTimesLinearInArccschByParts with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c"))
          (.var "x")) (.pow (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int
          2))) (.pow (.var "x") (.int 2))) (.int 2)) (.int (-1))))
      integrals := []})
    (.inl rfl) rfl rfl (by decide) 1 (.inl ⟨rfl, rfl⟩) fun env hb x hF hN y z hz => ?_
  rw [← (L.evalWithPowers_eq_exprValue_and_defined_iff _ F).1, hV, (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
  have hS := (hD _ ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hF)).2
  replace hF := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 (hD _ ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hF)).1
  replace hN := hN.mono fun v hv => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 (hD _ ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hv)).1
  simp only [rubi07_05_01UnreleasedRule034XPowerTimesQuadraticBinomialPowerTimesLinearInArccschByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, IsEmpty.forall_iff, IsDifferentiableTerm, Expr.varList, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false, or_true] at hF hN hz hS ⊢
  have l0 : I.fnDefined .arcsinh ((env "c" * x)⁻¹) := by tauto
  have q0 : env "c" * x ≠ 0 := by tauto
  have q1 : env "c" ≠ 0 := left_ne_zero_of_mul q0
  have q2 : x ≠ 0 := right_ne_zero_of_mul q0
  have o0 := FunctionHasDerivativeAt.arcsinh ic l0 rfl
  have k0 : SquareRootDefinedAndNonzero I (-1 * env "c" ^ 2 * x ^ 2) := hS q0
  have u0 : 1 + (env "c" * x)⁻¹ ^ 2 = 1 + -(-1 * env "c" ^ 2 * x ^ 2)⁻¹ := by
    field_simp
  have k1 : SquareRootDefinedAndNonzero I (1 + -(-1 * env "c" ^ 2 * x ^ 2)⁻¹) := u0 ▸ ic.arcsinh_root _ l0
  obtain ⟨k2, k3⟩ := R.root_sub_one_eq_root_mul_root_one_sub_inv k0 k1
  have v0 : -1 + -1 * env "c" ^ 2 * x ^ 2 = -1 * env "c" ^ 2 * x ^ 2 + -1 := by ring
  have v1 := u0
  obtain ⟨o1, o2⟩ := o0
  have w0 := R.ne _ k0
  have w1 := R.ne _ k1
  have w2 := R.sq _ k0
  have w3 : ¬x * (I.root (-1 * env "c" ^ 2 * x ^ 2) 2 * I.root (1 + -(-1 * env "c" ^ 2 * x ^ 2)⁻¹) 2) = 0 := mul_ne_zero q2 (mul_ne_zero w0 w1)
  have w4 := k0.1
  have w5 := k0.2
  have w6 := k2.1
  subst hz
  simp only [Int.cast_ofNat, v0, v1, k3]
  repeat' apply And.intro
  all_goals first
    | assumption
    | tauto
    | ring1
    | (generalize I.root (-1 * env "c" ^ 2 * x ^ 2) 2 = r at *
       generalize I.root (1 + -(-1 * env "c" ^ 2 * x ^ 2)⁻¹) 2 = q at *
       have w8 : (env "c" * x) ^ 2 = -r ^ 2 := by linear_combination 1 * w2
       try simp only [w8]
       field_simp
       try ring1)

/-- Off the branch cut of `√(c² x²)`, which is the one of `√(-c² x²)`. -/
theorem rubi07_05_01UnreleasedRule034XPowerTimesQuadraticBinomialPowerTimesLinearInArccschByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_05_01UnreleasedRule034XPowerTimesQuadraticBinomialPowerTimesLinearInArccschByParts.heads rubi07_05_01UnreleasedRule034XPowerTimesQuadraticBinomialPowerTimesLinearInArccschByParts .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_05_01UnreleasedRule034XPowerTimesQuadraticBinomialPowerTimesLinearInArccschByParts.heads], fun E _ => ⟨Section07_05_01.branchCutsAreThin_neg_sq (by decide),
    rubi07_05_01UnreleasedRule034XPowerTimesQuadraticBinomialPowerTimesLinearInArccschByParts_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E) (.complex E)
      (fun _ h => ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 h).imp id fun h _ => squareRootDefinedAndNonzero_complex_iff_mem_slitPlane.2 (by
        simpa [evalWithPowers, (InterpretationLaws.complexWithHeads E).pow.pow_two] using (h _ (List.mem_singleton_self _)).2)) fun _ => evalWithPowers_undefinedOnBranchCutsOf _ _⟩⟩

end

end OSR.Rubi
