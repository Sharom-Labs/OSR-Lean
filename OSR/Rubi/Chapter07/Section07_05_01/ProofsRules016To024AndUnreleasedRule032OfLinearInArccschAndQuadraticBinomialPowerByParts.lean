module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_05_01.ProofsRule016QuadraticBinomialPowerTimesLinearInArccschByParts
public import OSR.Rubi.Chapter07.Section07_05_01.StatedRules001To036
public import OSR.Toolkit.BranchCuts
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.ReciprocalRoots
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter07.Section07_05_01.ProofsRules025To026AndUnreleasedRules033To034OfXPowerAndQuadraticBinomialPowerByParts
import OSR.Toolkit.InverseHyperbolicSecant
import OSR.Toolkit.ReciprocalQuadratic
import OSR.Toolkit.ReductionTwoIntegrals
import OSR.Toolkit.SharedIntegrals
import OSR.Toolkit.SlitRoots
import OSR.Toolkit.SubstitutionPowers

@[expose] public section
noncomputable section

/-! # Rubi section 7.5.1: integration by parts of `arcsinh(1/(c x))` -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi07_05_01Rule016QuadraticBinomialPowerTimesLinearInArccschByParts_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (R : ReciprocalRoots I) {F : Expr}
    (hD : ∀ env, DefinedWithPowers I P env F → DefinedWithPowers I P env rubi07_05_01Rule016QuadraticBinomialPowerTimesLinearInArccschByParts.body ∧
      (env "c" * env "x" ≠ 0 → SquareRootDefinedAndNonzero I (-1 * env "c" ^ 2 * env "x" ^ 2)))
    (hV : ∀ env, evalWithPowers I P env F = evalWithPowers I P env rubi07_05_01Rule016QuadraticBinomialPowerTimesLinearInArccschByParts.body) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi07_05_01Rule016QuadraticBinomialPowerTimesLinearInArccschByParts.conditions F rubi07_05_01Rule016QuadraticBinomialPowerTimesLinearInArccschByParts.result rubi07_05_01Rule016QuadraticBinomialPowerTimesLinearInArccschByParts.integrals := by
  refine L.shared_integral_rewriting_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.pow
      (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))))
    (V' := derivative% {rubi07_05_01Rule016QuadraticBinomialPowerTimesLinearInArccschByParts with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.pow (.app2 .mul
          (.var "c") (.var "x")) (.int (-1))))))
      integrals := []})
    (C := (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "x")) (.pow (.app2 .root
        (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))
        (.int 2)) (.int (-1)))))
    (C' := derivative% {rubi07_05_01Rule016QuadraticBinomialPowerTimesLinearInArccschByParts with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "x")) (.pow (.app2
          .root (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x")
          (.int 2))) (.int 2)) (.int (-1))))
      integrals := []})
    (.inl rfl) rfl rfl (by decide) (-1) (.inr ⟨rfl, rfl⟩) fun env hb x hF hN y z hz => ?_
  rw [← (L.evalWithPowers_eq_exprValue_and_defined_iff _ F).1, hV, (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
  have hS := (hD _ ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hF)).2
  replace hF := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 (hD _ ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hF)).1
  replace hN := hN.mono fun v hv => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 (hD _ ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hv)).1
  simp only [rubi07_05_01Rule016QuadraticBinomialPowerTimesLinearInArccschByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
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
theorem rubi07_05_01Rule016QuadraticBinomialPowerTimesLinearInArccschByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_05_01Rule016QuadraticBinomialPowerTimesLinearInArccschByParts.heads rubi07_05_01Rule016QuadraticBinomialPowerTimesLinearInArccschByParts .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_05_01Rule016QuadraticBinomialPowerTimesLinearInArccschByParts.heads], fun E _ => ⟨Section07_05_01.branchCutsAreThin_neg_sq (by decide),
    rubi07_05_01Rule016QuadraticBinomialPowerTimesLinearInArccschByParts_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E) (.complex E)
      (fun _ h => ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 h).imp id fun h _ => squareRootDefinedAndNonzero_complex_iff_mem_slitPlane.2 (by
        simpa [evalWithPowers, (InterpretationLaws.complexWithHeads E).pow.pow_two] using (h _ (List.mem_singleton_self _)).2)) fun _ => evalWithPowers_undefinedOnBranchCutsOf _ _⟩⟩

theorem rubi07_05_01UnreleasedRule032QuadraticBinomialPowerTimesLinearInArccschByParts_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (R : ReciprocalRoots I) {F : Expr}
    (hD : ∀ env, DefinedWithPowers I P env F → DefinedWithPowers I P env rubi07_05_01UnreleasedRule032QuadraticBinomialPowerTimesLinearInArccschByParts.body ∧
      (env "c" * env "x" ≠ 0 → SquareRootDefinedAndNonzero I (-1 * env "c" ^ 2 * env "x" ^ 2)))
    (hV : ∀ env, evalWithPowers I P env F = evalWithPowers I P env rubi07_05_01UnreleasedRule032QuadraticBinomialPowerTimesLinearInArccschByParts.body) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi07_05_01UnreleasedRule032QuadraticBinomialPowerTimesLinearInArccschByParts.conditions F rubi07_05_01UnreleasedRule032QuadraticBinomialPowerTimesLinearInArccschByParts.result rubi07_05_01UnreleasedRule032QuadraticBinomialPowerTimesLinearInArccschByParts.integrals := by
  refine L.shared_integral_rewriting_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.pow
      (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))))
    (V' := derivative% {rubi07_05_01UnreleasedRule032QuadraticBinomialPowerTimesLinearInArccschByParts with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.pow (.app2 .mul
          (.var "c") (.var "x")) (.int (-1))))))
      integrals := []})
    (C := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "x")) (.pow (.app2 .root
        (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))
        (.int 2)) (.int (-1)))))
    (C' := derivative% {rubi07_05_01UnreleasedRule032QuadraticBinomialPowerTimesLinearInArccschByParts with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "x")) (.pow (.app2
          .root (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x")
          (.int 2))) (.int 2)) (.int (-1))))
      integrals := []})
    (.inl rfl) rfl rfl (by decide) 1 (.inl ⟨rfl, rfl⟩) fun env hb x hF hN y z hz => ?_
  rw [← (L.evalWithPowers_eq_exprValue_and_defined_iff _ F).1, hV, (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
  have hS := (hD _ ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hF)).2
  replace hF := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 (hD _ ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hF)).1
  replace hN := hN.mono fun v hv => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 (hD _ ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hv)).1
  simp only [rubi07_05_01UnreleasedRule032QuadraticBinomialPowerTimesLinearInArccschByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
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
theorem rubi07_05_01UnreleasedRule032QuadraticBinomialPowerTimesLinearInArccschByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_05_01UnreleasedRule032QuadraticBinomialPowerTimesLinearInArccschByParts.heads rubi07_05_01UnreleasedRule032QuadraticBinomialPowerTimesLinearInArccschByParts .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_05_01UnreleasedRule032QuadraticBinomialPowerTimesLinearInArccschByParts.heads], fun E _ => ⟨Section07_05_01.branchCutsAreThin_neg_sq (by decide),
    rubi07_05_01UnreleasedRule032QuadraticBinomialPowerTimesLinearInArccschByParts_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E) (.complex E)
      (fun _ h => ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 h).imp id fun h _ => squareRootDefinedAndNonzero_complex_iff_mem_slitPlane.2 (by
        simpa [evalWithPowers, (InterpretationLaws.complexWithHeads E).pow.pow_two] using (h _ (List.mem_singleton_self _)).2)) fun _ => evalWithPowers_undefinedOnBranchCutsOf _ _⟩⟩

/-- The cut is a curve where `1/(c x)` has a value. -/
theorem Section07_05_01.branchCutsAreThin_neg_sq_under_conditions {E : HeadInterpretation ℂ} {F : Expr} {cs : List Condition}
    (hF : containsSubterm (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))) F = true) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x" cs F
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

theorem rubi07_05_01Rule024XTimesQuadraticBinomialPowerTimesLinearInArccschReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (R : ReciprocalRoots I) {F : Expr}
    (hD : ∀ env, DefinedWithPowers I P env F → DefinedWithPowers I P env rubi07_05_01Rule024XTimesQuadraticBinomialPowerTimesLinearInArccschReduction.body ∧
      (env "c" * env "x" ≠ 0 → SquareRootDefinedAndNonzero I (-1 * env "c" ^ 2 * env "x" ^ 2)))
    (hV : ∀ env, evalWithPowers I P env F = evalWithPowers I P env rubi07_05_01Rule024XTimesQuadraticBinomialPowerTimesLinearInArccschReduction.body) :
    ReductionHoldsForAllExponents I P "x" rubi07_05_01Rule024XTimesQuadraticBinomialPowerTimesLinearInArccschReduction.conditions F rubi07_05_01Rule024XTimesQuadraticBinomialPowerTimesLinearInArccschReduction.result rubi07_05_01Rule024XTimesQuadraticBinomialPowerTimesLinearInArccschReduction.integrals := by
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have hS := (hD _ ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hF.self_of_nhds)).2
  replace hF := hF.mono fun v hv => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 (hD _ ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hv)).1
  have ht := hF.self_of_nhds
  rw [← (L.evalWithPowers_eq_exprValue_and_defined_iff _ F).1, hV, (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
  simp only [rubi07_05_01Rule024XTimesQuadraticBinomialPowerTimesLinearInArccschReduction] at hc hF ht ⊢
  read_rule at hc hF ht hS ⊢
  obtain ⟨p1, e0⟩ := hc
  have u0 : env "c" * t ≠ 0 := by tauto
  have c0 : env "c" ≠ 0 := left_ne_zero_of_mul u0
  have t0 : t ≠ 0 := right_ne_zero_of_mul u0
  have hf : I.fnDefined .arcsinh (env "c" * t)⁻¹ := by tauto
  have hU : P.powDefined (env "d" + env "e" * t ^ 2) (env "p") := by tauto
  obtain ⟨d1, e1⟩ := L.pow_succ_exponent hU
  have hu : HasDerivAt (fun v => env "c" * v) (env "c") t := by simpa using (hasDerivAt_id' t).const_mul (env "c")
  obtain ⟨s0, hW⟩ := ic.hasDerivAt_arcsinh_reciprocal hu u0 hf
  have k0 : SquareRootDefinedAndNonzero I (-1 * env "c" ^ 2 * t ^ 2) := hS u0
  have z1 : 1 + (env "c" * t)⁻¹ ^ 2 = 1 + -(-1 * env "c" ^ 2 * t ^ 2)⁻¹ := by field_simp
  have k1 : SquareRootDefinedAndNonzero I (1 + -(-1 * env "c" ^ 2 * t ^ 2)⁻¹) :=
    z1 ▸ ic.arcsinh_root _ hf
  obtain ⟨k2, k3⟩ := R.root_sub_one_eq_root_mul_root_one_sub_inv k0 k1
  have v0 : -1 + -1 * env "c" ^ 2 * t ^ 2 = -1 * env "c" ^ 2 * t ^ 2 + -1 := by ring
  have sS : HasLogarithmicDerivativeAt (fun v => -1 * env "c" ^ 2 * v ^ 2) (2 * t⁻¹) t :=
    ⟨k0.2, ((hasDerivAt_pow 2 t).const_mul (-1 * env "c" ^ 2)).congr_deriv (by simp; field_simp)⟩
  have hφ : HasDerivAt (fun v => -(env "b" * env "c") * (2 * env "e" * (env "p" + 1))⁻¹ * (v * (I.root (-1 * env "c" ^ 2 * v ^ 2) 2)⁻¹)) 0 t :=
    ((((hasLogarithmicDerivativeAt_id t0).mul (sS.root L k0.1).inv).hasDerivAt_zero (by field_simp; ring)).const_mul _).congr_deriv (mul_zero _)
  have dU : HasDerivAt (fun v => env "d" + env "e" * v ^ 2) (2 * env "e" * t) t :=
    (((hasDerivAt_pow 2 t).const_mul (env "e")).const_add (env "d")).congr_deriv (by simp; ring)
  have hA := ((L.hasDerivAt_pow_comp dU (.inr d1)).fun_mul ((hW.const_mul (env "b")).const_add (env "a"))).mul_const (2 * env "e" * (env "p" + 1))⁻¹
  have q0 := R.ne _ k0
  have q1 := R.ne _ k1
  have q2 := R.sq _ k0
  have q3 := k0.1
  have q4 := k2.1
  have q5 : ¬(t * (I.root (-1 * env "c" ^ 2 * t ^ 2) 2 * I.root (1 + -(-1 * env "c" ^ 2 * t ^ 2)⁻¹) 2)) = 0 := mul_ne_zero t0 (mul_ne_zero q0 q1)
  have q6 : ¬(2 * env "e" * (env "p" + 1)) = 0 := mul_ne_zero (mul_ne_zero two_ne_zero e0) p1
  have q7 : ¬(2 * env "e" * (env "p" + 1) * I.root (-1 * env "c" ^ 2 * t ^ 2) 2) = 0 := mul_ne_zero q6 q0
  rw [z1, add_assoc, add_neg_cancel, add_zero] at hA
  simp only [v0, k3]
  refine ⟨fun v => P.pow (env "d" + env "e" * v ^ 2) (env "p" + 1) * (env "a" + env "b" * I.fn .arcsinh (env "c" * v)⁻¹) * (2 * env "e" * (env "p" + 1))⁻¹,
    fun v => -(env "b" * env "c") * (2 * env "e" * (env "p" + 1))⁻¹ * (v * (I.root (-1 * env "c" ^ 2 * v ^ 2) 2)⁻¹), _, fun v z => ?_, hA, hφ, ?_, ?_, ?_⟩
  · simp only [mul_inv]
    ring
  rotate_right
  · clear hA hφ sS hW hu
    beta_reduce
    rw [e1]
    generalize I.root (1 + -(-1 * env "c" ^ 2 * t ^ 2)⁻¹) 2 = s at *
    generalize I.root (-1 * env "c" ^ 2 * t ^ 2) 2 = q at *
    generalize P.pow (env "d" + env "e" * t ^ 2) (env "p") = X
    generalize I.fn .arcsinh (env "c" * t)⁻¹ = Y
    generalize (env "d" + env "e" * t ^ 2) = Z
    have q8 : (env "c" * t) ^ 2 = -q ^ 2 := by rw [q2]; ring
    rw [q8]
    have p2 : env "p" + 1 ≠ 0 := p1
    field_simp
    ring
  all_goals
    repeat' apply And.intro
    all_goals tauto

/-- Off the branch cut of `√(-c² x²)`. -/
theorem rubi07_05_01Rule024XTimesQuadraticBinomialPowerTimesLinearInArccschReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_05_01Rule024XTimesQuadraticBinomialPowerTimesLinearInArccschReduction.heads rubi07_05_01Rule024XTimesQuadraticBinomialPowerTimesLinearInArccschReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_05_01Rule024XTimesQuadraticBinomialPowerTimesLinearInArccschReduction.heads], fun E _ => ⟨Section07_05_01.branchCutsAreThin_neg_sq_under_conditions (by decide),
    rubi07_05_01Rule024XTimesQuadraticBinomialPowerTimesLinearInArccschReduction_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E) (.complex E)
      (fun _ h => ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 h).imp id fun h _ => squareRootDefinedAndNonzero_complex_iff_mem_slitPlane.2 (by
        simpa [evalWithPowers, (InterpretationLaws.complexWithHeads E).pow.pow_two] using (h _ (List.mem_singleton_self _)).2)) fun _ => evalWithPowers_undefinedOnBranchCutsOf _ _⟩⟩

/-- `rubi07_05_01Rule024XTimesQuadraticBinomialPowerTimesLinearInArccschReduction` with real roots: neither root of the printed result is ever real, and with the opposite signs under both
roots their product changes its sign. -/
def rubi07_05_01Rule024XTimesQuadraticBinomialPowerTimesLinearInArccschReductionRealForm : CalculusRule := {rubi07_05_01Rule024XTimesQuadraticBinomialPowerTimesLinearInArccschReduction with
  id := rubi07_05_01Rule024XTimesQuadraticBinomialPowerTimesLinearInArccschReduction.id ++ "RealForm"
  offCutComplex := []
  result := .app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e")
      (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.var "a") (.app2 .mul (.var "b")
      (.app1 .arcsinh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))))
      (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "p") (.int 1))) (.int (-1))))
    (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "x"))
      (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "p") (.int 1)))
        (.app2 .root (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2))) (.int 2))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2))))
      (.app2 .add (.var "p") (.int 1))) (.pow (.app2 .mul (.var "x") (.app2 .root (.app2 .add (.int 1)
      (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1)))))]}

/-- The heads `rubi07_05_01Rule024XTimesQuadraticBinomialPowerTimesLinearInArccschReductionRealForm` uses. -/
def rubi07_05_01Rule024XTimesQuadraticBinomialPowerTimesLinearInArccschReductionRealForm.heads : List HeadSemantics := []

theorem rubi07_05_01Rule024XTimesQuadraticBinomialPowerTimesLinearInArccschReductionRealForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_05_01Rule024XTimesQuadraticBinomialPowerTimesLinearInArccschReductionRealForm.heads rubi07_05_01Rule024XTimesQuadraticBinomialPowerTimesLinearInArccschReductionRealForm .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi07_05_01Rule024XTimesQuadraticBinomialPowerTimesLinearInArccschReductionRealForm.heads], fun E _ => ?_⟩
  have L := InterpretationLaws.realWithHeads E
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_05_01Rule024XTimesQuadraticBinomialPowerTimesLinearInArccschReductionRealForm, rubi07_05_01Rule024XTimesQuadraticBinomialPowerTimesLinearInArccschReduction] at hc hF ht ⊢
  read_rule at hc hF ht ⊢
  obtain ⟨p1, e0⟩ := hc
  replace p1 : env "p" + 1 ≠ 0 := p1
  have u0 : env "c" * t ≠ 0 := by tauto
  have c0 : env "c" ≠ 0 := left_ne_zero_of_mul u0
  have t0 : t ≠ 0 := right_ne_zero_of_mul u0
  have hU : (PowerExtension.realWithHeads E).powDefined (env "d" + env "e" * t ^ 2) (env "p") := ht.1
  obtain ⟨d1, e1⟩ := L.pow_succ_exponent hU
  have k0 : 0 < env "c" ^ 2 * t ^ 2 := by positivity
  have k1 : 0 < 1 + env "c" ^ 2 * t ^ 2 := by positivity
  have hW : HasDerivAt (fun v => (FieldInterpretation.real.withHeadInterpretation E).fn .arcsinh (env "c" * v)⁻¹)
      (-(env "c" * t * ((FieldInterpretation.real.withHeadInterpretation E).root (env "c" ^ 2 * t ^ 2) 2)⁻¹) *
        (t * (FieldInterpretation.real.withHeadInterpretation E).root (1 + env "c" ^ 2 * t ^ 2) 2)⁻¹) t := Section07_05_01.hasDerivAt_arsinh_inv c0 t0
  have o0 : SquareRootDefinedAndNonzero (FieldInterpretation.real.withHeadInterpretation E) (env "c" ^ 2 * t ^ 2) := squareRootDefinedAndNonzero_real_iff_pos.2 k0
  have o1 : SquareRootDefinedAndNonzero (FieldInterpretation.real.withHeadInterpretation E) (1 + env "c" ^ 2 * t ^ 2) := squareRootDefinedAndNonzero_real_iff_pos.2 k1
  have R := ReciprocalRoots.real E
  have sS : HasLogarithmicDerivativeAt (fun v => env "c" ^ 2 * v ^ 2) (2 * t⁻¹) t :=
    ⟨o0.2, ((hasDerivAt_pow 2 t).const_mul (env "c" ^ 2)).congr_deriv (by simp; field_simp)⟩
  have hφ : HasDerivAt (fun v => env "b" * env "c" * (2 * env "e" * (env "p" + 1))⁻¹ *
      (v * ((FieldInterpretation.real.withHeadInterpretation E).root (env "c" ^ 2 * v ^ 2) 2)⁻¹)) 0 t :=
    ((((hasLogarithmicDerivativeAt_id t0).mul (sS.root L o0.1).inv).hasDerivAt_zero (by field_simp; ring)).const_mul _).congr_deriv (mul_zero _)
  have dU : HasDerivAt (fun v => env "d" + env "e" * v ^ 2) (2 * env "e" * t) t :=
    (((hasDerivAt_pow 2 t).const_mul (env "e")).const_add (env "d")).congr_deriv (by simp; ring)
  have hA := ((L.hasDerivAt_pow_comp dU (.inr d1)).fun_mul ((hW.const_mul (env "b")).const_add (env "a"))).mul_const
    (2 * env "e" * (env "p" + 1))⁻¹
  have q0 := R.ne _ o0
  have q1 := R.ne _ o1
  have q3 := o0.1
  have q4 := o1.1
  have q5 : ¬t * (FieldInterpretation.real.withHeadInterpretation E).root (1 + env "c" ^ 2 * t ^ 2) 2 = 0 := mul_ne_zero t0 q1
  have q6 : ¬2 * env "e" * (env "p" + 1) = 0 := mul_ne_zero (mul_ne_zero two_ne_zero e0) p1
  have q7 : ¬2 * env "e" * (env "p" + 1) * (FieldInterpretation.real.withHeadInterpretation E).root (env "c" ^ 2 * t ^ 2) 2 = 0 := mul_ne_zero q6 q0
  refine ⟨_, _, _, fun v z => ?_, hA, hφ, ?_, ?_, ?_⟩
  · simp only [mul_inv]
    ring
  rotate_right
  · clear hA hφ sS hW
    beta_reduce
    rw [show env "p" + 1 + -1 = env "p" by ring, e1]
    generalize (FieldInterpretation.real.withHeadInterpretation E).root (1 + env "c" ^ 2 * t ^ 2) 2 = s at *
    generalize (FieldInterpretation.real.withHeadInterpretation E).root (env "c" ^ 2 * t ^ 2) 2 = q at *
    generalize (PowerExtension.realWithHeads E).pow (env "d" + env "e" * t ^ 2) (env "p") = X
    generalize (FieldInterpretation.real.withHeadInterpretation E).fn .arcsinh (env "c" * t)⁻¹ = Y
    generalize env "d" + env "e" * t ^ 2 = Z
    field_simp
    ring
  all_goals
    repeat' first | assumption | apply And.intro
    all_goals tauto

/-- `rubi07_05_01UnreleasedRule032QuadraticBinomialPowerTimesLinearInArccschByParts` with the result of `rubi07_05_01Rule016QuadraticBinomialPowerTimesLinearInArccschByPartsRealForm`; the integrands are the same. -/
def rubi07_05_01UnreleasedRule032QuadraticBinomialPowerTimesLinearInArccschByPartsRealForm : CalculusRule := {rubi07_05_01UnreleasedRule032QuadraticBinomialPowerTimesLinearInArccschByParts with
  id := rubi07_05_01UnreleasedRule032QuadraticBinomialPowerTimesLinearInArccschByParts.id ++ "RealForm"
  offCutComplex := []
  result := rubi07_05_01Rule016QuadraticBinomialPowerTimesLinearInArccschByPartsRealForm.result
  integrals := rubi07_05_01Rule016QuadraticBinomialPowerTimesLinearInArccschByPartsRealForm.integrals}

/-- The heads `rubi07_05_01UnreleasedRule032QuadraticBinomialPowerTimesLinearInArccschByPartsRealForm` uses. -/
def rubi07_05_01UnreleasedRule032QuadraticBinomialPowerTimesLinearInArccschByPartsRealForm.heads : List HeadSemantics := []

theorem rubi07_05_01UnreleasedRule032QuadraticBinomialPowerTimesLinearInArccschByPartsRealForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_05_01UnreleasedRule032QuadraticBinomialPowerTimesLinearInArccschByPartsRealForm.heads rubi07_05_01UnreleasedRule032QuadraticBinomialPowerTimesLinearInArccschByPartsRealForm .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_05_01UnreleasedRule032QuadraticBinomialPowerTimesLinearInArccschByPartsRealForm.heads], fun E _ =>
    rubi07_05_01Rule016QuadraticBinomialPowerTimesLinearInArccschByPartsRealForm_holds_real.2 E (by simp [HeadInterpretation.Admits, rubi07_05_01Rule016QuadraticBinomialPowerTimesLinearInArccschByPartsRealForm.heads])⟩

end OSR.Rubi
