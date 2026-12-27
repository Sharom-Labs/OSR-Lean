module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_05_01.StatedRules025To026AndUnreleasedRules033To034
public import OSR.Toolkit.BranchCuts
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.ReciprocalRoots
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionScale
import OSR.Toolkit.SharedIntegrals
import OSR.Toolkit.SlitRoots

@[expose] public section
noncomputable section

/-! # Rubi section 5.5.1: proofs by parts with any first integral -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The cut is a curve where `1/(c x)` has a value. -/
theorem Section05_05_01.branchCutsAreThin_sq {E : HeadInterpretation ℂ} {F : Expr}
    (hF : containsSubterm (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))) F = true) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x" [] F
      [.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2))] := by
  refine branchCutsAreThin_of_hasNonzeroDerivativeNear fun env _ t ht e he => ?_
  obtain rfl := List.mem_singleton.1 he
  have h0 : env "c" * t ≠ 0 := by
    have h : (¬env "c" = 0 ∧ ¬t = 0) ∨ (PowerExtension.complexWithHeads E).powDefined (env "c" * t) (-1) := by
      simpa [DefinedWithPowers, evalWithPowers] using ((definedWithPowers_of_containsSubterm F hF).1 ht.self_of_nhds)
    exact h.elim (fun h => mul_ne_zero h.1 h.2) ((InterpretationLaws.complexWithHeads E).pow.ne_zero _ _)
  refine ⟨.of_forall fun v => by simp [DefinedWithPowers, evalWithPowers], ((HasNonzeroDerivativeNear.sq t).const_mul
    (c := env "c" ^ 2) (by simpa using left_ne_zero_of_mul h0)).congr fun v => ?_⟩
  simp [evalWithPowers, (InterpretationLaws.complexWithHeads E).pow.pow_two]

theorem rubi05_05_01Rule025XPowerTimesQuadraticBinomialPowerTimesLinearInArcsecByParts_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (R : ReciprocalRoots I) {F : Expr}
    (hD : ∀ env, DefinedWithPowers I P env F → DefinedWithPowers I P env rubi05_05_01Rule025XPowerTimesQuadraticBinomialPowerTimesLinearInArcsecByParts.body ∧
      (env "c" * env "x" ≠ 0 → SquareRootDefinedAndNonzero I (env "c" ^ 2 * env "x" ^ 2)))
    (hV : ∀ env, evalWithPowers I P env F = evalWithPowers I P env rubi05_05_01Rule025XPowerTimesQuadraticBinomialPowerTimesLinearInArcsecByParts.body) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi05_05_01Rule025XPowerTimesQuadraticBinomialPowerTimesLinearInArcsecByParts.conditions F rubi05_05_01Rule025XPowerTimesQuadraticBinomialPowerTimesLinearInArcsecByParts.result rubi05_05_01Rule025XPowerTimesQuadraticBinomialPowerTimesLinearInArcsecByParts.integrals := by
  refine L.shared_integral_rewriting_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.pow
      (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))))
    (V' := derivative% {rubi05_05_01Rule025XPowerTimesQuadraticBinomialPowerTimesLinearInArcsecByParts with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.pow (.app2 .mul (.var
          "c") (.var "x")) (.int (-1))))))
      integrals := []})
    (C := (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "x")) (.pow (.app2 .root
        (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2))) (.int 2)) (.int (-1)))))
    (C' := derivative% {rubi05_05_01Rule025XPowerTimesQuadraticBinomialPowerTimesLinearInArcsecByParts with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "x")) (.pow (.app2
          .root (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2))) (.int 2)) (.int
          (-1))))
      integrals := []})
    (.inl rfl) rfl rfl (by decide) (-1) (.inr ⟨rfl, rfl⟩) fun env hb x hF hN y z hz => ?_
  rw [← (L.evalWithPowers_eq_exprValue_and_defined_iff _ F).1, hV, (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
  have hS := (hD _ ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hF)).2
  replace hF := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 (hD _ ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hF)).1
  replace hN := hN.mono fun v hv => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 (hD _ ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hv)).1
  simp only [rubi05_05_01Rule025XPowerTimesQuadraticBinomialPowerTimesLinearInArcsecByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, IsEmpty.forall_iff, IsDifferentiableTerm, Expr.varList, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false, or_true] at hF hN hz hS ⊢
  have l0 : I.fnDefined .arccos ((env "c" * x)⁻¹) := by tauto
  have q0 : env "c" * x ≠ 0 := by tauto
  have q1 : env "c" ≠ 0 := left_ne_zero_of_mul q0
  have q2 : x ≠ 0 := right_ne_zero_of_mul q0
  have z0 : 1 - (env "c" * x)⁻¹ ^ 2 ≠ 0 := one_sub_sq_ne_zero_of_arccos_inv_linear ic (a := 0) (b := env "c") (x := x)
    (hN.mono fun v hv => by rw [zero_add]; tauto) q1 (by simpa using q0) (by simp)
  have o0 := FunctionHasDerivativeAt.arccos ic l0 z0 rfl
  have k0 : SquareRootDefinedAndNonzero I (env "c" ^ 2 * x ^ 2) := hS q0
  have u0 : 1 - (env "c" * x)⁻¹ ^ 2 = 1 + -(env "c" ^ 2 * x ^ 2)⁻¹ := by
    rw [inv_pow, mul_pow, sub_eq_add_neg]
  have k1 : SquareRootDefinedAndNonzero I (1 + -(env "c" ^ 2 * x ^ 2)⁻¹) :=
    u0 ▸ ⟨ic.arcsin_root _ ((ic.arccos_iff _).1 l0), z0⟩
  obtain ⟨k2, k3⟩ := R.root_sub_one_eq_root_mul_root_one_sub_inv k0 k1
  have v0 : env "c" ^ 2 * x ^ 2 + -1 * 1 = env "c" ^ 2 * x ^ 2 + -1 := by ring
  have v1 : 1 + -(env "c" * x)⁻¹ ^ 2 = 1 + -(env "c" ^ 2 * x ^ 2)⁻¹ := by
    rw [inv_pow, mul_pow]
  obtain ⟨o1, o2⟩ := o0
  have w0 := R.ne _ k0
  have w1 := R.ne _ k1
  have w2 := R.sq _ k0
  have w3 : ¬x * (I.root (env "c" ^ 2 * x ^ 2) 2 * I.root (1 + -(env "c" ^ 2 * x ^ 2)⁻¹) 2) = 0 := mul_ne_zero q2 (mul_ne_zero w0 w1)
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
    | (generalize I.root (env "c" ^ 2 * x ^ 2) 2 = r at *
       generalize I.root (1 + -(env "c" ^ 2 * x ^ 2)⁻¹) 2 = q at *
       have w8 : (env "c" * x) ^ 2 = r ^ 2 := by linear_combination -1 * w2
       try simp only [w8]
       field_simp
       try ring1)

theorem rubi05_05_01Rule025XPowerTimesQuadraticBinomialPowerTimesLinearInArcsecByParts_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_05_01Rule025XPowerTimesQuadraticBinomialPowerTimesLinearInArcsecByParts.heads rubi05_05_01Rule025XPowerTimesQuadraticBinomialPowerTimesLinearInArcsecByParts .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_05_01Rule025XPowerTimesQuadraticBinomialPowerTimesLinearInArcsecByParts.heads], fun E _ => rubi05_05_01Rule025XPowerTimesQuadraticBinomialPowerTimesLinearInArcsecByParts_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E)
    (.real E) (fun _ h => ⟨h, fun h => squareRootDefinedAndNonzero_real_iff_pos.2 (by rw [← mul_pow]; positivity)⟩) fun _ => rfl⟩

/-- Off the branch cut of `√(c² x²)`. -/
theorem rubi05_05_01Rule025XPowerTimesQuadraticBinomialPowerTimesLinearInArcsecByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_05_01Rule025XPowerTimesQuadraticBinomialPowerTimesLinearInArcsecByParts.heads rubi05_05_01Rule025XPowerTimesQuadraticBinomialPowerTimesLinearInArcsecByParts .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_05_01Rule025XPowerTimesQuadraticBinomialPowerTimesLinearInArcsecByParts.heads], fun E _ => ⟨Section05_05_01.branchCutsAreThin_sq (by decide),
    rubi05_05_01Rule025XPowerTimesQuadraticBinomialPowerTimesLinearInArcsecByParts_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E) (.complex E)
      (fun _ h => ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 h).imp id fun h _ => squareRootDefinedAndNonzero_complex_iff_mem_slitPlane.2 (by
        simpa [evalWithPowers, (InterpretationLaws.complexWithHeads E).pow.pow_two] using (h _ (List.mem_singleton_self _)).2)) fun _ => evalWithPowers_undefinedOnBranchCutsOf _ _⟩⟩

theorem rubi05_05_01Rule026XPowerTimesQuadraticBinomialPowerTimesLinearInArccscByParts_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (R : ReciprocalRoots I) {F : Expr}
    (hD : ∀ env, DefinedWithPowers I P env F → DefinedWithPowers I P env rubi05_05_01Rule026XPowerTimesQuadraticBinomialPowerTimesLinearInArccscByParts.body ∧
      (env "c" * env "x" ≠ 0 → SquareRootDefinedAndNonzero I (env "c" ^ 2 * env "x" ^ 2)))
    (hV : ∀ env, evalWithPowers I P env F = evalWithPowers I P env rubi05_05_01Rule026XPowerTimesQuadraticBinomialPowerTimesLinearInArccscByParts.body) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi05_05_01Rule026XPowerTimesQuadraticBinomialPowerTimesLinearInArccscByParts.conditions F rubi05_05_01Rule026XPowerTimesQuadraticBinomialPowerTimesLinearInArccscByParts.result rubi05_05_01Rule026XPowerTimesQuadraticBinomialPowerTimesLinearInArccscByParts.integrals := by
  refine L.shared_integral_rewriting_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.pow
      (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))))
    (V' := derivative% {rubi05_05_01Rule026XPowerTimesQuadraticBinomialPowerTimesLinearInArccscByParts with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.pow (.app2 .mul (.var
          "c") (.var "x")) (.int (-1))))))
      integrals := []})
    (C := (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "x")) (.pow (.app2 .root
        (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2))) (.int 2)) (.int (-1)))))
    (C' := derivative% {rubi05_05_01Rule026XPowerTimesQuadraticBinomialPowerTimesLinearInArccscByParts with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "x")) (.pow (.app2
          .root (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2))) (.int 2)) (.int
          (-1))))
      integrals := []})
    (.inl rfl) rfl rfl (by decide) 1 (.inl ⟨rfl, rfl⟩) fun env hb x hF hN y z hz => ?_
  rw [← (L.evalWithPowers_eq_exprValue_and_defined_iff _ F).1, hV, (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
  have hS := (hD _ ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hF)).2
  replace hF := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 (hD _ ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hF)).1
  replace hN := hN.mono fun v hv => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 (hD _ ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hv)).1
  simp only [rubi05_05_01Rule026XPowerTimesQuadraticBinomialPowerTimesLinearInArccscByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, IsEmpty.forall_iff, IsDifferentiableTerm, Expr.varList, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false, or_true] at hF hN hz hS ⊢
  have l0 : I.fnDefined .arcsin ((env "c" * x)⁻¹) := by tauto
  have q0 : env "c" * x ≠ 0 := by tauto
  have q1 : env "c" ≠ 0 := left_ne_zero_of_mul q0
  have q2 : x ≠ 0 := right_ne_zero_of_mul q0
  have z0 : 1 - (env "c" * x)⁻¹ ^ 2 ≠ 0 := one_sub_sq_ne_zero_of_arcsin_inv_linear ic (a := 0) (b := env "c") (x := x)
    (hN.mono fun v hv => by rw [zero_add]; tauto) q1 (by simpa using q0) (by simp)
  have o0 := FunctionHasDerivativeAt.arcsin ic l0 z0 rfl
  have k0 : SquareRootDefinedAndNonzero I (env "c" ^ 2 * x ^ 2) := hS q0
  have u0 : 1 - (env "c" * x)⁻¹ ^ 2 = 1 + -(env "c" ^ 2 * x ^ 2)⁻¹ := by
    rw [inv_pow, mul_pow, sub_eq_add_neg]
  have k1 : SquareRootDefinedAndNonzero I (1 + -(env "c" ^ 2 * x ^ 2)⁻¹) :=
    u0 ▸ ⟨ic.arcsin_root _ l0, z0⟩
  obtain ⟨k2, k3⟩ := R.root_sub_one_eq_root_mul_root_one_sub_inv k0 k1
  have v0 : env "c" ^ 2 * x ^ 2 + -1 * 1 = env "c" ^ 2 * x ^ 2 + -1 := by ring
  have v1 : 1 + -(env "c" * x)⁻¹ ^ 2 = 1 + -(env "c" ^ 2 * x ^ 2)⁻¹ := by
    rw [inv_pow, mul_pow]
  obtain ⟨o1, o2⟩ := o0
  have w0 := R.ne _ k0
  have w1 := R.ne _ k1
  have w2 := R.sq _ k0
  have w3 : ¬x * (I.root (env "c" ^ 2 * x ^ 2) 2 * I.root (1 + -(env "c" ^ 2 * x ^ 2)⁻¹) 2) = 0 := mul_ne_zero q2 (mul_ne_zero w0 w1)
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
    | (generalize I.root (env "c" ^ 2 * x ^ 2) 2 = r at *
       generalize I.root (1 + -(env "c" ^ 2 * x ^ 2)⁻¹) 2 = q at *
       have w8 : (env "c" * x) ^ 2 = r ^ 2 := by linear_combination -1 * w2
       try simp only [w8]
       field_simp
       try ring1)

theorem rubi05_05_01Rule026XPowerTimesQuadraticBinomialPowerTimesLinearInArccscByParts_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_05_01Rule026XPowerTimesQuadraticBinomialPowerTimesLinearInArccscByParts.heads rubi05_05_01Rule026XPowerTimesQuadraticBinomialPowerTimesLinearInArccscByParts .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_05_01Rule026XPowerTimesQuadraticBinomialPowerTimesLinearInArccscByParts.heads], fun E _ => rubi05_05_01Rule026XPowerTimesQuadraticBinomialPowerTimesLinearInArccscByParts_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E)
    (.real E) (fun _ h => ⟨h, fun h => squareRootDefinedAndNonzero_real_iff_pos.2 (by rw [← mul_pow]; positivity)⟩) fun _ => rfl⟩

/-- Off the branch cut of `√(c² x²)`. -/
theorem rubi05_05_01Rule026XPowerTimesQuadraticBinomialPowerTimesLinearInArccscByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_05_01Rule026XPowerTimesQuadraticBinomialPowerTimesLinearInArccscByParts.heads rubi05_05_01Rule026XPowerTimesQuadraticBinomialPowerTimesLinearInArccscByParts .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_05_01Rule026XPowerTimesQuadraticBinomialPowerTimesLinearInArccscByParts.heads], fun E _ => ⟨Section05_05_01.branchCutsAreThin_sq (by decide),
    rubi05_05_01Rule026XPowerTimesQuadraticBinomialPowerTimesLinearInArccscByParts_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E) (.complex E)
      (fun _ h => ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 h).imp id fun h _ => squareRootDefinedAndNonzero_complex_iff_mem_slitPlane.2 (by
        simpa [evalWithPowers, (InterpretationLaws.complexWithHeads E).pow.pow_two] using (h _ (List.mem_singleton_self _)).2)) fun _ => evalWithPowers_undefinedOnBranchCutsOf _ _⟩⟩

theorem rubi05_05_01UnreleasedRule033XPowerTimesQuadraticBinomialPowerTimesLinearInArcsecByParts_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (R : ReciprocalRoots I) {F : Expr}
    (hD : ∀ env, DefinedWithPowers I P env F → DefinedWithPowers I P env rubi05_05_01UnreleasedRule033XPowerTimesQuadraticBinomialPowerTimesLinearInArcsecByParts.body ∧
      (env "c" * env "x" ≠ 0 → SquareRootDefinedAndNonzero I (env "c" ^ 2 * env "x" ^ 2)))
    (hV : ∀ env, evalWithPowers I P env F = evalWithPowers I P env rubi05_05_01UnreleasedRule033XPowerTimesQuadraticBinomialPowerTimesLinearInArcsecByParts.body) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi05_05_01UnreleasedRule033XPowerTimesQuadraticBinomialPowerTimesLinearInArcsecByParts.conditions F rubi05_05_01UnreleasedRule033XPowerTimesQuadraticBinomialPowerTimesLinearInArcsecByParts.result rubi05_05_01UnreleasedRule033XPowerTimesQuadraticBinomialPowerTimesLinearInArcsecByParts.integrals := by
  refine L.shared_integral_rewriting_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.pow
      (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))))
    (V' := derivative% {rubi05_05_01UnreleasedRule033XPowerTimesQuadraticBinomialPowerTimesLinearInArcsecByParts with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.pow (.app2 .mul (.var
          "c") (.var "x")) (.int (-1))))))
      integrals := []})
    (C := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var
        "x")) (.pow (.app2 .root (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2)))
        (.int 2)) (.int (-1)))))
    (C' := derivative% {rubi05_05_01UnreleasedRule033XPowerTimesQuadraticBinomialPowerTimesLinearInArcsecByParts with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c"))
          (.var "x")) (.pow (.app2 .root (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x")
          (.int 2))) (.int 2)) (.int (-1))))
      integrals := []})
    (.inl rfl) rfl rfl (by decide) 1 (.inl ⟨rfl, rfl⟩) fun env hb x hF hN y z hz => ?_
  rw [← (L.evalWithPowers_eq_exprValue_and_defined_iff _ F).1, hV, (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
  have hS := (hD _ ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hF)).2
  replace hF := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 (hD _ ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hF)).1
  replace hN := hN.mono fun v hv => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 (hD _ ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hv)).1
  simp only [rubi05_05_01UnreleasedRule033XPowerTimesQuadraticBinomialPowerTimesLinearInArcsecByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, IsEmpty.forall_iff, IsDifferentiableTerm, Expr.varList, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false, or_true] at hF hN hz hS ⊢
  have l0 : I.fnDefined .arccos ((env "c" * x)⁻¹) := by tauto
  have q0 : env "c" * x ≠ 0 := by tauto
  have q1 : env "c" ≠ 0 := left_ne_zero_of_mul q0
  have q2 : x ≠ 0 := right_ne_zero_of_mul q0
  have z0 : 1 - (env "c" * x)⁻¹ ^ 2 ≠ 0 := one_sub_sq_ne_zero_of_arccos_inv_linear ic (a := 0) (b := env "c") (x := x)
    (hN.mono fun v hv => by rw [zero_add]; tauto) q1 (by simpa using q0) (by simp)
  have o0 := FunctionHasDerivativeAt.arccos ic l0 z0 rfl
  have k0 : SquareRootDefinedAndNonzero I (env "c" ^ 2 * x ^ 2) := hS q0
  have u0 : 1 - (env "c" * x)⁻¹ ^ 2 = 1 + -(env "c" ^ 2 * x ^ 2)⁻¹ := by
    rw [inv_pow, mul_pow, sub_eq_add_neg]
  have k1 : SquareRootDefinedAndNonzero I (1 + -(env "c" ^ 2 * x ^ 2)⁻¹) :=
    u0 ▸ ⟨ic.arcsin_root _ ((ic.arccos_iff _).1 l0), z0⟩
  obtain ⟨k2, k3⟩ := R.root_sub_one_eq_root_mul_root_one_sub_inv k0 k1
  have v0 : env "c" ^ 2 * x ^ 2 + -1 * 1 = env "c" ^ 2 * x ^ 2 + -1 := by ring
  have v1 : 1 + -(env "c" * x)⁻¹ ^ 2 = 1 + -(env "c" ^ 2 * x ^ 2)⁻¹ := by
    rw [inv_pow, mul_pow]
  obtain ⟨o1, o2⟩ := o0
  have w0 := R.ne _ k0
  have w1 := R.ne _ k1
  have w2 := R.sq _ k0
  have w3 : ¬x * (I.root (env "c" ^ 2 * x ^ 2) 2 * I.root (1 + -(env "c" ^ 2 * x ^ 2)⁻¹) 2) = 0 := mul_ne_zero q2 (mul_ne_zero w0 w1)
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
    | (generalize I.root (env "c" ^ 2 * x ^ 2) 2 = r at *
       generalize I.root (1 + -(env "c" ^ 2 * x ^ 2)⁻¹) 2 = q at *
       have w8 : (env "c" * x) ^ 2 = r ^ 2 := by linear_combination -1 * w2
       try simp only [w8]
       field_simp
       try ring1)

theorem rubi05_05_01UnreleasedRule033XPowerTimesQuadraticBinomialPowerTimesLinearInArcsecByParts_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_05_01UnreleasedRule033XPowerTimesQuadraticBinomialPowerTimesLinearInArcsecByParts.heads rubi05_05_01UnreleasedRule033XPowerTimesQuadraticBinomialPowerTimesLinearInArcsecByParts .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_05_01UnreleasedRule033XPowerTimesQuadraticBinomialPowerTimesLinearInArcsecByParts.heads], fun E _ => rubi05_05_01UnreleasedRule033XPowerTimesQuadraticBinomialPowerTimesLinearInArcsecByParts_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E)
    (.real E) (fun _ h => ⟨h, fun h => squareRootDefinedAndNonzero_real_iff_pos.2 (by rw [← mul_pow]; positivity)⟩) fun _ => rfl⟩

/-- Off the branch cut of `√(c² x²)`. -/
theorem rubi05_05_01UnreleasedRule033XPowerTimesQuadraticBinomialPowerTimesLinearInArcsecByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_05_01UnreleasedRule033XPowerTimesQuadraticBinomialPowerTimesLinearInArcsecByParts.heads rubi05_05_01UnreleasedRule033XPowerTimesQuadraticBinomialPowerTimesLinearInArcsecByParts .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_05_01UnreleasedRule033XPowerTimesQuadraticBinomialPowerTimesLinearInArcsecByParts.heads], fun E _ => ⟨Section05_05_01.branchCutsAreThin_sq (by decide),
    rubi05_05_01UnreleasedRule033XPowerTimesQuadraticBinomialPowerTimesLinearInArcsecByParts_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E) (.complex E)
      (fun _ h => ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 h).imp id fun h _ => squareRootDefinedAndNonzero_complex_iff_mem_slitPlane.2 (by
        simpa [evalWithPowers, (InterpretationLaws.complexWithHeads E).pow.pow_two] using (h _ (List.mem_singleton_self _)).2)) fun _ => evalWithPowers_undefinedOnBranchCutsOf _ _⟩⟩

theorem rubi05_05_01UnreleasedRule034XPowerTimesQuadraticBinomialPowerTimesLinearInArccscByParts_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (R : ReciprocalRoots I) {F : Expr}
    (hD : ∀ env, DefinedWithPowers I P env F → DefinedWithPowers I P env rubi05_05_01UnreleasedRule034XPowerTimesQuadraticBinomialPowerTimesLinearInArccscByParts.body ∧
      (env "c" * env "x" ≠ 0 → SquareRootDefinedAndNonzero I (env "c" ^ 2 * env "x" ^ 2)))
    (hV : ∀ env, evalWithPowers I P env F = evalWithPowers I P env rubi05_05_01UnreleasedRule034XPowerTimesQuadraticBinomialPowerTimesLinearInArccscByParts.body) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi05_05_01UnreleasedRule034XPowerTimesQuadraticBinomialPowerTimesLinearInArccscByParts.conditions F rubi05_05_01UnreleasedRule034XPowerTimesQuadraticBinomialPowerTimesLinearInArccscByParts.result rubi05_05_01UnreleasedRule034XPowerTimesQuadraticBinomialPowerTimesLinearInArccscByParts.integrals := by
  refine L.shared_integral_rewriting_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.pow
      (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))))
    (V' := derivative% {rubi05_05_01UnreleasedRule034XPowerTimesQuadraticBinomialPowerTimesLinearInArccscByParts with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.pow (.app2 .mul (.var
          "c") (.var "x")) (.int (-1))))))
      integrals := []})
    (C := (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "x")) (.pow (.app2 .root
        (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2))) (.int 2)) (.int (-1)))))
    (C' := derivative% {rubi05_05_01UnreleasedRule034XPowerTimesQuadraticBinomialPowerTimesLinearInArccscByParts with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "x")) (.pow (.app2
          .root (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2))) (.int 2)) (.int
          (-1))))
      integrals := []})
    (.inl rfl) rfl rfl (by decide) 1 (.inl ⟨rfl, rfl⟩) fun env hb x hF hN y z hz => ?_
  rw [← (L.evalWithPowers_eq_exprValue_and_defined_iff _ F).1, hV, (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
  have hS := (hD _ ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hF)).2
  replace hF := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 (hD _ ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hF)).1
  replace hN := hN.mono fun v hv => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 (hD _ ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hv)).1
  simp only [rubi05_05_01UnreleasedRule034XPowerTimesQuadraticBinomialPowerTimesLinearInArccscByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, IsEmpty.forall_iff, IsDifferentiableTerm, Expr.varList, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false, or_true] at hF hN hz hS ⊢
  have l0 : I.fnDefined .arcsin ((env "c" * x)⁻¹) := by tauto
  have q0 : env "c" * x ≠ 0 := by tauto
  have q1 : env "c" ≠ 0 := left_ne_zero_of_mul q0
  have q2 : x ≠ 0 := right_ne_zero_of_mul q0
  have z0 : 1 - (env "c" * x)⁻¹ ^ 2 ≠ 0 := one_sub_sq_ne_zero_of_arcsin_inv_linear ic (a := 0) (b := env "c") (x := x)
    (hN.mono fun v hv => by rw [zero_add]; tauto) q1 (by simpa using q0) (by simp)
  have o0 := FunctionHasDerivativeAt.arcsin ic l0 z0 rfl
  have k0 : SquareRootDefinedAndNonzero I (env "c" ^ 2 * x ^ 2) := hS q0
  have u0 : 1 - (env "c" * x)⁻¹ ^ 2 = 1 + -(env "c" ^ 2 * x ^ 2)⁻¹ := by
    rw [inv_pow, mul_pow, sub_eq_add_neg]
  have k1 : SquareRootDefinedAndNonzero I (1 + -(env "c" ^ 2 * x ^ 2)⁻¹) :=
    u0 ▸ ⟨ic.arcsin_root _ l0, z0⟩
  obtain ⟨k2, k3⟩ := R.root_sub_one_eq_root_mul_root_one_sub_inv k0 k1
  have v0 : env "c" ^ 2 * x ^ 2 + -1 * 1 = env "c" ^ 2 * x ^ 2 + -1 := by ring
  have v1 : 1 + -(env "c" * x)⁻¹ ^ 2 = 1 + -(env "c" ^ 2 * x ^ 2)⁻¹ := by
    rw [inv_pow, mul_pow]
  obtain ⟨o1, o2⟩ := o0
  have w0 := R.ne _ k0
  have w1 := R.ne _ k1
  have w2 := R.sq _ k0
  have w3 : ¬x * (I.root (env "c" ^ 2 * x ^ 2) 2 * I.root (1 + -(env "c" ^ 2 * x ^ 2)⁻¹) 2) = 0 := mul_ne_zero q2 (mul_ne_zero w0 w1)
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
    | (generalize I.root (env "c" ^ 2 * x ^ 2) 2 = r at *
       generalize I.root (1 + -(env "c" ^ 2 * x ^ 2)⁻¹) 2 = q at *
       have w8 : (env "c" * x) ^ 2 = r ^ 2 := by linear_combination -1 * w2
       try simp only [w8]
       field_simp
       try ring1)

theorem rubi05_05_01UnreleasedRule034XPowerTimesQuadraticBinomialPowerTimesLinearInArccscByParts_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_05_01UnreleasedRule034XPowerTimesQuadraticBinomialPowerTimesLinearInArccscByParts.heads rubi05_05_01UnreleasedRule034XPowerTimesQuadraticBinomialPowerTimesLinearInArccscByParts .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_05_01UnreleasedRule034XPowerTimesQuadraticBinomialPowerTimesLinearInArccscByParts.heads], fun E _ => rubi05_05_01UnreleasedRule034XPowerTimesQuadraticBinomialPowerTimesLinearInArccscByParts_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E)
    (.real E) (fun _ h => ⟨h, fun h => squareRootDefinedAndNonzero_real_iff_pos.2 (by rw [← mul_pow]; positivity)⟩) fun _ => rfl⟩

/-- Off the branch cut of `√(c² x²)`. -/
theorem rubi05_05_01UnreleasedRule034XPowerTimesQuadraticBinomialPowerTimesLinearInArccscByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_05_01UnreleasedRule034XPowerTimesQuadraticBinomialPowerTimesLinearInArccscByParts.heads rubi05_05_01UnreleasedRule034XPowerTimesQuadraticBinomialPowerTimesLinearInArccscByParts .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_05_01UnreleasedRule034XPowerTimesQuadraticBinomialPowerTimesLinearInArccscByParts.heads], fun E _ => ⟨Section05_05_01.branchCutsAreThin_sq (by decide),
    rubi05_05_01UnreleasedRule034XPowerTimesQuadraticBinomialPowerTimesLinearInArccscByParts_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E) (.complex E)
      (fun _ h => ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 h).imp id fun h _ => squareRootDefinedAndNonzero_complex_iff_mem_slitPlane.2 (by
        simpa [evalWithPowers, (InterpretationLaws.complexWithHeads E).pow.pow_two] using (h _ (List.mem_singleton_self _)).2)) fun _ => evalWithPowers_undefinedOnBranchCutsOf _ _⟩⟩

end

end OSR.Rubi
