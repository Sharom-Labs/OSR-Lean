module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_04.StatedRules113To114AndUnreleasedRules154To155
public import OSR.Toolkit.BranchCuts
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.Nonconstant
import OSR.Toolkit.SharedIntegrals

@[expose] public section
noncomputable section

/-! # Rubi section 5.3.4: proofs by parts with any first integral -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- `1 + (c x)²` is on the cut only on curves, also for `c = 0`. -/
theorem Section05_03_04.branchCutsAreThin_arctan {E : HeadInterpretation ℂ} (F : Expr) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x" [] F
      [.app2 .add (.int 1) (.pow (.app2 .mul (.var "c") (.var "x")) (.int 2))] := by
  intro env _ t ht
  by_cases hc : env "c" = 0
  · refine (eventually_eventually_nhds.2 (ht.mono fun v hv =>
      (definedWithPowers_undefinedOnBranchCutsOf_complex F _).2 ⟨hv, ?_⟩)).frequently
    simp [DefinedWithPowers, evalWithPowers, hc, (InterpretationLaws.complexWithHeads E).pow.pow_two]
  · refine branchCutsAreThin_of_hasNonzeroDerivativeNear (cs := [.ne (.var "c") (.int 0)]) (fun env' hc' t _ e he => ?_) env
      (by simp [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, hc]) t ht
    obtain rfl := List.mem_singleton.1 he
    have h1 : env' "c" ≠ 0 := ne_zero_of_conditionHoldsWithPowers hc' "c" (by simp)
    refine ⟨.of_forall fun v => by simp [DefinedWithPowers, evalWithPowers],
      (((HasNonzeroDerivativeNear.sq t).const_mul (pow_ne_zero 2 h1)).const_add 1).congr fun v => ?_⟩
    simp [evalWithPowers, mul_pow, (InterpretationLaws.complexWithHeads E).pow.pow_two]

/-- `1 + 1/(c x)²` is on the cut only on curves where it has a value. -/
theorem Section05_03_04.branchCutsAreThin_arccot {E : HeadInterpretation ℂ} {F : Expr}
    (hF : containsSubterm (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))) F = true) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x" [] F
      [.app2 .add (.int 1) (.pow (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))
        (.int 2))] := by
  refine branchCutsAreThin_of_hasNonzeroDerivativeNear fun env _ t ht e he => ?_
  obtain rfl := List.mem_singleton.1 he
  have hd := ht.mono fun _ hd => (definedWithPowers_of_containsSubterm F hF).1 hd
  have h0 : ∀ᶠ v in 𝓝 t, env "c" * v ≠ 0 := hd.mono fun v hv => by
    have hv : (¬env "c" = 0 ∧ ¬v = 0) ∨ (PowerExtension.complexWithHeads E).powDefined (env "c" * v) (-1) := by
      simpa [DefinedWithPowers, evalWithPowers] using hv
    exact hv.elim (fun h => mul_ne_zero h.1 h.2) ((InterpretationLaws.complexWithHeads E).pow.ne_zero _ _)
  have h1 : env "c" ≠ 0 := left_ne_zero_of_mul h0.self_of_nhds
  have K := (InterpretationLaws.complexWithHeads E).pow
  refine ⟨h0.mono fun v hv => by
    have hv : ¬env "c" = 0 ∧ ¬v = 0 := by simpa using hv
    simp [DefinedWithPowers, evalWithPowers, hv.1, hv.2], ?_⟩
  refine ((HasNonzeroDerivativeNear.mul_inv_linear (a := 1) (b := 0) (c := 0) (d := env "c") (by simpa using h1)
    (h0.mono fun v hv => by simpa using hv)).comp (g := fun w => 1 + w ^ 2) (g' := fun w => 2 * w)
      (h0.mono fun v hv => ⟨by simpa using (hasDerivAt_pow 2 _).const_add (1 : ℂ),
        mul_ne_zero two_ne_zero (by
          simpa [and_comm] using hv)⟩)).congr fun v => ?_
  simp [evalWithPowers, K.pow_two, K.pow_neg_one]

theorem rubi05_03_04Rule113XPowerTimesQuadraticBinomialPowerTimesLinearInArctanByParts_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ac : ArctanDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi05_03_04Rule113XPowerTimesQuadraticBinomialPowerTimesLinearInArctanByParts.conditions rubi05_03_04Rule113XPowerTimesQuadraticBinomialPowerTimesLinearInArctanByParts.body rubi05_03_04Rule113XPowerTimesQuadraticBinomialPowerTimesLinearInArctanByParts.result rubi05_03_04Rule113XPowerTimesQuadraticBinomialPowerTimesLinearInArctanByParts.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan
      (.app2 .mul (.var "c") (.var "x"))))))
    (V' := derivative% {rubi05_03_04Rule113XPowerTimesQuadraticBinomialPowerTimesLinearInArctanByParts with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c")
          (.var "x")))))
      integrals := []})
    (T := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2"))))
    (T' := derivative% {rubi05_03_04Rule113XPowerTimesQuadraticBinomialPowerTimesLinearInArctanByParts with
      result := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2")))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi05_03_04Rule113XPowerTimesQuadraticBinomialPowerTimesLinearInArctanByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, IsEmpty.forall_iff, IsDifferentiableTerm, Expr.varList, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.arctanDefined (env "c" * x) := by tauto
  have z0 : 1 + (env "c" * x) ^ 2 ≠ 0 := ac.ne _ l0
  obtain ⟨s0, o0⟩ := FunctionHasDerivativeAt.arctan ac l0 rfl
  have e0 : 1 + (env "c" * x) ^ 2 = 1 + env "c" ^ 2 * x ^ 2 := by ring
  have g0 : 1 + env "c" ^ 2 * x ^ 2 ≠ 0 := fun h => z0 (e0.trans h)
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [e0]; field_simp; ring1)

theorem rubi05_03_04Rule113XPowerTimesQuadraticBinomialPowerTimesLinearInArctanByParts_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule113XPowerTimesQuadraticBinomialPowerTimesLinearInArctanByParts.heads rubi05_03_04Rule113XPowerTimesQuadraticBinomialPowerTimesLinearInArctanByParts .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule113XPowerTimesQuadraticBinomialPowerTimesLinearInArctanByParts.heads], fun E _ => rubi05_03_04Rule113XPowerTimesQuadraticBinomialPowerTimesLinearInArctanByParts_holds_of_laws (.realWithHeads E)
    (ArctanDerivativeLaws.real_with_heads E)⟩

/-- Off the branch cut of the arctangent. -/
theorem rubi05_03_04Rule113XPowerTimesQuadraticBinomialPowerTimesLinearInArctanByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule113XPowerTimesQuadraticBinomialPowerTimesLinearInArctanByParts.heads rubi05_03_04Rule113XPowerTimesQuadraticBinomialPowerTimesLinearInArctanByParts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_shared_integrals_off_branch_cuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule113XPowerTimesQuadraticBinomialPowerTimesLinearInArctanByParts.heads]) (fun _ _ => Section05_03_04.branchCutsAreThin_arctan _)
    fun E _ => rubi05_03_04Rule113XPowerTimesQuadraticBinomialPowerTimesLinearInArctanByParts_holds_of_laws (.complex_away_from_log_cut E) (ArctanDerivativeLaws.complex_away_from_log_cut E)

theorem rubi05_03_04Rule114XPowerTimesQuadraticBinomialPowerTimesLinearInArccotByParts_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ac : ArctanDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi05_03_04Rule114XPowerTimesQuadraticBinomialPowerTimesLinearInArccotByParts.conditions rubi05_03_04Rule114XPowerTimesQuadraticBinomialPowerTimesLinearInArccotByParts.body rubi05_03_04Rule114XPowerTimesQuadraticBinomialPowerTimesLinearInArccotByParts.result rubi05_03_04Rule114XPowerTimesQuadraticBinomialPowerTimesLinearInArccotByParts.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow
      (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))))
    (V' := derivative% {rubi05_03_04Rule114XPowerTimesQuadraticBinomialPowerTimesLinearInArccotByParts with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var
          "c") (.var "x")) (.int (-1))))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2")))
    (T' := derivative% {rubi05_03_04Rule114XPowerTimesQuadraticBinomialPowerTimesLinearInArccotByParts with
      result := (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi05_03_04Rule114XPowerTimesQuadraticBinomialPowerTimesLinearInArccotByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, IsEmpty.forall_iff, IsDifferentiableTerm, Expr.varList, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.arctanDefined ((env "c" * x)⁻¹) := by tauto
  have z0 : 1 + (env "c" * x)⁻¹ ^ 2 ≠ 0 := ac.ne _ l0
  obtain ⟨s0, o0⟩ := FunctionHasDerivativeAt.arctan ac l0 rfl
  have q0 : env "c" * x ≠ 0 := by tauto
  have q1 : env "c" ≠ 0 := left_ne_zero_of_mul q0
  have q2 : x ≠ 0 := right_ne_zero_of_mul q0
  have e0 : 1 + (env "c" * x)⁻¹ ^ 2 = (1 + env "c" ^ 2 * x ^ 2) * ((env "c" * x) ^ 2)⁻¹ := by
    field_simp
    ring
  have g0 : 1 + env "c" ^ 2 * x ^ 2 ≠ 0 := fun h => z0 (e0.trans (by rw [h]; ring))
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [e0]; field_simp; ring1)

theorem rubi05_03_04Rule114XPowerTimesQuadraticBinomialPowerTimesLinearInArccotByParts_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule114XPowerTimesQuadraticBinomialPowerTimesLinearInArccotByParts.heads rubi05_03_04Rule114XPowerTimesQuadraticBinomialPowerTimesLinearInArccotByParts .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule114XPowerTimesQuadraticBinomialPowerTimesLinearInArccotByParts.heads], fun E _ => rubi05_03_04Rule114XPowerTimesQuadraticBinomialPowerTimesLinearInArccotByParts_holds_of_laws (.realWithHeads E)
    (ArctanDerivativeLaws.real_with_heads E)⟩

/-- Off the branch cut of the arctangent. -/
theorem rubi05_03_04Rule114XPowerTimesQuadraticBinomialPowerTimesLinearInArccotByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule114XPowerTimesQuadraticBinomialPowerTimesLinearInArccotByParts.heads rubi05_03_04Rule114XPowerTimesQuadraticBinomialPowerTimesLinearInArccotByParts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_shared_integrals_off_branch_cuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule114XPowerTimesQuadraticBinomialPowerTimesLinearInArccotByParts.heads]) (fun _ _ => Section05_03_04.branchCutsAreThin_arccot (by decide))
    fun E _ => rubi05_03_04Rule114XPowerTimesQuadraticBinomialPowerTimesLinearInArccotByParts_holds_of_laws (.complex_away_from_log_cut E) (ArctanDerivativeLaws.complex_away_from_log_cut E)

theorem rubi05_03_04UnreleasedRule154XPowerTimesQuadraticBinomialPowerTimesLinearInArctanByParts_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ac : ArctanDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi05_03_04UnreleasedRule154XPowerTimesQuadraticBinomialPowerTimesLinearInArctanByParts.conditions rubi05_03_04UnreleasedRule154XPowerTimesQuadraticBinomialPowerTimesLinearInArctanByParts.body rubi05_03_04UnreleasedRule154XPowerTimesQuadraticBinomialPowerTimesLinearInArctanByParts.result rubi05_03_04UnreleasedRule154XPowerTimesQuadraticBinomialPowerTimesLinearInArctanByParts.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan
      (.app2 .mul (.var "c") (.var "x"))))))
    (V' := derivative% {rubi05_03_04UnreleasedRule154XPowerTimesQuadraticBinomialPowerTimesLinearInArctanByParts with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c")
          (.var "x")))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "I2")))
    (T' := derivative% {rubi05_03_04UnreleasedRule154XPowerTimesQuadraticBinomialPowerTimesLinearInArctanByParts with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi05_03_04UnreleasedRule154XPowerTimesQuadraticBinomialPowerTimesLinearInArctanByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, IsEmpty.forall_iff, IsDifferentiableTerm, Expr.varList, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.arctanDefined (env "c" * x) := by tauto
  have z0 : 1 + (env "c" * x) ^ 2 ≠ 0 := ac.ne _ l0
  obtain ⟨s0, o0⟩ := FunctionHasDerivativeAt.arctan ac l0 rfl
  have e0 : 1 + (env "c" * x) ^ 2 = 1 + env "c" ^ 2 * x ^ 2 := by ring
  have g0 : 1 + env "c" ^ 2 * x ^ 2 ≠ 0 := fun h => z0 (e0.trans h)
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [e0]; field_simp; ring1)

theorem rubi05_03_04UnreleasedRule154XPowerTimesQuadraticBinomialPowerTimesLinearInArctanByParts_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04UnreleasedRule154XPowerTimesQuadraticBinomialPowerTimesLinearInArctanByParts.heads rubi05_03_04UnreleasedRule154XPowerTimesQuadraticBinomialPowerTimesLinearInArctanByParts .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04UnreleasedRule154XPowerTimesQuadraticBinomialPowerTimesLinearInArctanByParts.heads], fun E _ => rubi05_03_04UnreleasedRule154XPowerTimesQuadraticBinomialPowerTimesLinearInArctanByParts_holds_of_laws (.realWithHeads E)
    (ArctanDerivativeLaws.real_with_heads E)⟩

/-- Off the branch cut of the arctangent. -/
theorem rubi05_03_04UnreleasedRule154XPowerTimesQuadraticBinomialPowerTimesLinearInArctanByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04UnreleasedRule154XPowerTimesQuadraticBinomialPowerTimesLinearInArctanByParts.heads rubi05_03_04UnreleasedRule154XPowerTimesQuadraticBinomialPowerTimesLinearInArctanByParts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_shared_integrals_off_branch_cuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_04UnreleasedRule154XPowerTimesQuadraticBinomialPowerTimesLinearInArctanByParts.heads]) (fun _ _ => Section05_03_04.branchCutsAreThin_arctan _)
    fun E _ => rubi05_03_04UnreleasedRule154XPowerTimesQuadraticBinomialPowerTimesLinearInArctanByParts_holds_of_laws (.complex_away_from_log_cut E) (ArctanDerivativeLaws.complex_away_from_log_cut E)

theorem rubi05_03_04UnreleasedRule155XPowerTimesQuadraticBinomialPowerTimesLinearInArccotByParts_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ac : ArctanDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi05_03_04UnreleasedRule155XPowerTimesQuadraticBinomialPowerTimesLinearInArccotByParts.conditions rubi05_03_04UnreleasedRule155XPowerTimesQuadraticBinomialPowerTimesLinearInArccotByParts.body rubi05_03_04UnreleasedRule155XPowerTimesQuadraticBinomialPowerTimesLinearInArccotByParts.result rubi05_03_04UnreleasedRule155XPowerTimesQuadraticBinomialPowerTimesLinearInArccotByParts.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow
      (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))))
    (V' := derivative% {rubi05_03_04UnreleasedRule155XPowerTimesQuadraticBinomialPowerTimesLinearInArccotByParts with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var
          "c") (.var "x")) (.int (-1))))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2")))
    (T' := derivative% {rubi05_03_04UnreleasedRule155XPowerTimesQuadraticBinomialPowerTimesLinearInArccotByParts with
      result := (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi05_03_04UnreleasedRule155XPowerTimesQuadraticBinomialPowerTimesLinearInArccotByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, IsEmpty.forall_iff, IsDifferentiableTerm, Expr.varList, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.arctanDefined ((env "c" * x)⁻¹) := by tauto
  have z0 : 1 + (env "c" * x)⁻¹ ^ 2 ≠ 0 := ac.ne _ l0
  obtain ⟨s0, o0⟩ := FunctionHasDerivativeAt.arctan ac l0 rfl
  have q0 : env "c" * x ≠ 0 := by tauto
  have q1 : env "c" ≠ 0 := left_ne_zero_of_mul q0
  have q2 : x ≠ 0 := right_ne_zero_of_mul q0
  have e0 : 1 + (env "c" * x)⁻¹ ^ 2 = (1 + env "c" ^ 2 * x ^ 2) * ((env "c" * x) ^ 2)⁻¹ := by
    field_simp
    ring
  have g0 : 1 + env "c" ^ 2 * x ^ 2 ≠ 0 := fun h => z0 (e0.trans (by rw [h]; ring))
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [e0]; field_simp; ring1)

theorem rubi05_03_04UnreleasedRule155XPowerTimesQuadraticBinomialPowerTimesLinearInArccotByParts_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04UnreleasedRule155XPowerTimesQuadraticBinomialPowerTimesLinearInArccotByParts.heads rubi05_03_04UnreleasedRule155XPowerTimesQuadraticBinomialPowerTimesLinearInArccotByParts .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04UnreleasedRule155XPowerTimesQuadraticBinomialPowerTimesLinearInArccotByParts.heads], fun E _ => rubi05_03_04UnreleasedRule155XPowerTimesQuadraticBinomialPowerTimesLinearInArccotByParts_holds_of_laws (.realWithHeads E)
    (ArctanDerivativeLaws.real_with_heads E)⟩

/-- Off the branch cut of the arctangent. -/
theorem rubi05_03_04UnreleasedRule155XPowerTimesQuadraticBinomialPowerTimesLinearInArccotByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04UnreleasedRule155XPowerTimesQuadraticBinomialPowerTimesLinearInArccotByParts.heads rubi05_03_04UnreleasedRule155XPowerTimesQuadraticBinomialPowerTimesLinearInArccotByParts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_shared_integrals_off_branch_cuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_04UnreleasedRule155XPowerTimesQuadraticBinomialPowerTimesLinearInArccotByParts.heads]) (fun _ _ => Section05_03_04.branchCutsAreThin_arccot (by decide))
    fun E _ => rubi05_03_04UnreleasedRule155XPowerTimesQuadraticBinomialPowerTimesLinearInArccotByParts_holds_of_laws (.complex_away_from_log_cut E) (ArctanDerivativeLaws.complex_away_from_log_cut E)

end

end OSR.Rubi
