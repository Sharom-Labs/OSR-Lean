module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter02.Section02_03.StatedRules002To107AndUnreleasedRule094AndVersion4_16Rules002To003
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.WithExt
import OSR.Toolkit.SharedIntegrals

@[expose] public section
noncomputable section

/-! # Rubi section 2.3: proofs by parts (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi02_03Rule052XPowerTimesExpTimesPowerOfLinearInExpOfFunctionByParts_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi02_03Rule052XPowerTimesExpTimesPowerOfLinearInExpOfFunctionByParts.conditions rubi02_03Rule052XPowerTimesExpTimesPowerOfLinearInExpOfFunctionByParts.body rubi02_03Rule052XPowerTimesExpTimesPowerOfLinearInExpOfFunctionByParts.result rubi02_03Rule052XPowerTimesExpTimesPowerOfLinearInExpOfFunctionByParts.integrals := by
  refine L.shared_integral_reduction_holds (V := (.pow (.var "x") (.var "m")))
    (V' := derivative% {rubi02_03Rule052XPowerTimesExpTimesPowerOfLinearInExpOfFunctionByParts with
      result := (.pow (.var "x") (.var "m"))
      integrals := []})
    (T := (.app2 .mul (.int (-1)) (.app2 .mul (.var "m") (.var "I2"))))
    (T' := derivative% {rubi02_03Rule052XPowerTimesExpTimesPowerOfLinearInExpOfFunctionByParts with
      result := (.app2 .mul (.int (-1)) (.app2 .mul (.var "m") (.var "I2")))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi02_03Rule052XPowerTimesExpTimesPowerOfLinearInExpOfFunctionByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.cast_neg, Int.cast_one, mul_one,
    IsDifferentiableTerm, evalWithPowers, evalArgumentsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers] at hF hN hz ⊢
  have d0 : P.powDefined x (env "m") := by tauto
  have n0 := L.pow.ne_zero _ _ d0
  have m0 := L.alg.ne_zero _ _ d0
  have t0 := L.pow.shift_defined _ _ (-1) d0
  have r0 : P.pow x (env "m" + -1) = P.pow x (env "m") * x⁻¹ := by
    have := L.pow.pow_eq_pow_mul_zpow (-1) n0 (rfl : (env "m" + ((-1 : ℤ) : 𝕜)) = env "m" + ((-1 : ℤ) : 𝕜))
    simpa using this
  push_cast at t0
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [r0]; field_simp <;> ring1)

theorem rubi02_03Rule052XPowerTimesExpTimesPowerOfLinearInExpOfFunctionByParts_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi02_03Rule052XPowerTimesExpTimesPowerOfLinearInExpOfFunctionByParts.heads rubi02_03Rule052XPowerTimesExpTimesPowerOfLinearInExpOfFunctionByParts .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi02_03Rule052XPowerTimesExpTimesPowerOfLinearInExpOfFunctionByParts.heads, Heads.identicallyEqual], fun E _ => rubi02_03Rule052XPowerTimesExpTimesPowerOfLinearInExpOfFunctionByParts_holds_of_laws (.realWithHeads E) ⟩

theorem rubi02_03Rule052XPowerTimesExpTimesPowerOfLinearInExpOfFunctionByParts_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi02_03Rule052XPowerTimesExpTimesPowerOfLinearInExpOfFunctionByParts.heads rubi02_03Rule052XPowerTimesExpTimesPowerOfLinearInExpOfFunctionByParts .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi02_03Rule052XPowerTimesExpTimesPowerOfLinearInExpOfFunctionByParts.heads, Heads.identicallyEqual], fun E _ => rubi02_03Rule052XPowerTimesExpTimesPowerOfLinearInExpOfFunctionByParts_holds_of_laws (.complexWithHeads E) ⟩

theorem rubi02_03Rule075XPowerOverLinearInExpAndExpOfFunctionByParts_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi02_03Rule075XPowerOverLinearInExpAndExpOfFunctionByParts.conditions rubi02_03Rule075XPowerOverLinearInExpAndExpOfFunctionByParts.body rubi02_03Rule075XPowerOverLinearInExpAndExpOfFunctionByParts.result rubi02_03Rule075XPowerOverLinearInExpAndExpOfFunctionByParts.integrals := by
  refine L.shared_integral_reduction_holds (V := (.pow (.var "x") (.var "m")))
    (V' := derivative% {rubi02_03Rule075XPowerOverLinearInExpAndExpOfFunctionByParts with
      result := (.pow (.var "x") (.var "m"))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.int (-1)) (.var "m")) (.var "I2")))
    (T' := derivative% {rubi02_03Rule075XPowerOverLinearInExpAndExpOfFunctionByParts with
      result := (.app2 .mul (.app2 .mul (.int (-1)) (.var "m")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi02_03Rule075XPowerOverLinearInExpAndExpOfFunctionByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, one_mul, mul_one, IsDifferentiableTerm, evalWithPowers, evalArgumentsWithPowers,
    DefinedWithPowers, DefinedArgumentsWithPowers] at hF hN hz ⊢
  have d0 : P.powDefined x (env "m") := by tauto
  have n0 := L.pow.ne_zero _ _ d0
  have m0 := L.alg.ne_zero _ _ d0
  have t0 := L.pow.shift_defined _ _ (-1) d0
  have r0 : P.pow x (env "m" + -1) = P.pow x (env "m") * x⁻¹ := by
    have := L.pow.pow_eq_pow_mul_zpow (-1) n0 (rfl : (env "m" + ((-1 : ℤ) : 𝕜)) = env "m" + ((-1 : ℤ) : 𝕜))
    simpa using this
  push_cast at t0
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [r0]; field_simp <;> ring1)

theorem rubi02_03Rule075XPowerOverLinearInExpAndExpOfFunctionByParts_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi02_03Rule075XPowerOverLinearInExpAndExpOfFunctionByParts.heads rubi02_03Rule075XPowerOverLinearInExpAndExpOfFunctionByParts .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi02_03Rule075XPowerOverLinearInExpAndExpOfFunctionByParts.heads, Heads.identicallyEqual], fun E _ => rubi02_03Rule075XPowerOverLinearInExpAndExpOfFunctionByParts_holds_of_laws (.realWithHeads E) ⟩

theorem rubi02_03Rule075XPowerOverLinearInExpAndExpOfFunctionByParts_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi02_03Rule075XPowerOverLinearInExpAndExpOfFunctionByParts.heads rubi02_03Rule075XPowerOverLinearInExpAndExpOfFunctionByParts .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi02_03Rule075XPowerOverLinearInExpAndExpOfFunctionByParts.heads, Heads.identicallyEqual], fun E _ => rubi02_03Rule075XPowerOverLinearInExpAndExpOfFunctionByParts_holds_of_laws (.complexWithHeads E) ⟩

theorem rubi02_03UnreleasedRule094XPowerTimesExpTimesPowerOfLinearInExpOfFunctionByParts_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi02_03UnreleasedRule094XPowerTimesExpTimesPowerOfLinearInExpOfFunctionByParts.conditions rubi02_03UnreleasedRule094XPowerTimesExpTimesPowerOfLinearInExpOfFunctionByParts.body rubi02_03UnreleasedRule094XPowerTimesExpTimesPowerOfLinearInExpOfFunctionByParts.result
        rubi02_03UnreleasedRule094XPowerTimesExpTimesPowerOfLinearInExpOfFunctionByParts.integrals := by
  refine L.shared_integral_reduction_holds (V := (.pow (.var "x") (.var "m")))
    (V' := derivative% {rubi02_03UnreleasedRule094XPowerTimesExpTimesPowerOfLinearInExpOfFunctionByParts with
      result := (.pow (.var "x") (.var "m"))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.int (-1)) (.var "m")) (.var "I2")))
    (T' := derivative% {rubi02_03UnreleasedRule094XPowerTimesExpTimesPowerOfLinearInExpOfFunctionByParts with
      result := (.app2 .mul (.app2 .mul (.int (-1)) (.var "m")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi02_03UnreleasedRule094XPowerTimesExpTimesPowerOfLinearInExpOfFunctionByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.cast_neg, Int.cast_one, mul_one,
    IsDifferentiableTerm, evalWithPowers, evalArgumentsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers] at hF hN hz ⊢
  have d0 : P.powDefined x (env "m") := by tauto
  have n0 := L.pow.ne_zero _ _ d0
  have m0 := L.alg.ne_zero _ _ d0
  have t0 := L.pow.shift_defined _ _ (-1) d0
  have r0 : P.pow x (env "m" + -1) = P.pow x (env "m") * x⁻¹ := by
    have := L.pow.pow_eq_pow_mul_zpow (-1) n0 (rfl : (env "m" + ((-1 : ℤ) : 𝕜)) = env "m" + ((-1 : ℤ) : 𝕜))
    simpa using this
  push_cast at t0
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [r0]; field_simp <;> ring1)

theorem rubi02_03UnreleasedRule094XPowerTimesExpTimesPowerOfLinearInExpOfFunctionByParts_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi02_03UnreleasedRule094XPowerTimesExpTimesPowerOfLinearInExpOfFunctionByParts.heads rubi02_03UnreleasedRule094XPowerTimesExpTimesPowerOfLinearInExpOfFunctionByParts .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi02_03UnreleasedRule094XPowerTimesExpTimesPowerOfLinearInExpOfFunctionByParts.heads, Heads.identicallyEqual], fun E _ => rubi02_03UnreleasedRule094XPowerTimesExpTimesPowerOfLinearInExpOfFunctionByParts_holds_of_laws
      (.realWithHeads E) ⟩

theorem rubi02_03UnreleasedRule094XPowerTimesExpTimesPowerOfLinearInExpOfFunctionByParts_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi02_03UnreleasedRule094XPowerTimesExpTimesPowerOfLinearInExpOfFunctionByParts.heads rubi02_03UnreleasedRule094XPowerTimesExpTimesPowerOfLinearInExpOfFunctionByParts .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi02_03UnreleasedRule094XPowerTimesExpTimesPowerOfLinearInExpOfFunctionByParts.heads, Heads.identicallyEqual], fun E _ => rubi02_03UnreleasedRule094XPowerTimesExpTimesPowerOfLinearInExpOfFunctionByParts_holds_of_laws
      (.complexWithHeads E) ⟩

theorem rubi02_03Rule052XPowerTimesExpTimesPowerOfLinearInExpOfFunctionByParts_holds_complex :
    rubi02_03Rule052XPowerTimesExpTimesPowerOfLinearInExpOfFunctionByParts.HoldsForAllExponentsWithHeads rubi02_03Rule052XPowerTimesExpTimesPowerOfLinearInExpOfFunctionByParts.heads .complex := by
  refine ⟨rubi02_03Rule052XPowerTimesExpTimesPowerOfLinearInExpOfFunctionByParts_holds_off_all_cuts.1, fun E _ =>
    ⟨fun h => absurd rfl h, ⟨?_, ?_⟩⟩⟩
  · intro _ _ _ _ e he
    cases he
  · intro env _ t hF Φ hΦ
    have K := PowerDerivativeLaws.complexWithHeads E
    have h1 := hΦ _ (List.mem_cons_self ..)
    have h2 := hΦ _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))
    simp [rubi02_03Rule052XPowerTimesExpTimesPowerOfLinearInExpOfFunctionByParts, HasValueOffCuts, ArgumentsHaveValuesOffCuts,
      Expr.variesWith, Expr.varList, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles,
      evalWithPowers, evalArgumentsWithPowers, Expr.closed, assignmentWithIntegralValues,
      undefinedAtZerosOf, undefinedOnBranchCutsOf, -eventually_and] at hF h1 h2 ⊢
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · exact hF.mono fun _ hv => ⟨hv.1.2, hv.2⟩
    · exact hF.mono fun _ hv => K.defined_sub_one hv.1.1
    · exact hF.mono fun _ hv => hv.1.1
    · refine (((K.deriv _ _ hF.self_of_nhds.1.1).mul h1).sub (h2.const_mul (env "m"))).congr_deriv ?_
      have hn := K.ne_zero _ _ hF.self_of_nhds.1.1
      have hp := K.pow_eq_pow_mul_zpow (-1) hn (rfl : env "m" + ((-1 : ℤ) : ℂ) = env "m" + ((-1 : ℤ) : ℂ))
      simp only [Int.cast_neg, Int.cast_one, zpow_neg, zpow_one] at hp
      rw [sub_eq_add_neg (env "m") (1 : ℂ), hp]
      ring

theorem rubi02_03UnreleasedRule094XPowerTimesExpTimesPowerOfLinearInExpOfFunctionByParts_holds_complex :
    rubi02_03UnreleasedRule094XPowerTimesExpTimesPowerOfLinearInExpOfFunctionByParts.HoldsForAllExponentsWithHeads rubi02_03UnreleasedRule094XPowerTimesExpTimesPowerOfLinearInExpOfFunctionByParts.heads .complex := by
  refine ⟨rubi02_03UnreleasedRule094XPowerTimesExpTimesPowerOfLinearInExpOfFunctionByParts_holds_off_all_cuts.1, fun E hE =>
    ⟨fun h => absurd rfl h, ⟨(rubi02_03Rule052XPowerTimesExpTimesPowerOfLinearInExpOfFunctionByParts_holds_complex.2 E hE).2.1, ?_⟩⟩⟩
  intro env hc t ht Φ hΦ
  obtain ⟨h1, h2, h3⟩ := (rubi02_03Rule052XPowerTimesExpTimesPowerOfLinearInExpOfFunctionByParts_holds_complex.2 E hE).2.2 env hc t ht Φ hΦ
  refine ⟨h1, ?_, ?_⟩
  · exact h2.mono fun _ h => by simpa only [rubi02_03Rule052XPowerTimesExpTimesPowerOfLinearInExpOfFunctionByParts, rubi02_03UnreleasedRule094XPowerTimesExpTimesPowerOfLinearInExpOfFunctionByParts, HasValueOffCuts, evalWithPowers, Expr.closed, true_and, and_true, Bool.false_eq_true, false_and, false_or, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList] using h
  · simpa only [rubi02_03Rule052XPowerTimesExpTimesPowerOfLinearInExpOfFunctionByParts, rubi02_03UnreleasedRule094XPowerTimesExpTimesPowerOfLinearInExpOfFunctionByParts, evalWithPowers, mul_assoc] using h3

/-- Both versions apply at `x = 1` with `F = -2`, `v(x) = 2x`, `c = 0`, and `p = -1`. -/
theorem exponential_function_parts_instance :
    ∃ E : HeadInterpretation ℂ, E.Admits HeadSemantics.complex [Heads.identicallyEqual] ∧
      ∃ env : String → ℂ, env "F" = -2 ∧ ∀ r ∈
        [rubi02_03Rule052XPowerTimesExpTimesPowerOfLinearInExpOfFunctionByParts,
          rubi02_03UnreleasedRule094XPowerTimesExpTimesPowerOfLinearInExpOfFunctionByParts],
        (∀ c ∈ r.conditions, ConditionHoldsWithPrincipalValues (FieldInterpretation.complex.withHeadInterpretation E)
          (PowerExtension.complexWithHeads E) .complex env c) ∧
        HasValueOffCuts (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
          .complex r.varyingVariables (Function.update env r.x 1) r.body := by
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _
    rubi02_03Rule052XPowerTimesExpTimesPowerOfLinearInExpOfFunctionByParts_holds_complex.1
  have h : ({ E with fn := fun _ xs => 2 * xs.headD 0, fnDefined := fun _ _ => True } : HeadInterpretation ℂ).Admits
      HeadSemantics.complex [Heads.identicallyEqual] := fun k hk m hm => by cases m <;> exact hE k hk _ hm
  have hId := h Heads.identicallyEqual List.mem_cons_self _ rfl
  simp only [HeadInterpretation.GivesMeaning, Heads.identicallyEqual, Heads.identicallyEqualMeaning] at hId
  refine ⟨_, h, fun k => if k = "F" then -2 else if k = "p" then -1 else if k = "c" then 0 else 1, rfl, ?_⟩
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  obtain rfl | rfl := hr <;> change
    (∀ c ∈ rubi02_03Rule052XPowerTimesExpTimesPowerOfLinearInExpOfFunctionByParts.conditions, _) ∧ _
  all_goals
    simp [rubi02_03Rule052XPowerTimesExpTimesPowerOfLinearInExpOfFunctionByParts,
      rubi02_03UnreleasedRule094XPowerTimesExpTimesPowerOfLinearInExpOfFunctionByParts,
      CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, HasValueOffCuts, ArgumentsHaveValuesOffCuts,
      PrincipalDomain.complex, ConditionHoldsWithPrincipalValues, HaveValuesSomewhereOffCuts, evalBodiesOffCuts,
      Expr.variesWith, Expr.varList, evalWithPowers, evalArgumentsWithPowers, Expr.closed,
      FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, Function.update,
      PowerExtension.complexWithHeads, PowerExtension.complex, Complex.slitPlane, Complex.cpow_ofNat, hId]
    norm_num [intValue?_eq_some_iff]
    exact ⟨-1, by norm_num⟩

end

end OSR.Rubi
