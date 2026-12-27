module

public import OSR.Rubi.Chapter01.Section01_04_01.ProofsRules006To078WithFunctionsInPlaceOfConstants
public import OSR.Rubi.Chapter01.Section01_04_01.StatedRules014To039WithDifferentiableQuotient
public import OSR.Toolkit.FactorOfArbitraryFunction
public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.ReadsDerivative

import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section

/-!
# Rubi section 1.4.1: functions of `x`, where the factor of the integral does not jump

Over ℂ the factor of the integral has countably many values at most.  Where it is differentiable it
is constant (`OSR.Toolkit.FactorOfArbitraryFunction`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi01_04_01Rule014FunctionTimesTwoPowersOfLinearInFunctionRewritingDifferentiableQuotientFunctionVariables_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads
    rubi01_04_01Rule014FunctionTimesTwoPowersOfLinearInFunctionRewritingDifferentiableQuotientFunctionVariables.heads
    rubi01_04_01Rule014FunctionTimesTwoPowersOfLinearInFunctionRewritingDifferentiableQuotientFunctionVariables .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_04_01Rule014FunctionTimesTwoPowersOfLinearInFunctionRewritingDifferentiableQuotientFunctionVariables.heads,
      OSR.Heads.differentiable], fun E hE => ?_⟩
  have dd := differentiableHeadHasItsMeaning_complex (E := E) (l :=
      rubi01_04_01Rule014FunctionTimesTwoPowersOfLinearInFunctionRewritingDifferentiableQuotientFunctionVariables.heads)
      (by simp [rubi01_04_01Rule014FunctionTimesTwoPowersOfLinearInFunctionRewritingDifferentiableQuotientFunctionVariables.heads]) hE
  have L := InterpretationLaws.complexWithHeads E
  refine L.reductionHoldsForAllExponents_of_factor_hasDerivAt_zero (x := "x")
      (cs := rubi01_04_01Rule014FunctionTimesTwoPowersOfLinearInFunctionRewritingDifferentiableQuotientFunctionVariables.conditions)
    (F := rubi01_04_01Rule014FunctionTimesTwoPowersOfLinearInFunctionRewritingDifferentiableQuotientFunctionVariables.body) (by decide) (by decide) fun env hc t
        hF => ?_
  simp only [rubi01_04_01Rule014FunctionTimesTwoPowersOfLinearInFunctionRewritingDifferentiableQuotientFunctionVariables, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue,
      assignmentWithIntegrals, evalWithPowers, evalArgumentsWithPowers,
    DefinedWithPowers, DefinedArgumentsWithPowers, Expr.closed, Bool.false_and, Bool.and_true, Bool.true_and,
        Bool.and_false, Bool.false_eq_true,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    evalBodies, evalBodiesAsFunctions, eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere, conditionHoldsWithPowers_pred,
    evalBodiesAsFunctionsWithPowers, DefinedSomewhereWithPowers] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "c" = c, env "d" = d, env "n" = n at *
  obtain ⟨hq, hn, hd⟩ := hc
  have slit : ∀ {z : ℂ}, (z ∈ Complex.slitPlane ∨ (z ≠ 0 ∧ ∃ k : ℤ, n = k)) →
      z ∈ Complex.slitPlane := fun h => h.resolve_right fun h => hn h.2
  have hF' : ∀ᶠ w in 𝓝 t, E.fnDefined "u" [w] ∧ E.fnDefined "v" [w] ∧
      PowerExtension.complex.powDefined (a + b * E.fn "v" [w]) m ∧
      c + d * E.fn "v" [w] ∈ Complex.slitPlane :=
    hF.mono fun w h => ⟨h.1.1, h.1.2.1, h.1.2.2, slit h.2.2⟩
  obtain ⟨hu, hv, h1, h2⟩ := hF'.self_of_nhds
  have h3 := Complex.slitPlane_ne_zero h2
  refine ⟨?_, ⟨hu, hv, .inl h2⟩, ⟨⟨hv, h1⟩, ⟨hv, .inl h2⟩, L.pow_ne (.inl h2)⟩, ?_⟩
  · have hd' : ∀ᶠ w in 𝓝 t, DifferentiableAt ℂ (fun w => (a + b * E.fn "v" [w]) ^ m *
        ((c + d * E.fn "v" [w]) ^ m)⁻¹) w :=
      hF'.eventually_nhds.mono fun w h => by
        have h' := (dd _).1 hd.2 w (h.mono fun z hz =>
          ⟨⟨hz.2.1, hz.2.2.1⟩, ⟨hz.2.1, .inl hz.2.2.2⟩,
            .inl ⟨-1, FractionalPower.toInt?_neg_one _, fun _ => L.pow_ne (.inl hz.2.2.2)⟩⟩)
        simpa only [FractionalPower.toInt?_neg_one, zpow_neg_one, Complex.cpow_neg_one,
          PowerExtension.complexWithHeads, PowerExtension.complex, FieldInterpretation.withHeadInterpretation] using h'
    have h := hasDerivAt_cpow_mul_inv_cpow (X := fun w => a + b * E.fn "v" [w])
      (W := fun w => c + d * E.fn "v" [w]) (m := m) 1 (hF'.mono fun w h =>
        ⟨L.pow.ne_zero _ _ h.2.2.1, Complex.slitPlane_ne_zero h.2.2.2, by
          linear_combination (E.fn "v" [w] - E.fn "v" [t]) * hq⟩)
      (hd'.mono fun w h => by simpa only [one_mul] using h)
    simp only [one_mul] at h
    exact h
  · change (a + b * E.fn "v" [t]) ^ m * ((c + d * E.fn "v" [t]) ^ m)⁻¹ *
      (E.fn "u" [t] * (c + d * E.fn "v" [t]) ^ (m + n)) =
        E.fn "u" [t] * (a + b * E.fn "v" [t]) ^ m * (c + d * E.fn "v" [t]) ^ n
    have h : (c + d * E.fn "v" [t]) ^ m ≠ 0 := L.pow_ne (.inl h2)
    rw [Complex.cpow_add _ _ h3]
    linear_combination (a + b * E.fn "v" [t]) ^ m * E.fn "u" [t] *
      (c + d * E.fn "v" [t]) ^ n * mul_inv_cancel₀ h

theorem rubi01_04_01Rule039FunctionTimesTwoFunctionPowersRewritingDifferentiableQuotientFunctionVariables_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads
    rubi01_04_01Rule039FunctionTimesTwoFunctionPowersRewritingDifferentiableQuotientFunctionVariables.heads
    rubi01_04_01Rule039FunctionTimesTwoFunctionPowersRewritingDifferentiableQuotientFunctionVariables .complex := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_04_01Rule039FunctionTimesTwoFunctionPowersRewritingDifferentiableQuotientFunctionVariables.heads,
      OSR.Heads.differentiable], fun E hE => ?_⟩
  have dd := differentiableHeadHasItsMeaning_complex (E := E) (l :=
      rubi01_04_01Rule039FunctionTimesTwoFunctionPowersRewritingDifferentiableQuotientFunctionVariables.heads)
      (by simp [rubi01_04_01Rule039FunctionTimesTwoFunctionPowersRewritingDifferentiableQuotientFunctionVariables.heads]) hE
  have L := InterpretationLaws.complexWithHeads E
  refine L.reductionHoldsForAllExponents_of_factor_hasDerivAt_zero (x := "x")
      (cs := rubi01_04_01Rule039FunctionTimesTwoFunctionPowersRewritingDifferentiableQuotientFunctionVariables.conditions)
    (F := rubi01_04_01Rule039FunctionTimesTwoFunctionPowersRewritingDifferentiableQuotientFunctionVariables.body) (by decide) (by decide) fun env hc t
        hF => ?_
  simp only [rubi01_04_01Rule039FunctionTimesTwoFunctionPowersRewritingDifferentiableQuotientFunctionVariables, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue,
      assignmentWithIntegrals, evalWithPowers, evalArgumentsWithPowers,
    DefinedWithPowers, DefinedArgumentsWithPowers, Expr.closed, Bool.false_and, Bool.and_true, Bool.true_and,
        Bool.and_false, Bool.false_eq_true,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    evalBodies, evalBodiesAsFunctions, eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere, conditionHoldsWithPowers_pred,
    evalBodiesAsFunctionsWithPowers, DefinedSomewhereWithPowers] at hc hF ⊢
  generalize env "a" = a, env "m" = m, env "b" = b, env "n" = n at *
  obtain ⟨⟨l, hl⟩, hd⟩ := hc
  have at_point := fun w ha hb => rubi01_04_01Rule039FunctionTimesTwoFunctionPowersRewriting_factor_mul_power L
    (a := a) (b := b) (v := E.fn "v" [w]) ha hb hl
  obtain ⟨⟨d1, d2, d3⟩, e⟩ := at_point t hF.self_of_nhds.1.2.2 hF.self_of_nhds.2.2
  obtain ⟨⟨hu, hv, -⟩, -, h2⟩ := hF.self_of_nhds
  have hd' : ∀ᶠ w in 𝓝 t, DifferentiableAt ℂ (fun w => a ^ (m + n) * (b * E.fn "v" [w]) ^ n *
      ((a * E.fn "v" [w]) ^ n)⁻¹) w :=
    hF.eventually_nhds.mono fun w h => by
      have h' := (dd _).1 hd.2 w (h.mono fun z hz => by
        obtain ⟨⟨-, da, d⟩, -⟩ := at_point z hz.1.2.2 hz.2.2
        exact ⟨⟨da, hz.2⟩, ⟨hz.2.1, d⟩,
          .inl ⟨-1, FractionalPower.toInt?_neg_one _, fun _ => L.pow_ne d⟩⟩)
      simpa only [FractionalPower.toInt?_neg_one, zpow_neg_one, Complex.cpow_neg_one,
        PowerExtension.complexWithHeads, PowerExtension.complex, FieldInterpretation.withHeadInterpretation] using h'
  refine ⟨hasDerivAt_cpow_mul_inv_cpow (X := fun w => b * E.fn "v" [w])
    (W := fun w => a * E.fn "v" [w]) (a ^ (m + n)) (hF.mono fun w h => ?_) hd', ⟨hu, hv, d1⟩,
    ⟨⟨d2, hv, h2⟩, ⟨hv, d3⟩, L.pow_ne d3⟩, by
      simp only [FieldInterpretation.withHeadInterpretation, mul_one, one_mul] at e ⊢
      linear_combination E.fn "u" [t] * e⟩
  exact ⟨L.pow.ne_zero _ _ h.2.2, L.pow.ne_zero _ _ h.1.2.2, by ring⟩

theorem rubi01_04_01Rule039FunctionTimesTwoFunctionPowersRewritingDifferentiableQuotientFunctionVariables_holds_complex :
    rubi01_04_01Rule039FunctionTimesTwoFunctionPowersRewritingDifferentiableQuotientFunctionVariables.HoldsForAllExponentsWithHeads
      rubi01_04_01Rule039FunctionTimesTwoFunctionPowersRewritingDifferentiableQuotientFunctionVariables.heads .complex := by
  refine ⟨rubi01_04_01Rule039FunctionTimesTwoFunctionPowersRewritingDifferentiableQuotientFunctionVariables_holds_off_all_cuts.1,
    fun E hE => ⟨fun h => absurd rfl h, ⟨fun _ _ _ _ _ h => False.elim (List.not_mem_nil h), ?_⟩⟩⟩
  have dd := differentiableHeadHasItsMeaning_complex (E := E) (l :=
    rubi01_04_01Rule039FunctionTimesTwoFunctionPowersRewritingDifferentiableQuotientFunctionVariables.heads)
    (by simp [rubi01_04_01Rule039FunctionTimesTwoFunctionPowersRewritingDifferentiableQuotientFunctionVariables.heads]) hE
  intro env hc t hF
  obtain ⟨l, hl⟩ := (hc _ List.mem_cons_self).2.imp fun _ h => (intValue?_eq_some_iff _ _).1 h
  have hd := (hc _ (List.mem_cons_of_mem _ List.mem_cons_self)).2.2
  simp [rubi01_04_01Rule039FunctionTimesTwoFunctionPowersRewritingDifferentiableQuotientFunctionVariables,
    rubi01_04_01Rule039FunctionTimesTwoFunctionPowersRewriting, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles,
    HasValueOffCuts, ArgumentsHaveValuesOffCuts, evalBodiesOffCuts, evalWithPowers, evalArgumentsWithPowers,
    Expr.args, Expr.variesWith, Expr.varList, Expr.closed, FieldInterpretation.withHeadInterpretation, Function.update,
    PrincipalDomain.complex, undefinedOnBranchCutsOf, undefinedAtZerosOf, PowerExtension.complexWithHeads,
    assignmentWithIntegralValues, -eventually_and, -eventually_const, -mul_eq_zero, -Complex.cpow_eq_zero_iff] at hF hd hl ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "n" = n at *
  let V (w : ℂ) := E.fn "v" [w]
  have L := InterpretationLaws.complexWithHeads E
  have at_point (w : ℂ) (ha : PowerExtension.complex.powDefined (a * V w) m)
      (hb : PowerExtension.complex.powDefined (b * V w) n) :=
    rubi01_04_01Rule039FunctionTimesTwoFunctionPowersRewriting_factor_mul_power L (v := V w) ha hb hl
  have hA := left_ne_zero_of_mul (L.pow.ne_zero _ _ hF.self_of_nhds.1.2.2)
  have hd' : ∀ᶠ w in 𝓝 t, DifferentiableAt ℂ (fun w => a ^ (m + n) * (b * V w) ^ n * ((a * V w) ^ n)⁻¹) w :=
    hF.eventually_nhds.mono fun w hw => by
      have h := (dd _).1 hd w (hw.mono fun z hz => by
        have d := (at_point z hz.1.2.2 hz.2.2).1.2.2
        exact ⟨⟨hA, hz.2⟩, ⟨hz.2.1, d⟩, Or.inl (L.pow_ne d)⟩)
      simpa [V, PowerExtension.complex, Complex.cpow_neg, Complex.cpow_one] using h
  have hz := hasDerivAt_cpow_mul_inv_cpow (X := fun w => b * V w) (W := fun w => a * V w) (a ^ (m + n))
    (hF.mono fun w hw => ⟨L.pow.ne_zero _ _ hw.2.2, L.pow.ne_zero _ _ hw.1.2.2, by ring⟩) hd'
  refine ⟨hF.mono (fun w hw => ⟨hw.1.1, hw.2.1, (at_point w hw.1.2.2 hw.2.2).1.1⟩), ?_⟩
  intro Φ hΦ
  refine ⟨hF.mono (fun w hw => ?_), ?_⟩
  · have d := (at_point w hw.1.2.2 hw.2.2).1.2.2
    exact ⟨⟨hA, hw.2⟩, ⟨hw.2.1, d⟩, Or.inl (L.pow_ne d)⟩
  · have H := hz.mul hΦ
    simp only [zero_mul, zero_add] at H
    have e := (at_point t hF.self_of_nhds.1.2.2 hF.self_of_nhds.2.2).2
    change a ^ (m + n) * (b * V t) ^ n * ((a * V t) ^ n)⁻¹ * V t ^ (m + n) =
      (a * V t) ^ m * (b * V t) ^ n at e
    simp only [PowerExtension.complex, Complex.cpow_neg, Complex.cpow_one]
    refine H.congr_deriv ?_
    linear_combination E.fn "u" [t] * e

/-- A negative scalar `a` is allowed, with both varying powers nonintegral. -/
theorem scalar_pair_integer_sum_principal_instance :
    let r := rubi01_04_01Rule039FunctionTimesTwoFunctionPowersRewritingDifferentiableQuotientFunctionVariables
    ∃ E : HeadInterpretation ℂ, E.Admits HeadSemantics.complex [Heads.differentiable] ∧
      let env : String → ℂ := fun k => if k = "a" then -2 else if k = "b" then 3 else 1 / 2
      (∀ c ∈ r.conditions, ConditionHoldsWithPrincipalValues (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) .complex env c) ∧
      HasValueOffCuts (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
        .complex r.varyingVariables env r.body := by
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _
    rubi01_04_01Rule039FunctionTimesTwoFunctionPowersRewritingDifferentiableQuotientFunctionVariables_holds_complex.1
  let E' : HeadInterpretation ℂ := { E with fn := fun _ _ => Complex.I, fnDefined := fun _ _ => True }
  have h : E'.Admits HeadSemantics.complex
      rubi01_04_01Rule039FunctionTimesTwoFunctionPowersRewritingDifferentiableQuotientFunctionVariables.heads :=
    fun k hk m hm => by cases m <;> exact hE k hk _ hm
  have dd := differentiableHeadHasItsMeaning_complex (E := E') (l :=
    rubi01_04_01Rule039FunctionTimesTwoFunctionPowersRewritingDifferentiableQuotientFunctionVariables.heads)
    (by simp [rubi01_04_01Rule039FunctionTimesTwoFunctionPowersRewritingDifferentiableQuotientFunctionVariables.heads]) h
  refine ⟨E', h, ?_⟩
  norm_num [rubi01_04_01Rule039FunctionTimesTwoFunctionPowersRewritingDifferentiableQuotientFunctionVariables,
    rubi01_04_01Rule039FunctionTimesTwoFunctionPowersRewriting, CalculusRule.varyingVariables,
    CalculusRule.residualIntegralHoles, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
    ArgumentsHaveValuesOffCuts, HaveValuesSomewhereOffCuts, evalBodiesOffCuts, evalWithPowers,
    evalArgumentsWithPowers, Expr.args, Expr.variesWith, Expr.varList, Expr.closed,
    FieldInterpretation.withHeadInterpretation, Function.update, PrincipalDomain.complex, E',
    PowerExtension.complexWithHeads, PowerExtension.complex, Complex.slitPlane, Complex.mul_im]
  exact (dd _).2 fun _ _ => differentiableAt_const _

end OSR.Rubi
