module

public import OSR.FractionalPower.PrincipalValues.RulesWithCutConditions
public import OSR.Rubi.Chapter01.Section01_04_01.ProofsRules006To078WithFunctionsInPlaceOfConstants
public import OSR.Rubi.Chapter01.Section01_04_01.StatedRules014To039WithDifferentiableQuotient
public import OSR.Toolkit.FactorOfArbitraryFunction
public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.ReadsDerivative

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

open OSR.Calculus in
/-- `rubi01_04_01Rule039FunctionTimesTwoFunctionPowersRewritingDifferentiableQuotientFunctionVariables`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi01_04_01Rule039FunctionTimesTwoFunctionPowersRewritingDifferentiableQuotientFunctionVariablesWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi01_04_01Rule039FunctionTimesTwoFunctionPowersRewritingDifferentiableQuotientFunctionVariables.withConstantsOffCut with id := "integration.rubi01_04_01Rule039FunctionTimesTwoFunctionPowersRewritingDifferentiableQuotientFunctionVariablesWithConstantsOffCut" }

/-- The heads of `rubi01_04_01Rule039FunctionTimesTwoFunctionPowersRewritingDifferentiableQuotientFunctionVariablesWithConstantsOffCut`. -/
noncomputable def rubi01_04_01Rule039FunctionTimesTwoFunctionPowersRewritingDifferentiableQuotientFunctionVariablesWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi01_04_01Rule039FunctionTimesTwoFunctionPowersRewritingDifferentiableQuotientFunctionVariables.heads

theorem rubi01_04_01Rule039FunctionTimesTwoFunctionPowersRewritingDifferentiableQuotientFunctionVariablesWithConstantsOffCut_holds_complex : OSR.Rubi.rubi01_04_01Rule039FunctionTimesTwoFunctionPowersRewritingDifferentiableQuotientFunctionVariablesWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi01_04_01Rule039FunctionTimesTwoFunctionPowersRewritingDifferentiableQuotientFunctionVariablesWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi01_04_01Rule039FunctionTimesTwoFunctionPowersRewritingDifferentiableQuotientFunctionVariables.heads] <;> decide) rubi01_04_01Rule039FunctionTimesTwoFunctionPowersRewritingDifferentiableQuotientFunctionVariables_holds_off_all_cuts

end OSR.Rubi
