module

public import OSR.FractionalPower.PrincipalValues.RulesWithCutConditions
public import OSR.Rubi.Chapter02.Section02_03.StatedRule097WithDifferentiableQuotient
public import OSR.Toolkit.BasePowers
public import OSR.Toolkit.FactorOfArbitraryFunction
public import OSR.Toolkit.LinearCombinationPolynomials
public import OSR.Toolkit.ReadsDerivative

@[expose] public section

/-!
# Rubi section 2.3: functions of `x`, where the factor of the integral does not jump

Over ℂ the factor of the integral has countably many values at most.  Where it is differentiable it
is constant (`OSR.Toolkit.FactorOfArbitraryFunction`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- `(a F^v)^n / F^(n v)` is `a^n` times a power of `exp (2 π i n)`. -/
theorem Section02_03.cpow_mul_inv_cpow_mul_mem_range {a F n v : ℂ} (ha : a ≠ 0) (hF : F ≠ 0) :
    (a * F ^ v) ^ n * (F ^ (n * v))⁻¹ ∈
      Set.range fun j : ℤ => Complex.exp ((Complex.log a + j * (2 * Real.pi * Complex.I)) * n) := by
  have h0 : a * F ^ v ≠ 0 := mul_ne_zero ha (by
    rw [Complex.cpow_def_of_ne_zero hF]; exact Complex.exp_ne_zero _)
  obtain ⟨j, hj⟩ := Complex.exp_eq_exp_iff_exists_int.1
    (show Complex.exp (Complex.log (a * F ^ v)) =
        Complex.exp (Complex.log a + Complex.log F * v) by
      rw [Complex.exp_log h0, Complex.exp_add, Complex.exp_log ha, Complex.cpow_def_of_ne_zero hF])
  refine ⟨j, ?_⟩
  rw [Complex.cpow_def_of_ne_zero h0, Complex.cpow_def_of_ne_zero hF (n * v), ← Complex.exp_neg,
    ← Complex.exp_add, hj]
  congr 1
  ring

/-- Where `F^n` and `F^v` have values over ℂ, so has `F^(n v)`. -/
theorem Section02_03.cpow_mul_defined {F n v : ℂ} (hn : PowerExtension.complex.powDefined F n)
    (hv : PowerExtension.complex.powDefined F v) : PowerExtension.complex.powDefined F (n * v) := by
  rcases hn with h | ⟨h0, i, rfl⟩
  · exact .inl h
  · rcases hv with h | ⟨-, j, rfl⟩
    · exact .inl h
    · exact .inr ⟨h0, i * j, by push_cast; ring⟩

theorem rubi02_03Rule097FunctionTimesPowerOfExpOfFunctionRewritingDifferentiableQuotientFunctionVariables_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads
    rubi02_03Rule097FunctionTimesPowerOfExpOfFunctionRewritingDifferentiableQuotientFunctionVariables.heads
    rubi02_03Rule097FunctionTimesPowerOfExpOfFunctionRewritingDifferentiableQuotientFunctionVariables .complex := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi02_03Rule097FunctionTimesPowerOfExpOfFunctionRewritingDifferentiableQuotientFunctionVariables.heads,
      OSR.Heads.differentiable], fun E hE => ?_⟩
  have dd := differentiableHeadHasItsMeaning_complex (E := E) (l :=
      rubi02_03Rule097FunctionTimesPowerOfExpOfFunctionRewritingDifferentiableQuotientFunctionVariables.heads)
      (by simp [rubi02_03Rule097FunctionTimesPowerOfExpOfFunctionRewritingDifferentiableQuotientFunctionVariables.heads]) hE
  have L := InterpretationLaws.complexWithHeads E
  refine L.reductionHoldsForAllExponents_of_factor_hasDerivAt_zero (x := "x")
      (cs := rubi02_03Rule097FunctionTimesPowerOfExpOfFunctionRewritingDifferentiableQuotientFunctionVariables.conditions)
    (F := rubi02_03Rule097FunctionTimesPowerOfExpOfFunctionRewritingDifferentiableQuotientFunctionVariables.body) (by decide) (by decide) fun env hc t
        hF => ?_
  simp only [rubi02_03Rule097FunctionTimesPowerOfExpOfFunctionRewritingDifferentiableQuotientFunctionVariables, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue,
      assignmentWithIntegrals, evalWithPowers, evalArgumentsWithPowers,
    DefinedWithPowers, DefinedArgumentsWithPowers, Expr.closed, Bool.false_and, Bool.and_true, Bool.true_and,
        Bool.and_false, Bool.false_eq_true,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    evalBodies, evalBodiesAsFunctions, eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere, conditionHoldsWithPowers_pred,
    evalBodiesAsFunctionsWithPowers, DefinedSomewhereWithPowers] at hc hF ⊢
  generalize env "a" = a, env "F" = F, env "n" = n at *
  obtain ⟨hn, hd⟩ := hc
  have hF' : ∀ᶠ w in 𝓝 t, E.fnDefined "u" [w] ∧ E.fnDefined "v" [w] ∧
      PowerExtension.complex.powDefined F (E.fn "v" [w]) ∧
      PowerExtension.complex.powDefined (a * F ^ E.fn "v" [w]) n :=
    hF.mono fun w h => ⟨h.1, h.2.1.1, h.2.1.2, h.2.2⟩
  obtain ⟨hu, hv, h1, h2⟩ := hF'.self_of_nhds
  have k1 := Section02_03.cpow_mul_defined hn h1
  have k2 := L.pow_ne k1
  refine ⟨hasDerivAt_zero_of_countable (Set.countable_range _)
    (hF'.eventually_nhds.mono fun w h => by
      have h' := (dd _).1 hd.2 w (h.mono fun z hz =>
        have k := Section02_03.cpow_mul_defined hn hz.2.2.1
        ⟨⟨⟨hz.2.1, hz.2.2.1⟩, hz.2.2.2⟩, ⟨hz.2.1, k⟩,
          .inl ⟨-1, FractionalPower.toInt?_neg_one _, fun _ => L.pow_ne k⟩⟩)
      simpa only [FractionalPower.toInt?_neg_one, zpow_neg_one, L.pow.pow_neg_one] using h')
    (.of_forall fun w => Section02_03.cpow_mul_inv_cpow_mul_mem_range
      (left_ne_zero_of_mul (L.pow.ne_zero _ _ h2)) (L.pow.ne_zero _ _ h1)),
    ⟨hu, hv, k1⟩, ⟨⟨⟨hv, h1⟩, h2⟩, ⟨hv, k1⟩, k2⟩, ?_⟩
  simp only [FieldInterpretation.withHeadInterpretation]
  let A := (PowerExtension.complexWithHeads E).pow
    (a * (PowerExtension.complexWithHeads E).pow F (E.fn "v" [t])) n
  let B := (PowerExtension.complexWithHeads E).pow F (n * E.fn "v" [t])
  let u := E.fn "u" [t]
  change A * B⁻¹ * (u * B) = u * A
  linear_combination A * u * inv_mul_cancel₀ (show B ≠ 0 from k2)

open OSR.Calculus in
/-- `rubi02_03Rule097FunctionTimesPowerOfExpOfFunctionRewritingDifferentiableQuotientFunctionVariables`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi02_03Rule097FunctionTimesPowerOfExpOfFunctionRewritingDifferentiableQuotientFunctionVariablesWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi02_03Rule097FunctionTimesPowerOfExpOfFunctionRewritingDifferentiableQuotientFunctionVariables.withConstantsOffCut with id := "integration.rubi02_03Rule097FunctionTimesPowerOfExpOfFunctionRewritingDifferentiableQuotientFunctionVariablesWithConstantsOffCut" }

/-- The heads of `rubi02_03Rule097FunctionTimesPowerOfExpOfFunctionRewritingDifferentiableQuotientFunctionVariablesWithConstantsOffCut`. -/
noncomputable def rubi02_03Rule097FunctionTimesPowerOfExpOfFunctionRewritingDifferentiableQuotientFunctionVariablesWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi02_03Rule097FunctionTimesPowerOfExpOfFunctionRewritingDifferentiableQuotientFunctionVariables.heads

theorem rubi02_03Rule097FunctionTimesPowerOfExpOfFunctionRewritingDifferentiableQuotientFunctionVariablesWithConstantsOffCut_holds_complex : OSR.Rubi.rubi02_03Rule097FunctionTimesPowerOfExpOfFunctionRewritingDifferentiableQuotientFunctionVariablesWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi02_03Rule097FunctionTimesPowerOfExpOfFunctionRewritingDifferentiableQuotientFunctionVariablesWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi02_03Rule097FunctionTimesPowerOfExpOfFunctionRewritingDifferentiableQuotientFunctionVariables.heads] <;> decide) rubi02_03Rule097FunctionTimesPowerOfExpOfFunctionRewritingDifferentiableQuotientFunctionVariables_holds_off_all_cuts

end OSR.Rubi
