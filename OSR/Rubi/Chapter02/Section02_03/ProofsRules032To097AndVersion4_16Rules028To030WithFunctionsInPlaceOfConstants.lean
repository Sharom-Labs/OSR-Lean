module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter02.Section02_03.StatedRules032To097AndVersion4_16Rules028To030WithFunctionsInPlaceOfConstants
public import OSR.Toolkit.BasePowers
import OSR.FractionalPower.PrincipalValues.ExponentialBases
import OSR.FractionalPower.PrincipalValues.RulesFromTurnedBranch
import OSR.Toolkit.ArbitraryFunctions
import OSR.Toolkit.Exponential
import OSR.Toolkit.FactorOfArbitraryFunction
import OSR.Toolkit.RewrittenFunctions

@[expose] public section

/-!
# Rubi section 2.3: functions of `x` in place of constants

Most of these rules follow from the theorem for constants (`OSR.Toolkit.ArbitraryFunctions`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- `F^(a (v + b ln z)) = F^(a v) z^(a b ln F)`. -/
theorem Section02_03.pow_mul_add_ln (L : InterpretationLaws I P) (X : PowEqExpMulLnLaw I P) {F z : 𝕜} (hF : I.lnDefined F)
    (hz : I.lnDefined z) (a b v : 𝕜) :
    P.pow F (a * (v + b * I.ln z)) = P.pow F (a * v) * P.pow z (a * b * I.ln F) := by
  rw [X _ _ hF, X _ _ hF, X _ _ hz, ← L.fn.exp_add]
  congr 1
  ring

/-- The rule for constants, without the conditions that only the constants need. -/
theorem rubi02_03Rule083FunctionTimesExpOfLinearInFunctionRewritingFunctionVariables_constants [CharZero 𝕜] (L : InterpretationLaws I P) (X : PowEqExpMulLnLaw I P)
    (hd : ∀ u q : 𝕜, I.lnDefined u → P.powDefined u q) :
    ReductionHoldsForAllExponents I P "x" rubi02_03Rule083FunctionTimesExpOfLinearInFunctionRewritingFunctionVariables.conditions
      (.app2 .mul (.var "u") (.pow (.var "F") (.app2 .mul (.var "a")
          (.app2 .add (.var "v") (.app2 .mul (.var "b") (.app1 .ln (.var "z")))))))
      rubi02_03Rule083FunctionTimesExpOfLinearInFunctionRewritingFunctionVariables.result
      [("I1", .app2 .mul (.app2 .mul (.var "u") (.pow (.var "F")
          (.app2 .mul (.var "a") (.var "v")))) (.pow (.var "z")
          (.app2 .mul (.app2 .mul (.var "a") (.var "b")) (.app1 .ln (.var "F")))))] := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi02_03Rule083FunctionTimesExpOfLinearInFunctionRewritingFunctionVariables, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers,
      evalArgumentsWithPowers,
    DefinedWithPowers, DefinedArgumentsWithPowers, Expr.closed, Bool.false_and, Bool.and_true, Bool.true_and,
        Bool.and_false, Bool.false_eq_true,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero] at hc hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "u" = u, env "v" = v, env "z" = z at *
  obtain ⟨hz, -⟩ := hF
  rw [Section02_03.pow_mul_add_ln L X hc hz]
  exact ⟨⟨hd _ _ hc, hc, hd _ _ hz⟩, by ring⟩

theorem rubi02_03Rule083FunctionTimesExpOfLinearInFunctionRewritingFunctionVariables_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi02_03Rule083FunctionTimesExpOfLinearInFunctionRewritingFunctionVariables.heads
    rubi02_03Rule083FunctionTimesExpOfLinearInFunctionRewritingFunctionVariables .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_constants (us := ["u", "v", "z"])
      (F := .app2 .mul (.var "u") (.pow (.var "F") (.app2 .mul (.var "a")
      (.app2 .add (.var "v") (.app2 .mul (.var "b") (.app1 .ln (.var "z")))))))
    (ints := [("I1", .app2 .mul (.app2 .mul (.var "u")
        (.pow (.var "F") (.app2 .mul (.var "a") (.var "v"))))
        (.pow (.var "z") (.app2 .mul (.app2 .mul (.var "a") (.var "b")) (.app1 .ln (.var "F")))))])
    (by decide) (by decide) {} fun E => rubi02_03Rule083FunctionTimesExpOfLinearInFunctionRewritingFunctionVariables_constants (.realWithHeads E) PowEqExpMulLnLaw.real
        fun _ _ h => .inl h

/-- The rule for constants, without the conditions that only the constants need. -/
theorem rubi02_03Rule083FunctionTimesExpOfLinearInFunctionRewritingIntegerExponentFunctionVariables_constants [CharZero 𝕜] (L : InterpretationLaws I P)
    (X : PowEqExpMulLnLaw I P)
    (h0 : ∀ u : 𝕜, I.lnDefined u → u ≠ 0)
    (hd : ∀ u q : 𝕜, I.lnDefined u → I.rootDefined u 2 → P.powDefined u q) :
    ReductionHoldsForAllExponents I P "x" rubi02_03Rule083FunctionTimesExpOfLinearInFunctionRewritingIntegerExponentFunctionVariables.conditions
      (.app2 .mul (.var "u") (.pow (.var "F") (.app2 .mul (.var "a")
          (.app2 .add (.var "v") (.app2 .mul (.var "b") (.app1 .ln (.var "z")))))))
      rubi02_03Rule083FunctionTimesExpOfLinearInFunctionRewritingIntegerExponentFunctionVariables.result
      [("I1", .app2 .mul (.app2 .mul (.var "u") (.pow (.var "F")
          (.app2 .mul (.var "a") (.var "v")))) (.pow (.var "z")
          (.app2 .mul (.app2 .mul (.var "a") (.var "b")) (.app1 .ln (.var "F")))))] := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi02_03Rule083FunctionTimesExpOfLinearInFunctionRewritingIntegerExponentFunctionVariables, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue,
      assignmentWithIntegrals, evalWithPowers, evalArgumentsWithPowers,
    DefinedWithPowers, DefinedArgumentsWithPowers, Expr.closed, Bool.false_and, Bool.and_true, Bool.true_and,
        Bool.and_false, Bool.false_eq_true,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero] at hc hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "u" = u, env "v" = v, env "z" = z at *
  obtain ⟨hf, hr, -, k, hk⟩ := hc
  obtain ⟨hz, -⟩ := hF
  rw [Section02_03.pow_mul_add_ln L X hf hz]
  exact ⟨⟨hd _ _ hf hr, hf, hk ▸ L.pow.int_defined z k (h0 z hz)⟩, by ring⟩

theorem rubi02_03Rule083FunctionTimesExpOfLinearInFunctionRewritingIntegerExponentFunctionVariables_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads
    rubi02_03Rule083FunctionTimesExpOfLinearInFunctionRewritingIntegerExponentFunctionVariables.heads rubi02_03Rule083FunctionTimesExpOfLinearInFunctionRewritingIntegerExponentFunctionVariables
    .complex :=
  holdsOffAllCutsWithHeads_complex_of_constants (us := ["u", "v", "z"])
      (F := .app2 .mul (.var "u") (.pow (.var "F") (.app2 .mul (.var "a")
      (.app2 .add (.var "v") (.app2 .mul (.var "b") (.app1 .ln (.var "z")))))))
    (ints := [("I1", .app2 .mul (.app2 .mul (.var "u")
        (.pow (.var "F") (.app2 .mul (.var "a") (.var "v"))))
        (.pow (.var "z") (.app2 .mul (.app2 .mul (.var "a") (.var "b")) (.app1 .ln (.var "F")))))])
    (by decide) (by decide) {} fun E => rubi02_03Rule083FunctionTimesExpOfLinearInFunctionRewritingIntegerExponentFunctionVariables_constants
        (.complexWithHeads E) PowEqExpMulLnLaw.complex (fun _ h => h)
      fun _ _ h h' => .inl (h'.2.resolve_right h)

/-- `F^(n v) = (F^v)^n` over ℝ where `F^n` and `F^v` have values. -/
theorem Section02_03.rpow_mul_of_rpow_defined {F n v : ℝ} (hn : 0 < F ∨ (F ≠ 0 ∧ ∃ k : ℤ, n = k))
    (hv : 0 < F ∨ (F ≠ 0 ∧ ∃ k : ℤ, v = k)) :
    (0 < F ∨ (F ≠ 0 ∧ ∃ k : ℤ, n * v = k)) ∧
      (0 < F ^ v ∨ (F ^ v ≠ 0 ∧ ∃ k : ℤ, n = k)) ∧ F ^ (n * v) = (F ^ v) ^ n := by
  by_cases hF : 0 < F
  · exact ⟨.inl hF, .inl (Real.rpow_pos_of_pos hF v), by rw [mul_comm, Real.rpow_mul hF.le]⟩
  · obtain ⟨h0, i, rfl⟩ := hn.resolve_left hF
    obtain ⟨-, j, rfl⟩ := hv.resolve_left hF
    refine ⟨.inr ⟨h0, i * j, by push_cast; ring⟩,
      .inr ⟨by rw [Real.rpow_intCast]; exact zpow_ne_zero j h0, i, rfl⟩, ?_⟩
    rw [show (i : ℝ) * j = ((j * i : ℤ) : ℝ) by push_cast; ring, Real.rpow_intCast,
      Real.rpow_intCast, Real.rpow_intCast, zpow_mul]

theorem rubi02_03Rule097FunctionTimesPowerOfExpOfFunctionRewritingFunctionVariables_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi02_03Rule097FunctionTimesPowerOfExpOfFunctionRewritingFunctionVariables.heads
    rubi02_03Rule097FunctionTimesPowerOfExpOfFunctionRewritingFunctionVariables .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi02_03Rule097FunctionTimesPowerOfExpOfFunctionRewritingFunctionVariables.heads], fun E _ => ?_⟩
  have L := InterpretationLaws.realWithHeads E
  refine L.reductionHoldsForAllExponents_of_factor_hasDerivAt_zero (x := "x") (cs := rubi02_03Rule097FunctionTimesPowerOfExpOfFunctionRewritingFunctionVariables.conditions)
    (F := rubi02_03Rule097FunctionTimesPowerOfExpOfFunctionRewritingFunctionVariables.body) (by decide) (by decide) fun env hc t hF => ?_
  simp only [rubi02_03Rule097FunctionTimesPowerOfExpOfFunctionRewritingFunctionVariables, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers,
      evalArgumentsWithPowers,
    DefinedWithPowers, DefinedArgumentsWithPowers, Expr.closed, Bool.false_and, Bool.and_true, Bool.true_and,
        Bool.and_false, Bool.false_eq_true,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero] at hc hF ⊢
  generalize env "a" = a, env "F" = F, env "n" = n at *
  have hF' : ∀ᶠ w in 𝓝 t, E.fnDefined "u" [w] ∧ E.fnDefined "v" [w] ∧
      (0 < F ∨ (F ≠ 0 ∧ ∃ k : ℤ, E.fn "v" [w] = k)) ∧
      (0 < a * F ^ E.fn "v" [w] ∨ (a * F ^ E.fn "v" [w] ≠ 0 ∧ ∃ k : ℤ, n = k)) :=
    hF.mono fun w h => ⟨h.1, h.2.1.1, h.2.1.2, h.2.2⟩
  have key := hF'.mono fun w h => Section02_03.rpow_mul_of_rpow_defined hc h.2.2.1
  obtain ⟨hu, hv, h1, h2⟩ := hF'.self_of_nhds
  obtain ⟨k1, k2, k3⟩ := key.self_of_nhds
  have k4 := L.pow_ne k1
  refine ⟨?_, ⟨hu, hv, k1⟩, ⟨⟨⟨hv, h1⟩, h2⟩, ⟨hv, k1⟩, k4⟩, ?_⟩
  · have h := hasDerivAt_rpow_mul_inv_rpow (X := fun w => a * F ^ E.fn "v" [w])
      (W := fun w => F ^ E.fn "v" [w]) (m := n) 1 (hF'.mp (key.mono fun w h h' =>
        ⟨h'.2.2.2, h.2.1, by ring⟩))
    simp only [one_mul] at h
    refine h.congr_of_eventuallyEq (key.mono fun w h => ?_)
    exact congrArg (fun z => (a * F ^ E.fn "v" [w]) ^ n * z⁻¹) h.2.2
  · simp only [FieldInterpretation.withHeadInterpretation]
    let A := (PowerExtension.realWithHeads E).pow
      (a * (PowerExtension.realWithHeads E).pow F (E.fn "v" [t])) n
    let B := (PowerExtension.realWithHeads E).pow F (n * E.fn "v" [t])
    let u := E.fn "u" [t]
    change A * B⁻¹ * (u * B) = u * A
    linear_combination A * u * inv_mul_cancel₀ (show B ≠ 0 from k4)

theorem rubi02_03Rule032LinearPowerTimesExpOfBinomialUnevaluatedFunctionVariables_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi02_03Rule032LinearPowerTimesExpOfBinomialUnevaluatedFunctionVariables.heads
    rubi02_03Rule032LinearPowerTimesExpOfBinomialUnevaluatedFunctionVariables .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_function_rewriting {}

theorem rubi02_03Rule032LinearPowerTimesExpOfBinomialUnevaluatedFunctionVariables_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi02_03Rule032LinearPowerTimesExpOfBinomialUnevaluatedFunctionVariables.heads
    rubi02_03Rule032LinearPowerTimesExpOfBinomialUnevaluatedFunctionVariables .complex :=
  holdsOffAllCutsWithHeads_complex_of_function_rewriting {}

theorem rubi02_03Rule034PolynomialTimesExpOfBinomialInLinearUnevaluatedFunctionVariables_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi02_03Rule034PolynomialTimesExpOfBinomialInLinearUnevaluatedFunctionVariables.heads
    rubi02_03Rule034PolynomialTimesExpOfBinomialInLinearUnevaluatedFunctionVariables .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_function_rewriting {}

theorem rubi02_03Rule034PolynomialTimesExpOfBinomialInLinearUnevaluatedFunctionVariables_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi02_03Rule034PolynomialTimesExpOfBinomialInLinearUnevaluatedFunctionVariables.heads
    rubi02_03Rule034PolynomialTimesExpOfBinomialInLinearUnevaluatedFunctionVariables .complex :=
  holdsOffAllCutsWithHeads_complex_of_function_rewriting {}

theorem rubi02_03Rule042ExpOfQuadraticUnevaluatedFunctionVariables_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi02_03Rule042ExpOfQuadraticUnevaluatedFunctionVariables.heads
    rubi02_03Rule042ExpOfQuadraticUnevaluatedFunctionVariables .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_function_rewriting {}

theorem rubi02_03Rule042ExpOfQuadraticUnevaluatedFunctionVariables_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi02_03Rule042ExpOfQuadraticUnevaluatedFunctionVariables.heads
    rubi02_03Rule042ExpOfQuadraticUnevaluatedFunctionVariables .complex :=
  holdsOffAllCutsWithHeads_complex_of_function_rewriting {}

theorem rubi02_03Rule051LinearPowerTimesExpOfQuadraticUnevaluatedFunctionVariables_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi02_03Rule051LinearPowerTimesExpOfQuadraticUnevaluatedFunctionVariables.heads
    rubi02_03Rule051LinearPowerTimesExpOfQuadraticUnevaluatedFunctionVariables .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_function_rewriting {}

theorem rubi02_03Rule051LinearPowerTimesExpOfQuadraticUnevaluatedFunctionVariables_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi02_03Rule051LinearPowerTimesExpOfQuadraticUnevaluatedFunctionVariables.heads
    rubi02_03Rule051LinearPowerTimesExpOfQuadraticUnevaluatedFunctionVariables .complex :=
  holdsOffAllCutsWithHeads_complex_of_function_rewriting {}

theorem rubi02_03Rule060ExpTimesPowerOfLinearInExpUnevaluatedFunctionVariables_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi02_03Rule060ExpTimesPowerOfLinearInExpUnevaluatedFunctionVariables.heads
    rubi02_03Rule060ExpTimesPowerOfLinearInExpUnevaluatedFunctionVariables .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_function_rewriting {}

theorem rubi02_03Rule060ExpTimesPowerOfLinearInExpUnevaluatedFunctionVariables_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi02_03Rule060ExpTimesPowerOfLinearInExpUnevaluatedFunctionVariables.heads
    rubi02_03Rule060ExpTimesPowerOfLinearInExpUnevaluatedFunctionVariables .complex :=
  holdsOffAllCutsWithHeads_complex_of_function_rewriting {}

theorem rubi02_03Rule069TwoExpsTimesPowerOfLinearInExpUnevaluatedFunctionVariables_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi02_03Rule069TwoExpsTimesPowerOfLinearInExpUnevaluatedFunctionVariables.heads
    rubi02_03Rule069TwoExpsTimesPowerOfLinearInExpUnevaluatedFunctionVariables .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_function_rewriting {}

theorem rubi02_03Rule069TwoExpsTimesPowerOfLinearInExpUnevaluatedFunctionVariables_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi02_03Rule069TwoExpsTimesPowerOfLinearInExpUnevaluatedFunctionVariables.heads
    rubi02_03Rule069TwoExpsTimesPowerOfLinearInExpUnevaluatedFunctionVariables .complex :=
  holdsOffAllCutsWithHeads_complex_of_function_rewriting {}

theorem rubi02_03Version4_16Rule028LinearPowerTimesExpOfBinomialUnevaluatedFunctionVariables_holds_real : CalculusRule.HoldsForAllExponentsWithHeads
    rubi02_03Version4_16Rule028LinearPowerTimesExpOfBinomialUnevaluatedFunctionVariables.heads rubi02_03Version4_16Rule028LinearPowerTimesExpOfBinomialUnevaluatedFunctionVariables .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_function_rewriting {}

theorem rubi02_03Version4_16Rule028LinearPowerTimesExpOfBinomialUnevaluatedFunctionVariables_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads
    rubi02_03Version4_16Rule028LinearPowerTimesExpOfBinomialUnevaluatedFunctionVariables.heads rubi02_03Version4_16Rule028LinearPowerTimesExpOfBinomialUnevaluatedFunctionVariables .complex :=
  holdsOffAllCutsWithHeads_complex_of_function_rewriting {}

theorem rubi02_03Version4_16Rule030PolynomialTimesExpOfLinearInFunctionUnevaluatedFunctionVariables_holds_real : CalculusRule.HoldsForAllExponentsWithHeads
    rubi02_03Version4_16Rule030PolynomialTimesExpOfLinearInFunctionUnevaluatedFunctionVariables.heads rubi02_03Version4_16Rule030PolynomialTimesExpOfLinearInFunctionUnevaluatedFunctionVariables .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_function_rewriting {}

theorem rubi02_03Version4_16Rule030PolynomialTimesExpOfLinearInFunctionUnevaluatedFunctionVariables_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads
    rubi02_03Version4_16Rule030PolynomialTimesExpOfLinearInFunctionUnevaluatedFunctionVariables.heads rubi02_03Version4_16Rule030PolynomialTimesExpOfLinearInFunctionUnevaluatedFunctionVariables .complex := OSR.FractionalPower.holdsForAllExponentsWithHeads_of_doubled_exponents ["F"] ["a", "b"] (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_function_rewriting {}

private theorem integral_of_eventually_equal {r : CalculusRule} {D : (String → ℂ) → Expr → Prop}
    {C : (String → ℂ) → Condition → Prop} {I : FieldInterpretation ℂ} {P : PowerExtension I} {F H : Expr}
    (hr : r.shape = .antiderivRec) (hx : r.x = "x") (hi : r.integrals = [("I1", H)])
    (hg : r.result = .var "I1") (hv : ∀ env, D env (.var "I1"))
    (h : ∀ env, (∀ c ∈ r.conditions, C env c) → ∀ t,
      (∀ᶠ v in 𝓝 t, D (Function.update env "x" v) F) →
      ∀ᶠ v in 𝓝 t, D (Function.update env "x" v) H ∧
        evalWithPowers I P (Function.update env "x" v) F = evalWithPowers I P (Function.update env "x" v) H) :
    r.HoldsOnDomain I P D C F := by
  simp only [CalculusRule.HoldsOnDomain, hr, hx, hi, hg]
  intro env hc t ht
  have hh := h env hc t ht
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨.of_forall fun _ => hv _, ?_⟩⟩
  · obtain rfl := List.mem_singleton.1 hi
    exact hh.mono fun _ h => h.1
  · rw [hh.self_of_nhds.2]
    simpa [evalWithPowers, assignmentWithIntegralValues] using hΦ _ (List.mem_singleton_self ("I1", H))

theorem rubi02_03Rule083FunctionTimesExpOfLinearInFunctionRewritingIntegerExponentFunctionVariables_holds_complex :
    rubi02_03Rule083FunctionTimesExpOfLinearInFunctionRewritingIntegerExponentFunctionVariables.HoldsForAllExponentsWithHeads
      rubi02_03Rule083FunctionTimesExpOfLinearInFunctionRewritingIntegerExponentFunctionVariables.heads .complex := by
  refine ⟨rubi02_03Rule083FunctionTimesExpOfLinearInFunctionRewritingIntegerExponentFunctionVariables_holds_off_all_cuts.1,
    fun E _ => ⟨fun h => absurd rfl h, ⟨fun _ _ _ _ _ h => False.elim (List.not_mem_nil h), ?_⟩⟩⟩
  refine integral_of_eventually_equal rfl rfl rfl rfl (fun _ => trivial) fun env hc t ht => ?_
  have hF := (hc _ List.mem_cons_self).2
  have hk := exists_integer_of_int (E := E)
    (hc _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  filter_upwards [ht] with w hw
  simp [rubi02_03Rule083FunctionTimesExpOfLinearInFunctionRewritingIntegerExponentFunctionVariables,
    rubi02_03Rule083FunctionTimesExpOfLinearInFunctionRewriting, HasValueOffCuts, ArgumentsHaveValuesOffCuts,
    CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.closed, Expr.variesWith, Expr.varList,
    undefinedOnBranchCutsOf, undefinedAtZerosOf, evalWithPowers, evalArgumentsWithPowers, Expr.args, Function.update,
    FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, PowerExtension.complexWithHeads,
    PowerExtension.complex, PrincipalDomain.complex] at hw hF hk ⊢
  obtain ⟨j, hj⟩ := hk
  exact ⟨⟨⟨hw.1, hw.2.1.1, hF⟩, hw.2.1.2.1, hF, .inr ⟨hw.2.1.2.2, j, hj⟩⟩,
    by rw [complex_cpow_add_mul_log _ _ _ _ _ hF hw.2.1.2.2, ← mul_assoc]⟩

private theorem eventually_ne_zero_away (t : ℂ) : ∀ᶠ v in 𝓝[≠] t, v ≠ 0 := by
  by_cases h : t = 0
  · exact h ▸ self_mem_nhdsWithin
  · exact nhdsWithin_le_nhds (eventually_ne_nhds h)

theorem rubi02_03Rule032LinearPowerTimesExpOfBinomialUnevaluatedFunctionVariables_holds_complex :
    rubi02_03Rule032LinearPowerTimesExpOfBinomialUnevaluatedFunctionVariables.HoldsForAllExponentsWithHeads rubi02_03Rule032LinearPowerTimesExpOfBinomialUnevaluatedFunctionVariables.heads .complex := by
  refine ⟨rubi02_03Rule032LinearPowerTimesExpOfBinomialUnevaluatedFunctionVariables_holds_off_all_cuts.1, fun E hE =>
    ⟨fun h => absurd rfl h, ?_, ?_⟩⟩
  · intro _ _ t _ e he
    obtain rfl := List.mem_singleton.1 he
    exact (eventually_ne_zero_away t).mono fun v hv => ⟨trivial, by change v ≠ 0; exact hv⟩
  · refine integral_of_eventually_equal rfl rfl rfl rfl (fun _ => trivial) fun env hc t ht => ?_
    have hR := reads_rewrites_complex (by simp [rubi02_03Rule032LinearPowerTimesExpOfBinomialUnevaluatedFunctionVariables.heads]) hE
    have hv := hc _ (List.mem_cons_self)
    have hv := hR _ _ hv.2.2 t (ht.mono fun v hv => by
      simpa [rubi02_03Rule032LinearPowerTimesExpOfBinomialUnevaluatedFunctionVariables, rubi02_03Rule032LinearPowerTimesExpOfBinomialUnevaluated, HasValueOffCuts, ArgumentsHaveValuesOffCuts,
        undefinedAtZerosOf, ConditionHoldsWithPrincipalValues, evalBodiesOffCuts, evalWithPowers,
        evalArgumentsWithPowers, Expr.args, undefinedOnBranchCutsOf, Expr.closed, Expr.variesWith,
        Expr.varList, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles] using
        And.intro hv.1.2.2.1 hv.2)
    filter_upwards [ht, hv] with v ht hv
    simp [rubi02_03Rule032LinearPowerTimesExpOfBinomialUnevaluatedFunctionVariables, rubi02_03Rule032LinearPowerTimesExpOfBinomialUnevaluated, HasValueOffCuts, ArgumentsHaveValuesOffCuts,
      undefinedAtZerosOf, evalWithPowers, evalArgumentsWithPowers, Expr.args, undefinedOnBranchCutsOf,
      Expr.closed, Expr.variesWith, Expr.varList, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles,
      evalBodiesOffCuts] at ht hv ⊢
    rw [← hv.2]
    tauto

theorem rubi02_03Rule042ExpOfQuadraticUnevaluatedFunctionVariables_holds_complex :
    rubi02_03Rule042ExpOfQuadraticUnevaluatedFunctionVariables.HoldsForAllExponentsWithHeads rubi02_03Rule042ExpOfQuadraticUnevaluatedFunctionVariables.heads .complex := by
  refine ⟨rubi02_03Rule042ExpOfQuadraticUnevaluatedFunctionVariables_holds_off_all_cuts.1, fun E hE =>
    ⟨fun h => absurd rfl h, ?_, ?_⟩⟩
  · intro _ _ t _ e he
    cases he
  · refine integral_of_eventually_equal rfl rfl rfl rfl (fun _ => trivial) fun env hc t ht => ?_
    have hR := reads_rewrites_complex (by simp [rubi02_03Rule042ExpOfQuadraticUnevaluatedFunctionVariables.heads]) hE
    have hv := hc _ (List.mem_cons_self)
    have hv := hR _ _ hv.2.2 t (ht.mono fun v hv => by
      simpa [rubi02_03Rule042ExpOfQuadraticUnevaluatedFunctionVariables, rubi02_03Rule042ExpOfQuadraticUnevaluated, HasValueOffCuts, ArgumentsHaveValuesOffCuts,
        undefinedAtZerosOf, ConditionHoldsWithPrincipalValues, evalBodiesOffCuts, evalWithPowers,
        evalArgumentsWithPowers, Expr.args, undefinedOnBranchCutsOf, Expr.closed, Expr.variesWith,
        Expr.varList, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles] using
        hv.2.1)
    filter_upwards [ht, hv] with v ht hv
    simp [rubi02_03Rule042ExpOfQuadraticUnevaluatedFunctionVariables, rubi02_03Rule042ExpOfQuadraticUnevaluated, HasValueOffCuts, ArgumentsHaveValuesOffCuts,
      undefinedAtZerosOf, evalWithPowers, evalArgumentsWithPowers, Expr.args, undefinedOnBranchCutsOf,
      Expr.closed, Expr.variesWith, Expr.varList, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles,
      evalBodiesOffCuts] at ht hv ⊢
    rw [← hv]
    tauto

theorem rubi02_03Rule051LinearPowerTimesExpOfQuadraticUnevaluatedFunctionVariables_holds_complex :
    rubi02_03Rule051LinearPowerTimesExpOfQuadraticUnevaluatedFunctionVariables.HoldsForAllExponentsWithHeads rubi02_03Rule051LinearPowerTimesExpOfQuadraticUnevaluatedFunctionVariables.heads .complex := by
  refine ⟨rubi02_03Rule051LinearPowerTimesExpOfQuadraticUnevaluatedFunctionVariables_holds_off_all_cuts.1, fun E hE =>
    ⟨fun h => absurd rfl h, ?_, ?_⟩⟩
  · intro _ _ t _ e he
    cases he
  · refine integral_of_eventually_equal rfl rfl rfl rfl (fun _ => trivial) fun env hc t ht => ?_
    have hR := reads_rewrites_complex (by simp [rubi02_03Rule051LinearPowerTimesExpOfQuadraticUnevaluatedFunctionVariables.heads]) hE
    have hu := hc _ (List.mem_cons_self)
    have hv := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
    have hu := hR _ _ hu.2.2 t (ht.mono fun v hv => by
      simpa [rubi02_03Rule051LinearPowerTimesExpOfQuadraticUnevaluatedFunctionVariables, rubi02_03Rule051LinearPowerTimesExpOfQuadraticUnevaluated, HasValueOffCuts, ArgumentsHaveValuesOffCuts,
        undefinedAtZerosOf, ConditionHoldsWithPrincipalValues, evalBodiesOffCuts, evalWithPowers,
        evalArgumentsWithPowers, Expr.args, undefinedOnBranchCutsOf, Expr.closed, Expr.variesWith,
        Expr.varList, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles] using
        hv.1.1)
    have hv := hR _ _ hv.2.2 t (ht.mono fun v hv => by
      simpa [rubi02_03Rule051LinearPowerTimesExpOfQuadraticUnevaluatedFunctionVariables, rubi02_03Rule051LinearPowerTimesExpOfQuadraticUnevaluated, HasValueOffCuts, ArgumentsHaveValuesOffCuts,
        undefinedAtZerosOf, ConditionHoldsWithPrincipalValues, evalBodiesOffCuts, evalWithPowers,
        evalArgumentsWithPowers, Expr.args, undefinedOnBranchCutsOf, Expr.closed, Expr.variesWith,
        Expr.varList, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles] using
        hv.2.2.1)
    filter_upwards [ht, hu, hv] with v ht hu hv
    simp [rubi02_03Rule051LinearPowerTimesExpOfQuadraticUnevaluatedFunctionVariables, rubi02_03Rule051LinearPowerTimesExpOfQuadraticUnevaluated, HasValueOffCuts, ArgumentsHaveValuesOffCuts,
      undefinedAtZerosOf, evalWithPowers, evalArgumentsWithPowers, Expr.args, undefinedOnBranchCutsOf,
      Expr.closed, Expr.variesWith, Expr.varList, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles,
      evalBodiesOffCuts] at ht hu hv ⊢
    rw [← hu, ← hv]
    tauto

theorem rubi02_03Version4_16Rule028LinearPowerTimesExpOfBinomialUnevaluatedFunctionVariables_holds_complex :
    rubi02_03Version4_16Rule028LinearPowerTimesExpOfBinomialUnevaluatedFunctionVariables.HoldsForAllExponentsWithHeads rubi02_03Version4_16Rule028LinearPowerTimesExpOfBinomialUnevaluatedFunctionVariables.heads .complex := by
  refine ⟨rubi02_03Version4_16Rule028LinearPowerTimesExpOfBinomialUnevaluatedFunctionVariables_holds_off_all_cuts.1, fun E hE =>
    ⟨fun h => absurd rfl h, ?_, ?_⟩⟩
  · intro _ _ t _ e he
    obtain rfl := List.mem_singleton.1 he
    exact (eventually_ne_zero_away t).mono fun v hv => ⟨trivial, by change v ≠ 0; exact hv⟩
  · refine integral_of_eventually_equal rfl rfl rfl rfl (fun _ => trivial) fun env hc t ht => ?_
    have hR := reads_rewrites_complex (by simp [rubi02_03Version4_16Rule028LinearPowerTimesExpOfBinomialUnevaluatedFunctionVariables.heads]) hE
    have hu := hc _ (List.mem_cons_self)
    have hv := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
    have hu := hR _ _ hu.2.2 t (ht.mono fun v hv => by
      simpa [rubi02_03Version4_16Rule028LinearPowerTimesExpOfBinomialUnevaluatedFunctionVariables, rubi02_03Version4_16Rule028LinearPowerTimesExpOfBinomialUnevaluated, HasValueOffCuts, ArgumentsHaveValuesOffCuts,
        undefinedAtZerosOf, ConditionHoldsWithPrincipalValues, evalBodiesOffCuts, evalWithPowers,
        evalArgumentsWithPowers, Expr.args, undefinedOnBranchCutsOf, Expr.closed, Expr.variesWith,
        Expr.varList, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles] using
        And.intro hv.1.1.1 hv.2)
    have hv := hR _ _ hv.2.2 t (ht.mono fun v hv => by
      simpa [rubi02_03Version4_16Rule028LinearPowerTimesExpOfBinomialUnevaluatedFunctionVariables, rubi02_03Version4_16Rule028LinearPowerTimesExpOfBinomialUnevaluated, HasValueOffCuts, ArgumentsHaveValuesOffCuts,
        undefinedAtZerosOf, ConditionHoldsWithPrincipalValues, evalBodiesOffCuts, evalWithPowers,
        evalArgumentsWithPowers, Expr.args, undefinedOnBranchCutsOf, Expr.closed, Expr.variesWith,
        Expr.varList, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles] using
        And.intro hv.1.2.2.1 hv.2)
    filter_upwards [ht, hu, hv] with v ht hu hv
    simp [rubi02_03Version4_16Rule028LinearPowerTimesExpOfBinomialUnevaluatedFunctionVariables, rubi02_03Version4_16Rule028LinearPowerTimesExpOfBinomialUnevaluated, HasValueOffCuts, ArgumentsHaveValuesOffCuts,
      undefinedAtZerosOf, evalWithPowers, evalArgumentsWithPowers, Expr.args, undefinedOnBranchCutsOf,
      Expr.closed, Expr.variesWith, Expr.varList, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles,
      evalBodiesOffCuts] at ht hu hv ⊢
    rw [← hu, ← hv.2]
    tauto

/-- All four rewrites apply at `x = 1` with `F = -2` and the functions `u` and `v` both equal to 1. -/
theorem exponential_function_rewrites_instance : ∃ E : HeadInterpretation ℂ,
    E.Admits HeadSemantics.complex [Heads.rewrites] ∧ ∃ env : String → ℂ, env "F" = -2 ∧
    ∀ r ∈ [rubi02_03Rule032LinearPowerTimesExpOfBinomialUnevaluatedFunctionVariables,
      rubi02_03Rule042ExpOfQuadraticUnevaluatedFunctionVariables,
      rubi02_03Rule051LinearPowerTimesExpOfQuadraticUnevaluatedFunctionVariables,
      rubi02_03Version4_16Rule028LinearPowerTimesExpOfBinomialUnevaluatedFunctionVariables],
    (∀ c ∈ r.conditions, ConditionHoldsWithPrincipalValues (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) .complex env c) ∧
    HasValueOffCuts (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      .complex r.varyingVariables (Function.update env r.x 1) (undefinedAtZerosOf (undefinedOnBranchCutsOf r.body r.offCutComplex) r.excluded) := by
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _
    rubi02_03Rule042ExpOfQuadraticUnevaluatedFunctionVariables_holds_complex.1
  have h : ({ E with fn := fun _ _ => 1, fnDefined := fun _ _ => True } : HeadInterpretation ℂ).Admits
      HeadSemantics.complex [Heads.rewrites] := fun k hk m hm => by cases m <;> exact hE k hk _ hm
  have hrw := h Heads.rewrites List.mem_cons_self _ rfl
  simp only [HeadInterpretation.GivesMeaning, Heads.rewrites, Heads.rewritesMeaning, Heads.rewritesSymbol] at hrw
  refine ⟨_, h, fun k => if k = "F" then -2 else if k = "u0" || k = "v0" || k = "e" then 1 else 0, rfl, ?_⟩
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  have hne : ∃ v : ℂ, v ≠ 0 := ⟨1, one_ne_zero⟩
  have hz : ∃ k : ℤ, (0 : ℂ) = k := ⟨0, by simp⟩

  rcases hr with rfl | rfl | rfl | rfl <;>
    simp [rubi02_03Rule032LinearPowerTimesExpOfBinomialUnevaluatedFunctionVariables, rubi02_03Rule032LinearPowerTimesExpOfBinomialUnevaluated,
      rubi02_03Rule042ExpOfQuadraticUnevaluatedFunctionVariables, rubi02_03Rule042ExpOfQuadraticUnevaluated,
      rubi02_03Rule051LinearPowerTimesExpOfQuadraticUnevaluatedFunctionVariables, rubi02_03Rule051LinearPowerTimesExpOfQuadraticUnevaluated,
      rubi02_03Version4_16Rule028LinearPowerTimesExpOfBinomialUnevaluatedFunctionVariables, rubi02_03Version4_16Rule028LinearPowerTimesExpOfBinomialUnevaluated,
      CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles,
      undefinedOnBranchCutsOf, undefinedAtZerosOf, hrw, HasValueOffCuts, ArgumentsHaveValuesOffCuts, PrincipalDomain.complex,
      ConditionHoldsWithPrincipalValues, HaveValuesSomewhereOffCuts, evalBodiesOffCuts, Expr.variesWith, Expr.varList,
      evalWithPowers, evalArgumentsWithPowers, Expr.closed, FieldInterpretation.withHeadInterpretation, Function.update,
      PowerExtension.complexWithHeads, PowerExtension.complex, Complex.slitPlane, hz, hne, -eventually_and]
  all_goals first | exact ⟨⟨1, Or.inr one_ne_zero⟩, fun _ h => h.mono fun _ hv => Or.inr hv⟩ | norm_num

/-- The function rewrite applies with `F = -2` and exponent `1/2`. -/
theorem exponential_function_split_negative_base_instance :
    let r := rubi02_03Rule083FunctionTimesExpOfLinearInFunctionRewritingIntegerExponentFunctionVariables
    let E : HeadInterpretation ℂ := { FieldInterpretation.complex.ext with fn := fun _ _ => 1, fnDefined := fun _ _ => True }
    let env : String → ℂ := fun k => if k = "F" then -2 else if k = "a" then 1/2 else if k = "b" then 0 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPrincipalValues (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) .complex env c) ∧
    HasValueOffCuts (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      .complex r.varyingVariables env r.body := by
  norm_num [rubi02_03Rule083FunctionTimesExpOfLinearInFunctionRewritingIntegerExponentFunctionVariables,
    rubi02_03Rule083FunctionTimesExpOfLinearInFunctionRewriting, CalculusRule.varyingVariables,
    CalculusRule.residualIntegralHoles, HasValueOffCuts, ArgumentsHaveValuesOffCuts, Expr.variesWith, Expr.varList,
    Expr.closed, Expr.args, ConditionHoldsWithPrincipalValues, evalWithPowers, evalArgumentsWithPowers,
    PrincipalDomain.complex, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
    PowerExtension.complexWithHeads, PowerExtension.complex, intValue?_eq_some_iff]

end OSR.Rubi
