module

public import OSR.FractionalPower.PrincipalValues.RulesWithCutConditions
public import OSR.Rubi.Chapter02.Section02_03.StatedRules032To097AndVersion4_16Rules028To030WithFunctionsInPlaceOfConstants
public import OSR.Toolkit.ArbitraryFunctions
public import OSR.Toolkit.BasePowers
public import OSR.Toolkit.FactorOfArbitraryFunction
public import OSR.Toolkit.RewrittenFunctions
import OSR.FractionalPower.PrincipalValues.ExponentialBases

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

open OSR.Calculus in
/-- `rubi02_03Rule083FunctionTimesExpOfLinearInFunctionRewritingIntegerExponentFunctionVariables`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi02_03Rule083FunctionTimesExpOfLinearInFunctionRewritingIntegerExponentFunctionVariablesWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi02_03Rule083FunctionTimesExpOfLinearInFunctionRewritingIntegerExponentFunctionVariables.withConstantsOffCut with id := "integration.rubi02_03Rule083FunctionTimesExpOfLinearInFunctionRewritingIntegerExponentFunctionVariablesWithConstantsOffCut" }

/-- The heads of `rubi02_03Rule083FunctionTimesExpOfLinearInFunctionRewritingIntegerExponentFunctionVariablesWithConstantsOffCut`. -/
noncomputable def rubi02_03Rule083FunctionTimesExpOfLinearInFunctionRewritingIntegerExponentFunctionVariablesWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi02_03Rule083FunctionTimesExpOfLinearInFunctionRewritingIntegerExponentFunctionVariables.heads

theorem rubi02_03Rule083FunctionTimesExpOfLinearInFunctionRewritingIntegerExponentFunctionVariablesWithConstantsOffCut_holds_complex : OSR.Rubi.rubi02_03Rule083FunctionTimesExpOfLinearInFunctionRewritingIntegerExponentFunctionVariablesWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi02_03Rule083FunctionTimesExpOfLinearInFunctionRewritingIntegerExponentFunctionVariablesWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi02_03Rule083FunctionTimesExpOfLinearInFunctionRewritingIntegerExponentFunctionVariables.heads]) rubi02_03Rule083FunctionTimesExpOfLinearInFunctionRewritingIntegerExponentFunctionVariables_holds_off_all_cuts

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

open OSR.Calculus in
/-- `rubi02_03Rule032LinearPowerTimesExpOfBinomialUnevaluatedFunctionVariables`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi02_03Rule032LinearPowerTimesExpOfBinomialUnevaluatedFunctionVariablesWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi02_03Rule032LinearPowerTimesExpOfBinomialUnevaluatedFunctionVariables.withConstantsOffCut with id := "integration.rubi02_03Rule032LinearPowerTimesExpOfBinomialUnevaluatedFunctionVariablesWithConstantsOffCut" }

/-- The heads of `rubi02_03Rule032LinearPowerTimesExpOfBinomialUnevaluatedFunctionVariablesWithConstantsOffCut`. -/
noncomputable def rubi02_03Rule032LinearPowerTimesExpOfBinomialUnevaluatedFunctionVariablesWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi02_03Rule032LinearPowerTimesExpOfBinomialUnevaluatedFunctionVariables.heads

theorem rubi02_03Rule032LinearPowerTimesExpOfBinomialUnevaluatedFunctionVariablesWithConstantsOffCut_holds_complex : OSR.Rubi.rubi02_03Rule032LinearPowerTimesExpOfBinomialUnevaluatedFunctionVariablesWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi02_03Rule032LinearPowerTimesExpOfBinomialUnevaluatedFunctionVariablesWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi02_03Rule032LinearPowerTimesExpOfBinomialUnevaluatedFunctionVariables.heads] <;> decide) rubi02_03Rule032LinearPowerTimesExpOfBinomialUnevaluatedFunctionVariables_holds_off_all_cuts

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

open OSR.Calculus in
/-- `rubi02_03Rule042ExpOfQuadraticUnevaluatedFunctionVariables`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi02_03Rule042ExpOfQuadraticUnevaluatedFunctionVariablesWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi02_03Rule042ExpOfQuadraticUnevaluatedFunctionVariables.withConstantsOffCut with id := "integration.rubi02_03Rule042ExpOfQuadraticUnevaluatedFunctionVariablesWithConstantsOffCut" }

/-- The heads of `rubi02_03Rule042ExpOfQuadraticUnevaluatedFunctionVariablesWithConstantsOffCut`. -/
noncomputable def rubi02_03Rule042ExpOfQuadraticUnevaluatedFunctionVariablesWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi02_03Rule042ExpOfQuadraticUnevaluatedFunctionVariables.heads

theorem rubi02_03Rule042ExpOfQuadraticUnevaluatedFunctionVariablesWithConstantsOffCut_holds_complex : OSR.Rubi.rubi02_03Rule042ExpOfQuadraticUnevaluatedFunctionVariablesWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi02_03Rule042ExpOfQuadraticUnevaluatedFunctionVariablesWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi02_03Rule042ExpOfQuadraticUnevaluatedFunctionVariables.heads] <;> decide) rubi02_03Rule042ExpOfQuadraticUnevaluatedFunctionVariables_holds_off_all_cuts

theorem rubi02_03Rule051LinearPowerTimesExpOfQuadraticUnevaluatedFunctionVariables_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi02_03Rule051LinearPowerTimesExpOfQuadraticUnevaluatedFunctionVariables.heads
    rubi02_03Rule051LinearPowerTimesExpOfQuadraticUnevaluatedFunctionVariables .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_function_rewriting {}

theorem rubi02_03Rule051LinearPowerTimesExpOfQuadraticUnevaluatedFunctionVariables_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi02_03Rule051LinearPowerTimesExpOfQuadraticUnevaluatedFunctionVariables.heads
    rubi02_03Rule051LinearPowerTimesExpOfQuadraticUnevaluatedFunctionVariables .complex :=
  holdsOffAllCutsWithHeads_complex_of_function_rewriting {}

open OSR.Calculus in
/-- `rubi02_03Rule051LinearPowerTimesExpOfQuadraticUnevaluatedFunctionVariables`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi02_03Rule051LinearPowerTimesExpOfQuadraticUnevaluatedFunctionVariablesWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi02_03Rule051LinearPowerTimesExpOfQuadraticUnevaluatedFunctionVariables.withConstantsOffCut with id := "integration.rubi02_03Rule051LinearPowerTimesExpOfQuadraticUnevaluatedFunctionVariablesWithConstantsOffCut" }

/-- The heads of `rubi02_03Rule051LinearPowerTimesExpOfQuadraticUnevaluatedFunctionVariablesWithConstantsOffCut`. -/
noncomputable def rubi02_03Rule051LinearPowerTimesExpOfQuadraticUnevaluatedFunctionVariablesWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi02_03Rule051LinearPowerTimesExpOfQuadraticUnevaluatedFunctionVariables.heads

theorem rubi02_03Rule051LinearPowerTimesExpOfQuadraticUnevaluatedFunctionVariablesWithConstantsOffCut_holds_complex : OSR.Rubi.rubi02_03Rule051LinearPowerTimesExpOfQuadraticUnevaluatedFunctionVariablesWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi02_03Rule051LinearPowerTimesExpOfQuadraticUnevaluatedFunctionVariablesWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi02_03Rule051LinearPowerTimesExpOfQuadraticUnevaluatedFunctionVariables.heads] <;> decide) rubi02_03Rule051LinearPowerTimesExpOfQuadraticUnevaluatedFunctionVariables_holds_off_all_cuts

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

open OSR.Calculus in
/-- `rubi02_03Version4_16Rule028LinearPowerTimesExpOfBinomialUnevaluatedFunctionVariables`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi02_03Version4_16Rule028LinearPowerTimesExpOfBinomialUnevaluatedFunctionVariablesWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi02_03Version4_16Rule028LinearPowerTimesExpOfBinomialUnevaluatedFunctionVariables.withConstantsOffCut with id := "integration.rubi02_03Version4_16Rule028LinearPowerTimesExpOfBinomialUnevaluatedFunctionVariablesWithConstantsOffCut" }

/-- The heads of `rubi02_03Version4_16Rule028LinearPowerTimesExpOfBinomialUnevaluatedFunctionVariablesWithConstantsOffCut`. -/
noncomputable def rubi02_03Version4_16Rule028LinearPowerTimesExpOfBinomialUnevaluatedFunctionVariablesWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi02_03Version4_16Rule028LinearPowerTimesExpOfBinomialUnevaluatedFunctionVariables.heads

theorem rubi02_03Version4_16Rule028LinearPowerTimesExpOfBinomialUnevaluatedFunctionVariablesWithConstantsOffCut_holds_complex : OSR.Rubi.rubi02_03Version4_16Rule028LinearPowerTimesExpOfBinomialUnevaluatedFunctionVariablesWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi02_03Version4_16Rule028LinearPowerTimesExpOfBinomialUnevaluatedFunctionVariablesWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi02_03Version4_16Rule028LinearPowerTimesExpOfBinomialUnevaluatedFunctionVariables.heads] <;> decide) rubi02_03Version4_16Rule028LinearPowerTimesExpOfBinomialUnevaluatedFunctionVariables_holds_off_all_cuts

theorem rubi02_03Version4_16Rule030PolynomialTimesExpOfLinearInFunctionUnevaluatedFunctionVariables_holds_real : CalculusRule.HoldsForAllExponentsWithHeads
    rubi02_03Version4_16Rule030PolynomialTimesExpOfLinearInFunctionUnevaluatedFunctionVariables.heads rubi02_03Version4_16Rule030PolynomialTimesExpOfLinearInFunctionUnevaluatedFunctionVariables .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_function_rewriting {}

theorem rubi02_03Version4_16Rule030PolynomialTimesExpOfLinearInFunctionUnevaluatedFunctionVariables_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads
    rubi02_03Version4_16Rule030PolynomialTimesExpOfLinearInFunctionUnevaluatedFunctionVariables.heads rubi02_03Version4_16Rule030PolynomialTimesExpOfLinearInFunctionUnevaluatedFunctionVariables .complex := OSR.FractionalPower.holdsForAllExponentsWithHeads_of_doubled_exponents ["F"] ["a", "b"] (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_function_rewriting {}

end OSR.Rubi
