module

public import OSR.FractionalPower.PrincipalValues.RulesWithCutConditions
public import OSR.Rubi.Chapter02.Section02_03.StatedRules002To107AndUnreleasedRule094AndVersion4_16Rules002To003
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

open OSR.Calculus in
/-- `rubi02_03Rule052XPowerTimesExpTimesPowerOfLinearInExpOfFunctionByParts`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi02_03Rule052XPowerTimesExpTimesPowerOfLinearInExpOfFunctionByPartsWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi02_03Rule052XPowerTimesExpTimesPowerOfLinearInExpOfFunctionByParts.withConstantsOffCut with id := "integration.rubi02_03Rule052XPowerTimesExpTimesPowerOfLinearInExpOfFunctionByPartsWithConstantsOffCut" }

/-- The heads of `rubi02_03Rule052XPowerTimesExpTimesPowerOfLinearInExpOfFunctionByPartsWithConstantsOffCut`. -/
noncomputable def rubi02_03Rule052XPowerTimesExpTimesPowerOfLinearInExpOfFunctionByPartsWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi02_03Rule052XPowerTimesExpTimesPowerOfLinearInExpOfFunctionByParts.heads

theorem rubi02_03Rule052XPowerTimesExpTimesPowerOfLinearInExpOfFunctionByPartsWithConstantsOffCut_holds_complex : OSR.Rubi.rubi02_03Rule052XPowerTimesExpTimesPowerOfLinearInExpOfFunctionByPartsWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi02_03Rule052XPowerTimesExpTimesPowerOfLinearInExpOfFunctionByPartsWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi02_03Rule052XPowerTimesExpTimesPowerOfLinearInExpOfFunctionByParts.heads] <;> decide) rubi02_03Rule052XPowerTimesExpTimesPowerOfLinearInExpOfFunctionByParts_holds_off_all_cuts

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

open OSR.Calculus in
/-- `rubi02_03UnreleasedRule094XPowerTimesExpTimesPowerOfLinearInExpOfFunctionByParts`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi02_03UnreleasedRule094XPowerTimesExpTimesPowerOfLinearInExpOfFunctionByPartsWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi02_03UnreleasedRule094XPowerTimesExpTimesPowerOfLinearInExpOfFunctionByParts.withConstantsOffCut with id := "integration.rubi02_03UnreleasedRule094XPowerTimesExpTimesPowerOfLinearInExpOfFunctionByPartsWithConstantsOffCut" }

/-- The heads of `rubi02_03UnreleasedRule094XPowerTimesExpTimesPowerOfLinearInExpOfFunctionByPartsWithConstantsOffCut`. -/
noncomputable def rubi02_03UnreleasedRule094XPowerTimesExpTimesPowerOfLinearInExpOfFunctionByPartsWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi02_03UnreleasedRule094XPowerTimesExpTimesPowerOfLinearInExpOfFunctionByParts.heads

theorem rubi02_03UnreleasedRule094XPowerTimesExpTimesPowerOfLinearInExpOfFunctionByPartsWithConstantsOffCut_holds_complex : OSR.Rubi.rubi02_03UnreleasedRule094XPowerTimesExpTimesPowerOfLinearInExpOfFunctionByPartsWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi02_03UnreleasedRule094XPowerTimesExpTimesPowerOfLinearInExpOfFunctionByPartsWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi02_03UnreleasedRule094XPowerTimesExpTimesPowerOfLinearInExpOfFunctionByParts.heads] <;> decide) rubi02_03UnreleasedRule094XPowerTimesExpTimesPowerOfLinearInExpOfFunctionByParts_holds_off_all_cuts

end

end OSR.Rubi
