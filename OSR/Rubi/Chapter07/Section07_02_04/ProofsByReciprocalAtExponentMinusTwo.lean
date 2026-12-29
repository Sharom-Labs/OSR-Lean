module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_02_04.StatedRules001To055
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LinearCombination
import OSR.Toolkit.ReciprocalSquareWeight
import OSR.Toolkit.ReciprocalSubstitution

@[expose] public section

/-! At `m = -2`, `y = 1/x` absorbs the inverse square of `x` into the Jacobian.
The root and inverse-function weight keep their original branches. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- Remove the inverse square of the coordinate without an `m + 2` denominator. -/
def rubi07_02_04Rule015XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccoshReductionByReciprocalAtMinusTwo : CalculusRule :=
  { rubi07_02_04Rule015XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccoshReduction with
    id := rubi07_02_04Rule015XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccoshReduction.id ++ "ByReciprocalAtMinusTwo"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.4 (f x)^m (d+e x^2)^p (a+b arccosh(c x))^n.m:15"
    shape := .antiderivSubst
    result := .app2 .mul (.int (-1)) (.var "I1")
    integrals := [("I1",
      (.app2 .mul (.app2 .mul (.pow (.var "f") (.int (-2))) (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.pow (.var "x") (.int (-1))) (.int 2)))) (.int 2))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "c") (.pow (.var "x") (.int (-1))))))) (.var "n"))))]
    substs := [("I1", .pow (.var "x") (.int (-1)))]
    conditions := [.eq (.var "m") (.int (-2))] }

private theorem reciprocal_015_of_laws {𝕜 : Type} [RCLike 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi07_02_04Rule015XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccoshReductionByReciprocalAtMinusTwo.conditions
      rubi07_02_04Rule015XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccoshReductionByReciprocalAtMinusTwo.body rubi07_02_04Rule015XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccoshReductionByReciprocalAtMinusTwo.result rubi07_02_04Rule015XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccoshReductionByReciprocalAtMinusTwo.integrals rubi07_02_04Rule015XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccoshReductionByReciprocalAtMinusTwo.substs := by
  refine substitutionHoldsForAllExponents_reciprocal K (.inl rfl) fun env hc v hF => ?_
  have hm : env "m" = -2 := by
    simpa [evalWithPowers] using (hc _ (List.mem_singleton_self _)).2.2
  have hv := (K.nonzero_of_scaled_variable_power (by decide) (by decide) hF.1.1).2
  have hx := EqualValues.reciprocal_variable (env := env) (x := "x") K hv
  refine ⟨hv, ?_⟩
  exact (.mul_right (.scaled_square_weight_of_reciprocal K (by decide) (by decide) hm (.app2 .root (.app2 .add (.var (n := "d") (by simp [(by decide : "d" ≠ "x")])) (.app2 .mul (.var (n := "e") (by simp [(by decide : "e" ≠ "x")])) (.pow hx (.int 2) (fun h => h)))) (.int 2)))
    (.pow (.app2 .add (.var (n := "a") (by simp [(by decide : "a" ≠ "x")])) (.app2 .mul (.var (n := "b") (by simp [(by decide : "b" ≠ "x")])) (.app1 .arccosh (.app2 .mul (.var (n := "c") (by simp [(by decide : "c" ≠ "x")])) hx)))) (.var (n := "n") (by simp [(by decide : "n" ≠ "x")])) (fun h => h)))

theorem rubi07_02_04Rule015XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccoshReductionByReciprocalAtMinusTwo_holds_real :
    rubi07_02_04Rule015XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccoshReductionByReciprocalAtMinusTwo.HoldsForAllExponents .real := reciprocal_015_of_laws InterpretationLaws.real.pow

theorem rubi07_02_04Rule015XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccoshReductionByReciprocalAtMinusTwo_holds_complex :
    rubi07_02_04Rule015XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccoshReductionByReciprocalAtMinusTwo.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| reciprocal_015_of_laws InterpretationLaws.complex.pow

/-- Remove the inverse square of the coordinate without an `m + 2` denominator. -/
def rubi07_02_04Rule016XPowerTimesTwoSqrtsOfLinearTimesPowerOfLinearInArccoshReductionByReciprocalAtMinusTwo : CalculusRule :=
  { rubi07_02_04Rule016XPowerTimesTwoSqrtsOfLinearTimesPowerOfLinearInArccoshReduction with
    id := rubi07_02_04Rule016XPowerTimesTwoSqrtsOfLinearTimesPowerOfLinearInArccoshReduction.id ++ "ByReciprocalAtMinusTwo"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.4 (f x)^m (d+e x^2)^p (a+b arccosh(c x))^n.m:16"
    shape := .antiderivSubst
    result := .app2 .mul (.int (-1)) (.var "I1")
    integrals := [("I1",
      (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "f") (.int (-2))) (.app2 .root (.app2 .add (.var "d1") (.app2 .mul (.var "e1") (.pow (.var "x") (.int (-1))))) (.int 2))) (.app2 .root (.app2 .add (.var "d2") (.app2 .mul (.var "e2") (.pow (.var "x") (.int (-1))))) (.int 2))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "c") (.pow (.var "x") (.int (-1))))))) (.var "n"))))]
    substs := [("I1", .pow (.var "x") (.int (-1)))]
    conditions := [.eq (.var "m") (.int (-2))] }

private theorem reciprocal_016_of_laws {𝕜 : Type} [RCLike 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi07_02_04Rule016XPowerTimesTwoSqrtsOfLinearTimesPowerOfLinearInArccoshReductionByReciprocalAtMinusTwo.conditions
      rubi07_02_04Rule016XPowerTimesTwoSqrtsOfLinearTimesPowerOfLinearInArccoshReductionByReciprocalAtMinusTwo.body rubi07_02_04Rule016XPowerTimesTwoSqrtsOfLinearTimesPowerOfLinearInArccoshReductionByReciprocalAtMinusTwo.result rubi07_02_04Rule016XPowerTimesTwoSqrtsOfLinearTimesPowerOfLinearInArccoshReductionByReciprocalAtMinusTwo.integrals rubi07_02_04Rule016XPowerTimesTwoSqrtsOfLinearTimesPowerOfLinearInArccoshReductionByReciprocalAtMinusTwo.substs := by
  refine substitutionHoldsForAllExponents_reciprocal K (.inl rfl) fun env hc v hF => ?_
  have hm : env "m" = -2 := by
    simpa [evalWithPowers] using (hc _ (List.mem_singleton_self _)).2.2
  have hv := (K.nonzero_of_scaled_variable_power (by decide) (by decide) hF.1.1.1).2
  have hx := EqualValues.reciprocal_variable (env := env) (x := "x") K hv
  refine ⟨hv, ?_⟩
  exact (.mul_right (.mul_right (.scaled_square_weight_of_reciprocal K (by decide) (by decide) hm (.app2 .root (.app2 .add (.var (n := "d1") (by simp [(by decide : "d1" ≠ "x")])) (.app2 .mul (.var (n := "e1") (by simp [(by decide : "e1" ≠ "x")])) hx)) (.int 2))) (.app2 .root (.app2 .add (.var (n := "d2") (by simp [(by decide : "d2" ≠ "x")])) (.app2 .mul (.var (n := "e2") (by simp [(by decide : "e2" ≠ "x")])) hx)) (.int 2)))
    (.pow (.app2 .add (.var (n := "a") (by simp [(by decide : "a" ≠ "x")])) (.app2 .mul (.var (n := "b") (by simp [(by decide : "b" ≠ "x")])) (.app1 .arccosh (.app2 .mul (.var (n := "c") (by simp [(by decide : "c" ≠ "x")])) hx)))) (.var (n := "n") (by simp [(by decide : "n" ≠ "x")])) (fun h => h)))

theorem rubi07_02_04Rule016XPowerTimesTwoSqrtsOfLinearTimesPowerOfLinearInArccoshReductionByReciprocalAtMinusTwo_holds_real :
    rubi07_02_04Rule016XPowerTimesTwoSqrtsOfLinearTimesPowerOfLinearInArccoshReductionByReciprocalAtMinusTwo.HoldsForAllExponents .real := reciprocal_016_of_laws InterpretationLaws.real.pow

theorem rubi07_02_04Rule016XPowerTimesTwoSqrtsOfLinearTimesPowerOfLinearInArccoshReductionByReciprocalAtMinusTwo_holds_complex :
    rubi07_02_04Rule016XPowerTimesTwoSqrtsOfLinearTimesPowerOfLinearInArccoshReductionByReciprocalAtMinusTwo.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| reciprocal_016_of_laws InterpretationLaws.complex.pow

end OSR.Rubi
