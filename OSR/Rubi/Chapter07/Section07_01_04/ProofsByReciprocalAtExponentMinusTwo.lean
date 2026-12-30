module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_01_04.StatedRules001To030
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
def rubi07_01_04Rule010XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReductionByReciprocalAtMinusTwo : CalculusRule :=
  { rubi07_01_04Rule010XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReduction with
    id := rubi07_01_04Rule010XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReduction.id ++ "ByReciprocalAtMinusTwo"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.4 (f x)^m (d+e x^2)^p (a+b arcsinh(c x))^n.m:10"
    shape := .antiderivSubst
    result := .app2 .mul (.int (-1)) (.var "I1")
    integrals := [("I1",
      (.app2 .mul (.app2 .mul (.pow (.var "f") (.int (-2))) (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.pow (.var "x") (.int (-1))) (.int (2))))) (.int (2)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var "c") (.pow (.var "x") (.int (-1))))))) (.var "n"))))]
    substs := [("I1", .pow (.var "x") (.int (-1)))]
    conditions := [.eq (.var "m") (.int (-2))] }

private theorem reciprocal_010_of_laws {𝕜 : Type} [RCLike 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi07_01_04Rule010XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReductionByReciprocalAtMinusTwo.conditions
      rubi07_01_04Rule010XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReductionByReciprocalAtMinusTwo.body rubi07_01_04Rule010XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReductionByReciprocalAtMinusTwo.result rubi07_01_04Rule010XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReductionByReciprocalAtMinusTwo.integrals rubi07_01_04Rule010XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReductionByReciprocalAtMinusTwo.substs := by
  refine substitutionHoldsForAllExponents_reciprocal K (.inl rfl) fun env hc v hF => ?_
  have hm : env "m" = -2 := by
    simpa [evalWithPowers] using (hc _ (List.mem_singleton_self _)).2.2
  have hv := (K.nonzero_of_scaled_variable_power (by decide) (by decide) hF.1.1).2
  have hx := EqualValues.reciprocal_variable (env := env) (x := "x") K hv
  refine ⟨hv, ?_⟩
  exact (.mul_right (.scaled_square_weight_of_reciprocal K (by decide) (by decide) hm (.app2 .root (.app2 .add (.var (n := "d") (by simp [(by decide : "d" ≠ "x")])) (.app2 .mul (.var (n := "e") (by simp [(by decide : "e" ≠ "x")])) (.pow hx (.int (2)) (fun h => h)))) (.int (2))))
    (.pow (.app2 .add (.var (n := "a") (by simp [(by decide : "a" ≠ "x")])) (.app2 .mul (.var (n := "b") (by simp [(by decide : "b" ≠ "x")])) (.app1 .arcsinh (.app2 .mul (.var (n := "c") (by simp [(by decide : "c" ≠ "x")])) hx)))) (.var (n := "n") (by simp [(by decide : "n" ≠ "x")])) (fun h => h)))

theorem rubi07_01_04Rule010XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReductionByReciprocalAtMinusTwo_holds_real :
    rubi07_01_04Rule010XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReductionByReciprocalAtMinusTwo.HoldsForAllExponents .real := reciprocal_010_of_laws InterpretationLaws.real.pow

theorem rubi07_01_04Rule010XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReductionByReciprocalAtMinusTwo_holds_complex :
    rubi07_01_04Rule010XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReductionByReciprocalAtMinusTwo.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| reciprocal_010_of_laws InterpretationLaws.complex.pow

end OSR.Rubi
