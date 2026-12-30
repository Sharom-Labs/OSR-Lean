module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_01_04.StatedRules001To023WithPowersOfLinearInArccosOrArcsin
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
def rubi05_01_04Rule019XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReductionByReciprocalAtMinusTwo : CalculusRule :=
  { rubi05_01_04Rule019XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReduction with
    id := rubi05_01_04Rule019XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReduction.id ++ "ByReciprocalAtMinusTwo"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.1 Inverse sine/5.1.4 (f x)^m (d+e x^2)^p (a+b arcsin(c x))^n.m:19"
    shape := .antiderivSubst
    result := .app2 .mul (.int (-1)) (.var "I1")
    integrals := [("I1",
      (.app2 .mul (.app2 .mul (.pow (.var "f") (.int (-2))) (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.pow (.var "x") (.int (-1))) (.int 2)))) (.int 2))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .mul (.var "c") (.pow (.var "x") (.int (-1))))))) (.var "n"))))]
    substs := [("I1", .pow (.var "x") (.int (-1)))]
    conditions := [.eq (.var "m") (.int (-2))] }

private theorem reciprocal_019_of_laws {𝕜 : Type} [RCLike 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi05_01_04Rule019XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReductionByReciprocalAtMinusTwo.conditions
      rubi05_01_04Rule019XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReductionByReciprocalAtMinusTwo.body rubi05_01_04Rule019XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReductionByReciprocalAtMinusTwo.result rubi05_01_04Rule019XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReductionByReciprocalAtMinusTwo.integrals rubi05_01_04Rule019XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReductionByReciprocalAtMinusTwo.substs := by
  refine substitutionHoldsForAllExponents_reciprocal K (.inl rfl) fun env hc v hF => ?_
  have hm : env "m" = -2 := by
    simpa [evalWithPowers] using (hc _ (List.mem_singleton_self _)).2.2
  have hv := (K.nonzero_of_scaled_variable_power (by decide) (by decide) hF.1.1).2
  have hx := EqualValues.reciprocal_variable (env := env) (x := "x") K hv
  refine ⟨hv, ?_⟩
  exact (.mul_right (.scaled_square_weight_of_reciprocal K (by decide) (by decide) hm (.app2 .root (.app2 .add (.var (n := "d") (by simp [(by decide : "d" ≠ "x")])) (.app2 .mul (.var (n := "e") (by simp [(by decide : "e" ≠ "x")])) (.pow hx (.int 2) (fun h => h)))) (.int 2)))
    (.pow (.app2 .add (.var (n := "a") (by simp [(by decide : "a" ≠ "x")])) (.app2 .mul (.var (n := "b") (by simp [(by decide : "b" ≠ "x")])) (.app1 .arcsin (.app2 .mul (.var (n := "c") (by simp [(by decide : "c" ≠ "x")])) hx)))) (.var (n := "n") (by simp [(by decide : "n" ≠ "x")])) (fun h => h)))

theorem rubi05_01_04Rule019XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReductionByReciprocalAtMinusTwo_holds_real :
    rubi05_01_04Rule019XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReductionByReciprocalAtMinusTwo.HoldsForAllExponents .real := reciprocal_019_of_laws InterpretationLaws.real.pow

theorem rubi05_01_04Rule019XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReductionByReciprocalAtMinusTwo_holds_complex :
    rubi05_01_04Rule019XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReductionByReciprocalAtMinusTwo.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| reciprocal_019_of_laws InterpretationLaws.complex.pow

/-- Remove the inverse square of the coordinate without an `m + 2` denominator. -/
def rubi05_01_04Rule020XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReductionByReciprocalAtMinusTwo : CalculusRule :=
  { rubi05_01_04Rule020XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction with
    id := rubi05_01_04Rule020XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction.id ++ "ByReciprocalAtMinusTwo"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.1 Inverse sine/5.1.4 (f x)^m (d+e x^2)^p (a+b arcsin(c x))^n.m:20"
    shape := .antiderivSubst
    result := .app2 .mul (.int (-1)) (.var "I1")
    integrals := [("I1",
      (.app2 .mul (.app2 .mul (.pow (.var "f") (.int (-2))) (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.pow (.var "x") (.int (-1))) (.int 2)))) (.int 2))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .mul (.var "c") (.pow (.var "x") (.int (-1))))))) (.var "n"))))]
    substs := [("I1", .pow (.var "x") (.int (-1)))]
    conditions := [.eq (.var "m") (.int (-2))] }

private theorem reciprocal_020_of_laws {𝕜 : Type} [RCLike 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi05_01_04Rule020XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReductionByReciprocalAtMinusTwo.conditions
      rubi05_01_04Rule020XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReductionByReciprocalAtMinusTwo.body rubi05_01_04Rule020XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReductionByReciprocalAtMinusTwo.result rubi05_01_04Rule020XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReductionByReciprocalAtMinusTwo.integrals rubi05_01_04Rule020XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReductionByReciprocalAtMinusTwo.substs := by
  refine substitutionHoldsForAllExponents_reciprocal K (.inl rfl) fun env hc v hF => ?_
  have hm : env "m" = -2 := by
    simpa [evalWithPowers] using (hc _ (List.mem_singleton_self _)).2.2
  have hv := (K.nonzero_of_scaled_variable_power (by decide) (by decide) hF.1.1).2
  have hx := EqualValues.reciprocal_variable (env := env) (x := "x") K hv
  refine ⟨hv, ?_⟩
  exact (.mul_right (.scaled_square_weight_of_reciprocal K (by decide) (by decide) hm (.app2 .root (.app2 .add (.var (n := "d") (by simp [(by decide : "d" ≠ "x")])) (.app2 .mul (.var (n := "e") (by simp [(by decide : "e" ≠ "x")])) (.pow hx (.int 2) (fun h => h)))) (.int 2)))
    (.pow (.app2 .add (.var (n := "a") (by simp [(by decide : "a" ≠ "x")])) (.app2 .mul (.var (n := "b") (by simp [(by decide : "b" ≠ "x")])) (.app1 .arccos (.app2 .mul (.var (n := "c") (by simp [(by decide : "c" ≠ "x")])) hx)))) (.var (n := "n") (by simp [(by decide : "n" ≠ "x")])) (fun h => h)))

theorem rubi05_01_04Rule020XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReductionByReciprocalAtMinusTwo_holds_real :
    rubi05_01_04Rule020XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReductionByReciprocalAtMinusTwo.HoldsForAllExponents .real := reciprocal_020_of_laws InterpretationLaws.real.pow

theorem rubi05_01_04Rule020XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReductionByReciprocalAtMinusTwo_holds_complex :
    rubi05_01_04Rule020XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReductionByReciprocalAtMinusTwo.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| reciprocal_020_of_laws InterpretationLaws.complex.pow

end OSR.Rubi
