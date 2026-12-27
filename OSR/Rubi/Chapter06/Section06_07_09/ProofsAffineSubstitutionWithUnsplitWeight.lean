module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Semantics
public import OSR.Rubi.Chapter06.Section06_07_09.StatedRules051To096WithHyperbolicFunctionsOfOtherArguments
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.RealRule

@[expose] public section

/-! # Affine substitution without splitting the weight’s base -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower

/-- Substitute the affine argument, keeping its inverse substitution inside the weight. -/
def rubi06_07_09Rule082LinearPowerTimesPowerOfSinhOfBinomialInLinearSubstitutionWithUnsplitWeight : CalculusRule := { rubi06_07_09Rule082LinearPowerTimesPowerOfSinhOfBinomialInLinearSubstitution with
  id := "integration.rubi06_07_09Rule082LinearPowerTimesPowerOfSinhOfBinomialInLinearSubstitutionWithUnsplitWeight"
  conditions := [.ne (.var "d") (.int 0)]
  result := .app2 .mul (.pow (.var "d") (.int (-1))) (.var "I1")
  integrals := [("I1", .app2 .mul
    (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f")
      (.app2 .mul (.app2 .add (.var "x") (.app2 .mul (.int (-1)) (.var "c"))) (.pow (.var "d") (.int (-1)))))) (.var "m"))
    (.pow (.app1 .sinh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.var "p")))] }

/-- Substitute the affine argument, keeping its inverse substitution inside the weight. -/
def rubi06_07_09Rule083LinearPowerTimesPowerOfCoshOfBinomialInLinearSubstitutionWithUnsplitWeight : CalculusRule := { rubi06_07_09Rule083LinearPowerTimesPowerOfCoshOfBinomialInLinearSubstitution with
  id := "integration.rubi06_07_09Rule083LinearPowerTimesPowerOfCoshOfBinomialInLinearSubstitutionWithUnsplitWeight"
  conditions := [.ne (.var "d") (.int 0)]
  result := .app2 .mul (.pow (.var "d") (.int (-1))) (.var "I1")
  integrals := [("I1", .app2 .mul
    (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f")
      (.app2 .mul (.app2 .add (.var "x") (.app2 .mul (.int (-1)) (.var "c"))) (.pow (.var "d") (.int (-1)))))) (.var "m"))
    (.pow (.app1 .cosh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.var "p")))] }

private theorem affine_hyperbolic_substitutions {𝕜 : Type} [RCLike 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P) :
    (SubstitutionHoldsForAllExponents I P "x" rubi06_07_09Rule082LinearPowerTimesPowerOfSinhOfBinomialInLinearSubstitutionWithUnsplitWeight.conditions
      rubi06_07_09Rule082LinearPowerTimesPowerOfSinhOfBinomialInLinearSubstitutionWithUnsplitWeight.body rubi06_07_09Rule082LinearPowerTimesPowerOfSinhOfBinomialInLinearSubstitutionWithUnsplitWeight.result rubi06_07_09Rule082LinearPowerTimesPowerOfSinhOfBinomialInLinearSubstitutionWithUnsplitWeight.integrals rubi06_07_09Rule082LinearPowerTimesPowerOfSinhOfBinomialInLinearSubstitutionWithUnsplitWeight.substs) ∧
    (SubstitutionHoldsForAllExponents I P "x" rubi06_07_09Rule083LinearPowerTimesPowerOfCoshOfBinomialInLinearSubstitutionWithUnsplitWeight.conditions
      rubi06_07_09Rule083LinearPowerTimesPowerOfCoshOfBinomialInLinearSubstitutionWithUnsplitWeight.body rubi06_07_09Rule083LinearPowerTimesPowerOfCoshOfBinomialInLinearSubstitutionWithUnsplitWeight.result rubi06_07_09Rule083LinearPowerTimesPowerOfCoshOfBinomialInLinearSubstitutionWithUnsplitWeight.integrals rubi06_07_09Rule083LinearPowerTimesPowerOfCoshOfBinomialInLinearSubstitutionWithUnsplitWeight.substs) := by
  constructor <;>
  · refine substitutionHoldsForAllExponents_of_constant_factor (by decide) fun env hc => ?_
    have hd : env "d" ≠ 0 := by
      simpa [evalWithPowers] using (hc (.ne (.var "d") (.int 0)) (by simp [rubi06_07_09Rule082LinearPowerTimesPowerOfSinhOfBinomialInLinearSubstitutionWithUnsplitWeight, rubi06_07_09Rule083LinearPowerTimesPowerOfCoshOfBinomialInLinearSubstitutionWithUnsplitWeight])).2.2
    refine ⟨(env "d")⁻¹, fun x => env "c" + env "d" * x, fun x hF => ?_⟩
    have hD (env' : String → 𝕜) (he : AssignmentsAgreeExceptAt env env' "x" "I1") : env' "d" = env "d" :=
      he "d" (by decide) (by decide)
    simp [rubi06_07_09Rule082LinearPowerTimesPowerOfSinhOfBinomialInLinearSubstitutionWithUnsplitWeight, rubi06_07_09Rule083LinearPowerTimesPowerOfCoshOfBinomialInLinearSubstitutionWithUnsplitWeight, rubi06_07_09Rule082LinearPowerTimesPowerOfSinhOfBinomialInLinearSubstitution, rubi06_07_09Rule083LinearPowerTimesPowerOfCoshOfBinomialInLinearSubstitution, DefinedWithPowers, evalWithPowers, K.pow_neg_one, hD] at hF ⊢
    rw [show (env "d" * x) * (env "d")⁻¹ = x by field_simp]
    refine ⟨?_, ⟨⟨.inl hd, hF.1⟩, hF.2⟩, env "d", ?_, hd, ?_⟩
    · intro env' he _
      exact by rw [hD env' he]; exact ⟨.inl hd, rfl⟩
    · change HasStrictDerivAt (fun y : 𝕜 => env "d" * y) (env "d") x
      simpa only [id_eq, mul_one] using (hasStrictDerivAt_id x).const_mul (env "d")
    · field_simp

theorem rubi06_07_09Rule082LinearPowerTimesPowerOfSinhOfBinomialInLinearSubstitutionWithUnsplitWeight_holds_real :
    rubi06_07_09Rule082LinearPowerTimesPowerOfSinhOfBinomialInLinearSubstitutionWithUnsplitWeight.HoldsForAllExponents .real :=
  (affine_hyperbolic_substitutions PowerDerivativeLaws.real).1

theorem rubi06_07_09Rule082LinearPowerTimesPowerOfSinhOfBinomialInLinearSubstitutionWithUnsplitWeight_holds_complex :
    rubi06_07_09Rule082LinearPowerTimesPowerOfSinhOfBinomialInLinearSubstitutionWithUnsplitWeight.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  (affine_hyperbolic_substitutions PowerDerivativeLaws.complex).1

theorem rubi06_07_09Rule083LinearPowerTimesPowerOfCoshOfBinomialInLinearSubstitutionWithUnsplitWeight_holds_real :
    rubi06_07_09Rule083LinearPowerTimesPowerOfCoshOfBinomialInLinearSubstitutionWithUnsplitWeight.HoldsForAllExponents .real :=
  (affine_hyperbolic_substitutions PowerDerivativeLaws.real).2

theorem rubi06_07_09Rule083LinearPowerTimesPowerOfCoshOfBinomialInLinearSubstitutionWithUnsplitWeight_holds_complex :
    rubi06_07_09Rule083LinearPowerTimesPowerOfCoshOfBinomialInLinearSubstitutionWithUnsplitWeight.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  (affine_hyperbolic_substitutions PowerDerivativeLaws.complex).2

end OSR.Rubi
