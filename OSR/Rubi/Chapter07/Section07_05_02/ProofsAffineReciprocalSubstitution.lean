module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_05_02.StatedRules001To032
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.AffineSubstitution

@[expose] public section

/-! # Affine substitution into reciprocal inverse hyperbolic arguments -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower

private theorem reciprocal_inverse_affine (op : UnaryOperation) {𝕜 : Type} [NontriviallyNormedField 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} {env : String → 𝕜} {v : 𝕜} :
    EqualValues I P (Function.update env "x" v) (Function.update env "x" (env "c" + env "d" * v))
      (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 op
        (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))) (.var "p"))
      (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 op
        (.pow (.var "x") (.int (-1)))))) (.var "p")) :=
  .pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.app1 _ (.pow .of_linear_substitution (.int _) (by decide)))))
    (.var rfl) (by decide)

/-- Make the affine change of variable without selecting the power by order or integrality. -/
def rubi07_05_02Rule003PowerOfLinearInArcsechOfLinearSubstitutionWithNonzeroSlope : CalculusRule :=
  { rubi07_05_02Rule003PowerOfLinearInArcsechOfLinearSubstitution with
    id := "integration.rubi07_05_02Rule003PowerOfLinearInArcsechOfLinearSubstitutionWithNonzeroSlope"
    description := "Change the reciprocal inverse hyperbolic argument by a nonzero affine slope"
    conditions := [
      .ne (.var "d") (.int 0)] }

private theorem rubi07_05_02Rule003PowerOfLinearInArcsechOfLinearSubstitutionWithNonzeroSlope_holds_of_laws {𝕜 : Type} [RCLike 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P) :
    SubstitutionHoldsForAllExponents I P rubi07_05_02Rule003PowerOfLinearInArcsechOfLinearSubstitutionWithNonzeroSlope.x rubi07_05_02Rule003PowerOfLinearInArcsechOfLinearSubstitutionWithNonzeroSlope.conditions
      rubi07_05_02Rule003PowerOfLinearInArcsechOfLinearSubstitutionWithNonzeroSlope.body rubi07_05_02Rule003PowerOfLinearInArcsechOfLinearSubstitutionWithNonzeroSlope.result rubi07_05_02Rule003PowerOfLinearInArcsechOfLinearSubstitutionWithNonzeroSlope.integrals rubi07_05_02Rule003PowerOfLinearInArcsechOfLinearSubstitutionWithNonzeroSlope.substs :=
  substitutionHoldsForAllExponents_affine K "c" "d" (fun _ hc =>
    env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 0) rfl)))
    fun _ _ _ _ => by
    exact reciprocal_inverse_affine .arccosh

theorem rubi07_05_02Rule003PowerOfLinearInArcsechOfLinearSubstitutionWithNonzeroSlope_holds_real : rubi07_05_02Rule003PowerOfLinearInArcsechOfLinearSubstitutionWithNonzeroSlope.HoldsForAllExponents .real :=
  rubi07_05_02Rule003PowerOfLinearInArcsechOfLinearSubstitutionWithNonzeroSlope_holds_of_laws PowerDerivativeLaws.real

theorem rubi07_05_02Rule003PowerOfLinearInArcsechOfLinearSubstitutionWithNonzeroSlope_holds_complex : rubi07_05_02Rule003PowerOfLinearInArcsechOfLinearSubstitutionWithNonzeroSlope.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_05_02Rule003PowerOfLinearInArcsechOfLinearSubstitutionWithNonzeroSlope_holds_of_laws PowerDerivativeLaws.complex

/-- Make the affine change of variable without selecting the power by order or integrality. -/
def rubi07_05_02Rule004PowerOfLinearInArccschOfLinearSubstitutionWithNonzeroSlope : CalculusRule :=
  { rubi07_05_02Rule004PowerOfLinearInArccschOfLinearSubstitution with
    id := "integration.rubi07_05_02Rule004PowerOfLinearInArccschOfLinearSubstitutionWithNonzeroSlope"
    description := "Change the reciprocal inverse hyperbolic argument by a nonzero affine slope"
    conditions := [
      .ne (.var "d") (.int 0)] }

private theorem rubi07_05_02Rule004PowerOfLinearInArccschOfLinearSubstitutionWithNonzeroSlope_holds_of_laws {𝕜 : Type} [RCLike 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P) :
    SubstitutionHoldsForAllExponents I P rubi07_05_02Rule004PowerOfLinearInArccschOfLinearSubstitutionWithNonzeroSlope.x rubi07_05_02Rule004PowerOfLinearInArccschOfLinearSubstitutionWithNonzeroSlope.conditions
      rubi07_05_02Rule004PowerOfLinearInArccschOfLinearSubstitutionWithNonzeroSlope.body rubi07_05_02Rule004PowerOfLinearInArccschOfLinearSubstitutionWithNonzeroSlope.result rubi07_05_02Rule004PowerOfLinearInArccschOfLinearSubstitutionWithNonzeroSlope.integrals rubi07_05_02Rule004PowerOfLinearInArccschOfLinearSubstitutionWithNonzeroSlope.substs :=
  substitutionHoldsForAllExponents_affine K "c" "d" (fun _ hc =>
    env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 0) rfl)))
    fun _ _ _ _ => by
    exact reciprocal_inverse_affine .arcsinh

theorem rubi07_05_02Rule004PowerOfLinearInArccschOfLinearSubstitutionWithNonzeroSlope_holds_real : rubi07_05_02Rule004PowerOfLinearInArccschOfLinearSubstitutionWithNonzeroSlope.HoldsForAllExponents .real :=
  rubi07_05_02Rule004PowerOfLinearInArccschOfLinearSubstitutionWithNonzeroSlope_holds_of_laws PowerDerivativeLaws.real

theorem rubi07_05_02Rule004PowerOfLinearInArccschOfLinearSubstitutionWithNonzeroSlope_holds_complex : rubi07_05_02Rule004PowerOfLinearInArccschOfLinearSubstitutionWithNonzeroSlope.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_05_02Rule004PowerOfLinearInArccschOfLinearSubstitutionWithNonzeroSlope_holds_of_laws PowerDerivativeLaws.complex

/-- Make the affine change of variable without selecting the power by order or integrality. -/
def rubi07_05_02Rule007LinearPowerTimesPowerOfLinearInArcsechOfLinearSubstitutionWithNonzeroSlope : CalculusRule :=
  { rubi07_05_02Rule007LinearPowerTimesPowerOfLinearInArcsechOfLinearSubstitution with
    id := "integration.rubi07_05_02Rule007LinearPowerTimesPowerOfLinearInArcsechOfLinearSubstitutionWithNonzeroSlope"
    description := "Change the reciprocal inverse hyperbolic argument by a nonzero affine slope"
    conditions := [
      .eq (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int 0),
      .ne (.var "d") (.int 0)] }

private theorem rubi07_05_02Rule007LinearPowerTimesPowerOfLinearInArcsechOfLinearSubstitutionWithNonzeroSlope_holds_of_laws {𝕜 : Type} [RCLike 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P) :
    SubstitutionHoldsForAllExponents I P rubi07_05_02Rule007LinearPowerTimesPowerOfLinearInArcsechOfLinearSubstitutionWithNonzeroSlope.x rubi07_05_02Rule007LinearPowerTimesPowerOfLinearInArcsechOfLinearSubstitutionWithNonzeroSlope.conditions
      rubi07_05_02Rule007LinearPowerTimesPowerOfLinearInArcsechOfLinearSubstitutionWithNonzeroSlope.body rubi07_05_02Rule007LinearPowerTimesPowerOfLinearInArcsechOfLinearSubstitutionWithNonzeroSlope.result rubi07_05_02Rule007LinearPowerTimesPowerOfLinearInArcsechOfLinearSubstitutionWithNonzeroSlope.integrals rubi07_05_02Rule007LinearPowerTimesPowerOfLinearInArcsechOfLinearSubstitutionWithNonzeroSlope.substs :=
  substitutionHoldsForAllExponents_affine K "c" "d" (fun _ hc =>
    env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 1) rfl)))
    fun env hc hd v => by
    have h := (hc _ (List.mem_of_getElem? (i := 0) rfl)).2.2
    simp only [evalWithPowers, Int.cast_neg, Int.cast_one, Int.cast_zero] at h
    have hrel : env "e" * env "d" = env "f" * env "c" := by linear_combination h
    exact .app2 _ (.pow (.proportional_linear_of_affine_substitution K hd hrel rfl rfl hd)
      (.var rfl) (by decide)) (reciprocal_inverse_affine .arccosh)

theorem rubi07_05_02Rule007LinearPowerTimesPowerOfLinearInArcsechOfLinearSubstitutionWithNonzeroSlope_holds_real : rubi07_05_02Rule007LinearPowerTimesPowerOfLinearInArcsechOfLinearSubstitutionWithNonzeroSlope.HoldsForAllExponents .real :=
  rubi07_05_02Rule007LinearPowerTimesPowerOfLinearInArcsechOfLinearSubstitutionWithNonzeroSlope_holds_of_laws PowerDerivativeLaws.real

theorem rubi07_05_02Rule007LinearPowerTimesPowerOfLinearInArcsechOfLinearSubstitutionWithNonzeroSlope_holds_complex : rubi07_05_02Rule007LinearPowerTimesPowerOfLinearInArcsechOfLinearSubstitutionWithNonzeroSlope.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_05_02Rule007LinearPowerTimesPowerOfLinearInArcsechOfLinearSubstitutionWithNonzeroSlope_holds_of_laws PowerDerivativeLaws.complex

/-- Make the affine change of variable without selecting the power by order or integrality. -/
def rubi07_05_02Rule008LinearPowerTimesPowerOfLinearInArccschOfLinearSubstitutionWithNonzeroSlope : CalculusRule :=
  { rubi07_05_02Rule008LinearPowerTimesPowerOfLinearInArccschOfLinearSubstitution with
    id := "integration.rubi07_05_02Rule008LinearPowerTimesPowerOfLinearInArccschOfLinearSubstitutionWithNonzeroSlope"
    description := "Change the reciprocal inverse hyperbolic argument by a nonzero affine slope"
    conditions := [
      .eq (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int 0),
      .ne (.var "d") (.int 0)] }

private theorem rubi07_05_02Rule008LinearPowerTimesPowerOfLinearInArccschOfLinearSubstitutionWithNonzeroSlope_holds_of_laws {𝕜 : Type} [RCLike 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P) :
    SubstitutionHoldsForAllExponents I P rubi07_05_02Rule008LinearPowerTimesPowerOfLinearInArccschOfLinearSubstitutionWithNonzeroSlope.x rubi07_05_02Rule008LinearPowerTimesPowerOfLinearInArccschOfLinearSubstitutionWithNonzeroSlope.conditions
      rubi07_05_02Rule008LinearPowerTimesPowerOfLinearInArccschOfLinearSubstitutionWithNonzeroSlope.body rubi07_05_02Rule008LinearPowerTimesPowerOfLinearInArccschOfLinearSubstitutionWithNonzeroSlope.result rubi07_05_02Rule008LinearPowerTimesPowerOfLinearInArccschOfLinearSubstitutionWithNonzeroSlope.integrals rubi07_05_02Rule008LinearPowerTimesPowerOfLinearInArccschOfLinearSubstitutionWithNonzeroSlope.substs :=
  substitutionHoldsForAllExponents_affine K "c" "d" (fun _ hc =>
    env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 1) rfl)))
    fun env hc hd v => by
    have h := (hc _ (List.mem_of_getElem? (i := 0) rfl)).2.2
    simp only [evalWithPowers, Int.cast_neg, Int.cast_one, Int.cast_zero] at h
    have hrel : env "e" * env "d" = env "f" * env "c" := by linear_combination h
    exact .app2 _ (.pow (.proportional_linear_of_affine_substitution K hd hrel rfl rfl hd)
      (.var rfl) (by decide)) (reciprocal_inverse_affine .arcsinh)

theorem rubi07_05_02Rule008LinearPowerTimesPowerOfLinearInArccschOfLinearSubstitutionWithNonzeroSlope_holds_real : rubi07_05_02Rule008LinearPowerTimesPowerOfLinearInArccschOfLinearSubstitutionWithNonzeroSlope.HoldsForAllExponents .real :=
  rubi07_05_02Rule008LinearPowerTimesPowerOfLinearInArccschOfLinearSubstitutionWithNonzeroSlope_holds_of_laws PowerDerivativeLaws.real

theorem rubi07_05_02Rule008LinearPowerTimesPowerOfLinearInArccschOfLinearSubstitutionWithNonzeroSlope_holds_complex : rubi07_05_02Rule008LinearPowerTimesPowerOfLinearInArccschOfLinearSubstitutionWithNonzeroSlope.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_05_02Rule008LinearPowerTimesPowerOfLinearInArccschOfLinearSubstitutionWithNonzeroSlope_holds_of_laws PowerDerivativeLaws.complex

/-- Make the affine change of variable without selecting the power by order or integrality. -/
def rubi07_05_02Rule013LinearPowerTimesPowerOfLinearInArcsechOfLinearSubstitutionWithNonzeroSlope : CalculusRule :=
  { rubi07_05_02Rule013LinearPowerTimesPowerOfLinearInArcsechOfLinearSubstitution with
    id := "integration.rubi07_05_02Rule013LinearPowerTimesPowerOfLinearInArcsechOfLinearSubstitutionWithNonzeroSlope"
    description := "Change the reciprocal inverse hyperbolic argument by a nonzero affine slope"
    conditions := [
      .ne (.var "d") (.int 0)] }

private theorem rubi07_05_02Rule013LinearPowerTimesPowerOfLinearInArcsechOfLinearSubstitutionWithNonzeroSlope_holds_of_laws {𝕜 : Type} [RCLike 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P) :
    SubstitutionHoldsForAllExponents I P rubi07_05_02Rule013LinearPowerTimesPowerOfLinearInArcsechOfLinearSubstitutionWithNonzeroSlope.x rubi07_05_02Rule013LinearPowerTimesPowerOfLinearInArcsechOfLinearSubstitutionWithNonzeroSlope.conditions
      rubi07_05_02Rule013LinearPowerTimesPowerOfLinearInArcsechOfLinearSubstitutionWithNonzeroSlope.body rubi07_05_02Rule013LinearPowerTimesPowerOfLinearInArcsechOfLinearSubstitutionWithNonzeroSlope.result rubi07_05_02Rule013LinearPowerTimesPowerOfLinearInArcsechOfLinearSubstitutionWithNonzeroSlope.integrals rubi07_05_02Rule013LinearPowerTimesPowerOfLinearInArcsechOfLinearSubstitutionWithNonzeroSlope.substs :=
  substitutionHoldsForAllExponents_affine K "c" "d" (fun _ hc =>
    env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 0) rfl)))
    fun _ _ hd _ => by
    exact .app2 _ (.pow (.linear_of_affine_substitution K hd) (.var rfl) (by decide)) (reciprocal_inverse_affine .arccosh)

theorem rubi07_05_02Rule013LinearPowerTimesPowerOfLinearInArcsechOfLinearSubstitutionWithNonzeroSlope_holds_real : rubi07_05_02Rule013LinearPowerTimesPowerOfLinearInArcsechOfLinearSubstitutionWithNonzeroSlope.HoldsForAllExponents .real :=
  rubi07_05_02Rule013LinearPowerTimesPowerOfLinearInArcsechOfLinearSubstitutionWithNonzeroSlope_holds_of_laws PowerDerivativeLaws.real

theorem rubi07_05_02Rule013LinearPowerTimesPowerOfLinearInArcsechOfLinearSubstitutionWithNonzeroSlope_holds_complex : rubi07_05_02Rule013LinearPowerTimesPowerOfLinearInArcsechOfLinearSubstitutionWithNonzeroSlope.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_05_02Rule013LinearPowerTimesPowerOfLinearInArcsechOfLinearSubstitutionWithNonzeroSlope_holds_of_laws PowerDerivativeLaws.complex

/-- Make the affine change of variable without selecting the power by order or integrality. -/
def rubi07_05_02Rule014LinearPowerTimesPowerOfLinearInArccschOfLinearSubstitutionWithNonzeroSlope : CalculusRule :=
  { rubi07_05_02Rule014LinearPowerTimesPowerOfLinearInArccschOfLinearSubstitution with
    id := "integration.rubi07_05_02Rule014LinearPowerTimesPowerOfLinearInArccschOfLinearSubstitutionWithNonzeroSlope"
    description := "Change the reciprocal inverse hyperbolic argument by a nonzero affine slope"
    conditions := [
      .ne (.var "d") (.int 0)] }

private theorem rubi07_05_02Rule014LinearPowerTimesPowerOfLinearInArccschOfLinearSubstitutionWithNonzeroSlope_holds_of_laws {𝕜 : Type} [RCLike 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P) :
    SubstitutionHoldsForAllExponents I P rubi07_05_02Rule014LinearPowerTimesPowerOfLinearInArccschOfLinearSubstitutionWithNonzeroSlope.x rubi07_05_02Rule014LinearPowerTimesPowerOfLinearInArccschOfLinearSubstitutionWithNonzeroSlope.conditions
      rubi07_05_02Rule014LinearPowerTimesPowerOfLinearInArccschOfLinearSubstitutionWithNonzeroSlope.body rubi07_05_02Rule014LinearPowerTimesPowerOfLinearInArccschOfLinearSubstitutionWithNonzeroSlope.result rubi07_05_02Rule014LinearPowerTimesPowerOfLinearInArccschOfLinearSubstitutionWithNonzeroSlope.integrals rubi07_05_02Rule014LinearPowerTimesPowerOfLinearInArccschOfLinearSubstitutionWithNonzeroSlope.substs :=
  substitutionHoldsForAllExponents_affine K "c" "d" (fun _ hc =>
    env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 0) rfl)))
    fun _ _ hd _ => by
    exact .app2 _ (.pow (.linear_of_affine_substitution K hd) (.var rfl) (by decide)) (reciprocal_inverse_affine .arcsinh)

theorem rubi07_05_02Rule014LinearPowerTimesPowerOfLinearInArccschOfLinearSubstitutionWithNonzeroSlope_holds_real : rubi07_05_02Rule014LinearPowerTimesPowerOfLinearInArccschOfLinearSubstitutionWithNonzeroSlope.HoldsForAllExponents .real :=
  rubi07_05_02Rule014LinearPowerTimesPowerOfLinearInArccschOfLinearSubstitutionWithNonzeroSlope_holds_of_laws PowerDerivativeLaws.real

theorem rubi07_05_02Rule014LinearPowerTimesPowerOfLinearInArccschOfLinearSubstitutionWithNonzeroSlope_holds_complex : rubi07_05_02Rule014LinearPowerTimesPowerOfLinearInArccschOfLinearSubstitutionWithNonzeroSlope.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_05_02Rule014LinearPowerTimesPowerOfLinearInArccschOfLinearSubstitutionWithNonzeroSlope_holds_of_laws PowerDerivativeLaws.complex

end OSR.Rubi
