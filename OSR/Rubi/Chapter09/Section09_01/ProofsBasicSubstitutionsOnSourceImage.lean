module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter09.Section09_01.StatedRules009To021
public import OSR.Toolkit.SourceImageDomain
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.BasicSourceImageSubstitutions

@[expose] public section

/-! The written target integral cannot be used at a stationary image lacking a target neighborhood. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The release has no target-neighborhood condition. -/
def rubi09_01Rule009FunctionOfTwoFunctionsTimesSumOfDerivativeAndFunctionSubstitutionAsPrinted : CalculusRule := { rubi09_01Rule009FunctionOfTwoFunctionsTimesSumOfDerivativeAndFunctionSubstitution with
  id := "integration.rubi09_01Rule009FunctionOfTwoFunctionsTimesSumOfDerivativeAndFunctionSubstitutionAsPrinted"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:9 Miscellaneous/9.1 Derivative integration rules.m:9"
  conditions := [] }

noncomputable def rubi09_01Rule009FunctionOfTwoFunctionsTimesSumOfDerivativeAndFunctionSubstitutionAsPrinted.heads : List HeadSemantics := [Heads.derivative]

/-- Ask for the residual domain only at images of the full source chart. -/
def rubi09_01Rule009FunctionOfTwoFunctionsTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage : CalculusRule := { rubi09_01Rule009FunctionOfTwoFunctionsTimesSumOfDerivativeAndFunctionSubstitution with
  id := "integration.rubi09_01Rule009FunctionOfTwoFunctionsTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage"
  legacyId := some "rubi:9 Miscellaneous/9.1 Derivative integration rules:7"
  conditions := [sourceImageDomain "x" "u" rubi09_01Rule009FunctionOfTwoFunctionsTimesSumOfDerivativeAndFunctionSubstitution.body (.app2 .mul (.fn "f" (.args [.var "x"])) (.fn "g" (.args [.var "x"])))] }

noncomputable def rubi09_01Rule009FunctionOfTwoFunctionsTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage.heads : List HeadSemantics := [Heads.derivative, Heads.definedNear]

/-- Let `a = 1` and `f = g = 0`, and let `u` be defined only at `0`. At `x = 0` the
source is defined on an entire neighborhood, but the written residual has no
target neighborhood at `0`. No branch cut is involved. -/
theorem rubi09_01Rule009FunctionOfTwoFunctionsTimesSumOfDerivativeAndFunctionSubstitutionAsPrinted_not_holds_real :
    ¬ rubi09_01Rule009FunctionOfTwoFunctionsTimesSumOfDerivativeAndFunctionSubstitutionAsPrinted.HoldsForAllExponentsWithHeads rubi09_01Rule009FunctionOfTwoFunctionsTimesSumOfDerivativeAndFunctionSubstitutionAsPrinted.heads .real :=
  unguardedProductCoordinate_not_holds_real

theorem rubi09_01Rule009FunctionOfTwoFunctionsTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage_holds_real :
    rubi09_01Rule009FunctionOfTwoFunctionsTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage.HoldsForAllExponentsWithHeads rubi09_01Rule009FunctionOfTwoFunctionsTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi09_01Rule009FunctionOfTwoFunctionsTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage.heads, Heads.derivative, Heads.definedNear], fun E hE =>
    InterpretationLaws.substitution_holds_for_function_mul_function_on_source_image (.realWithHeads E)
      (derivativeHeadHasItsMeaning_real (by simp [rubi09_01Rule009FunctionOfTwoFunctionsTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage.heads]) hE)
      (definedNearHeadHasItsMeaning_real (by simp [rubi09_01Rule009FunctionOfTwoFunctionsTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage.heads]) hE)⟩

/-- Let `a = 1` and `f = g = 0`, and let `u` be defined only at `0`. At `x = 0` the
source is defined on an entire neighborhood, but the written residual has no
target neighborhood at `0`. No branch cut is involved. -/
theorem rubi09_01Rule009FunctionOfTwoFunctionsTimesSumOfDerivativeAndFunctionSubstitutionAsPrinted_not_holds_complex :
    ¬ rubi09_01Rule009FunctionOfTwoFunctionsTimesSumOfDerivativeAndFunctionSubstitutionAsPrinted.HoldsForAllExponentsWithHeads rubi09_01Rule009FunctionOfTwoFunctionsTimesSumOfDerivativeAndFunctionSubstitutionAsPrinted.heads .complex :=
  unguardedProductCoordinate_not_holds_complex

theorem rubi09_01Rule009FunctionOfTwoFunctionsTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage_holds_complex :
    rubi09_01Rule009FunctionOfTwoFunctionsTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage.HoldsForAllExponentsWithHeads rubi09_01Rule009FunctionOfTwoFunctionsTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage.heads .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi09_01Rule009FunctionOfTwoFunctionsTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage.heads, Heads.derivative, Heads.definedNear], fun E hE =>
    InterpretationLaws.substitution_holds_for_function_mul_function_on_source_image (.complexWithHeads E)
      (derivativeHeadHasItsMeaning_complex (by simp [rubi09_01Rule009FunctionOfTwoFunctionsTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage.heads]) hE)
      (definedNearHeadHasItsMeaning_complex (by simp [rubi09_01Rule009FunctionOfTwoFunctionsTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage.heads]) hE)⟩

def releaseBasicSourceImageRules : List CalculusRule := [
  rubi09_01Rule009FunctionOfTwoFunctionsTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage]

private theorem releaseBasicSourceImageRules_sample {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
    (hI : I.ext = sourceImageSample 𝕜) : ∀ r ∈ releaseBasicSourceImageRules,
      (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P sourceImageSampleEnv c) ∧
      DefinedWithPowers I P sourceImageSampleEnv r.body := by
  have hN : ∀ᶠ v : 𝕜 in 𝓝 1, 0 < RCLike.re v ∨ v = -2 :=
    (RCLike.continuous_re.continuousAt.eventually (lt_mem_nhds (by simp))).mono fun _ hv => Or.inl hv
  intro r hr
  simp only [releaseBasicSourceImageRules, List.mem_cons, List.not_mem_nil, or_false] at hr
  subst r
  simp only [rubi09_01Rule009FunctionOfTwoFunctionsTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage,
    rubi09_01Rule009FunctionOfTwoFunctionsTimesSumOfDerivativeAndFunctionSubstitution, sourceImageDomain,
    List.mem_cons, List.not_mem_nil, or_false, forall_eq, forall_eq_or_imp]
  read_rule
  simp [hI, sourceImageSampleEnv, sourceImageSample, HeadInterpretation.ofList, lookupMeaning,
    Heads.definedNearMeaning, Heads.derivativeMeaning, differentiableAt_const, hN]

/-- The source is defined at `x = 0` with constant inner functions taking the value `1`. -/
theorem releaseBasicSourceImageRules_instance_real : ∀ r ∈ releaseBasicSourceImageRules,
    let E := sourceImageSample ℝ
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P sourceImageSampleEnv c) ∧
      DefinedWithPowers I P sourceImageSampleEnv r.body :=
  releaseBasicSourceImageRules_sample rfl

/-- The source is defined at `x = 0` with constant inner functions taking the value `1`. -/
theorem releaseBasicSourceImageRules_instance_complex : ∀ r ∈ releaseBasicSourceImageRules,
    let E := sourceImageSample ℂ
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P sourceImageSampleEnv c) ∧
      DefinedWithPowers I P sourceImageSampleEnv r.body :=
  releaseBasicSourceImageRules_sample rfl

end OSR.Rubi
