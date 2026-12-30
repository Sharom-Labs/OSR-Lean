module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter09.Section09_01.StatedRules009To021
public import OSR.Toolkit.SourceImageDomain
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Rubi.Chapter09.Section09_02Version4_16.SourceImageSubstitutions
import OSR.Toolkit.StationaryPoweredSubstitution

@[expose] public section

/-! At a stationary power substitution, a defined source need not have an open target chart. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Restore the written balance without assuming a target neighborhood or a nonzero divisor. -/
def rubi09_01Rule012FunctionOfProductOfFunctionPowerAndFunctionTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitutionAsPrinted : CalculusRule := { rubi09_01Rule012FunctionOfProductOfFunctionPowerAndFunctionTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitution with
  id := "integration.rubi09_01Rule012FunctionOfProductOfFunctionPowerAndFunctionTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitutionAsPrinted"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:9 Miscellaneous/9.1 Derivative integration rules.m:12"
  conditions := [.eq (.var "a") (.app2 .mul (.var "b") (.app2 .add (.var "p") (.int 1)))] }

noncomputable def rubi09_01Rule012FunctionOfProductOfFunctionPowerAndFunctionTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitutionAsPrinted.heads : List HeadSemantics := [Heads.derivative]

/-- At `x = 0`, `a = b = 1`, `p = q = 0`, `f = g = 1`, and `u`
defined only at `1`, the source has a value everywhere but the written
residual has no target neighborhood. This is not a branch cut. -/
theorem rubi09_01Rule012FunctionOfProductOfFunctionPowerAndFunctionTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitutionAsPrinted_not_holds_real :
    ¬ rubi09_01Rule012FunctionOfProductOfFunctionPowerAndFunctionTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitutionAsPrinted.HoldsForAllExponentsWithHeads rubi09_01Rule012FunctionOfProductOfFunctionPowerAndFunctionTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitutionAsPrinted.heads .real :=
  unguardedLeftPoweredCoordinate_not_holds_real

/-- At `x = 0`, `a = b = 1`, `p = q = 0`, `f = g = 1`, and `u`
defined only at `1`, the source has a value everywhere but the written
residual has no target neighborhood. This is not a branch cut. -/
theorem rubi09_01Rule012FunctionOfProductOfFunctionPowerAndFunctionTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitutionAsPrinted_not_holds_complex :
    ¬ rubi09_01Rule012FunctionOfProductOfFunctionPowerAndFunctionTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitutionAsPrinted.HoldsForAllExponentsWithHeads rubi09_01Rule012FunctionOfProductOfFunctionPowerAndFunctionTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitutionAsPrinted.heads .complex :=
  unguardedLeftPoweredCoordinate_not_holds_complex

/-- Require only the target neighborhoods reached by the written source. -/
def rubi09_01Rule012FunctionOfProductOfFunctionPowerAndFunctionTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage : CalculusRule := { rubi09_01Rule012FunctionOfProductOfFunctionPowerAndFunctionTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitution with
  id := "integration.rubi09_01Rule012FunctionOfProductOfFunctionPowerAndFunctionTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage"
  legacyId := some "rubi:9 Miscellaneous/9.1 Derivative integration rules:8"
  conditions := [.eq (.var "a") (.app2 .mul (.var "b") (.app2 .add (.var "p") (.int 1))),
    sourceImageDomain "x" "u" rubi09_01Rule012FunctionOfProductOfFunctionPowerAndFunctionTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitution.body (.app2 .mul (.pow (.fn "f" (.args [(.var "x")])) (.app2 .add (.var "p") (.int 1))) (.fn "g" (.args [(.var "x")])))] }

noncomputable def rubi09_01Rule012FunctionOfProductOfFunctionPowerAndFunctionTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage.heads : List HeadSemantics := [Heads.derivative, Heads.definedNear]

theorem rubi09_01Rule012FunctionOfProductOfFunctionPowerAndFunctionTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage_holds_real :
    rubi09_01Rule012FunctionOfProductOfFunctionPowerAndFunctionTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage.HoldsForAllExponentsWithHeads rubi09_01Rule012FunctionOfProductOfFunctionPowerAndFunctionTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi09_01Rule012FunctionOfProductOfFunctionPowerAndFunctionTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage.heads, Heads.derivative, Heads.definedNear], fun E hE =>
    InterpretationLaws.substitution_holds_for_function_pow_mul_function_on_source_image (.realWithHeads E)
      (derivativeHeadHasItsMeaning_real (by simp [rubi09_01Rule012FunctionOfProductOfFunctionPowerAndFunctionTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage.heads]) hE)
      (definedNearHeadHasItsMeaning_real (by simp [rubi09_01Rule012FunctionOfProductOfFunctionPowerAndFunctionTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage.heads]) hE)⟩

theorem rubi09_01Rule012FunctionOfProductOfFunctionPowerAndFunctionTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage_holds_complex :
    rubi09_01Rule012FunctionOfProductOfFunctionPowerAndFunctionTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage.HoldsForAllExponentsWithHeads rubi09_01Rule012FunctionOfProductOfFunctionPowerAndFunctionTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage.heads .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi09_01Rule012FunctionOfProductOfFunctionPowerAndFunctionTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage.heads, Heads.derivative, Heads.definedNear], fun E hE =>
    InterpretationLaws.substitution_holds_for_function_pow_mul_function_on_source_image (.complexWithHeads E)
      (derivativeHeadHasItsMeaning_complex (by simp [rubi09_01Rule012FunctionOfProductOfFunctionPowerAndFunctionTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage.heads]) hE)
      (definedNearHeadHasItsMeaning_complex (by simp [rubi09_01Rule012FunctionOfProductOfFunctionPowerAndFunctionTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage.heads]) hE)⟩

private theorem powered_release_source_sample {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
    (K : PowerDerivativeLaws I P) (hI : I.ext = sourceImageSample 𝕜)
    (h0 : P.powDefined 1 0) (h1 : P.powDefined 1 1) :
    (∀ c ∈ rubi09_01Rule012FunctionOfProductOfFunctionPowerAndFunctionTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage.conditions, ConditionHoldsWithPowers I P sourceImageSampleEnv c) ∧
      DefinedWithPowers I P sourceImageSampleEnv rubi09_01Rule012FunctionOfProductOfFunctionPowerAndFunctionTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage.body := by
  have hp0 : P.pow 1 0 = 1 := by simpa using K.pow_int (1 : 𝕜) 0
  have hN : ∀ᶠ v : 𝕜 in 𝓝 1, 0 < RCLike.re v ∨ v = -2 :=
    (RCLike.continuous_re.continuousAt.eventually (lt_mem_nhds (by simp))).mono fun _ hv => Or.inl hv
  simp only [rubi09_01Rule012FunctionOfProductOfFunctionPowerAndFunctionTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage, rubi09_01Rule012FunctionOfProductOfFunctionPowerAndFunctionTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitution, sourceImageDomain,
    List.mem_cons, List.not_mem_nil, or_false, forall_eq, forall_eq_or_imp]
  read_rule
  simp [hI, sourceImageSampleEnv, sourceImageSample, HeadInterpretation.ofList, lookupMeaning,
    Heads.definedNearMeaning, Heads.derivativeMeaning, K.pow_one, hp0, h0, h1, differentiableAt_const, hN]

/-- At `x = 0` with `f=g=1` and `p=0`, the target lies inside the open positive-real-part chart. -/
theorem rubi09_01Rule012FunctionOfProductOfFunctionPowerAndFunctionTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage_instance_real :
    let E := sourceImageSample ℝ
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    (∀ c ∈ rubi09_01Rule012FunctionOfProductOfFunctionPowerAndFunctionTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage.conditions, ConditionHoldsWithPowers I P sourceImageSampleEnv c) ∧
      DefinedWithPowers I P sourceImageSampleEnv rubi09_01Rule012FunctionOfProductOfFunctionPowerAndFunctionTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage.body :=
  powered_release_source_sample (PowerDerivativeLaws.realWithHeads _) rfl (Or.inl (by norm_num)) (Or.inl (by norm_num))

/-- At `x = 0` with `f=g=1` and `p=0`, the target lies inside the open positive-real-part chart. -/
theorem rubi09_01Rule012FunctionOfProductOfFunctionPowerAndFunctionTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage_instance_complex :
    let E := sourceImageSample ℂ
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    (∀ c ∈ rubi09_01Rule012FunctionOfProductOfFunctionPowerAndFunctionTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage.conditions, ConditionHoldsWithPowers I P sourceImageSampleEnv c) ∧
      DefinedWithPowers I P sourceImageSampleEnv rubi09_01Rule012FunctionOfProductOfFunctionPowerAndFunctionTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage.body :=
  powered_release_source_sample (PowerDerivativeLaws.complexWithHeads _) rfl (Or.inl (Complex.one_mem_slitPlane)) (Or.inl (Complex.one_mem_slitPlane))

end OSR.Rubi
