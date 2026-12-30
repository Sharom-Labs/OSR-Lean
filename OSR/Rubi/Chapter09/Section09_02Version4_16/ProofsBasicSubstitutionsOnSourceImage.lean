module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter09.Section09_02Version4_16.StatedVersion4_16Rules001To018
public import OSR.Toolkit.SourceImageDomain
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.BasicSourceImageSubstitutions

@[expose] public section

/-! The written target integral cannot be used at a stationary image lacking a target neighborhood. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The release has no target-neighborhood condition. -/
def rubi09_02Version4_16Rule008CompositeFunctionTimesDerivativeSubstitutionAsPrinted : CalculusRule := { rubi09_02Version4_16Rule008CompositeFunctionTimesDerivativeSubstitution with
  id := "integration.rubi09_02Version4_16Rule008CompositeFunctionTimesDerivativeSubstitutionAsPrinted"
  legacyId := some "rubi:9 Miscellaneous/9.2 Derivative integration rules:8"
  conditions := [] }

noncomputable def rubi09_02Version4_16Rule008CompositeFunctionTimesDerivativeSubstitutionAsPrinted.heads : List HeadSemantics := [Heads.derivative]

/-- Ask for the residual domain only at images of the full source chart. -/
def rubi09_02Version4_16Rule008CompositeFunctionTimesDerivativeSubstitutionOnSourceImage : CalculusRule := { rubi09_02Version4_16Rule008CompositeFunctionTimesDerivativeSubstitution with
  id := "integration.rubi09_02Version4_16Rule008CompositeFunctionTimesDerivativeSubstitutionOnSourceImage"
  legacyId := some "rubi:9 Miscellaneous/9.2 Derivative integration rules:8"
  conditions := [sourceImageDomain "x" "u" rubi09_02Version4_16Rule008CompositeFunctionTimesDerivativeSubstitution.body (.fn "g" (.args [.var "x"]))] }

noncomputable def rubi09_02Version4_16Rule008CompositeFunctionTimesDerivativeSubstitutionOnSourceImage.heads : List HeadSemantics := [Heads.derivative, Heads.definedNear]

/-- Let `g = 0`, and let `u` be defined only at `0`. At `x = 0` the
source is defined on an entire neighborhood, but the written residual has no
target neighborhood at `0`. No branch cut is involved. -/
theorem rubi09_02Version4_16Rule008CompositeFunctionTimesDerivativeSubstitutionAsPrinted_not_holds_real :
    ¬ rubi09_02Version4_16Rule008CompositeFunctionTimesDerivativeSubstitutionAsPrinted.HoldsForAllExponentsWithHeads rubi09_02Version4_16Rule008CompositeFunctionTimesDerivativeSubstitutionAsPrinted.heads .real :=
  unguardedSingleCoordinate_not_holds_real

theorem rubi09_02Version4_16Rule008CompositeFunctionTimesDerivativeSubstitutionOnSourceImage_holds_real :
    rubi09_02Version4_16Rule008CompositeFunctionTimesDerivativeSubstitutionOnSourceImage.HoldsForAllExponentsWithHeads rubi09_02Version4_16Rule008CompositeFunctionTimesDerivativeSubstitutionOnSourceImage.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi09_02Version4_16Rule008CompositeFunctionTimesDerivativeSubstitutionOnSourceImage.heads, Heads.derivative, Heads.definedNear], fun E hE =>
    InterpretationLaws.substitution_holds_for_unknown_function_on_source_image (.realWithHeads E)
      (derivativeHeadHasItsMeaning_real (by simp [rubi09_02Version4_16Rule008CompositeFunctionTimesDerivativeSubstitutionOnSourceImage.heads]) hE)
      (definedNearHeadHasItsMeaning_real (by simp [rubi09_02Version4_16Rule008CompositeFunctionTimesDerivativeSubstitutionOnSourceImage.heads]) hE)⟩

/-- Let `g = 0`, and let `u` be defined only at `0`. At `x = 0` the
source is defined on an entire neighborhood, but the written residual has no
target neighborhood at `0`. No branch cut is involved. -/
theorem rubi09_02Version4_16Rule008CompositeFunctionTimesDerivativeSubstitutionAsPrinted_not_holds_complex :
    ¬ rubi09_02Version4_16Rule008CompositeFunctionTimesDerivativeSubstitutionAsPrinted.HoldsForAllExponentsWithHeads rubi09_02Version4_16Rule008CompositeFunctionTimesDerivativeSubstitutionAsPrinted.heads .complex :=
  unguardedSingleCoordinate_not_holds_complex

theorem rubi09_02Version4_16Rule008CompositeFunctionTimesDerivativeSubstitutionOnSourceImage_holds_complex :
    rubi09_02Version4_16Rule008CompositeFunctionTimesDerivativeSubstitutionOnSourceImage.HoldsForAllExponentsWithHeads rubi09_02Version4_16Rule008CompositeFunctionTimesDerivativeSubstitutionOnSourceImage.heads .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi09_02Version4_16Rule008CompositeFunctionTimesDerivativeSubstitutionOnSourceImage.heads, Heads.derivative, Heads.definedNear], fun E hE =>
    InterpretationLaws.substitution_holds_for_unknown_function_on_source_image (.complexWithHeads E)
      (derivativeHeadHasItsMeaning_complex (by simp [rubi09_02Version4_16Rule008CompositeFunctionTimesDerivativeSubstitutionOnSourceImage.heads]) hE)
      (definedNearHeadHasItsMeaning_complex (by simp [rubi09_02Version4_16Rule008CompositeFunctionTimesDerivativeSubstitutionOnSourceImage.heads]) hE)⟩

/-- The release has no target-neighborhood condition. -/
def rubi09_02Version4_16Rule009FunctionOfTwoFunctionsTimesSumOfDerivativeAndFunctionSubstitutionAsPrinted : CalculusRule := { rubi09_02Version4_16Rule009FunctionOfTwoFunctionsTimesSumOfDerivativeAndFunctionSubstitution with
  id := "integration.rubi09_02Version4_16Rule009FunctionOfTwoFunctionsTimesSumOfDerivativeAndFunctionSubstitutionAsPrinted"
  legacyId := some "rubi:9 Miscellaneous/9.2 Derivative integration rules:9"
  conditions := [] }

noncomputable def rubi09_02Version4_16Rule009FunctionOfTwoFunctionsTimesSumOfDerivativeAndFunctionSubstitutionAsPrinted.heads : List HeadSemantics := [Heads.derivative]

/-- Ask for the residual domain only at images of the full source chart. -/
def rubi09_02Version4_16Rule009FunctionOfTwoFunctionsTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage : CalculusRule := { rubi09_02Version4_16Rule009FunctionOfTwoFunctionsTimesSumOfDerivativeAndFunctionSubstitution with
  id := "integration.rubi09_02Version4_16Rule009FunctionOfTwoFunctionsTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage"
  legacyId := some "rubi:9 Miscellaneous/9.2 Derivative integration rules:9"
  conditions := [sourceImageDomain "x" "u" rubi09_02Version4_16Rule009FunctionOfTwoFunctionsTimesSumOfDerivativeAndFunctionSubstitution.body (.app2 .mul (.fn "f" (.args [.var "x"])) (.fn "g" (.args [.var "x"])))] }

noncomputable def rubi09_02Version4_16Rule009FunctionOfTwoFunctionsTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage.heads : List HeadSemantics := [Heads.derivative, Heads.definedNear]

/-- Let `a = 1` and `f = g = 0`, and let `u` be defined only at `0`. At `x = 0` the
source is defined on an entire neighborhood, but the written residual has no
target neighborhood at `0`. No branch cut is involved. -/
theorem rubi09_02Version4_16Rule009FunctionOfTwoFunctionsTimesSumOfDerivativeAndFunctionSubstitutionAsPrinted_not_holds_real :
    ¬ rubi09_02Version4_16Rule009FunctionOfTwoFunctionsTimesSumOfDerivativeAndFunctionSubstitutionAsPrinted.HoldsForAllExponentsWithHeads rubi09_02Version4_16Rule009FunctionOfTwoFunctionsTimesSumOfDerivativeAndFunctionSubstitutionAsPrinted.heads .real :=
  unguardedProductCoordinate_not_holds_real

theorem rubi09_02Version4_16Rule009FunctionOfTwoFunctionsTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage_holds_real :
    rubi09_02Version4_16Rule009FunctionOfTwoFunctionsTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage.HoldsForAllExponentsWithHeads rubi09_02Version4_16Rule009FunctionOfTwoFunctionsTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi09_02Version4_16Rule009FunctionOfTwoFunctionsTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage.heads, Heads.derivative, Heads.definedNear], fun E hE =>
    InterpretationLaws.substitution_holds_for_function_mul_function_on_source_image (.realWithHeads E)
      (derivativeHeadHasItsMeaning_real (by simp [rubi09_02Version4_16Rule009FunctionOfTwoFunctionsTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage.heads]) hE)
      (definedNearHeadHasItsMeaning_real (by simp [rubi09_02Version4_16Rule009FunctionOfTwoFunctionsTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage.heads]) hE)⟩

/-- Let `a = 1` and `f = g = 0`, and let `u` be defined only at `0`. At `x = 0` the
source is defined on an entire neighborhood, but the written residual has no
target neighborhood at `0`. No branch cut is involved. -/
theorem rubi09_02Version4_16Rule009FunctionOfTwoFunctionsTimesSumOfDerivativeAndFunctionSubstitutionAsPrinted_not_holds_complex :
    ¬ rubi09_02Version4_16Rule009FunctionOfTwoFunctionsTimesSumOfDerivativeAndFunctionSubstitutionAsPrinted.HoldsForAllExponentsWithHeads rubi09_02Version4_16Rule009FunctionOfTwoFunctionsTimesSumOfDerivativeAndFunctionSubstitutionAsPrinted.heads .complex :=
  unguardedProductCoordinate_not_holds_complex

theorem rubi09_02Version4_16Rule009FunctionOfTwoFunctionsTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage_holds_complex :
    rubi09_02Version4_16Rule009FunctionOfTwoFunctionsTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage.HoldsForAllExponentsWithHeads rubi09_02Version4_16Rule009FunctionOfTwoFunctionsTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage.heads .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi09_02Version4_16Rule009FunctionOfTwoFunctionsTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage.heads, Heads.derivative, Heads.definedNear], fun E hE =>
    InterpretationLaws.substitution_holds_for_function_mul_function_on_source_image (.complexWithHeads E)
      (derivativeHeadHasItsMeaning_complex (by simp [rubi09_02Version4_16Rule009FunctionOfTwoFunctionsTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage.heads]) hE)
      (definedNearHeadHasItsMeaning_complex (by simp [rubi09_02Version4_16Rule009FunctionOfTwoFunctionsTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage.heads]) hE)⟩

/-- The release has no target-neighborhood condition. -/
def rubi09_02Version4_16Rule010FunctionOfTwoFunctionsTimesSumOfDerivativeAndFunctionSubstitutionAsPrinted : CalculusRule := { rubi09_02Version4_16Rule010FunctionOfTwoFunctionsTimesSumOfDerivativeAndFunctionSubstitution with
  id := "integration.rubi09_02Version4_16Rule010FunctionOfTwoFunctionsTimesSumOfDerivativeAndFunctionSubstitutionAsPrinted"
  legacyId := some "rubi:9 Miscellaneous/9.2 Derivative integration rules:10"
  conditions := [] }

noncomputable def rubi09_02Version4_16Rule010FunctionOfTwoFunctionsTimesSumOfDerivativeAndFunctionSubstitutionAsPrinted.heads : List HeadSemantics := [Heads.derivative]

/-- Ask for the residual domain only at images of the full source chart. -/
def rubi09_02Version4_16Rule010FunctionOfTwoFunctionsTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage : CalculusRule := { rubi09_02Version4_16Rule010FunctionOfTwoFunctionsTimesSumOfDerivativeAndFunctionSubstitution with
  id := "integration.rubi09_02Version4_16Rule010FunctionOfTwoFunctionsTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage"
  legacyId := some "rubi:9 Miscellaneous/9.2 Derivative integration rules:10"
  conditions := [sourceImageDomain "x" "u" rubi09_02Version4_16Rule010FunctionOfTwoFunctionsTimesSumOfDerivativeAndFunctionSubstitution.body (.app2 .mul (.fn "f" (.args [.var "x"])) (.fn "g" (.args [.var "x"])))] }

noncomputable def rubi09_02Version4_16Rule010FunctionOfTwoFunctionsTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage.heads : List HeadSemantics := [Heads.derivative, Heads.definedNear]

/-- Let `a = 1` and `f = g = 0`, and let `u` be defined only at `0`. At `x = 0` the
source is defined on an entire neighborhood, but the written residual has no
target neighborhood at `0`. No branch cut is involved. -/
theorem rubi09_02Version4_16Rule010FunctionOfTwoFunctionsTimesSumOfDerivativeAndFunctionSubstitutionAsPrinted_not_holds_real :
    ¬ rubi09_02Version4_16Rule010FunctionOfTwoFunctionsTimesSumOfDerivativeAndFunctionSubstitutionAsPrinted.HoldsForAllExponentsWithHeads rubi09_02Version4_16Rule010FunctionOfTwoFunctionsTimesSumOfDerivativeAndFunctionSubstitutionAsPrinted.heads .real :=
  unguardedProductCoordinate_not_holds_real

theorem rubi09_02Version4_16Rule010FunctionOfTwoFunctionsTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage_holds_real :
    rubi09_02Version4_16Rule010FunctionOfTwoFunctionsTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage.HoldsForAllExponentsWithHeads rubi09_02Version4_16Rule010FunctionOfTwoFunctionsTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi09_02Version4_16Rule010FunctionOfTwoFunctionsTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage.heads, Heads.derivative, Heads.definedNear], fun E hE =>
    InterpretationLaws.substitution_holds_for_function_mul_function_on_source_image (.realWithHeads E)
      (derivativeHeadHasItsMeaning_real (by simp [rubi09_02Version4_16Rule010FunctionOfTwoFunctionsTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage.heads]) hE)
      (definedNearHeadHasItsMeaning_real (by simp [rubi09_02Version4_16Rule010FunctionOfTwoFunctionsTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage.heads]) hE)⟩

/-- Let `a = 1` and `f = g = 0`, and let `u` be defined only at `0`. At `x = 0` the
source is defined on an entire neighborhood, but the written residual has no
target neighborhood at `0`. No branch cut is involved. -/
theorem rubi09_02Version4_16Rule010FunctionOfTwoFunctionsTimesSumOfDerivativeAndFunctionSubstitutionAsPrinted_not_holds_complex :
    ¬ rubi09_02Version4_16Rule010FunctionOfTwoFunctionsTimesSumOfDerivativeAndFunctionSubstitutionAsPrinted.HoldsForAllExponentsWithHeads rubi09_02Version4_16Rule010FunctionOfTwoFunctionsTimesSumOfDerivativeAndFunctionSubstitutionAsPrinted.heads .complex :=
  unguardedProductCoordinate_not_holds_complex

theorem rubi09_02Version4_16Rule010FunctionOfTwoFunctionsTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage_holds_complex :
    rubi09_02Version4_16Rule010FunctionOfTwoFunctionsTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage.HoldsForAllExponentsWithHeads rubi09_02Version4_16Rule010FunctionOfTwoFunctionsTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage.heads .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi09_02Version4_16Rule010FunctionOfTwoFunctionsTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage.heads, Heads.derivative, Heads.definedNear], fun E hE =>
    InterpretationLaws.substitution_holds_for_function_mul_function_on_source_image (.complexWithHeads E)
      (derivativeHeadHasItsMeaning_complex (by simp [rubi09_02Version4_16Rule010FunctionOfTwoFunctionsTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage.heads]) hE)
      (definedNearHeadHasItsMeaning_complex (by simp [rubi09_02Version4_16Rule010FunctionOfTwoFunctionsTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage.heads]) hE)⟩

/-- The release has no target-neighborhood condition. -/
def rubi09_02Version4_16Rule011FunctionOfTwoFunctionsTimesSumOfDerivativeAndFunctionSubstitutionAsPrinted : CalculusRule := { rubi09_02Version4_16Rule011FunctionOfTwoFunctionsTimesSumOfDerivativeAndFunctionSubstitution with
  id := "integration.rubi09_02Version4_16Rule011FunctionOfTwoFunctionsTimesSumOfDerivativeAndFunctionSubstitutionAsPrinted"
  legacyId := some "rubi:9 Miscellaneous/9.2 Derivative integration rules:11"
  conditions := [] }

noncomputable def rubi09_02Version4_16Rule011FunctionOfTwoFunctionsTimesSumOfDerivativeAndFunctionSubstitutionAsPrinted.heads : List HeadSemantics := [Heads.derivative]

/-- Ask for the residual domain only at images of the full source chart. -/
def rubi09_02Version4_16Rule011FunctionOfTwoFunctionsTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage : CalculusRule := { rubi09_02Version4_16Rule011FunctionOfTwoFunctionsTimesSumOfDerivativeAndFunctionSubstitution with
  id := "integration.rubi09_02Version4_16Rule011FunctionOfTwoFunctionsTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage"
  legacyId := some "rubi:9 Miscellaneous/9.2 Derivative integration rules:11"
  conditions := [sourceImageDomain "x" "u" rubi09_02Version4_16Rule011FunctionOfTwoFunctionsTimesSumOfDerivativeAndFunctionSubstitution.body (.app2 .mul (.fn "f" (.args [.var "x"])) (.fn "g" (.args [.var "x"])))] }

noncomputable def rubi09_02Version4_16Rule011FunctionOfTwoFunctionsTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage.heads : List HeadSemantics := [Heads.derivative, Heads.definedNear]

/-- Let `a = 1` and `f = g = 0`, and let `u` be defined only at `0`. At `x = 0` the
source is defined on an entire neighborhood, but the written residual has no
target neighborhood at `0`. No branch cut is involved. -/
theorem rubi09_02Version4_16Rule011FunctionOfTwoFunctionsTimesSumOfDerivativeAndFunctionSubstitutionAsPrinted_not_holds_real :
    ¬ rubi09_02Version4_16Rule011FunctionOfTwoFunctionsTimesSumOfDerivativeAndFunctionSubstitutionAsPrinted.HoldsForAllExponentsWithHeads rubi09_02Version4_16Rule011FunctionOfTwoFunctionsTimesSumOfDerivativeAndFunctionSubstitutionAsPrinted.heads .real :=
  unguardedProductCoordinate_not_holds_real

theorem rubi09_02Version4_16Rule011FunctionOfTwoFunctionsTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage_holds_real :
    rubi09_02Version4_16Rule011FunctionOfTwoFunctionsTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage.HoldsForAllExponentsWithHeads rubi09_02Version4_16Rule011FunctionOfTwoFunctionsTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi09_02Version4_16Rule011FunctionOfTwoFunctionsTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage.heads, Heads.derivative, Heads.definedNear], fun E hE =>
    InterpretationLaws.substitution_holds_for_function_mul_function_on_source_image (.realWithHeads E)
      (derivativeHeadHasItsMeaning_real (by simp [rubi09_02Version4_16Rule011FunctionOfTwoFunctionsTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage.heads]) hE)
      (definedNearHeadHasItsMeaning_real (by simp [rubi09_02Version4_16Rule011FunctionOfTwoFunctionsTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage.heads]) hE)⟩

/-- Let `a = 1` and `f = g = 0`, and let `u` be defined only at `0`. At `x = 0` the
source is defined on an entire neighborhood, but the written residual has no
target neighborhood at `0`. No branch cut is involved. -/
theorem rubi09_02Version4_16Rule011FunctionOfTwoFunctionsTimesSumOfDerivativeAndFunctionSubstitutionAsPrinted_not_holds_complex :
    ¬ rubi09_02Version4_16Rule011FunctionOfTwoFunctionsTimesSumOfDerivativeAndFunctionSubstitutionAsPrinted.HoldsForAllExponentsWithHeads rubi09_02Version4_16Rule011FunctionOfTwoFunctionsTimesSumOfDerivativeAndFunctionSubstitutionAsPrinted.heads .complex :=
  unguardedProductCoordinate_not_holds_complex

theorem rubi09_02Version4_16Rule011FunctionOfTwoFunctionsTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage_holds_complex :
    rubi09_02Version4_16Rule011FunctionOfTwoFunctionsTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage.HoldsForAllExponentsWithHeads rubi09_02Version4_16Rule011FunctionOfTwoFunctionsTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage.heads .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi09_02Version4_16Rule011FunctionOfTwoFunctionsTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage.heads, Heads.derivative, Heads.definedNear], fun E hE =>
    InterpretationLaws.substitution_holds_for_function_mul_function_on_source_image (.complexWithHeads E)
      (derivativeHeadHasItsMeaning_complex (by simp [rubi09_02Version4_16Rule011FunctionOfTwoFunctionsTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage.heads]) hE)
      (definedNearHeadHasItsMeaning_complex (by simp [rubi09_02Version4_16Rule011FunctionOfTwoFunctionsTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage.heads]) hE)⟩

def olderBasicSourceImageRules : List CalculusRule := [
  rubi09_02Version4_16Rule008CompositeFunctionTimesDerivativeSubstitutionOnSourceImage,
  rubi09_02Version4_16Rule009FunctionOfTwoFunctionsTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage,
  rubi09_02Version4_16Rule010FunctionOfTwoFunctionsTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage,
  rubi09_02Version4_16Rule011FunctionOfTwoFunctionsTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage]

private theorem olderBasicSourceImageRules_sample {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
    (hI : I.ext = sourceImageSample 𝕜) : ∀ r ∈ olderBasicSourceImageRules,
      (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P sourceImageSampleEnv c) ∧
      DefinedWithPowers I P sourceImageSampleEnv r.body := by
  have hN : ∀ᶠ v : 𝕜 in 𝓝 1, 0 < RCLike.re v ∨ v = -2 :=
    (RCLike.continuous_re.continuousAt.eventually (lt_mem_nhds (by simp))).mono fun _ hv => Or.inl hv
  intro r hr
  simp only [olderBasicSourceImageRules, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl <;>
    simp only [rubi09_02Version4_16Rule008CompositeFunctionTimesDerivativeSubstitutionOnSourceImage, rubi09_02Version4_16Rule009FunctionOfTwoFunctionsTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage, rubi09_02Version4_16Rule010FunctionOfTwoFunctionsTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage, rubi09_02Version4_16Rule011FunctionOfTwoFunctionsTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage,
      rubi09_02Version4_16Rule008CompositeFunctionTimesDerivativeSubstitution, rubi09_02Version4_16Rule009FunctionOfTwoFunctionsTimesSumOfDerivativeAndFunctionSubstitution, rubi09_02Version4_16Rule010FunctionOfTwoFunctionsTimesSumOfDerivativeAndFunctionSubstitution, rubi09_02Version4_16Rule011FunctionOfTwoFunctionsTimesSumOfDerivativeAndFunctionSubstitution, sourceImageDomain,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq, forall_eq_or_imp] <;>
    read_rule <;>
    simp [hI, sourceImageSampleEnv, sourceImageSample, HeadInterpretation.ofList, lookupMeaning,
      Heads.definedNearMeaning, Heads.derivativeMeaning, differentiableAt_const, hN]

/-- The source is defined at `x = 0` with constant inner functions taking the value `1`. -/
theorem olderBasicSourceImageRules_instance_real : ∀ r ∈ olderBasicSourceImageRules,
    let E := sourceImageSample ℝ
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P sourceImageSampleEnv c) ∧
      DefinedWithPowers I P sourceImageSampleEnv r.body :=
  olderBasicSourceImageRules_sample rfl

/-- The source is defined at `x = 0` with constant inner functions taking the value `1`. -/
theorem olderBasicSourceImageRules_instance_complex : ∀ r ∈ olderBasicSourceImageRules,
    let E := sourceImageSample ℂ
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P sourceImageSampleEnv c) ∧
      DefinedWithPowers I P sourceImageSampleEnv r.body :=
  olderBasicSourceImageRules_sample rfl

end OSR.Rubi
