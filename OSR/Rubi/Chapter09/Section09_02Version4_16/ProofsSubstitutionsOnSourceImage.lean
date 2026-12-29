module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter09.Section09_02Version4_16.StatedVersion4_16Rules001To018
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReadsDerivative
import OSR.FractionalPower.Toolkit
import OSR.FractionalPower.WithExt
import OSR.Rubi.Chapter09.Section09_02Version4_16.SourceImageSubstitutions

@[expose] public section

/-! # Rubi 9.2: substitution neighborhoods only at images of the source chart -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Require a full neighborhood only around the images of source neighborhoods. -/
def rubi09_02Version4_16Rule012FunctionOfProductOfFunctionPowerAndFunctionTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage : CalculusRule := { rubi09_02Version4_16Rule012FunctionOfProductOfFunctionPowerAndFunctionTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitution with
  id := "integration.rubi09_02Version4_16Rule012FunctionOfProductOfFunctionPowerAndFunctionTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage"
  legacyId := some "rubi:9 Miscellaneous/9.2 Derivative integration rules:12"
  conditions := [.eq (.var "a") (.app2 .mul (.var "b") (.app2 .add (.var "p") (.int 1))),
    .pred ⟨"osr1", "defined_near"⟩ "x" (.args [(.fn "u" (.args [(.var "x")])),
      (.app2 .add (.app2 .mul (.pow (.fn "f" (.args [(.var "x")])) (.app2 .add (.var "p") (.int 1))) (.fn "g" (.args [(.var "x")]))) (.app2 .mul (.int 0) (.app2 .mul (.app2 .mul (.fn "u" (.args [(.app2 .mul (.pow (.fn "f" (.args [(.var "x")])) (.app2 .add (.var "p") (.int 1))) (.fn "g" (.args [(.var "x")])))])) (.pow (.fn "f" (.args [(.var "x")])) (.var "p"))) (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "f" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.fn "g" (.args [(.var "x")]))) (.app2 .mul (.app2 .mul (.var "b") (.fn "f" (.args [(.var "x")]))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "g" (.args [(.var "x")]))]) (.args [(.var "x")])))))))]) (.args [])] }

noncomputable def rubi09_02Version4_16Rule012FunctionOfProductOfFunctionPowerAndFunctionTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage.heads : List HeadSemantics := [Heads.derivative, Heads.definedNear]

theorem rubi09_02Version4_16Rule012FunctionOfProductOfFunctionPowerAndFunctionTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage_holds_real :
    rubi09_02Version4_16Rule012FunctionOfProductOfFunctionPowerAndFunctionTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage.HoldsForAllExponentsWithHeads rubi09_02Version4_16Rule012FunctionOfProductOfFunctionPowerAndFunctionTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi09_02Version4_16Rule012FunctionOfProductOfFunctionPowerAndFunctionTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage.heads, Heads.derivative, Heads.definedNear], fun E hE =>
    InterpretationLaws.substitution_holds_for_function_pow_mul_function_on_source_image (.realWithHeads E)
      (derivativeHeadHasItsMeaning_real (by simp [rubi09_02Version4_16Rule012FunctionOfProductOfFunctionPowerAndFunctionTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage.heads]) hE)
      (definedNearHeadHasItsMeaning_real (by simp [rubi09_02Version4_16Rule012FunctionOfProductOfFunctionPowerAndFunctionTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage.heads]) hE)⟩

theorem rubi09_02Version4_16Rule012FunctionOfProductOfFunctionPowerAndFunctionTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage_holds_complex :
    rubi09_02Version4_16Rule012FunctionOfProductOfFunctionPowerAndFunctionTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage.HoldsForAllExponentsWithHeads rubi09_02Version4_16Rule012FunctionOfProductOfFunctionPowerAndFunctionTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage.heads .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi09_02Version4_16Rule012FunctionOfProductOfFunctionPowerAndFunctionTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage.heads, Heads.derivative, Heads.definedNear], fun E hE =>
    InterpretationLaws.substitution_holds_for_function_pow_mul_function_on_source_image (.complexWithHeads E)
      (derivativeHeadHasItsMeaning_complex (by simp [rubi09_02Version4_16Rule012FunctionOfProductOfFunctionPowerAndFunctionTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage.heads]) hE)
      (definedNearHeadHasItsMeaning_complex (by simp [rubi09_02Version4_16Rule012FunctionOfProductOfFunctionPowerAndFunctionTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage.heads]) hE)⟩

/-- Require a full neighborhood only around the images of source neighborhoods. -/
def rubi09_02Version4_16Rule013FunctionOfProductOfFunctionPowerAndFunctionTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage : CalculusRule := { rubi09_02Version4_16Rule013FunctionOfProductOfFunctionPowerAndFunctionTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitution with
  id := "integration.rubi09_02Version4_16Rule013FunctionOfProductOfFunctionPowerAndFunctionTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage"
  legacyId := some "rubi:9 Miscellaneous/9.2 Derivative integration rules:13"
  conditions := [.eq (.var "a") (.app2 .mul (.var "b") (.app2 .add (.var "p") (.int 1))),
    .pred ⟨"osr1", "defined_near"⟩ "x" (.args [(.fn "u" (.args [(.var "x")])),
      (.app2 .add (.app2 .mul (.pow (.fn "f" (.args [(.var "x")])) (.app2 .add (.var "p") (.int 1))) (.fn "g" (.args [(.var "x")]))) (.app2 .mul (.int 0) (.app2 .mul (.app2 .mul (.fn "u" (.args [(.app2 .mul (.pow (.fn "f" (.args [(.var "x")])) (.app2 .add (.var "p") (.int 1))) (.fn "g" (.args [(.var "x")])))])) (.pow (.fn "f" (.args [(.var "x")])) (.var "p"))) (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "f" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.fn "g" (.args [(.var "x")]))) (.app2 .mul (.app2 .mul (.var "b") (.fn "f" (.args [(.var "x")]))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "g" (.args [(.var "x")]))]) (.args [(.var "x")])))))))]) (.args [])] }

noncomputable def rubi09_02Version4_16Rule013FunctionOfProductOfFunctionPowerAndFunctionTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage.heads : List HeadSemantics := [Heads.derivative, Heads.definedNear]

theorem rubi09_02Version4_16Rule013FunctionOfProductOfFunctionPowerAndFunctionTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage_holds_real :
    rubi09_02Version4_16Rule013FunctionOfProductOfFunctionPowerAndFunctionTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage.HoldsForAllExponentsWithHeads rubi09_02Version4_16Rule013FunctionOfProductOfFunctionPowerAndFunctionTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi09_02Version4_16Rule013FunctionOfProductOfFunctionPowerAndFunctionTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage.heads, Heads.derivative, Heads.definedNear], fun E hE =>
    InterpretationLaws.substitution_holds_for_function_pow_mul_function_on_source_image (.realWithHeads E)
      (derivativeHeadHasItsMeaning_real (by simp [rubi09_02Version4_16Rule013FunctionOfProductOfFunctionPowerAndFunctionTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage.heads]) hE)
      (definedNearHeadHasItsMeaning_real (by simp [rubi09_02Version4_16Rule013FunctionOfProductOfFunctionPowerAndFunctionTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage.heads]) hE)⟩

theorem rubi09_02Version4_16Rule013FunctionOfProductOfFunctionPowerAndFunctionTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage_holds_complex :
    rubi09_02Version4_16Rule013FunctionOfProductOfFunctionPowerAndFunctionTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage.HoldsForAllExponentsWithHeads rubi09_02Version4_16Rule013FunctionOfProductOfFunctionPowerAndFunctionTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage.heads .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi09_02Version4_16Rule013FunctionOfProductOfFunctionPowerAndFunctionTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage.heads, Heads.derivative, Heads.definedNear], fun E hE =>
    InterpretationLaws.substitution_holds_for_function_pow_mul_function_on_source_image (.complexWithHeads E)
      (derivativeHeadHasItsMeaning_complex (by simp [rubi09_02Version4_16Rule013FunctionOfProductOfFunctionPowerAndFunctionTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage.heads]) hE)
      (definedNearHeadHasItsMeaning_complex (by simp [rubi09_02Version4_16Rule013FunctionOfProductOfFunctionPowerAndFunctionTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage.heads]) hE)⟩

/-- Require a full neighborhood only around the images of source neighborhoods. -/
def rubi09_02Version4_16Rule014FunctionOfProductOfFunctionAndFunctionPowerTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage : CalculusRule := { rubi09_02Version4_16Rule014FunctionOfProductOfFunctionAndFunctionPowerTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitution with
  id := "integration.rubi09_02Version4_16Rule014FunctionOfProductOfFunctionAndFunctionPowerTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage"
  legacyId := some "rubi:9 Miscellaneous/9.2 Derivative integration rules:14"
  conditions := [.eq (.app2 .mul (.var "a") (.app2 .add (.var "q") (.int 1))) (.var "b"),
    .pred ⟨"osr1", "defined_near"⟩ "x" (.args [(.fn "u" (.args [(.var "x")])),
      (.app2 .add (.app2 .mul (.fn "f" (.args [(.var "x")])) (.pow (.fn "g" (.args [(.var "x")])) (.app2 .add (.var "q") (.int 1)))) (.app2 .mul (.int 0) (.app2 .mul (.app2 .mul (.fn "u" (.args [(.app2 .mul (.fn "f" (.args [(.var "x")])) (.pow (.fn "g" (.args [(.var "x")])) (.app2 .add (.var "q") (.int 1))))])) (.pow (.fn "g" (.args [(.var "x")])) (.var "q"))) (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "f" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.fn "g" (.args [(.var "x")]))) (.app2 .mul (.app2 .mul (.var "b") (.fn "f" (.args [(.var "x")]))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "g" (.args [(.var "x")]))]) (.args [(.var "x")])))))))]) (.args [])] }

noncomputable def rubi09_02Version4_16Rule014FunctionOfProductOfFunctionAndFunctionPowerTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage.heads : List HeadSemantics := [Heads.derivative, Heads.definedNear]

theorem rubi09_02Version4_16Rule014FunctionOfProductOfFunctionAndFunctionPowerTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage_holds_real :
    rubi09_02Version4_16Rule014FunctionOfProductOfFunctionAndFunctionPowerTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage.HoldsForAllExponentsWithHeads rubi09_02Version4_16Rule014FunctionOfProductOfFunctionAndFunctionPowerTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi09_02Version4_16Rule014FunctionOfProductOfFunctionAndFunctionPowerTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage.heads, Heads.derivative, Heads.definedNear], fun E hE =>
    InterpretationLaws.substitution_holds_for_function_mul_function_pow_on_source_image (.realWithHeads E)
      (derivativeHeadHasItsMeaning_real (by simp [rubi09_02Version4_16Rule014FunctionOfProductOfFunctionAndFunctionPowerTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage.heads]) hE)
      (definedNearHeadHasItsMeaning_real (by simp [rubi09_02Version4_16Rule014FunctionOfProductOfFunctionAndFunctionPowerTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage.heads]) hE)⟩

theorem rubi09_02Version4_16Rule014FunctionOfProductOfFunctionAndFunctionPowerTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage_holds_complex :
    rubi09_02Version4_16Rule014FunctionOfProductOfFunctionAndFunctionPowerTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage.HoldsForAllExponentsWithHeads rubi09_02Version4_16Rule014FunctionOfProductOfFunctionAndFunctionPowerTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage.heads .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi09_02Version4_16Rule014FunctionOfProductOfFunctionAndFunctionPowerTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage.heads, Heads.derivative, Heads.definedNear], fun E hE =>
    InterpretationLaws.substitution_holds_for_function_mul_function_pow_on_source_image (.complexWithHeads E)
      (derivativeHeadHasItsMeaning_complex (by simp [rubi09_02Version4_16Rule014FunctionOfProductOfFunctionAndFunctionPowerTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage.heads]) hE)
      (definedNearHeadHasItsMeaning_complex (by simp [rubi09_02Version4_16Rule014FunctionOfProductOfFunctionAndFunctionPowerTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage.heads]) hE)⟩

/-- Require a full neighborhood only around the images of source neighborhoods. -/
def rubi09_02Version4_16Rule015FunctionOfProductOfFunctionPowerAndFunctionTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage : CalculusRule := { rubi09_02Version4_16Rule015FunctionOfProductOfFunctionPowerAndFunctionTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitution with
  id := "integration.rubi09_02Version4_16Rule015FunctionOfProductOfFunctionPowerAndFunctionTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage"
  legacyId := some "rubi:9 Miscellaneous/9.2 Derivative integration rules:15"
  conditions := [.eq (.var "a") (.app2 .mul (.var "b") (.app2 .add (.var "p") (.int 1))),
    .pred ⟨"osr1", "defined_near"⟩ "x" (.args [(.fn "u" (.args [(.var "x")])),
      (.app2 .add (.app2 .mul (.pow (.fn "f" (.args [(.var "x")])) (.app2 .add (.var "p") (.int 1))) (.fn "g" (.args [(.var "x")]))) (.app2 .mul (.int 0) (.app2 .mul (.app2 .mul (.fn "u" (.args [(.app2 .mul (.pow (.fn "f" (.args [(.var "x")])) (.app2 .add (.var "p") (.int 1))) (.fn "g" (.args [(.var "x")])))])) (.pow (.fn "f" (.args [(.var "x")])) (.var "p"))) (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "f" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.fn "g" (.args [(.var "x")]))) (.app2 .mul (.app2 .mul (.var "b") (.fn "f" (.args [(.var "x")]))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "g" (.args [(.var "x")]))]) (.args [(.var "x")])))))))]) (.args [])] }

noncomputable def rubi09_02Version4_16Rule015FunctionOfProductOfFunctionPowerAndFunctionTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage.heads : List HeadSemantics := [Heads.derivative, Heads.definedNear]

theorem rubi09_02Version4_16Rule015FunctionOfProductOfFunctionPowerAndFunctionTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage_holds_real :
    rubi09_02Version4_16Rule015FunctionOfProductOfFunctionPowerAndFunctionTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage.HoldsForAllExponentsWithHeads rubi09_02Version4_16Rule015FunctionOfProductOfFunctionPowerAndFunctionTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi09_02Version4_16Rule015FunctionOfProductOfFunctionPowerAndFunctionTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage.heads, Heads.derivative, Heads.definedNear], fun E hE =>
    InterpretationLaws.substitution_holds_for_function_pow_mul_function_on_source_image (.realWithHeads E)
      (derivativeHeadHasItsMeaning_real (by simp [rubi09_02Version4_16Rule015FunctionOfProductOfFunctionPowerAndFunctionTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage.heads]) hE)
      (definedNearHeadHasItsMeaning_real (by simp [rubi09_02Version4_16Rule015FunctionOfProductOfFunctionPowerAndFunctionTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage.heads]) hE)⟩

theorem rubi09_02Version4_16Rule015FunctionOfProductOfFunctionPowerAndFunctionTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage_holds_complex :
    rubi09_02Version4_16Rule015FunctionOfProductOfFunctionPowerAndFunctionTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage.HoldsForAllExponentsWithHeads rubi09_02Version4_16Rule015FunctionOfProductOfFunctionPowerAndFunctionTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage.heads .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi09_02Version4_16Rule015FunctionOfProductOfFunctionPowerAndFunctionTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage.heads, Heads.derivative, Heads.definedNear], fun E hE =>
    InterpretationLaws.substitution_holds_for_function_pow_mul_function_on_source_image (.complexWithHeads E)
      (derivativeHeadHasItsMeaning_complex (by simp [rubi09_02Version4_16Rule015FunctionOfProductOfFunctionPowerAndFunctionTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage.heads]) hE)
      (definedNearHeadHasItsMeaning_complex (by simp [rubi09_02Version4_16Rule015FunctionOfProductOfFunctionPowerAndFunctionTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage.heads]) hE)⟩

/-- Require a full neighborhood only around the images of source neighborhoods. -/
def rubi09_02Version4_16Rule016FunctionOfTwoFunctionPowersTimesTwoFunctionPowersTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage : CalculusRule := { rubi09_02Version4_16Rule016FunctionOfTwoFunctionPowersTimesTwoFunctionPowersTimesSumOfDerivativeAndFunctionSubstitution with
  id := "integration.rubi09_02Version4_16Rule016FunctionOfTwoFunctionPowersTimesTwoFunctionPowersTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage"
  legacyId := some "rubi:9 Miscellaneous/9.2 Derivative integration rules:16"
  conditions := [.eq (.app2 .mul (.var "a") (.app2 .add (.var "q") (.int 1))) (.app2 .mul (.var "b") (.app2 .add (.var "p") (.int 1))),
    .ne (.var "p") (.int (-1)),
    .pred ⟨"osr1", "defined_near"⟩ "x" (.args [(.fn "u" (.args [(.var "x")])),
      (.app2 .add (.app2 .mul (.pow (.fn "f" (.args [(.var "x")])) (.app2 .add (.var "p") (.int 1))) (.pow (.fn "g" (.args [(.var "x")])) (.app2 .add (.var "q") (.int 1)))) (.app2 .mul (.int 0) (.app2 .mul (.app2 .mul (.app2 .mul (.fn "u" (.args [(.app2 .mul (.pow (.fn "f" (.args [(.var "x")])) (.app2 .add (.var "p") (.int 1))) (.pow (.fn "g" (.args [(.var "x")])) (.app2 .add (.var "q") (.int 1))))])) (.pow (.fn "f" (.args [(.var "x")])) (.var "p"))) (.pow (.fn "g" (.args [(.var "x")])) (.var "q"))) (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "f" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.fn "g" (.args [(.var "x")]))) (.app2 .mul (.app2 .mul (.var "b") (.fn "f" (.args [(.var "x")]))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "g" (.args [(.var "x")]))]) (.args [(.var "x")])))))))]) (.args [])] }

noncomputable def rubi09_02Version4_16Rule016FunctionOfTwoFunctionPowersTimesTwoFunctionPowersTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage.heads : List HeadSemantics := [Heads.derivative, Heads.definedNear]

theorem rubi09_02Version4_16Rule016FunctionOfTwoFunctionPowersTimesTwoFunctionPowersTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage_holds_real :
    rubi09_02Version4_16Rule016FunctionOfTwoFunctionPowersTimesTwoFunctionPowersTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage.HoldsForAllExponentsWithHeads rubi09_02Version4_16Rule016FunctionOfTwoFunctionPowersTimesTwoFunctionPowersTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi09_02Version4_16Rule016FunctionOfTwoFunctionPowersTimesTwoFunctionPowersTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage.heads, Heads.derivative, Heads.definedNear], fun E hE =>
    InterpretationLaws.substitution_holds_for_function_pow_mul_function_pow_on_source_image (.realWithHeads E)
      (derivativeHeadHasItsMeaning_real (by simp [rubi09_02Version4_16Rule016FunctionOfTwoFunctionPowersTimesTwoFunctionPowersTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage.heads]) hE)
      (definedNearHeadHasItsMeaning_real (by simp [rubi09_02Version4_16Rule016FunctionOfTwoFunctionPowersTimesTwoFunctionPowersTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage.heads]) hE)⟩

theorem rubi09_02Version4_16Rule016FunctionOfTwoFunctionPowersTimesTwoFunctionPowersTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage_holds_complex :
    rubi09_02Version4_16Rule016FunctionOfTwoFunctionPowersTimesTwoFunctionPowersTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage.HoldsForAllExponentsWithHeads rubi09_02Version4_16Rule016FunctionOfTwoFunctionPowersTimesTwoFunctionPowersTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage.heads .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi09_02Version4_16Rule016FunctionOfTwoFunctionPowersTimesTwoFunctionPowersTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage.heads, Heads.derivative, Heads.definedNear], fun E hE =>
    InterpretationLaws.substitution_holds_for_function_pow_mul_function_pow_on_source_image (.complexWithHeads E)
      (derivativeHeadHasItsMeaning_complex (by simp [rubi09_02Version4_16Rule016FunctionOfTwoFunctionPowersTimesTwoFunctionPowersTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage.heads]) hE)
      (definedNearHeadHasItsMeaning_complex (by simp [rubi09_02Version4_16Rule016FunctionOfTwoFunctionPowersTimesTwoFunctionPowersTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage.heads]) hE)⟩

/-- Require a full neighborhood only around the images of source neighborhoods. -/
def rubi09_02Version4_16Rule017FunctionOfTwoFunctionPowersTimesTwoFunctionPowersTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage : CalculusRule := { rubi09_02Version4_16Rule017FunctionOfTwoFunctionPowersTimesTwoFunctionPowersTimesSumOfDerivativeAndFunctionSubstitution with
  id := "integration.rubi09_02Version4_16Rule017FunctionOfTwoFunctionPowersTimesTwoFunctionPowersTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage"
  legacyId := some "rubi:9 Miscellaneous/9.2 Derivative integration rules:17"
  conditions := [.eq (.app2 .mul (.var "a") (.app2 .add (.var "q") (.int 1))) (.app2 .mul (.var "b") (.app2 .add (.var "p") (.int 1))),
    .ne (.var "p") (.int (-1)),
    .pred ⟨"osr1", "defined_near"⟩ "x" (.args [(.fn "u" (.args [(.var "x")])),
      (.app2 .add (.app2 .mul (.pow (.fn "f" (.args [(.var "x")])) (.app2 .add (.var "p") (.int 1))) (.pow (.fn "g" (.args [(.var "x")])) (.app2 .add (.var "q") (.int 1)))) (.app2 .mul (.int 0) (.app2 .mul (.app2 .mul (.app2 .mul (.fn "u" (.args [(.app2 .mul (.pow (.fn "f" (.args [(.var "x")])) (.app2 .add (.var "p") (.int 1))) (.pow (.fn "g" (.args [(.var "x")])) (.app2 .add (.var "q") (.int 1))))])) (.pow (.fn "f" (.args [(.var "x")])) (.var "p"))) (.pow (.fn "g" (.args [(.var "x")])) (.var "q"))) (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "f" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.fn "g" (.args [(.var "x")]))) (.app2 .mul (.app2 .mul (.var "b") (.fn "f" (.args [(.var "x")]))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "g" (.args [(.var "x")]))]) (.args [(.var "x")])))))))]) (.args [])] }

noncomputable def rubi09_02Version4_16Rule017FunctionOfTwoFunctionPowersTimesTwoFunctionPowersTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage.heads : List HeadSemantics := [Heads.derivative, Heads.definedNear]

theorem rubi09_02Version4_16Rule017FunctionOfTwoFunctionPowersTimesTwoFunctionPowersTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage_holds_real :
    rubi09_02Version4_16Rule017FunctionOfTwoFunctionPowersTimesTwoFunctionPowersTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage.HoldsForAllExponentsWithHeads rubi09_02Version4_16Rule017FunctionOfTwoFunctionPowersTimesTwoFunctionPowersTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi09_02Version4_16Rule017FunctionOfTwoFunctionPowersTimesTwoFunctionPowersTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage.heads, Heads.derivative, Heads.definedNear], fun E hE =>
    InterpretationLaws.substitution_holds_for_function_pow_mul_function_pow_on_source_image (.realWithHeads E)
      (derivativeHeadHasItsMeaning_real (by simp [rubi09_02Version4_16Rule017FunctionOfTwoFunctionPowersTimesTwoFunctionPowersTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage.heads]) hE)
      (definedNearHeadHasItsMeaning_real (by simp [rubi09_02Version4_16Rule017FunctionOfTwoFunctionPowersTimesTwoFunctionPowersTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage.heads]) hE)⟩

theorem rubi09_02Version4_16Rule017FunctionOfTwoFunctionPowersTimesTwoFunctionPowersTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage_holds_complex :
    rubi09_02Version4_16Rule017FunctionOfTwoFunctionPowersTimesTwoFunctionPowersTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage.HoldsForAllExponentsWithHeads rubi09_02Version4_16Rule017FunctionOfTwoFunctionPowersTimesTwoFunctionPowersTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage.heads .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi09_02Version4_16Rule017FunctionOfTwoFunctionPowersTimesTwoFunctionPowersTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage.heads, Heads.derivative, Heads.definedNear], fun E hE =>
    InterpretationLaws.substitution_holds_for_function_pow_mul_function_pow_on_source_image (.complexWithHeads E)
      (derivativeHeadHasItsMeaning_complex (by simp [rubi09_02Version4_16Rule017FunctionOfTwoFunctionPowersTimesTwoFunctionPowersTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage.heads]) hE)
      (definedNearHeadHasItsMeaning_complex (by simp [rubi09_02Version4_16Rule017FunctionOfTwoFunctionPowersTimesTwoFunctionPowersTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage.heads]) hE)⟩

/-- Require a full neighborhood only around the images of source neighborhoods. -/
def rubi09_02Version4_16Rule018FunctionOfTwoFunctionPowersTimesTwoFunctionPowersTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage : CalculusRule := { rubi09_02Version4_16Rule018FunctionOfTwoFunctionPowersTimesTwoFunctionPowersTimesSumOfDerivativeAndFunctionSubstitution with
  id := "integration.rubi09_02Version4_16Rule018FunctionOfTwoFunctionPowersTimesTwoFunctionPowersTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage"
  legacyId := some "rubi:9 Miscellaneous/9.2 Derivative integration rules:18"
  conditions := [.eq (.app2 .mul (.var "a") (.app2 .add (.var "q") (.int 1))) (.app2 .mul (.var "b") (.app2 .add (.var "p") (.int 1))),
    .ne (.var "p") (.int (-1)),
    .pred ⟨"osr1", "defined_near"⟩ "x" (.args [(.fn "u" (.args [(.var "x")])),
      (.app2 .add (.app2 .mul (.pow (.fn "f" (.args [(.var "x")])) (.app2 .add (.var "p") (.int 1))) (.pow (.fn "g" (.args [(.var "x")])) (.app2 .add (.var "q") (.int 1)))) (.app2 .mul (.int 0) (.app2 .mul (.app2 .mul (.app2 .mul (.fn "u" (.args [(.app2 .mul (.pow (.fn "f" (.args [(.var "x")])) (.app2 .add (.var "p") (.int 1))) (.pow (.fn "g" (.args [(.var "x")])) (.app2 .add (.var "q") (.int 1))))])) (.pow (.fn "f" (.args [(.var "x")])) (.var "p"))) (.pow (.fn "g" (.args [(.var "x")])) (.var "q"))) (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "f" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.fn "g" (.args [(.var "x")]))) (.app2 .mul (.app2 .mul (.var "b") (.fn "f" (.args [(.var "x")]))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "g" (.args [(.var "x")]))]) (.args [(.var "x")])))))))]) (.args [])] }

noncomputable def rubi09_02Version4_16Rule018FunctionOfTwoFunctionPowersTimesTwoFunctionPowersTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage.heads : List HeadSemantics := [Heads.derivative, Heads.definedNear]

theorem rubi09_02Version4_16Rule018FunctionOfTwoFunctionPowersTimesTwoFunctionPowersTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage_holds_real :
    rubi09_02Version4_16Rule018FunctionOfTwoFunctionPowersTimesTwoFunctionPowersTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage.HoldsForAllExponentsWithHeads rubi09_02Version4_16Rule018FunctionOfTwoFunctionPowersTimesTwoFunctionPowersTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi09_02Version4_16Rule018FunctionOfTwoFunctionPowersTimesTwoFunctionPowersTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage.heads, Heads.derivative, Heads.definedNear], fun E hE =>
    InterpretationLaws.substitution_holds_for_function_pow_mul_function_pow_on_source_image (.realWithHeads E)
      (derivativeHeadHasItsMeaning_real (by simp [rubi09_02Version4_16Rule018FunctionOfTwoFunctionPowersTimesTwoFunctionPowersTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage.heads]) hE)
      (definedNearHeadHasItsMeaning_real (by simp [rubi09_02Version4_16Rule018FunctionOfTwoFunctionPowersTimesTwoFunctionPowersTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage.heads]) hE)⟩

theorem rubi09_02Version4_16Rule018FunctionOfTwoFunctionPowersTimesTwoFunctionPowersTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage_holds_complex :
    rubi09_02Version4_16Rule018FunctionOfTwoFunctionPowersTimesTwoFunctionPowersTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage.HoldsForAllExponentsWithHeads rubi09_02Version4_16Rule018FunctionOfTwoFunctionPowersTimesTwoFunctionPowersTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage.heads .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi09_02Version4_16Rule018FunctionOfTwoFunctionPowersTimesTwoFunctionPowersTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage.heads, Heads.derivative, Heads.definedNear], fun E hE =>
    InterpretationLaws.substitution_holds_for_function_pow_mul_function_pow_on_source_image (.complexWithHeads E)
      (derivativeHeadHasItsMeaning_complex (by simp [rubi09_02Version4_16Rule018FunctionOfTwoFunctionPowersTimesTwoFunctionPowersTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage.heads]) hE)
      (definedNearHeadHasItsMeaning_complex (by simp [rubi09_02Version4_16Rule018FunctionOfTwoFunctionPowersTimesTwoFunctionPowersTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage.heads]) hE)⟩

/-- Constant inner functions; `u` has an isolated extra domain point at `-2`. -/
noncomputable def sourceImageSample (𝕜 : Type) [RCLike 𝕜] : HeadInterpretation 𝕜 := {
  HeadInterpretation.ofList [(⟨"calculus1", "diff"⟩, Heads.derivativeMeaning),
    (⟨"osr1", "defined_near"⟩, Heads.definedNearMeaning)] with
  fn := fun s xs => if s = "u" then 2 + xs.headD 0 else 1
  fnDefined := fun s xs => if s = "u" then 0 < RCLike.re (xs.headD 0) ∨ xs.headD 0 = -2 else True }

/-- The same instance works for all seven variants. -/
def sourceImageRules : List CalculusRule := [
  rubi09_02Version4_16Rule012FunctionOfProductOfFunctionPowerAndFunctionTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage,
  rubi09_02Version4_16Rule013FunctionOfProductOfFunctionPowerAndFunctionTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage,
  rubi09_02Version4_16Rule014FunctionOfProductOfFunctionAndFunctionPowerTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage,
  rubi09_02Version4_16Rule015FunctionOfProductOfFunctionPowerAndFunctionTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage,
  rubi09_02Version4_16Rule016FunctionOfTwoFunctionPowersTimesTwoFunctionPowersTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage,
  rubi09_02Version4_16Rule017FunctionOfTwoFunctionPowersTimesTwoFunctionPowersTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage,
  rubi09_02Version4_16Rule018FunctionOfTwoFunctionPowersTimesTwoFunctionPowersTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage]

def sourceImageSampleEnv {𝕜 : Type} [Zero 𝕜] [One 𝕜] (s : String) : 𝕜 :=
  if s = "a" || s = "b" then 1 else 0

private theorem sourceImageRules_sample_aux {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
    (K : PowerDerivativeLaws I P) (hI : I.ext = sourceImageSample 𝕜)
    (h0 : P.powDefined 1 0) (h1 : P.powDefined 1 1) :
    ∀ r ∈ sourceImageRules,
      (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P sourceImageSampleEnv c) ∧
      DefinedWithPowers I P sourceImageSampleEnv r.body := by
  have hp0 : P.pow 1 0 = 1 := by simpa using K.pow_int (1 : 𝕜) 0
  have hN : ∀ᶠ v : 𝕜 in 𝓝 1, 0 < RCLike.re v ∨ v = -2 :=
    (RCLike.continuous_re.continuousAt.eventually (lt_mem_nhds (by simp))).mono fun _ hv => Or.inl hv
  intro r hr
  simp only [sourceImageRules, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [rubi09_02Version4_16Rule012FunctionOfProductOfFunctionPowerAndFunctionTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage,
      rubi09_02Version4_16Rule013FunctionOfProductOfFunctionPowerAndFunctionTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage,
      rubi09_02Version4_16Rule014FunctionOfProductOfFunctionAndFunctionPowerTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage,
      rubi09_02Version4_16Rule015FunctionOfProductOfFunctionPowerAndFunctionTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage,
      rubi09_02Version4_16Rule016FunctionOfTwoFunctionPowersTimesTwoFunctionPowersTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage,
      rubi09_02Version4_16Rule017FunctionOfTwoFunctionPowersTimesTwoFunctionPowersTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage,
      rubi09_02Version4_16Rule018FunctionOfTwoFunctionPowersTimesTwoFunctionPowersTimesSumOfDerivativeAndFunctionSubstitutionOnSourceImage,
      rubi09_02Version4_16Rule012FunctionOfProductOfFunctionPowerAndFunctionTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitution,
      rubi09_02Version4_16Rule013FunctionOfProductOfFunctionPowerAndFunctionTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitution,
      rubi09_02Version4_16Rule014FunctionOfProductOfFunctionAndFunctionPowerTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitution,
      rubi09_02Version4_16Rule015FunctionOfProductOfFunctionPowerAndFunctionTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitution,
      rubi09_02Version4_16Rule016FunctionOfTwoFunctionPowersTimesTwoFunctionPowersTimesSumOfDerivativeAndFunctionSubstitution,
      rubi09_02Version4_16Rule017FunctionOfTwoFunctionPowersTimesTwoFunctionPowersTimesSumOfDerivativeAndFunctionSubstitution,
      rubi09_02Version4_16Rule018FunctionOfTwoFunctionPowersTimesTwoFunctionPowersTimesSumOfDerivativeAndFunctionSubstitution, List.mem_cons, List.not_mem_nil, or_false, forall_eq, forall_eq_or_imp] <;>
    read_rule <;>
    simp [hI, sourceImageSampleEnv, sourceImageSample, HeadInterpretation.ofList, lookupMeaning, Heads.definedNearMeaning,
      Heads.derivativeMeaning, K.pow_one, hp0, h0, h1, differentiableAt_const, hN]

/-- At `x=0`, `f=g=1`, `a=b=1`, `p=q=0`; the target is the interior point `1`. -/
theorem sourceImageRules_instance_real : ∀ r ∈ sourceImageRules,
    let E := sourceImageSample ℝ
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P sourceImageSampleEnv c) ∧
      DefinedWithPowers I P sourceImageSampleEnv r.body :=
  sourceImageRules_sample_aux (PowerDerivativeLaws.realWithHeads _) rfl (Or.inl (by norm_num)) (Or.inl (by norm_num))

/-- The same partial-domain instance on the complex chart. -/
theorem sourceImageRules_instance_complex : ∀ r ∈ sourceImageRules,
    let E := sourceImageSample ℂ
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P sourceImageSampleEnv c) ∧
      DefinedWithPowers I P sourceImageSampleEnv r.body :=
  sourceImageRules_sample_aux (PowerDerivativeLaws.complexWithHeads _) rfl (Or.inl Complex.one_mem_slitPlane) (Or.inl Complex.one_mem_slitPlane)

end OSR.Rubi
