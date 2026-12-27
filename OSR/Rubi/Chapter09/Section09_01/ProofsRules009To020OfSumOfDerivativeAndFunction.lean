module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter09.Section09_01.StatedRules009To021
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.ReadsDerivative
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

/-! # Rubi section 9.1: rules with the derivatives of unknown functions -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi09_01Rule009FunctionOfTwoFunctionsTimesSumOfDerivativeAndFunctionSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi09_01Rule009FunctionOfTwoFunctionsTimesSumOfDerivativeAndFunctionSubstitution.heads rubi09_01Rule009FunctionOfTwoFunctionsTimesSumOfDerivativeAndFunctionSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi09_01Rule009FunctionOfTwoFunctionsTimesSumOfDerivativeAndFunctionSubstitution.heads, Heads.derivative, Heads.definedNear], fun E hE =>
    InterpretationLaws.substitution_holds_for_function_mul_function (.realWithHeads E)
      (derivativeHeadHasItsMeaning_real (by simp [rubi09_01Rule009FunctionOfTwoFunctionsTimesSumOfDerivativeAndFunctionSubstitution.heads]) hE) (definedNearHeadHasItsMeaning_real (by simp [rubi09_01Rule009FunctionOfTwoFunctionsTimesSumOfDerivativeAndFunctionSubstitution.heads]) hE)⟩

theorem rubi09_01Rule009FunctionOfTwoFunctionsTimesSumOfDerivativeAndFunctionSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi09_01Rule009FunctionOfTwoFunctionsTimesSumOfDerivativeAndFunctionSubstitution.heads rubi09_01Rule009FunctionOfTwoFunctionsTimesSumOfDerivativeAndFunctionSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi09_01Rule009FunctionOfTwoFunctionsTimesSumOfDerivativeAndFunctionSubstitution.heads, Heads.derivative, Heads.definedNear], fun E hE =>
    InterpretationLaws.substitution_holds_for_function_mul_function (.complexWithHeads E)
      (derivativeHeadHasItsMeaning_complex (by simp [rubi09_01Rule009FunctionOfTwoFunctionsTimesSumOfDerivativeAndFunctionSubstitution.heads]) hE) (definedNearHeadHasItsMeaning_complex (by simp [rubi09_01Rule009FunctionOfTwoFunctionsTimesSumOfDerivativeAndFunctionSubstitution.heads]) hE)⟩

theorem rubi09_01Rule012FunctionOfProductOfFunctionPowerAndFunctionTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi09_01Rule012FunctionOfProductOfFunctionPowerAndFunctionTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitution.heads rubi09_01Rule012FunctionOfProductOfFunctionPowerAndFunctionTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi09_01Rule012FunctionOfProductOfFunctionPowerAndFunctionTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitution.heads, Heads.derivative, Heads.nowhereEqual, Heads.openDomain], fun E hE =>
    InterpretationLaws.substitution_holds_for_function_pow_mul_function (.realWithHeads E)
      (derivativeHeadHasItsMeaning_real (by simp [rubi09_01Rule012FunctionOfProductOfFunctionPowerAndFunctionTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitution.heads]) hE) (openDomainHeadHasItsMeaning_real (by simp [rubi09_01Rule012FunctionOfProductOfFunctionPowerAndFunctionTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitution.heads]) hE)
      (apartHeadHasItsMeaning_real (by simp [rubi09_01Rule012FunctionOfProductOfFunctionPowerAndFunctionTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitution.heads]) hE) nonzeroDerivativeMapsAreOpen_real⟩

theorem rubi09_01Rule012FunctionOfProductOfFunctionPowerAndFunctionTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi09_01Rule012FunctionOfProductOfFunctionPowerAndFunctionTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitution.heads rubi09_01Rule012FunctionOfProductOfFunctionPowerAndFunctionTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi09_01Rule012FunctionOfProductOfFunctionPowerAndFunctionTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitution.heads, Heads.derivative, Heads.nowhereEqual, Heads.openDomain], fun E hE =>
    InterpretationLaws.substitution_holds_for_function_pow_mul_function (.complexWithHeads E)
      (derivativeHeadHasItsMeaning_complex (by simp [rubi09_01Rule012FunctionOfProductOfFunctionPowerAndFunctionTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitution.heads]) hE) (openDomainHeadHasItsMeaning_complex (by simp [rubi09_01Rule012FunctionOfProductOfFunctionPowerAndFunctionTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitution.heads]) hE)
      (apartHeadHasItsMeaning_complex (by simp [rubi09_01Rule012FunctionOfProductOfFunctionPowerAndFunctionTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitution.heads]) hE) nonzeroDerivativeMapsAreOpen_complex⟩

theorem rubi09_01Rule019SumOfDerivativeAndFunctionClosedForm_holds_of_laws (L : InterpretationLaws I P) (rd : DerivativeHeadHasItsMeaning I) :
    AntiderivativeHoldsForAllExponents I P "x" rubi09_01Rule019SumOfDerivativeAndFunctionClosedForm.conditions rubi09_01Rule019SumOfDerivativeAndFunctionClosedForm.body rubi09_01Rule019SumOfDerivativeAndFunctionClosedForm.result := by
  refine L.antiderivative_holds_near_point fun env hc t hF => ?_
  rw [rubi09_01Rule019SumOfDerivativeAndFunctionClosedForm] at hF ⊢
  read_rule at hF ⊢
  have k1 := rd.near (f := "f") (hF.mono fun v hv => by tauto)
  have k2 := rd.near (f := "g") (hF.mono fun v hv => by tauto)
  exact ⟨_, _, k1.self_of_nhds.fun_mul k2.self_of_nhds, by read_rule, hF.mono fun v hv => by
    (try read_rule); tauto⟩

theorem rubi09_01Rule019SumOfDerivativeAndFunctionClosedForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi09_01Rule019SumOfDerivativeAndFunctionClosedForm.heads rubi09_01Rule019SumOfDerivativeAndFunctionClosedForm .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi09_01Rule019SumOfDerivativeAndFunctionClosedForm.heads, Heads.derivative], fun E hE =>
    rubi09_01Rule019SumOfDerivativeAndFunctionClosedForm_holds_of_laws (.realWithHeads E)
      (derivativeHeadHasItsMeaning_real (by simp [rubi09_01Rule019SumOfDerivativeAndFunctionClosedForm.heads]) hE)⟩

theorem rubi09_01Rule019SumOfDerivativeAndFunctionClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi09_01Rule019SumOfDerivativeAndFunctionClosedForm.heads rubi09_01Rule019SumOfDerivativeAndFunctionClosedForm .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi09_01Rule019SumOfDerivativeAndFunctionClosedForm.heads, Heads.derivative], fun E hE =>
    rubi09_01Rule019SumOfDerivativeAndFunctionClosedForm_holds_of_laws (.complexWithHeads E)
      (derivativeHeadHasItsMeaning_complex (by simp [rubi09_01Rule019SumOfDerivativeAndFunctionClosedForm.heads]) hE)⟩

theorem rubi09_01Rule020SumOfDerivativeAndFunctionOverFunctionSquaredClosedForm_holds_of_laws (L : InterpretationLaws I P) (rd : DerivativeHeadHasItsMeaning I) :
    AntiderivativeHoldsForAllExponents I P "x" rubi09_01Rule020SumOfDerivativeAndFunctionOverFunctionSquaredClosedForm.conditions rubi09_01Rule020SumOfDerivativeAndFunctionOverFunctionSquaredClosedForm.body rubi09_01Rule020SumOfDerivativeAndFunctionOverFunctionSquaredClosedForm.result := by
  refine L.antiderivative_holds_near_point fun env hc t hF => ?_
  rw [rubi09_01Rule020SumOfDerivativeAndFunctionOverFunctionSquaredClosedForm] at hF ⊢
  read_rule at hF ⊢
  have k1 := rd.near (f := "f") (hF.mono fun v hv => by tauto)
  have k2 := rd.near (f := "g") (hF.mono fun v hv => by tauto)
  have h0 : I.ext.fn "g" [t] ≠ 0 := fun h => hF.self_of_nhds.2.2 (by rw [h]; ring)
  exact ⟨_, _, k1.self_of_nhds.fun_mul (k2.self_of_nhds.fun_inv h0), by (try read_rule); field_simp, hF.mono fun v hv => by
    have hg : I.ext.fn "g" [v] ≠ 0 := fun h => hv.2.2 (by rw [h]; ring)
    read_rule
    tauto⟩

theorem rubi09_01Rule020SumOfDerivativeAndFunctionOverFunctionSquaredClosedForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi09_01Rule020SumOfDerivativeAndFunctionOverFunctionSquaredClosedForm.heads rubi09_01Rule020SumOfDerivativeAndFunctionOverFunctionSquaredClosedForm .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi09_01Rule020SumOfDerivativeAndFunctionOverFunctionSquaredClosedForm.heads, Heads.derivative], fun E hE =>
    rubi09_01Rule020SumOfDerivativeAndFunctionOverFunctionSquaredClosedForm_holds_of_laws (.realWithHeads E)
      (derivativeHeadHasItsMeaning_real (by simp [rubi09_01Rule020SumOfDerivativeAndFunctionOverFunctionSquaredClosedForm.heads]) hE)⟩

theorem rubi09_01Rule020SumOfDerivativeAndFunctionOverFunctionSquaredClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi09_01Rule020SumOfDerivativeAndFunctionOverFunctionSquaredClosedForm.heads rubi09_01Rule020SumOfDerivativeAndFunctionOverFunctionSquaredClosedForm .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi09_01Rule020SumOfDerivativeAndFunctionOverFunctionSquaredClosedForm.heads, Heads.derivative], fun E hE =>
    rubi09_01Rule020SumOfDerivativeAndFunctionOverFunctionSquaredClosedForm_holds_of_laws (.complexWithHeads E)
      (derivativeHeadHasItsMeaning_complex (by simp [rubi09_01Rule020SumOfDerivativeAndFunctionOverFunctionSquaredClosedForm.heads]) hE)⟩

end

end OSR.Rubi
