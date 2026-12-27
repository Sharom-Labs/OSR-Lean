module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_03_05.StatedRules001To020
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.AffineSubstitution

/-! # Affine change of the inverse hyperbolic argument with an independent affine weight -/

@[expose] public section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower

private def arctanhWeight (r : Bool) (z : Expr) : Expr :=
  .pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh
    (if r then .pow z (.int (-1)) else z)))) (.var "p")

private theorem affine_arctanh_weight {𝕜 : Type} [NontriviallyNormedField 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} {env : String → 𝕜} {v : 𝕜} (r : Bool) :
    EqualValues I P (Function.update env "x" v) (Function.update env "x" (env "c" + env "d" * v))
      (arctanhWeight r (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))
      (arctanhWeight r (.var "x")) := by
  cases r
  · exact .pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.app1 _ .of_linear_substitution))) (.var rfl) (by decide)
  · exact .pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.app1 _ (.pow .of_linear_substitution (.int _) (by decide)))))
      (.var rfl) (by decide)

/-- Change the argument coordinate while preserving the full defined domain of both powers. -/
def rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02WithNonzeroSlope : CalculusRule :=
  { rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02 with
    id := "integration.rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02WithNonzeroSlope"
    conditions := [.ne (.var "d") (.int 0)]
    description := "Change the affine argument coordinate with no restriction on the powers" }

private theorem rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02WithNonzeroSlope_holds_of_laws {𝕜 : Type} [RCLike 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02WithNonzeroSlope.conditions
      rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02WithNonzeroSlope.body rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02WithNonzeroSlope.result rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02WithNonzeroSlope.integrals rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02WithNonzeroSlope.substs :=
  substitutionHoldsForAllExponents_affine K "c" "d" (fun _ hc =>
    env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 0) rfl)))
    fun _ _ hd _ => .app2 _ (.pow (.linear_of_affine_substitution K hd) (.var rfl) (by decide))
      (affine_arctanh_weight false)

theorem rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02WithNonzeroSlope_holds_real :
    rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02WithNonzeroSlope.HoldsForAllExponents .real :=
  rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02WithNonzeroSlope_holds_of_laws PowerDerivativeLaws.real

theorem rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02WithNonzeroSlope_holds_complex :
    rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02WithNonzeroSlope.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02WithNonzeroSlope_holds_of_laws PowerDerivativeLaws.complex

/-- Change the argument coordinate while preserving the full defined domain of both powers. -/
def rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionWithNonzeroSlope : CalculusRule :=
  { rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitution with
    id := "integration.rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionWithNonzeroSlope"
    conditions := [.ne (.var "d") (.int 0)]
    description := "Change the affine argument coordinate with no restriction on the powers" }

private theorem rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionWithNonzeroSlope_holds_of_laws {𝕜 : Type} [RCLike 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionWithNonzeroSlope.conditions
      rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionWithNonzeroSlope.body rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionWithNonzeroSlope.result rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionWithNonzeroSlope.integrals rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionWithNonzeroSlope.substs :=
  substitutionHoldsForAllExponents_affine K "c" "d" (fun _ hc =>
    env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 0) rfl)))
    fun _ _ hd _ => .app2 _ (.pow (.linear_of_affine_substitution K hd) (.var rfl) (by decide))
      (affine_arctanh_weight false)

theorem rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionWithNonzeroSlope_holds_real :
    rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionWithNonzeroSlope.HoldsForAllExponents .real :=
  rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionWithNonzeroSlope_holds_of_laws PowerDerivativeLaws.real

theorem rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionWithNonzeroSlope_holds_complex :
    rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionWithNonzeroSlope.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionWithNonzeroSlope_holds_of_laws PowerDerivativeLaws.complex

/-- Change the argument coordinate while preserving the full defined domain of both powers. -/
def rubi07_03_05Rule010LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02WithNonzeroSlope : CalculusRule :=
  { rubi07_03_05Rule010LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02 with
    id := "integration.rubi07_03_05Rule010LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02WithNonzeroSlope"
    conditions := [.ne (.var "d") (.int 0)]
    description := "Change the affine argument coordinate with no restriction on the powers" }

private theorem rubi07_03_05Rule010LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02WithNonzeroSlope_holds_of_laws {𝕜 : Type} [RCLike 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi07_03_05Rule010LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02WithNonzeroSlope.conditions
      rubi07_03_05Rule010LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02WithNonzeroSlope.body rubi07_03_05Rule010LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02WithNonzeroSlope.result rubi07_03_05Rule010LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02WithNonzeroSlope.integrals rubi07_03_05Rule010LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02WithNonzeroSlope.substs :=
  substitutionHoldsForAllExponents_affine K "c" "d" (fun _ hc =>
    env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 0) rfl)))
    fun _ _ hd _ => .app2 _ (.pow (.linear_of_affine_substitution K hd) (.var rfl) (by decide))
      (affine_arctanh_weight true)

theorem rubi07_03_05Rule010LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02WithNonzeroSlope_holds_real :
    rubi07_03_05Rule010LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02WithNonzeroSlope.HoldsForAllExponents .real :=
  rubi07_03_05Rule010LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02WithNonzeroSlope_holds_of_laws PowerDerivativeLaws.real

theorem rubi07_03_05Rule010LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02WithNonzeroSlope_holds_complex :
    rubi07_03_05Rule010LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02WithNonzeroSlope.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_03_05Rule010LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02WithNonzeroSlope_holds_of_laws PowerDerivativeLaws.complex

/-- Change the argument coordinate while preserving the full defined domain of both powers. -/
def rubi07_03_05Rule010LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionWithNonzeroSlope : CalculusRule :=
  { rubi07_03_05Rule010LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitution with
    id := "integration.rubi07_03_05Rule010LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionWithNonzeroSlope"
    conditions := [.ne (.var "d") (.int 0)]
    description := "Change the affine argument coordinate with no restriction on the powers" }

private theorem rubi07_03_05Rule010LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionWithNonzeroSlope_holds_of_laws {𝕜 : Type} [RCLike 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi07_03_05Rule010LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionWithNonzeroSlope.conditions
      rubi07_03_05Rule010LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionWithNonzeroSlope.body rubi07_03_05Rule010LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionWithNonzeroSlope.result rubi07_03_05Rule010LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionWithNonzeroSlope.integrals rubi07_03_05Rule010LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionWithNonzeroSlope.substs :=
  substitutionHoldsForAllExponents_affine K "c" "d" (fun _ hc =>
    env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 0) rfl)))
    fun _ _ hd _ => .app2 _ (.pow (.linear_of_affine_substitution K hd) (.var rfl) (by decide))
      (affine_arctanh_weight true)

theorem rubi07_03_05Rule010LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionWithNonzeroSlope_holds_real :
    rubi07_03_05Rule010LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionWithNonzeroSlope.HoldsForAllExponents .real :=
  rubi07_03_05Rule010LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionWithNonzeroSlope_holds_of_laws PowerDerivativeLaws.real

theorem rubi07_03_05Rule010LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionWithNonzeroSlope_holds_complex :
    rubi07_03_05Rule010LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionWithNonzeroSlope.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_03_05Rule010LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionWithNonzeroSlope_holds_of_laws PowerDerivativeLaws.complex

end OSR.Rubi
