module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_01_04.StatedRules001To030
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-! When the matched radicand is identically zero, the root makes the integrand zero on its
own domain. The written recurrence need not have a value there. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- An identically zero radicand gives the zero primitive without adding to the source. -/
def rubi07_01_04Rule010XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReductionAtZeroRadicand : CalculusRule :=
  { rubi07_01_04Rule010XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReduction with
    id := rubi07_01_04Rule010XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReduction.id ++ "AtZeroRadicand"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.4 (f x)^m (d+e x^2)^p (a+b arcsinh(c x))^n.m:10"
    shape := .antideriv
    result := .int 0
    integrals := []
    substs := []
    conditions := [.eq (.var "d") (.int 0), .eq (.var "e") (.int 0)] }

private theorem zero_root_010_of_laws {𝕜 : Type} [RCLike 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    AntiderivativeHoldsForAllExponents I P "x" rubi07_01_04Rule010XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReductionAtZeroRadicand.conditions
      rubi07_01_04Rule010XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReductionAtZeroRadicand.body rubi07_01_04Rule010XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReductionAtZeroRadicand.result := by
  intro env hc t _
  have hr : I.root 0 2 = 0 := by simpa using L.root_sq 0 L.root_zero
  simp only [rubi07_01_04Rule010XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReductionAtZeroRadicand, rubi07_01_04Rule010XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReduction] at hc ⊢
  refine ⟨.of_forall fun _ => trivial, ?_⟩
  read_rule
  have hd := (hc (.eq (.var "d") (.int 0)) (by simp)).2.2
  have he := (hc (.eq (.var "e") (.int 0)) (by simp)).2.2
  read_rule at hd he
  simpa [hd, he, hr] using hasDerivAt_const t (0 : 𝕜)

theorem rubi07_01_04Rule010XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReductionAtZeroRadicand_holds_real :
    rubi07_01_04Rule010XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReductionAtZeroRadicand.HoldsForAllExponents .real := zero_root_010_of_laws InterpretationLaws.real

theorem rubi07_01_04Rule010XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReductionAtZeroRadicand_holds_complex :
    rubi07_01_04Rule010XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReductionAtZeroRadicand.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| zero_root_010_of_laws InterpretationLaws.complex

end OSR.Rubi
