module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_01_04.StatedRules001To023WithPowersOfLinearInArccosOrArcsin
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-! When the matched radicand is identically zero, the root makes the integrand zero on its
own domain. The written recurrence need not have a value there. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- An identically zero radicand gives the zero primitive without adding to the source. -/
def rubi05_01_04Rule019XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReductionAtZeroRadicand : CalculusRule :=
  { rubi05_01_04Rule019XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReduction with
    id := rubi05_01_04Rule019XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReduction.id ++ "AtZeroRadicand"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.1 Inverse sine/5.1.4 (f x)^m (d+e x^2)^p (a+b arcsin(c x))^n.m:19"
    shape := .antideriv
    result := .int 0
    integrals := []
    substs := []
    conditions := [.eq (.var "d") (.int 0), .eq (.var "e") (.int 0)] }

private theorem zero_root_019_of_laws {𝕜 : Type} [RCLike 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    AntiderivativeHoldsForAllExponents I P "x" rubi05_01_04Rule019XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReductionAtZeroRadicand.conditions
      rubi05_01_04Rule019XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReductionAtZeroRadicand.body rubi05_01_04Rule019XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReductionAtZeroRadicand.result := by
  intro env hc t _
  have hr : I.root 0 2 = 0 := by simpa using L.root_sq 0 L.root_zero
  simp only [rubi05_01_04Rule019XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReductionAtZeroRadicand, rubi05_01_04Rule019XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReduction] at hc ⊢
  refine ⟨.of_forall fun _ => trivial, ?_⟩
  read_rule
  have hd := (hc (.eq (.var "d") (.int 0)) (by simp)).2.2
  have he := (hc (.eq (.var "e") (.int 0)) (by simp)).2.2
  read_rule at hd he
  simpa [hd, he, hr] using hasDerivAt_const t (0 : 𝕜)

theorem rubi05_01_04Rule019XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReductionAtZeroRadicand_holds_real :
    rubi05_01_04Rule019XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReductionAtZeroRadicand.HoldsForAllExponents .real := zero_root_019_of_laws InterpretationLaws.real

theorem rubi05_01_04Rule019XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReductionAtZeroRadicand_holds_complex :
    rubi05_01_04Rule019XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReductionAtZeroRadicand.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| zero_root_019_of_laws InterpretationLaws.complex

/-- An identically zero radicand gives the zero primitive without adding to the source. -/
def rubi05_01_04Rule020XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReductionAtZeroRadicand : CalculusRule :=
  { rubi05_01_04Rule020XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction with
    id := rubi05_01_04Rule020XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction.id ++ "AtZeroRadicand"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.1 Inverse sine/5.1.4 (f x)^m (d+e x^2)^p (a+b arcsin(c x))^n.m:20"
    shape := .antideriv
    result := .int 0
    integrals := []
    substs := []
    conditions := [.eq (.var "d") (.int 0), .eq (.var "e") (.int 0)] }

private theorem zero_root_020_of_laws {𝕜 : Type} [RCLike 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    AntiderivativeHoldsForAllExponents I P "x" rubi05_01_04Rule020XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReductionAtZeroRadicand.conditions
      rubi05_01_04Rule020XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReductionAtZeroRadicand.body rubi05_01_04Rule020XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReductionAtZeroRadicand.result := by
  intro env hc t _
  have hr : I.root 0 2 = 0 := by simpa using L.root_sq 0 L.root_zero
  simp only [rubi05_01_04Rule020XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReductionAtZeroRadicand, rubi05_01_04Rule020XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction] at hc ⊢
  refine ⟨.of_forall fun _ => trivial, ?_⟩
  read_rule
  have hd := (hc (.eq (.var "d") (.int 0)) (by simp)).2.2
  have he := (hc (.eq (.var "e") (.int 0)) (by simp)).2.2
  read_rule at hd he
  simpa [hd, he, hr] using hasDerivAt_const t (0 : 𝕜)

theorem rubi05_01_04Rule020XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReductionAtZeroRadicand_holds_real :
    rubi05_01_04Rule020XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReductionAtZeroRadicand.HoldsForAllExponents .real := zero_root_020_of_laws InterpretationLaws.real

theorem rubi05_01_04Rule020XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReductionAtZeroRadicand_holds_complex :
    rubi05_01_04Rule020XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReductionAtZeroRadicand.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| zero_root_020_of_laws InterpretationLaws.complex

end OSR.Rubi
