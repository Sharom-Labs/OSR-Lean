module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_02_04.StatedRules001To055
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-! When the matched radicand is identically zero, the root makes the integrand zero on its
own domain. The written recurrence need not have a value there. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- An identically zero radicand gives the zero primitive without adding to the source. -/
def rubi07_02_04Rule015XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccoshReductionAtZeroRadicand : CalculusRule :=
  { rubi07_02_04Rule015XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccoshReduction with
    id := rubi07_02_04Rule015XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccoshReduction.id ++ "AtZeroRadicand"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.4 (f x)^m (d+e x^2)^p (a+b arccosh(c x))^n.m:15"
    shape := .antideriv
    result := .int 0
    integrals := []
    substs := []
    conditions := [.eq (.var "d") (.int 0), .eq (.var "e") (.int 0)] }

private theorem zero_root_015_of_laws {𝕜 : Type} [RCLike 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    AntiderivativeHoldsForAllExponents I P "x" rubi07_02_04Rule015XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccoshReductionAtZeroRadicand.conditions
      rubi07_02_04Rule015XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccoshReductionAtZeroRadicand.body rubi07_02_04Rule015XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccoshReductionAtZeroRadicand.result := by
  intro env hc t _
  have hr : I.root 0 2 = 0 := by simpa using L.root_sq 0 L.root_zero
  simp only [rubi07_02_04Rule015XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccoshReductionAtZeroRadicand, rubi07_02_04Rule015XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccoshReduction] at hc ⊢
  refine ⟨.of_forall fun _ => trivial, ?_⟩
  read_rule
  have hd := (hc (.eq (.var "d") (.int 0)) (by simp)).2.2
  have he := (hc (.eq (.var "e") (.int 0)) (by simp)).2.2
  read_rule at hd he
  simpa [hd, he, hr] using hasDerivAt_const t (0 : 𝕜)

theorem rubi07_02_04Rule015XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccoshReductionAtZeroRadicand_holds_real :
    rubi07_02_04Rule015XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccoshReductionAtZeroRadicand.HoldsForAllExponents .real := zero_root_015_of_laws InterpretationLaws.real

theorem rubi07_02_04Rule015XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccoshReductionAtZeroRadicand_holds_complex :
    rubi07_02_04Rule015XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccoshReductionAtZeroRadicand.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| zero_root_015_of_laws InterpretationLaws.complex

/-- An identically zero radicand gives the zero primitive without adding to the source. -/
def rubi07_02_04Rule016XPowerTimesTwoSqrtsOfLinearTimesPowerOfLinearInArccoshReductionAtZeroRadicand : CalculusRule :=
  { rubi07_02_04Rule016XPowerTimesTwoSqrtsOfLinearTimesPowerOfLinearInArccoshReduction with
    id := rubi07_02_04Rule016XPowerTimesTwoSqrtsOfLinearTimesPowerOfLinearInArccoshReduction.id ++ "AtZeroRadicand"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.4 (f x)^m (d+e x^2)^p (a+b arccosh(c x))^n.m:16"
    shape := .antideriv
    result := .int 0
    integrals := []
    substs := []
    conditions := [.or (.eq (.var "d1") (.int 0)) (.eq (.var "d2") (.int 0)),
      .or (.eq (.var "e1") (.int 0)) (.eq (.var "e2") (.int 0)),
      .or (.eq (.var "d1") (.int 0)) (.eq (.var "e2") (.int 0)),
      .or (.eq (.var "d2") (.int 0)) (.eq (.var "e1") (.int 0))] }

private theorem zero_root_016_of_laws {𝕜 : Type} [RCLike 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    AntiderivativeHoldsForAllExponents I P "x" rubi07_02_04Rule016XPowerTimesTwoSqrtsOfLinearTimesPowerOfLinearInArccoshReductionAtZeroRadicand.conditions
      rubi07_02_04Rule016XPowerTimesTwoSqrtsOfLinearTimesPowerOfLinearInArccoshReductionAtZeroRadicand.body rubi07_02_04Rule016XPowerTimesTwoSqrtsOfLinearTimesPowerOfLinearInArccoshReductionAtZeroRadicand.result := by
  intro env hc t _
  have hr : I.root 0 2 = 0 := by simpa using L.root_sq 0 L.root_zero
  simp only [rubi07_02_04Rule016XPowerTimesTwoSqrtsOfLinearTimesPowerOfLinearInArccoshReductionAtZeroRadicand, rubi07_02_04Rule016XPowerTimesTwoSqrtsOfLinearTimesPowerOfLinearInArccoshReduction] at hc ⊢
  refine ⟨.of_forall fun _ => trivial, ?_⟩
  read_rule
  have h1 := hc (.or (.eq (.var "d1") (.int 0)) (.eq (.var "d2") (.int 0))) (by simp)
  have h2 := hc (.or (.eq (.var "e1") (.int 0)) (.eq (.var "e2") (.int 0))) (by simp)
  have h3 := hc (.or (.eq (.var "d1") (.int 0)) (.eq (.var "e2") (.int 0))) (by simp)
  have h4 := hc (.or (.eq (.var "d2") (.int 0)) (.eq (.var "e1") (.int 0))) (by simp)
  read_rule at h1 h2 h3 h4
  have h : (env "d1" = 0 ∧ env "e1" = 0) ∨ (env "d2" = 0 ∧ env "e2" = 0) := by tauto
  rcases h with ⟨hd, he⟩ | ⟨hd, he⟩ <;> simpa [hd, he, hr] using hasDerivAt_const t (0 : 𝕜)

theorem rubi07_02_04Rule016XPowerTimesTwoSqrtsOfLinearTimesPowerOfLinearInArccoshReductionAtZeroRadicand_holds_real :
    rubi07_02_04Rule016XPowerTimesTwoSqrtsOfLinearTimesPowerOfLinearInArccoshReductionAtZeroRadicand.HoldsForAllExponents .real := zero_root_016_of_laws InterpretationLaws.real

theorem rubi07_02_04Rule016XPowerTimesTwoSqrtsOfLinearTimesPowerOfLinearInArccoshReductionAtZeroRadicand_holds_complex :
    rubi07_02_04Rule016XPowerTimesTwoSqrtsOfLinearTimesPowerOfLinearInArccoshReductionAtZeroRadicand.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| zero_root_016_of_laws InterpretationLaws.complex

end OSR.Rubi
