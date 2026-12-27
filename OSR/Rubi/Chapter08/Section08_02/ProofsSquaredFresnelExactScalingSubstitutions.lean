module

public import OSR.FractionalPower.PrincipalValues.RulesWithCutConditions
public import OSR.Rubi.Chapter08.Section08_02.StatedRules001To018OfPowersOfFresnelSAndFresnelC
public import OSR.Toolkit.ErrorIntegrals
public import OSR.Toolkit.ReductionScale
import Mathlib.Data.String.Basic
import OSR.FractionalPower.WithExt
import OSR.Rubi.Stated.Common
import OSR.Toolkit.AffinePowerScaling
import OSR.Toolkit.ElementaryDerivatives
import OSR.Toolkit.LawsWithHeads

@[expose] public section
noncomputable section

/-! # Exact scaling substitutions for affine powers times squared Fresnel integrals -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The written substitution for RUBI 8.2 #15, with the constant-weight case as well as the affine scaling cases. -/
def rubi08_02Rule015LinearPowerTimesFresnelSSquaredSubstitutionWithExactPowerScaling : CalculusRule := { rubi08_02Rule015LinearPowerTimesFresnelSSquaredSubstitution with
  id := "integration.rubi08_02Rule015LinearPowerTimesFresnelSSquaredSubstitutionWithExactPowerScaling"
  legacyId := some "rubi:8 Special functions/8.2 Fresnel integral functions:15"
  conditions := [.ne (.var "b") (.int 0), .or (.or (.int (.var "m")) (.gt (.var "b") (.int 0))) (.eq (.var "d") (.int 0)),
    .or (.or (.int (.var "m")) (.gt (.var "b") (.int 0)))
        (.eq (.pow (.app2 .mul (.var "b") (.var "c")) (.var "m"))
          (.app2 .mul (.pow (.var "b") (.var "m")) (.pow (.var "c") (.var "m"))))] }

noncomputable def rubi08_02Rule015LinearPowerTimesFresnelSSquaredSubstitutionWithExactPowerScaling.heads : List HeadSemantics := rubi08_02Rule015LinearPowerTimesFresnelSSquaredSubstitution.heads

theorem rubi08_02Rule015LinearPowerTimesFresnelSSquaredSubstitutionWithExactPowerScaling_holds_of_laws (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (S : PositiveScaleLaws I P) {G : 𝕜 → 𝕜} (hE : FresnelSHeadHasItsMeaning I G) :
    SubstitutionHoldsForAllExponents I P "x" rubi08_02Rule015LinearPowerTimesFresnelSSquaredSubstitutionWithExactPowerScaling.conditions rubi08_02Rule015LinearPowerTimesFresnelSSquaredSubstitutionWithExactPowerScaling.body rubi08_02Rule015LinearPowerTimesFresnelSSquaredSubstitutionWithExactPowerScaling.result rubi08_02Rule015LinearPowerTimesFresnelSSquaredSubstitutionWithExactPowerScaling.integrals
        rubi08_02Rule015LinearPowerTimesFresnelSSquaredSubstitutionWithExactPowerScaling.substs := by
  intro env hcs t hF
  simp [rubi08_02Rule015LinearPowerTimesFresnelSSquaredSubstitutionWithExactPowerScaling, rubi08_02Rule015LinearPowerTimesFresnelSSquaredSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers, hE.head,
      hE.dom, I.toInt?_eq,
    K.pow_neg_one, K.pow_two]
    at hcs hF ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "a" = a, env "b" = b at *
  obtain ⟨hb, hd, hfactor⟩ := hcs
  obtain ⟨h, hcoef, hne, hsplit⟩ :=
    scale_affine_power K A S (a := a) hb hd hfactor hF.self_of_nhds
  refine ⟨K.defined_affine_nhds h, fun Φ H1 => ⟨⟨hcoef, .inl hne⟩, ?_⟩⟩
  refine ((H1.comp t hasDerivAt_const_add_const_mul).const_mul (P.pow b (m + 1))⁻¹).congr_deriv ?_
  calc
    _ = ((P.pow b (m + 1))⁻¹ * (P.pow (b * c + -(a * d) + d * (a + b * t)) m * b)) *
        (G (a + b * t)) ^ 2 := by ring
    _ = _ := by rw [hsplit]

theorem rubi08_02Rule015LinearPowerTimesFresnelSSquaredSubstitutionWithExactPowerScaling_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_02Rule015LinearPowerTimesFresnelSSquaredSubstitutionWithExactPowerScaling.heads rubi08_02Rule015LinearPowerTimesFresnelSSquaredSubstitutionWithExactPowerScaling .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_02Rule015LinearPowerTimesFresnelSSquaredSubstitutionWithExactPowerScaling.heads, rubi08_02Rule015LinearPowerTimesFresnelSSquaredSubstitution.heads, Heads.fresnelS], fun E hE => rubi08_02Rule015LinearPowerTimesFresnelSSquaredSubstitutionWithExactPowerScaling_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (PowerAlgebraLaws.real_with_heads E) (PositiveScaleLaws.realWithHeads E)
    (FresnelSHeadHasItsMeaning.real (by simp [rubi08_02Rule015LinearPowerTimesFresnelSSquaredSubstitutionWithExactPowerScaling.heads, rubi08_02Rule015LinearPowerTimesFresnelSSquaredSubstitution.heads]) hE)⟩

theorem rubi08_02Rule015LinearPowerTimesFresnelSSquaredSubstitutionWithExactPowerScaling_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi08_02Rule015LinearPowerTimesFresnelSSquaredSubstitutionWithExactPowerScaling.heads rubi08_02Rule015LinearPowerTimesFresnelSSquaredSubstitutionWithExactPowerScaling .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_02Rule015LinearPowerTimesFresnelSSquaredSubstitutionWithExactPowerScaling.heads, rubi08_02Rule015LinearPowerTimesFresnelSSquaredSubstitution.heads, Heads.fresnelS], fun E hE => rubi08_02Rule015LinearPowerTimesFresnelSSquaredSubstitutionWithExactPowerScaling_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (PowerAlgebraLaws.complex_with_heads E) (PositiveScaleLaws.complexWithHeads E)
    (FresnelSHeadHasItsMeaning.complex (by simp [rubi08_02Rule015LinearPowerTimesFresnelSSquaredSubstitutionWithExactPowerScaling.heads, rubi08_02Rule015LinearPowerTimesFresnelSSquaredSubstitution.heads]) hE)⟩

open OSR.Calculus in
/-- `rubi08_02Rule015LinearPowerTimesFresnelSSquaredSubstitutionWithExactPowerScaling`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi08_02Rule015LinearPowerTimesFresnelSSquaredSubstitutionWithExactPowerScalingWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi08_02Rule015LinearPowerTimesFresnelSSquaredSubstitutionWithExactPowerScaling.withConstantsOffCut with id := "integration.rubi08_02Rule015LinearPowerTimesFresnelSSquaredSubstitutionWithExactPowerScalingWithConstantsOffCut" }

/-- The heads of `rubi08_02Rule015LinearPowerTimesFresnelSSquaredSubstitutionWithExactPowerScalingWithConstantsOffCut`. -/
noncomputable def rubi08_02Rule015LinearPowerTimesFresnelSSquaredSubstitutionWithExactPowerScalingWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi08_02Rule015LinearPowerTimesFresnelSSquaredSubstitutionWithExactPowerScaling.heads

theorem rubi08_02Rule015LinearPowerTimesFresnelSSquaredSubstitutionWithExactPowerScalingWithConstantsOffCut_holds_complex : OSR.Rubi.rubi08_02Rule015LinearPowerTimesFresnelSSquaredSubstitutionWithExactPowerScalingWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi08_02Rule015LinearPowerTimesFresnelSSquaredSubstitutionWithExactPowerScalingWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi08_02Rule015LinearPowerTimesFresnelSSquaredSubstitutionWithExactPowerScaling.heads, rubi08_02Rule015LinearPowerTimesFresnelSSquaredSubstitution.heads] <;> decide) rubi08_02Rule015LinearPowerTimesFresnelSSquaredSubstitutionWithExactPowerScaling_holds_off_all_cuts

/-- The written substitution for RUBI 8.2 #16, with the constant-weight case as well as the affine scaling cases. -/
def rubi08_02Rule016LinearPowerTimesFresnelCSquaredSubstitutionWithExactPowerScaling : CalculusRule := { rubi08_02Rule016LinearPowerTimesFresnelCSquaredSubstitution with
  id := "integration.rubi08_02Rule016LinearPowerTimesFresnelCSquaredSubstitutionWithExactPowerScaling"
  legacyId := some "rubi:8 Special functions/8.2 Fresnel integral functions:16"
  conditions := [.ne (.var "b") (.int 0), .or (.or (.int (.var "m")) (.gt (.var "b") (.int 0))) (.eq (.var "d") (.int 0)),
    .or (.or (.int (.var "m")) (.gt (.var "b") (.int 0)))
        (.eq (.pow (.app2 .mul (.var "b") (.var "c")) (.var "m"))
          (.app2 .mul (.pow (.var "b") (.var "m")) (.pow (.var "c") (.var "m"))))] }

noncomputable def rubi08_02Rule016LinearPowerTimesFresnelCSquaredSubstitutionWithExactPowerScaling.heads : List HeadSemantics := rubi08_02Rule016LinearPowerTimesFresnelCSquaredSubstitution.heads

theorem rubi08_02Rule016LinearPowerTimesFresnelCSquaredSubstitutionWithExactPowerScaling_holds_of_laws (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (S : PositiveScaleLaws I P) {G : 𝕜 → 𝕜} (hEc : FresnelCHeadHasItsMeaning I G) :
    SubstitutionHoldsForAllExponents I P "x" rubi08_02Rule016LinearPowerTimesFresnelCSquaredSubstitutionWithExactPowerScaling.conditions rubi08_02Rule016LinearPowerTimesFresnelCSquaredSubstitutionWithExactPowerScaling.body rubi08_02Rule016LinearPowerTimesFresnelCSquaredSubstitutionWithExactPowerScaling.result rubi08_02Rule016LinearPowerTimesFresnelCSquaredSubstitutionWithExactPowerScaling.integrals
        rubi08_02Rule016LinearPowerTimesFresnelCSquaredSubstitutionWithExactPowerScaling.substs := by
  intro env hcs t hF
  simp [rubi08_02Rule016LinearPowerTimesFresnelCSquaredSubstitutionWithExactPowerScaling, rubi08_02Rule016LinearPowerTimesFresnelCSquaredSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers, hEc.head,
      hEc.dom, I.toInt?_eq,
    K.pow_neg_one, K.pow_two]
    at hcs hF ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "a" = a, env "b" = b at *
  obtain ⟨hb, hd, hfactor⟩ := hcs
  obtain ⟨h, hcoef, hne, hsplit⟩ :=
    scale_affine_power K A S (a := a) hb hd hfactor hF.self_of_nhds
  refine ⟨K.defined_affine_nhds h, fun Φ H1 => ⟨⟨hcoef, .inl hne⟩, ?_⟩⟩
  refine ((H1.comp t hasDerivAt_const_add_const_mul).const_mul (P.pow b (m + 1))⁻¹).congr_deriv ?_
  calc
    _ = ((P.pow b (m + 1))⁻¹ * (P.pow (b * c + -(a * d) + d * (a + b * t)) m * b)) *
        (G (a + b * t)) ^ 2 := by ring
    _ = _ := by rw [hsplit]

theorem rubi08_02Rule016LinearPowerTimesFresnelCSquaredSubstitutionWithExactPowerScaling_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_02Rule016LinearPowerTimesFresnelCSquaredSubstitutionWithExactPowerScaling.heads rubi08_02Rule016LinearPowerTimesFresnelCSquaredSubstitutionWithExactPowerScaling .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_02Rule016LinearPowerTimesFresnelCSquaredSubstitutionWithExactPowerScaling.heads, rubi08_02Rule016LinearPowerTimesFresnelCSquaredSubstitution.heads, Heads.fresnelC], fun E hE => rubi08_02Rule016LinearPowerTimesFresnelCSquaredSubstitutionWithExactPowerScaling_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (PowerAlgebraLaws.real_with_heads E) (PositiveScaleLaws.realWithHeads E)
    (FresnelCHeadHasItsMeaning.real (by simp [rubi08_02Rule016LinearPowerTimesFresnelCSquaredSubstitutionWithExactPowerScaling.heads, rubi08_02Rule016LinearPowerTimesFresnelCSquaredSubstitution.heads]) hE)⟩

theorem rubi08_02Rule016LinearPowerTimesFresnelCSquaredSubstitutionWithExactPowerScaling_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi08_02Rule016LinearPowerTimesFresnelCSquaredSubstitutionWithExactPowerScaling.heads rubi08_02Rule016LinearPowerTimesFresnelCSquaredSubstitutionWithExactPowerScaling .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_02Rule016LinearPowerTimesFresnelCSquaredSubstitutionWithExactPowerScaling.heads, rubi08_02Rule016LinearPowerTimesFresnelCSquaredSubstitution.heads, Heads.fresnelC], fun E hE => rubi08_02Rule016LinearPowerTimesFresnelCSquaredSubstitutionWithExactPowerScaling_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (PowerAlgebraLaws.complex_with_heads E) (PositiveScaleLaws.complexWithHeads E)
    (FresnelCHeadHasItsMeaning.complex (by simp [rubi08_02Rule016LinearPowerTimesFresnelCSquaredSubstitutionWithExactPowerScaling.heads, rubi08_02Rule016LinearPowerTimesFresnelCSquaredSubstitution.heads]) hE)⟩

open OSR.Calculus in
/-- `rubi08_02Rule016LinearPowerTimesFresnelCSquaredSubstitutionWithExactPowerScaling`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi08_02Rule016LinearPowerTimesFresnelCSquaredSubstitutionWithExactPowerScalingWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi08_02Rule016LinearPowerTimesFresnelCSquaredSubstitutionWithExactPowerScaling.withConstantsOffCut with id := "integration.rubi08_02Rule016LinearPowerTimesFresnelCSquaredSubstitutionWithExactPowerScalingWithConstantsOffCut" }

/-- The heads of `rubi08_02Rule016LinearPowerTimesFresnelCSquaredSubstitutionWithExactPowerScalingWithConstantsOffCut`. -/
noncomputable def rubi08_02Rule016LinearPowerTimesFresnelCSquaredSubstitutionWithExactPowerScalingWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi08_02Rule016LinearPowerTimesFresnelCSquaredSubstitutionWithExactPowerScaling.heads

theorem rubi08_02Rule016LinearPowerTimesFresnelCSquaredSubstitutionWithExactPowerScalingWithConstantsOffCut_holds_complex : OSR.Rubi.rubi08_02Rule016LinearPowerTimesFresnelCSquaredSubstitutionWithExactPowerScalingWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi08_02Rule016LinearPowerTimesFresnelCSquaredSubstitutionWithExactPowerScalingWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi08_02Rule016LinearPowerTimesFresnelCSquaredSubstitutionWithExactPowerScaling.heads, rubi08_02Rule016LinearPowerTimesFresnelCSquaredSubstitution.heads] <;> decide) rubi08_02Rule016LinearPowerTimesFresnelCSquaredSubstitutionWithExactPowerScaling_holds_off_all_cuts

end OSR.Rubi
