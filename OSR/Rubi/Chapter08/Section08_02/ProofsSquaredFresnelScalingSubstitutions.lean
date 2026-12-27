module

public import OSR.FractionalPower.PrincipalValues.RulesWithCutConditions
public import OSR.Rubi.Chapter08.Section08_02.StatedRules001To018OfPowersOfFresnelSAndFresnelC
public import OSR.Toolkit.ErrorIntegrals
public import OSR.Toolkit.ReductionScale
import Mathlib.Data.String.Basic
import OSR.FractionalPower.WithExt
import OSR.Rubi.Stated.Common
import OSR.Toolkit.ElementaryDerivatives
import OSR.Toolkit.LawsWithHeads

@[expose] public section
noncomputable section

/-! # Scaling substitutions for affine powers times squared Fresnel integrals -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

private theorem scale_affine_power (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P)
    (S : PositiveScaleLaws I P) {a b c d m t : 𝕜} (hb : b ≠ 0)
    (hscale : (∃ k : ℤ, m = k) ∨ I.lt 0 b) (hs : P.powDefined (c + d * t) m) :
    P.powDefined (b * c + -(a * d) + d * (a + b * t)) m ∧
    P.powDefined b (m + 1) ∧ P.pow b (m + 1) ≠ 0 ∧
    (P.pow b (m + 1))⁻¹ * (P.pow (b * c + -(a * d) + d * (a + b * t)) m * b) =
      P.pow (c + d * t) m := by
  have e : b * c + -(a * d) + d * (a + b * t) = b * (c + d * t) := by ring
  have h := S.scale b (c + d * t) m hscale hb hs
  obtain ⟨hb₀, hsplit⟩ := A.mul_base b (c + d * t) m hscale h hs
  have hb₁ := K.defined_of_eq_add_int 1 hb₀ (show m + 1 = m + ((1 : ℤ) : 𝕜) by simp)
  refine ⟨e ▸ h, hb₁, A.ne_zero _ _ hb₁, ?_⟩
  rw [e, hsplit, K.pow_add_one _ hb]
  have hn := A.ne_zero _ _ hb₀
  field_simp


/-- The written substitution for RUBI 8.2 #15, where the affine scale splits from the power. -/
def rubi08_02Rule015LinearPowerTimesFresnelSSquaredSubstitutionWithPowerScaling : CalculusRule := { rubi08_02Rule015LinearPowerTimesFresnelSSquaredSubstitution with
  id := "integration.rubi08_02Rule015LinearPowerTimesFresnelSSquaredSubstitutionWithPowerScaling"
  legacyId := some "rubi:8 Special functions/8.2 Fresnel integral functions:15"
  conditions := [.ne (.var "b") (.int 0), .or (.int (.var "m")) (.gt (.var "b") (.int 0))] }

noncomputable def rubi08_02Rule015LinearPowerTimesFresnelSSquaredSubstitutionWithPowerScaling.heads : List HeadSemantics := rubi08_02Rule015LinearPowerTimesFresnelSSquaredSubstitution.heads

theorem rubi08_02Rule015LinearPowerTimesFresnelSSquaredSubstitutionWithPowerScaling_holds_of_laws (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (S : PositiveScaleLaws I P) {G : 𝕜 → 𝕜} (hE : FresnelSHeadHasItsMeaning I G) :
    SubstitutionHoldsForAllExponents I P "x" rubi08_02Rule015LinearPowerTimesFresnelSSquaredSubstitutionWithPowerScaling.conditions rubi08_02Rule015LinearPowerTimesFresnelSSquaredSubstitutionWithPowerScaling.body rubi08_02Rule015LinearPowerTimesFresnelSSquaredSubstitutionWithPowerScaling.result rubi08_02Rule015LinearPowerTimesFresnelSSquaredSubstitutionWithPowerScaling.integrals
        rubi08_02Rule015LinearPowerTimesFresnelSSquaredSubstitutionWithPowerScaling.substs := by
  intro env hcs t hF
  simp [rubi08_02Rule015LinearPowerTimesFresnelSSquaredSubstitutionWithPowerScaling, rubi08_02Rule015LinearPowerTimesFresnelSSquaredSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers, hE.head,
      hE.dom, I.toInt?_eq,
    K.pow_neg_one, K.pow_two]
    at hcs hF ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "a" = a, env "b" = b at *
  obtain ⟨hb, hscale⟩ := hcs
  obtain ⟨h, hcoef, hne, hsplit⟩ :=
    scale_affine_power K A S (a := a) hb hscale hF.self_of_nhds
  refine ⟨K.defined_affine_nhds h, fun Φ H1 => ⟨⟨hcoef, .inl hne⟩, ?_⟩⟩
  refine ((H1.comp t hasDerivAt_const_add_const_mul).const_mul (P.pow b (m + 1))⁻¹).congr_deriv ?_
  calc
    _ = ((P.pow b (m + 1))⁻¹ * (P.pow (b * c + -(a * d) + d * (a + b * t)) m * b)) *
        (G (a + b * t)) ^ 2 := by ring
    _ = _ := by rw [hsplit]

theorem rubi08_02Rule015LinearPowerTimesFresnelSSquaredSubstitutionWithPowerScaling_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_02Rule015LinearPowerTimesFresnelSSquaredSubstitutionWithPowerScaling.heads rubi08_02Rule015LinearPowerTimesFresnelSSquaredSubstitutionWithPowerScaling .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_02Rule015LinearPowerTimesFresnelSSquaredSubstitutionWithPowerScaling.heads, rubi08_02Rule015LinearPowerTimesFresnelSSquaredSubstitution.heads, Heads.fresnelS], fun E hE => rubi08_02Rule015LinearPowerTimesFresnelSSquaredSubstitutionWithPowerScaling_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (PowerAlgebraLaws.real_with_heads E) (PositiveScaleLaws.realWithHeads E)
    (FresnelSHeadHasItsMeaning.real (by simp [rubi08_02Rule015LinearPowerTimesFresnelSSquaredSubstitutionWithPowerScaling.heads, rubi08_02Rule015LinearPowerTimesFresnelSSquaredSubstitution.heads]) hE)⟩

theorem rubi08_02Rule015LinearPowerTimesFresnelSSquaredSubstitutionWithPowerScaling_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_02Rule015LinearPowerTimesFresnelSSquaredSubstitutionWithPowerScaling.heads rubi08_02Rule015LinearPowerTimesFresnelSSquaredSubstitutionWithPowerScaling .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_02Rule015LinearPowerTimesFresnelSSquaredSubstitutionWithPowerScaling.heads, rubi08_02Rule015LinearPowerTimesFresnelSSquaredSubstitution.heads, Heads.fresnelS], fun E hE => rubi08_02Rule015LinearPowerTimesFresnelSSquaredSubstitutionWithPowerScaling_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (PowerAlgebraLaws.complex_with_heads E) (PositiveScaleLaws.complexWithHeads E)
    (FresnelSHeadHasItsMeaning.complex (by simp [rubi08_02Rule015LinearPowerTimesFresnelSSquaredSubstitutionWithPowerScaling.heads, rubi08_02Rule015LinearPowerTimesFresnelSSquaredSubstitution.heads]) hE)⟩

/-- The written substitution for RUBI 8.2 #16, where the affine scale splits from the power. -/
def rubi08_02Rule016LinearPowerTimesFresnelCSquaredSubstitutionWithPowerScaling : CalculusRule := { rubi08_02Rule016LinearPowerTimesFresnelCSquaredSubstitution with
  id := "integration.rubi08_02Rule016LinearPowerTimesFresnelCSquaredSubstitutionWithPowerScaling"
  legacyId := some "rubi:8 Special functions/8.2 Fresnel integral functions:16"
  conditions := [.ne (.var "b") (.int 0), .or (.int (.var "m")) (.gt (.var "b") (.int 0))] }

noncomputable def rubi08_02Rule016LinearPowerTimesFresnelCSquaredSubstitutionWithPowerScaling.heads : List HeadSemantics := rubi08_02Rule016LinearPowerTimesFresnelCSquaredSubstitution.heads

theorem rubi08_02Rule016LinearPowerTimesFresnelCSquaredSubstitutionWithPowerScaling_holds_of_laws (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (S : PositiveScaleLaws I P) {G : 𝕜 → 𝕜} (hEc : FresnelCHeadHasItsMeaning I G) :
    SubstitutionHoldsForAllExponents I P "x" rubi08_02Rule016LinearPowerTimesFresnelCSquaredSubstitutionWithPowerScaling.conditions rubi08_02Rule016LinearPowerTimesFresnelCSquaredSubstitutionWithPowerScaling.body rubi08_02Rule016LinearPowerTimesFresnelCSquaredSubstitutionWithPowerScaling.result rubi08_02Rule016LinearPowerTimesFresnelCSquaredSubstitutionWithPowerScaling.integrals
        rubi08_02Rule016LinearPowerTimesFresnelCSquaredSubstitutionWithPowerScaling.substs := by
  intro env hcs t hF
  simp [rubi08_02Rule016LinearPowerTimesFresnelCSquaredSubstitutionWithPowerScaling, rubi08_02Rule016LinearPowerTimesFresnelCSquaredSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers, hEc.head,
      hEc.dom, I.toInt?_eq,
    K.pow_neg_one, K.pow_two]
    at hcs hF ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "a" = a, env "b" = b at *
  obtain ⟨hb, hscale⟩ := hcs
  obtain ⟨h, hcoef, hne, hsplit⟩ :=
    scale_affine_power K A S (a := a) hb hscale hF.self_of_nhds
  refine ⟨K.defined_affine_nhds h, fun Φ H1 => ⟨⟨hcoef, .inl hne⟩, ?_⟩⟩
  refine ((H1.comp t hasDerivAt_const_add_const_mul).const_mul (P.pow b (m + 1))⁻¹).congr_deriv ?_
  calc
    _ = ((P.pow b (m + 1))⁻¹ * (P.pow (b * c + -(a * d) + d * (a + b * t)) m * b)) *
        (G (a + b * t)) ^ 2 := by ring
    _ = _ := by rw [hsplit]

theorem rubi08_02Rule016LinearPowerTimesFresnelCSquaredSubstitutionWithPowerScaling_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_02Rule016LinearPowerTimesFresnelCSquaredSubstitutionWithPowerScaling.heads rubi08_02Rule016LinearPowerTimesFresnelCSquaredSubstitutionWithPowerScaling .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_02Rule016LinearPowerTimesFresnelCSquaredSubstitutionWithPowerScaling.heads, rubi08_02Rule016LinearPowerTimesFresnelCSquaredSubstitution.heads, Heads.fresnelC], fun E hE => rubi08_02Rule016LinearPowerTimesFresnelCSquaredSubstitutionWithPowerScaling_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (PowerAlgebraLaws.real_with_heads E) (PositiveScaleLaws.realWithHeads E)
    (FresnelCHeadHasItsMeaning.real (by simp [rubi08_02Rule016LinearPowerTimesFresnelCSquaredSubstitutionWithPowerScaling.heads, rubi08_02Rule016LinearPowerTimesFresnelCSquaredSubstitution.heads]) hE)⟩

theorem rubi08_02Rule016LinearPowerTimesFresnelCSquaredSubstitutionWithPowerScaling_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_02Rule016LinearPowerTimesFresnelCSquaredSubstitutionWithPowerScaling.heads rubi08_02Rule016LinearPowerTimesFresnelCSquaredSubstitutionWithPowerScaling .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_02Rule016LinearPowerTimesFresnelCSquaredSubstitutionWithPowerScaling.heads, rubi08_02Rule016LinearPowerTimesFresnelCSquaredSubstitution.heads, Heads.fresnelC], fun E hE => rubi08_02Rule016LinearPowerTimesFresnelCSquaredSubstitutionWithPowerScaling_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (PowerAlgebraLaws.complex_with_heads E) (PositiveScaleLaws.complexWithHeads E)
    (FresnelCHeadHasItsMeaning.complex (by simp [rubi08_02Rule016LinearPowerTimesFresnelCSquaredSubstitutionWithPowerScaling.heads, rubi08_02Rule016LinearPowerTimesFresnelCSquaredSubstitution.heads]) hE)⟩

/-- When d = 0, the printed substitution only splits the power of the constant b c. -/
def rubi08_02Rule015LinearPowerTimesFresnelSSquaredSubstitutionWithConstantPowerBase : CalculusRule := { rubi08_02Rule015LinearPowerTimesFresnelSSquaredSubstitution with
  id := "integration.rubi08_02Rule015LinearPowerTimesFresnelSSquaredSubstitutionWithConstantPowerBase"
  legacyId := some "rubi:8 Special functions/8.2 Fresnel integral functions:15"
  conditions := [.eq (.var "d") (.int 0),
    .eq (.pow (.app2 .mul (.var "b") (.var "c")) (.var "m"))
      (.app2 .mul (.pow (.var "b") (.var "m")) (.pow (.var "c") (.var "m")))] }

noncomputable def rubi08_02Rule015LinearPowerTimesFresnelSSquaredSubstitutionWithConstantPowerBase.heads : List HeadSemantics := rubi08_02Rule015LinearPowerTimesFresnelSSquaredSubstitution.heads

theorem rubi08_02Rule015LinearPowerTimesFresnelSSquaredSubstitutionWithConstantPowerBase_holds_of_laws (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) {G : 𝕜 → 𝕜} (hE : FresnelSHeadHasItsMeaning I G) :
    SubstitutionHoldsForAllExponents I P "x" rubi08_02Rule015LinearPowerTimesFresnelSSquaredSubstitutionWithConstantPowerBase.conditions rubi08_02Rule015LinearPowerTimesFresnelSSquaredSubstitutionWithConstantPowerBase.body rubi08_02Rule015LinearPowerTimesFresnelSSquaredSubstitutionWithConstantPowerBase.result rubi08_02Rule015LinearPowerTimesFresnelSSquaredSubstitutionWithConstantPowerBase.integrals
        rubi08_02Rule015LinearPowerTimesFresnelSSquaredSubstitutionWithConstantPowerBase.substs := by
  intro env hcs t _
  simp [rubi08_02Rule015LinearPowerTimesFresnelSSquaredSubstitutionWithConstantPowerBase, rubi08_02Rule015LinearPowerTimesFresnelSSquaredSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers, hE.head,
      hE.dom,
    K.pow_neg_one, K.pow_two]
    at hcs ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "a" = a, env "b" = b at *
  obtain ⟨rfl, hbc, ⟨hb, _⟩, hsplit⟩ := hcs
  simp only [mul_zero, neg_zero, zero_mul, add_zero] at *
  have hb₀ := K.ne_zero _ _ hb
  have hb₁ := K.defined_of_eq_add_int 1 hb (show m + 1 = m + ((1 : ℤ) : 𝕜) by simp)
  have hn := A.ne_zero _ _ hb
  refine ⟨Eventually.of_forall (fun _ => hbc), fun Φ H1 => ⟨⟨hb₁, .inl (A.ne_zero _ _ hb₁)⟩, ?_⟩⟩
  refine ((H1.comp t hasDerivAt_const_add_const_mul).const_mul (P.pow b (m + 1))⁻¹).congr_deriv ?_
  rw [hsplit, K.pow_add_one _ hb₀]
  field_simp

theorem rubi08_02Rule015LinearPowerTimesFresnelSSquaredSubstitutionWithConstantPowerBase_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi08_02Rule015LinearPowerTimesFresnelSSquaredSubstitutionWithConstantPowerBase.heads rubi08_02Rule015LinearPowerTimesFresnelSSquaredSubstitutionWithConstantPowerBase .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_02Rule015LinearPowerTimesFresnelSSquaredSubstitutionWithConstantPowerBase.heads, rubi08_02Rule015LinearPowerTimesFresnelSSquaredSubstitution.heads, Heads.fresnelS], fun E hE => rubi08_02Rule015LinearPowerTimesFresnelSSquaredSubstitutionWithConstantPowerBase_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (PowerAlgebraLaws.complex_with_heads E)
    (FresnelSHeadHasItsMeaning.complex (by simp [rubi08_02Rule015LinearPowerTimesFresnelSSquaredSubstitutionWithConstantPowerBase.heads, rubi08_02Rule015LinearPowerTimesFresnelSSquaredSubstitution.heads]) hE)⟩

open OSR.Calculus in
/-- `rubi08_02Rule015LinearPowerTimesFresnelSSquaredSubstitutionWithConstantPowerBase`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi08_02Rule015LinearPowerTimesFresnelSSquaredSubstitutionWithConstantPowerBaseWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi08_02Rule015LinearPowerTimesFresnelSSquaredSubstitutionWithConstantPowerBase.withConstantsOffCut with id := "integration.rubi08_02Rule015LinearPowerTimesFresnelSSquaredSubstitutionWithConstantPowerBaseWithConstantsOffCut" }

/-- The heads of `rubi08_02Rule015LinearPowerTimesFresnelSSquaredSubstitutionWithConstantPowerBaseWithConstantsOffCut`. -/
noncomputable def rubi08_02Rule015LinearPowerTimesFresnelSSquaredSubstitutionWithConstantPowerBaseWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi08_02Rule015LinearPowerTimesFresnelSSquaredSubstitutionWithConstantPowerBase.heads

theorem rubi08_02Rule015LinearPowerTimesFresnelSSquaredSubstitutionWithConstantPowerBaseWithConstantsOffCut_holds_complex : OSR.Rubi.rubi08_02Rule015LinearPowerTimesFresnelSSquaredSubstitutionWithConstantPowerBaseWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi08_02Rule015LinearPowerTimesFresnelSSquaredSubstitutionWithConstantPowerBaseWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi08_02Rule015LinearPowerTimesFresnelSSquaredSubstitutionWithConstantPowerBase.heads, rubi08_02Rule015LinearPowerTimesFresnelSSquaredSubstitution.heads] <;> decide) rubi08_02Rule015LinearPowerTimesFresnelSSquaredSubstitutionWithConstantPowerBase_holds_off_all_cuts

/-- When d = 0, the printed substitution only splits the power of the constant b c. -/
def rubi08_02Rule016LinearPowerTimesFresnelCSquaredSubstitutionWithConstantPowerBase : CalculusRule := { rubi08_02Rule016LinearPowerTimesFresnelCSquaredSubstitution with
  id := "integration.rubi08_02Rule016LinearPowerTimesFresnelCSquaredSubstitutionWithConstantPowerBase"
  legacyId := some "rubi:8 Special functions/8.2 Fresnel integral functions:16"
  conditions := [.eq (.var "d") (.int 0),
    .eq (.pow (.app2 .mul (.var "b") (.var "c")) (.var "m"))
      (.app2 .mul (.pow (.var "b") (.var "m")) (.pow (.var "c") (.var "m")))] }

noncomputable def rubi08_02Rule016LinearPowerTimesFresnelCSquaredSubstitutionWithConstantPowerBase.heads : List HeadSemantics := rubi08_02Rule016LinearPowerTimesFresnelCSquaredSubstitution.heads

theorem rubi08_02Rule016LinearPowerTimesFresnelCSquaredSubstitutionWithConstantPowerBase_holds_of_laws (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) {G : 𝕜 → 𝕜} (hEc : FresnelCHeadHasItsMeaning I G) :
    SubstitutionHoldsForAllExponents I P "x" rubi08_02Rule016LinearPowerTimesFresnelCSquaredSubstitutionWithConstantPowerBase.conditions rubi08_02Rule016LinearPowerTimesFresnelCSquaredSubstitutionWithConstantPowerBase.body rubi08_02Rule016LinearPowerTimesFresnelCSquaredSubstitutionWithConstantPowerBase.result rubi08_02Rule016LinearPowerTimesFresnelCSquaredSubstitutionWithConstantPowerBase.integrals
        rubi08_02Rule016LinearPowerTimesFresnelCSquaredSubstitutionWithConstantPowerBase.substs := by
  intro env hcs t _
  simp [rubi08_02Rule016LinearPowerTimesFresnelCSquaredSubstitutionWithConstantPowerBase, rubi08_02Rule016LinearPowerTimesFresnelCSquaredSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers, hEc.head,
      hEc.dom,
    K.pow_neg_one, K.pow_two]
    at hcs ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "a" = a, env "b" = b at *
  obtain ⟨rfl, hbc, ⟨hb, _⟩, hsplit⟩ := hcs
  simp only [mul_zero, neg_zero, zero_mul, add_zero] at *
  have hb₀ := K.ne_zero _ _ hb
  have hb₁ := K.defined_of_eq_add_int 1 hb (show m + 1 = m + ((1 : ℤ) : 𝕜) by simp)
  have hn := A.ne_zero _ _ hb
  refine ⟨Eventually.of_forall (fun _ => hbc), fun Φ H1 => ⟨⟨hb₁, .inl (A.ne_zero _ _ hb₁)⟩, ?_⟩⟩
  refine ((H1.comp t hasDerivAt_const_add_const_mul).const_mul (P.pow b (m + 1))⁻¹).congr_deriv ?_
  rw [hsplit, K.pow_add_one _ hb₀]
  field_simp

theorem rubi08_02Rule016LinearPowerTimesFresnelCSquaredSubstitutionWithConstantPowerBase_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi08_02Rule016LinearPowerTimesFresnelCSquaredSubstitutionWithConstantPowerBase.heads rubi08_02Rule016LinearPowerTimesFresnelCSquaredSubstitutionWithConstantPowerBase .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_02Rule016LinearPowerTimesFresnelCSquaredSubstitutionWithConstantPowerBase.heads, rubi08_02Rule016LinearPowerTimesFresnelCSquaredSubstitution.heads, Heads.fresnelC], fun E hE => rubi08_02Rule016LinearPowerTimesFresnelCSquaredSubstitutionWithConstantPowerBase_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (PowerAlgebraLaws.complex_with_heads E)
    (FresnelCHeadHasItsMeaning.complex (by simp [rubi08_02Rule016LinearPowerTimesFresnelCSquaredSubstitutionWithConstantPowerBase.heads, rubi08_02Rule016LinearPowerTimesFresnelCSquaredSubstitution.heads]) hE)⟩

open OSR.Calculus in
/-- `rubi08_02Rule016LinearPowerTimesFresnelCSquaredSubstitutionWithConstantPowerBase`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi08_02Rule016LinearPowerTimesFresnelCSquaredSubstitutionWithConstantPowerBaseWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi08_02Rule016LinearPowerTimesFresnelCSquaredSubstitutionWithConstantPowerBase.withConstantsOffCut with id := "integration.rubi08_02Rule016LinearPowerTimesFresnelCSquaredSubstitutionWithConstantPowerBaseWithConstantsOffCut" }

/-- The heads of `rubi08_02Rule016LinearPowerTimesFresnelCSquaredSubstitutionWithConstantPowerBaseWithConstantsOffCut`. -/
noncomputable def rubi08_02Rule016LinearPowerTimesFresnelCSquaredSubstitutionWithConstantPowerBaseWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi08_02Rule016LinearPowerTimesFresnelCSquaredSubstitutionWithConstantPowerBase.heads

theorem rubi08_02Rule016LinearPowerTimesFresnelCSquaredSubstitutionWithConstantPowerBaseWithConstantsOffCut_holds_complex : OSR.Rubi.rubi08_02Rule016LinearPowerTimesFresnelCSquaredSubstitutionWithConstantPowerBaseWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi08_02Rule016LinearPowerTimesFresnelCSquaredSubstitutionWithConstantPowerBaseWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi08_02Rule016LinearPowerTimesFresnelCSquaredSubstitutionWithConstantPowerBase.heads, rubi08_02Rule016LinearPowerTimesFresnelCSquaredSubstitution.heads] <;> decide) rubi08_02Rule016LinearPowerTimesFresnelCSquaredSubstitutionWithConstantPowerBase_holds_off_all_cuts

end OSR.Rubi
