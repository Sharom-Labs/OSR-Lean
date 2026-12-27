module

public import OSR.FractionalPower.PrincipalValues.RulesWithCutConditions
public import OSR.Rubi.Chapter08.Section08_01.StatedRules001To024OfPowersOfErfErfcAndErfi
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

/-! # Exact scaling substitutions for affine powers times squared error functions -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The written substitution for RUBI 8.1 #19, with the constant-weight case as well as the affine scaling cases. -/
def rubi08_01Rule019LinearPowerTimesErfSquaredSubstitutionWithExactPowerScaling : CalculusRule := { rubi08_01Rule019LinearPowerTimesErfSquaredSubstitution with
  id := "integration.rubi08_01Rule019LinearPowerTimesErfSquaredSubstitutionWithExactPowerScaling"
  legacyId := some "rubi:8 Special functions/8.1 Error functions:19"
  conditions := [.ne (.var "b") (.int 0), .or (.or (.int (.var "m")) (.gt (.var "b") (.int 0))) (.eq (.var "d") (.int 0)),
    .or (.or (.int (.var "m")) (.gt (.var "b") (.int 0)))
        (.eq (.pow (.app2 .mul (.var "b") (.var "c")) (.var "m"))
          (.app2 .mul (.pow (.var "b") (.var "m")) (.pow (.var "c") (.var "m"))))] }

noncomputable def rubi08_01Rule019LinearPowerTimesErfSquaredSubstitutionWithExactPowerScaling.heads : List HeadSemantics := rubi08_01Rule019LinearPowerTimesErfSquaredSubstitution.heads

theorem rubi08_01Rule019LinearPowerTimesErfSquaredSubstitutionWithExactPowerScaling_holds_of_laws (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (S : PositiveScaleLaws I P) {G : 𝕜 → 𝕜} (hE : ErfHeadHasItsMeaning I G) :
    SubstitutionHoldsForAllExponents I P "x" rubi08_01Rule019LinearPowerTimesErfSquaredSubstitutionWithExactPowerScaling.conditions rubi08_01Rule019LinearPowerTimesErfSquaredSubstitutionWithExactPowerScaling.body rubi08_01Rule019LinearPowerTimesErfSquaredSubstitutionWithExactPowerScaling.result rubi08_01Rule019LinearPowerTimesErfSquaredSubstitutionWithExactPowerScaling.integrals
        rubi08_01Rule019LinearPowerTimesErfSquaredSubstitutionWithExactPowerScaling.substs := by
  intro env hcs t hF
  simp [rubi08_01Rule019LinearPowerTimesErfSquaredSubstitutionWithExactPowerScaling, rubi08_01Rule019LinearPowerTimesErfSquaredSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers, hE.head,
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

theorem rubi08_01Rule019LinearPowerTimesErfSquaredSubstitutionWithExactPowerScaling_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule019LinearPowerTimesErfSquaredSubstitutionWithExactPowerScaling.heads rubi08_01Rule019LinearPowerTimesErfSquaredSubstitutionWithExactPowerScaling .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_01Rule019LinearPowerTimesErfSquaredSubstitutionWithExactPowerScaling.heads, rubi08_01Rule019LinearPowerTimesErfSquaredSubstitution.heads, Heads.erf], fun E hE => rubi08_01Rule019LinearPowerTimesErfSquaredSubstitutionWithExactPowerScaling_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (PowerAlgebraLaws.real_with_heads E) (PositiveScaleLaws.realWithHeads E)
    (ErfHeadHasItsMeaning.real (by simp [rubi08_01Rule019LinearPowerTimesErfSquaredSubstitutionWithExactPowerScaling.heads, rubi08_01Rule019LinearPowerTimesErfSquaredSubstitution.heads]) hE)⟩

theorem rubi08_01Rule019LinearPowerTimesErfSquaredSubstitutionWithExactPowerScaling_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi08_01Rule019LinearPowerTimesErfSquaredSubstitutionWithExactPowerScaling.heads rubi08_01Rule019LinearPowerTimesErfSquaredSubstitutionWithExactPowerScaling .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_01Rule019LinearPowerTimesErfSquaredSubstitutionWithExactPowerScaling.heads, rubi08_01Rule019LinearPowerTimesErfSquaredSubstitution.heads, Heads.erf], fun E hE => rubi08_01Rule019LinearPowerTimesErfSquaredSubstitutionWithExactPowerScaling_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (PowerAlgebraLaws.complex_with_heads E) (PositiveScaleLaws.complexWithHeads E)
    (ErfHeadHasItsMeaning.complex (by simp [rubi08_01Rule019LinearPowerTimesErfSquaredSubstitutionWithExactPowerScaling.heads, rubi08_01Rule019LinearPowerTimesErfSquaredSubstitution.heads]) hE)⟩

open OSR.Calculus in
/-- `rubi08_01Rule019LinearPowerTimesErfSquaredSubstitutionWithExactPowerScaling`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi08_01Rule019LinearPowerTimesErfSquaredSubstitutionWithExactPowerScalingWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi08_01Rule019LinearPowerTimesErfSquaredSubstitutionWithExactPowerScaling.withConstantsOffCut with id := "integration.rubi08_01Rule019LinearPowerTimesErfSquaredSubstitutionWithExactPowerScalingWithConstantsOffCut" }

/-- The heads of `rubi08_01Rule019LinearPowerTimesErfSquaredSubstitutionWithExactPowerScalingWithConstantsOffCut`. -/
noncomputable def rubi08_01Rule019LinearPowerTimesErfSquaredSubstitutionWithExactPowerScalingWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi08_01Rule019LinearPowerTimesErfSquaredSubstitutionWithExactPowerScaling.heads

theorem rubi08_01Rule019LinearPowerTimesErfSquaredSubstitutionWithExactPowerScalingWithConstantsOffCut_holds_complex : OSR.Rubi.rubi08_01Rule019LinearPowerTimesErfSquaredSubstitutionWithExactPowerScalingWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi08_01Rule019LinearPowerTimesErfSquaredSubstitutionWithExactPowerScalingWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi08_01Rule019LinearPowerTimesErfSquaredSubstitutionWithExactPowerScaling.heads, rubi08_01Rule019LinearPowerTimesErfSquaredSubstitution.heads] <;> decide) rubi08_01Rule019LinearPowerTimesErfSquaredSubstitutionWithExactPowerScaling_holds_off_all_cuts

/-- The written substitution for RUBI 8.1 #20, with the constant-weight case as well as the affine scaling cases. -/
def rubi08_01Rule020LinearPowerTimesErfcSquaredSubstitutionWithExactPowerScaling : CalculusRule := { rubi08_01Rule020LinearPowerTimesErfcSquaredSubstitution with
  id := "integration.rubi08_01Rule020LinearPowerTimesErfcSquaredSubstitutionWithExactPowerScaling"
  legacyId := some "rubi:8 Special functions/8.1 Error functions:20"
  conditions := [.ne (.var "b") (.int 0), .or (.or (.int (.var "m")) (.gt (.var "b") (.int 0))) (.eq (.var "d") (.int 0)),
    .or (.or (.int (.var "m")) (.gt (.var "b") (.int 0)))
        (.eq (.pow (.app2 .mul (.var "b") (.var "c")) (.var "m"))
          (.app2 .mul (.pow (.var "b") (.var "m")) (.pow (.var "c") (.var "m"))))] }

noncomputable def rubi08_01Rule020LinearPowerTimesErfcSquaredSubstitutionWithExactPowerScaling.heads : List HeadSemantics := rubi08_01Rule020LinearPowerTimesErfcSquaredSubstitution.heads

theorem rubi08_01Rule020LinearPowerTimesErfcSquaredSubstitutionWithExactPowerScaling_holds_of_laws (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (S : PositiveScaleLaws I P) {G : 𝕜 → 𝕜} (hEc : ErfcHeadHasItsMeaning I G) :
    SubstitutionHoldsForAllExponents I P "x" rubi08_01Rule020LinearPowerTimesErfcSquaredSubstitutionWithExactPowerScaling.conditions rubi08_01Rule020LinearPowerTimesErfcSquaredSubstitutionWithExactPowerScaling.body rubi08_01Rule020LinearPowerTimesErfcSquaredSubstitutionWithExactPowerScaling.result rubi08_01Rule020LinearPowerTimesErfcSquaredSubstitutionWithExactPowerScaling.integrals
        rubi08_01Rule020LinearPowerTimesErfcSquaredSubstitutionWithExactPowerScaling.substs := by
  intro env hcs t hF
  simp [rubi08_01Rule020LinearPowerTimesErfcSquaredSubstitutionWithExactPowerScaling, rubi08_01Rule020LinearPowerTimesErfcSquaredSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers, hEc.head,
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

theorem rubi08_01Rule020LinearPowerTimesErfcSquaredSubstitutionWithExactPowerScaling_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule020LinearPowerTimesErfcSquaredSubstitutionWithExactPowerScaling.heads rubi08_01Rule020LinearPowerTimesErfcSquaredSubstitutionWithExactPowerScaling .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_01Rule020LinearPowerTimesErfcSquaredSubstitutionWithExactPowerScaling.heads, rubi08_01Rule020LinearPowerTimesErfcSquaredSubstitution.heads, Heads.erfc], fun E hE => rubi08_01Rule020LinearPowerTimesErfcSquaredSubstitutionWithExactPowerScaling_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (PowerAlgebraLaws.real_with_heads E) (PositiveScaleLaws.realWithHeads E)
    (ErfcHeadHasItsMeaning.real (by simp [rubi08_01Rule020LinearPowerTimesErfcSquaredSubstitutionWithExactPowerScaling.heads, rubi08_01Rule020LinearPowerTimesErfcSquaredSubstitution.heads]) hE)⟩

theorem rubi08_01Rule020LinearPowerTimesErfcSquaredSubstitutionWithExactPowerScaling_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi08_01Rule020LinearPowerTimesErfcSquaredSubstitutionWithExactPowerScaling.heads rubi08_01Rule020LinearPowerTimesErfcSquaredSubstitutionWithExactPowerScaling .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_01Rule020LinearPowerTimesErfcSquaredSubstitutionWithExactPowerScaling.heads, rubi08_01Rule020LinearPowerTimesErfcSquaredSubstitution.heads, Heads.erfc], fun E hE => rubi08_01Rule020LinearPowerTimesErfcSquaredSubstitutionWithExactPowerScaling_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (PowerAlgebraLaws.complex_with_heads E) (PositiveScaleLaws.complexWithHeads E)
    (ErfcHeadHasItsMeaning.complex (by simp [rubi08_01Rule020LinearPowerTimesErfcSquaredSubstitutionWithExactPowerScaling.heads, rubi08_01Rule020LinearPowerTimesErfcSquaredSubstitution.heads]) hE)⟩

open OSR.Calculus in
/-- `rubi08_01Rule020LinearPowerTimesErfcSquaredSubstitutionWithExactPowerScaling`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi08_01Rule020LinearPowerTimesErfcSquaredSubstitutionWithExactPowerScalingWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi08_01Rule020LinearPowerTimesErfcSquaredSubstitutionWithExactPowerScaling.withConstantsOffCut with id := "integration.rubi08_01Rule020LinearPowerTimesErfcSquaredSubstitutionWithExactPowerScalingWithConstantsOffCut" }

/-- The heads of `rubi08_01Rule020LinearPowerTimesErfcSquaredSubstitutionWithExactPowerScalingWithConstantsOffCut`. -/
noncomputable def rubi08_01Rule020LinearPowerTimesErfcSquaredSubstitutionWithExactPowerScalingWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi08_01Rule020LinearPowerTimesErfcSquaredSubstitutionWithExactPowerScaling.heads

theorem rubi08_01Rule020LinearPowerTimesErfcSquaredSubstitutionWithExactPowerScalingWithConstantsOffCut_holds_complex : OSR.Rubi.rubi08_01Rule020LinearPowerTimesErfcSquaredSubstitutionWithExactPowerScalingWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi08_01Rule020LinearPowerTimesErfcSquaredSubstitutionWithExactPowerScalingWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi08_01Rule020LinearPowerTimesErfcSquaredSubstitutionWithExactPowerScaling.heads, rubi08_01Rule020LinearPowerTimesErfcSquaredSubstitution.heads] <;> decide) rubi08_01Rule020LinearPowerTimesErfcSquaredSubstitutionWithExactPowerScaling_holds_off_all_cuts

/-- The written substitution for RUBI 8.1 #21, with the constant-weight case as well as the affine scaling cases. -/
def rubi08_01Rule021LinearPowerTimesErfiSquaredSubstitutionWithExactPowerScaling : CalculusRule := { rubi08_01Rule021LinearPowerTimesErfiSquaredSubstitution with
  id := "integration.rubi08_01Rule021LinearPowerTimesErfiSquaredSubstitutionWithExactPowerScaling"
  legacyId := some "rubi:8 Special functions/8.1 Error functions:21"
  conditions := [.ne (.var "b") (.int 0), .or (.or (.int (.var "m")) (.gt (.var "b") (.int 0))) (.eq (.var "d") (.int 0)),
    .or (.or (.int (.var "m")) (.gt (.var "b") (.int 0)))
        (.eq (.pow (.app2 .mul (.var "b") (.var "c")) (.var "m"))
          (.app2 .mul (.pow (.var "b") (.var "m")) (.pow (.var "c") (.var "m"))))] }

noncomputable def rubi08_01Rule021LinearPowerTimesErfiSquaredSubstitutionWithExactPowerScaling.heads : List HeadSemantics := rubi08_01Rule021LinearPowerTimesErfiSquaredSubstitution.heads

theorem rubi08_01Rule021LinearPowerTimesErfiSquaredSubstitutionWithExactPowerScaling_holds_of_laws (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (S : PositiveScaleLaws I P) {G : 𝕜 → 𝕜} (hEi : ErfiHeadHasItsMeaning I G) :
    SubstitutionHoldsForAllExponents I P "x" rubi08_01Rule021LinearPowerTimesErfiSquaredSubstitutionWithExactPowerScaling.conditions rubi08_01Rule021LinearPowerTimesErfiSquaredSubstitutionWithExactPowerScaling.body rubi08_01Rule021LinearPowerTimesErfiSquaredSubstitutionWithExactPowerScaling.result rubi08_01Rule021LinearPowerTimesErfiSquaredSubstitutionWithExactPowerScaling.integrals
        rubi08_01Rule021LinearPowerTimesErfiSquaredSubstitutionWithExactPowerScaling.substs := by
  intro env hcs t hF
  simp [rubi08_01Rule021LinearPowerTimesErfiSquaredSubstitutionWithExactPowerScaling, rubi08_01Rule021LinearPowerTimesErfiSquaredSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers, hEi.head,
      hEi.dom, I.toInt?_eq,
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

theorem rubi08_01Rule021LinearPowerTimesErfiSquaredSubstitutionWithExactPowerScaling_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule021LinearPowerTimesErfiSquaredSubstitutionWithExactPowerScaling.heads rubi08_01Rule021LinearPowerTimesErfiSquaredSubstitutionWithExactPowerScaling .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_01Rule021LinearPowerTimesErfiSquaredSubstitutionWithExactPowerScaling.heads, rubi08_01Rule021LinearPowerTimesErfiSquaredSubstitution.heads, Heads.erfi], fun E hE => rubi08_01Rule021LinearPowerTimesErfiSquaredSubstitutionWithExactPowerScaling_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (PowerAlgebraLaws.real_with_heads E) (PositiveScaleLaws.realWithHeads E)
    (ErfiHeadHasItsMeaning.real (by simp [rubi08_01Rule021LinearPowerTimesErfiSquaredSubstitutionWithExactPowerScaling.heads, rubi08_01Rule021LinearPowerTimesErfiSquaredSubstitution.heads]) hE)⟩

theorem rubi08_01Rule021LinearPowerTimesErfiSquaredSubstitutionWithExactPowerScaling_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi08_01Rule021LinearPowerTimesErfiSquaredSubstitutionWithExactPowerScaling.heads rubi08_01Rule021LinearPowerTimesErfiSquaredSubstitutionWithExactPowerScaling .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_01Rule021LinearPowerTimesErfiSquaredSubstitutionWithExactPowerScaling.heads, rubi08_01Rule021LinearPowerTimesErfiSquaredSubstitution.heads, Heads.erfi], fun E hE => rubi08_01Rule021LinearPowerTimesErfiSquaredSubstitutionWithExactPowerScaling_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (PowerAlgebraLaws.complex_with_heads E) (PositiveScaleLaws.complexWithHeads E)
    (ErfiHeadHasItsMeaning.complex (by simp [rubi08_01Rule021LinearPowerTimesErfiSquaredSubstitutionWithExactPowerScaling.heads, rubi08_01Rule021LinearPowerTimesErfiSquaredSubstitution.heads]) hE)⟩

open OSR.Calculus in
/-- `rubi08_01Rule021LinearPowerTimesErfiSquaredSubstitutionWithExactPowerScaling`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi08_01Rule021LinearPowerTimesErfiSquaredSubstitutionWithExactPowerScalingWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi08_01Rule021LinearPowerTimesErfiSquaredSubstitutionWithExactPowerScaling.withConstantsOffCut with id := "integration.rubi08_01Rule021LinearPowerTimesErfiSquaredSubstitutionWithExactPowerScalingWithConstantsOffCut" }

/-- The heads of `rubi08_01Rule021LinearPowerTimesErfiSquaredSubstitutionWithExactPowerScalingWithConstantsOffCut`. -/
noncomputable def rubi08_01Rule021LinearPowerTimesErfiSquaredSubstitutionWithExactPowerScalingWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi08_01Rule021LinearPowerTimesErfiSquaredSubstitutionWithExactPowerScaling.heads

theorem rubi08_01Rule021LinearPowerTimesErfiSquaredSubstitutionWithExactPowerScalingWithConstantsOffCut_holds_complex : OSR.Rubi.rubi08_01Rule021LinearPowerTimesErfiSquaredSubstitutionWithExactPowerScalingWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi08_01Rule021LinearPowerTimesErfiSquaredSubstitutionWithExactPowerScalingWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi08_01Rule021LinearPowerTimesErfiSquaredSubstitutionWithExactPowerScaling.heads, rubi08_01Rule021LinearPowerTimesErfiSquaredSubstitution.heads] <;> decide) rubi08_01Rule021LinearPowerTimesErfiSquaredSubstitutionWithExactPowerScaling_holds_off_all_cuts

end OSR.Rubi
