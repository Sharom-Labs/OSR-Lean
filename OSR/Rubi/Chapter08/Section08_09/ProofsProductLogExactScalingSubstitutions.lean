module

public import OSR.FractionalPower.PrincipalValues.RulesWithCutConditions
public import OSR.Rubi.Chapter08.Section08_09.Lemmas
public import OSR.Rubi.Chapter08.Section08_09.StatedRules001To043
public import OSR.Toolkit.ReductionScale
import Mathlib.Data.String.Basic
import OSR.FractionalPower.WithExt
import OSR.Rubi.Stated.Common
import OSR.Toolkit.AffinePowerScaling
import OSR.Toolkit.ElementaryDerivatives
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.PowerSubstitution

@[expose] public section
noncomputable section

/-! # ProductLog substitutions that split the affine power scale -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
  {W : 𝕜 → 𝕜} {D : Set 𝕜}

/-- The affine substitution where its extracted scale agrees with the written power, including constant bases. -/
def rubi08_09Rule003LinearPowerTimesPowerOfProductLogOfLinearSubstitutionWithExactPowerScaling : CalculusRule := { rubi08_09Rule003LinearPowerTimesPowerOfProductLogOfLinearSubstitution with
  id := "integration.rubi08_09Rule003LinearPowerTimesPowerOfProductLogOfLinearSubstitutionWithExactPowerScaling"
  conditions := [.ne (.var "b") (.int 0), .or (.or (.int (.var "m")) (.gt (.var "b") (.int 0))) (.eq (.var "f") (.int 0)),
    .or (.or (.int (.var "m")) (.gt (.var "b") (.int 0)))
        (.eq (.pow (.app2 .mul (.var "b") (.var "e")) (.var "m"))
          (.app2 .mul (.pow (.var "b") (.var "m")) (.pow (.var "e") (.var "m"))))] }

noncomputable def rubi08_09Rule003LinearPowerTimesPowerOfProductLogOfLinearSubstitutionWithExactPowerScaling.heads : List HeadSemantics := rubi08_09Rule003LinearPowerTimesPowerOfProductLogOfLinearSubstitution.heads

theorem rubi08_09Rule003LinearPowerTimesPowerOfProductLogOfLinearSubstitutionWithExactPowerScaling_holds_of_laws (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P) (S : PositiveScaleLaws I P) (wc : Section08_09.ProductLogarithmDerivativeLaws I W D) :
    SubstitutionHoldsForAllExponents I P "x" rubi08_09Rule003LinearPowerTimesPowerOfProductLogOfLinearSubstitutionWithExactPowerScaling.conditions rubi08_09Rule003LinearPowerTimesPowerOfProductLogOfLinearSubstitutionWithExactPowerScaling.body rubi08_09Rule003LinearPowerTimesPowerOfProductLogOfLinearSubstitutionWithExactPowerScaling.result rubi08_09Rule003LinearPowerTimesPowerOfProductLogOfLinearSubstitutionWithExactPowerScaling.integrals
        rubi08_09Rule003LinearPowerTimesPowerOfProductLogOfLinearSubstitutionWithExactPowerScaling.substs := by
  intro env hcs t hF
  simp [rubi08_09Rule003LinearPowerTimesPowerOfProductLogOfLinearSubstitutionWithExactPowerScaling, rubi08_09Rule003LinearPowerTimesPowerOfProductLogOfLinearSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers, wc.head,
    wc.dom, I.toInt?_eq, K.pow_neg_one] at hcs hF ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "c" = c, env "a" = a, env "b" = b, env "p" =
      p at *
  obtain ⟨hb, hf, hfactor⟩ := hcs
  have hp : ∀ᶠ x in 𝓝 t, P.powDefined (e + f * x) m := by tauto
  obtain ⟨hd, h5, h6, hsplit⟩ := scale_affine_power K A S (a := a) hb hf hfactor hp.self_of_nhds
  have h2 := K.defined_affine_nhds hd
  have h1 : D ∈ 𝓝 (a + b * t) := nhds_affine hb (by tauto)
  have h3 := nhds_affine hb (Q := fun u => P.powDefined (c * W u) p) (by tauto)
  refine ⟨by from_hyps, fun Φ H1 => ⟨by from_hyps, ?_⟩⟩
  refine ((H1.comp t hasDerivAt_const_add_const_mul).const_mul (P.pow b (m + 1))⁻¹).congr_deriv ?_
  linear_combination (P.pow (c * W (a + b * t)) p) * hsplit

theorem rubi08_09Rule003LinearPowerTimesPowerOfProductLogOfLinearSubstitutionWithExactPowerScaling_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_09Rule003LinearPowerTimesPowerOfProductLogOfLinearSubstitutionWithExactPowerScaling.heads rubi08_09Rule003LinearPowerTimesPowerOfProductLogOfLinearSubstitutionWithExactPowerScaling .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_09Rule003LinearPowerTimesPowerOfProductLogOfLinearSubstitutionWithExactPowerScaling.heads, rubi08_09Rule003LinearPowerTimesPowerOfProductLogOfLinearSubstitution.heads, Heads.productLog],
    fun E hE => rubi08_09Rule003LinearPowerTimesPowerOfProductLogOfLinearSubstitutionWithExactPowerScaling_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (PowerAlgebraLaws.real_with_heads E) (PositiveScaleLaws.realWithHeads E)
      (Section08_09.ProductLogarithmDerivativeLaws.real (hE.of_single_head (by simp [rubi08_09Rule003LinearPowerTimesPowerOfProductLogOfLinearSubstitutionWithExactPowerScaling.heads, rubi08_09Rule003LinearPowerTimesPowerOfProductLogOfLinearSubstitution.heads])))⟩

theorem rubi08_09Rule003LinearPowerTimesPowerOfProductLogOfLinearSubstitutionWithExactPowerScaling_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi08_09Rule003LinearPowerTimesPowerOfProductLogOfLinearSubstitutionWithExactPowerScaling.heads rubi08_09Rule003LinearPowerTimesPowerOfProductLogOfLinearSubstitutionWithExactPowerScaling .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_09Rule003LinearPowerTimesPowerOfProductLogOfLinearSubstitutionWithExactPowerScaling.heads, rubi08_09Rule003LinearPowerTimesPowerOfProductLogOfLinearSubstitution.heads, Heads.productLog],
    fun E hE => rubi08_09Rule003LinearPowerTimesPowerOfProductLogOfLinearSubstitutionWithExactPowerScaling_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (PowerAlgebraLaws.complex_with_heads E) (PositiveScaleLaws.complexWithHeads E)
      (Section08_09.ProductLogarithmDerivativeLaws.complex (hE.of_single_head (by simp [rubi08_09Rule003LinearPowerTimesPowerOfProductLogOfLinearSubstitutionWithExactPowerScaling.heads, rubi08_09Rule003LinearPowerTimesPowerOfProductLogOfLinearSubstitution.heads])))⟩

open OSR.Calculus in
/-- `rubi08_09Rule003LinearPowerTimesPowerOfProductLogOfLinearSubstitutionWithExactPowerScaling`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi08_09Rule003LinearPowerTimesPowerOfProductLogOfLinearSubstitutionWithExactPowerScalingWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi08_09Rule003LinearPowerTimesPowerOfProductLogOfLinearSubstitutionWithExactPowerScaling.withConstantsOffCut with id := "integration.rubi08_09Rule003LinearPowerTimesPowerOfProductLogOfLinearSubstitutionWithExactPowerScalingWithConstantsOffCut" }

/-- The heads of `rubi08_09Rule003LinearPowerTimesPowerOfProductLogOfLinearSubstitutionWithExactPowerScalingWithConstantsOffCut`. -/
noncomputable def rubi08_09Rule003LinearPowerTimesPowerOfProductLogOfLinearSubstitutionWithExactPowerScalingWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi08_09Rule003LinearPowerTimesPowerOfProductLogOfLinearSubstitutionWithExactPowerScaling.heads

theorem rubi08_09Rule003LinearPowerTimesPowerOfProductLogOfLinearSubstitutionWithExactPowerScalingWithConstantsOffCut_holds_complex : OSR.Rubi.rubi08_09Rule003LinearPowerTimesPowerOfProductLogOfLinearSubstitutionWithExactPowerScalingWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi08_09Rule003LinearPowerTimesPowerOfProductLogOfLinearSubstitutionWithExactPowerScalingWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi08_09Rule003LinearPowerTimesPowerOfProductLogOfLinearSubstitutionWithExactPowerScaling.heads, rubi08_09Rule003LinearPowerTimesPowerOfProductLogOfLinearSubstitution.heads] <;> decide) rubi08_09Rule003LinearPowerTimesPowerOfProductLogOfLinearSubstitutionWithExactPowerScaling_holds_off_all_cuts

/-- The affine substitution where its extracted scale agrees with the written power, including constant bases. -/
def rubi08_09Rule019LinearPowerOverLinearInProductLogOfLinearSubstitutionWithExactPowerScaling : CalculusRule := { rubi08_09Rule019LinearPowerOverLinearInProductLogOfLinearSubstitution with
  id := "integration.rubi08_09Rule019LinearPowerOverLinearInProductLogOfLinearSubstitutionWithExactPowerScaling"
  conditions := [.ne (.var "b") (.int 0), .or (.or (.int (.var "m")) (.gt (.var "b") (.int 0))) (.eq (.var "f") (.int 0)),
    .or (.or (.int (.var "m")) (.gt (.var "b") (.int 0)))
        (.eq (.pow (.app2 .mul (.var "b") (.var "e")) (.var "m"))
          (.app2 .mul (.pow (.var "b") (.var "m")) (.pow (.var "e") (.var "m"))))] }

noncomputable def rubi08_09Rule019LinearPowerOverLinearInProductLogOfLinearSubstitutionWithExactPowerScaling.heads : List HeadSemantics := rubi08_09Rule019LinearPowerOverLinearInProductLogOfLinearSubstitution.heads

theorem rubi08_09Rule019LinearPowerOverLinearInProductLogOfLinearSubstitutionWithExactPowerScaling_holds_of_laws (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P) (S : PositiveScaleLaws I P) (wc : Section08_09.ProductLogarithmDerivativeLaws I W D) :
    SubstitutionHoldsForAllExponents I P "x" rubi08_09Rule019LinearPowerOverLinearInProductLogOfLinearSubstitutionWithExactPowerScaling.conditions rubi08_09Rule019LinearPowerOverLinearInProductLogOfLinearSubstitutionWithExactPowerScaling.body rubi08_09Rule019LinearPowerOverLinearInProductLogOfLinearSubstitutionWithExactPowerScaling.result rubi08_09Rule019LinearPowerOverLinearInProductLogOfLinearSubstitutionWithExactPowerScaling.integrals
        rubi08_09Rule019LinearPowerOverLinearInProductLogOfLinearSubstitutionWithExactPowerScaling.substs := by
  intro env hcs t hF
  simp [rubi08_09Rule019LinearPowerOverLinearInProductLogOfLinearSubstitutionWithExactPowerScaling, rubi08_09Rule019LinearPowerOverLinearInProductLogOfLinearSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers,
    wc.head, wc.dom, I.toInt?_eq, K.pow_neg_one] at hcs hF ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "d" = d, env "a" = a, env "b" = b at *
  obtain ⟨hb, hf, hfactor⟩ := hcs
  have hp : ∀ᶠ x in 𝓝 t, P.powDefined (e + f * x) m := by tauto
  obtain ⟨hd, h5, h6, hsplit⟩ := scale_affine_power K A S (a := a) hb hf hfactor hp.self_of_nhds
  have h2 := K.defined_affine_nhds hd
  have h1 : D ∈ 𝓝 (a + b * t) := nhds_affine hb (by tauto)
  have h4 := nhds_affine hb (Q := fun u => ¬d + d * W u = 0 ∨ P.powDefined (d + d * W u) (-1)) (by tauto)
  refine ⟨by from_hyps, fun Φ H1 => ⟨by from_hyps, ?_⟩⟩
  refine ((H1.comp t hasDerivAt_const_add_const_mul).const_mul (P.pow b (m + 1))⁻¹).congr_deriv ?_
  linear_combination ((d + d * W (a + b * t))⁻¹) * hsplit

theorem rubi08_09Rule019LinearPowerOverLinearInProductLogOfLinearSubstitutionWithExactPowerScaling_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_09Rule019LinearPowerOverLinearInProductLogOfLinearSubstitutionWithExactPowerScaling.heads rubi08_09Rule019LinearPowerOverLinearInProductLogOfLinearSubstitutionWithExactPowerScaling .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_09Rule019LinearPowerOverLinearInProductLogOfLinearSubstitutionWithExactPowerScaling.heads, rubi08_09Rule019LinearPowerOverLinearInProductLogOfLinearSubstitution.heads, Heads.productLog],
    fun E hE => rubi08_09Rule019LinearPowerOverLinearInProductLogOfLinearSubstitutionWithExactPowerScaling_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (PowerAlgebraLaws.real_with_heads E) (PositiveScaleLaws.realWithHeads E)
      (Section08_09.ProductLogarithmDerivativeLaws.real (hE.of_single_head (by simp [rubi08_09Rule019LinearPowerOverLinearInProductLogOfLinearSubstitutionWithExactPowerScaling.heads, rubi08_09Rule019LinearPowerOverLinearInProductLogOfLinearSubstitution.heads])))⟩

theorem rubi08_09Rule019LinearPowerOverLinearInProductLogOfLinearSubstitutionWithExactPowerScaling_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi08_09Rule019LinearPowerOverLinearInProductLogOfLinearSubstitutionWithExactPowerScaling.heads rubi08_09Rule019LinearPowerOverLinearInProductLogOfLinearSubstitutionWithExactPowerScaling .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_09Rule019LinearPowerOverLinearInProductLogOfLinearSubstitutionWithExactPowerScaling.heads, rubi08_09Rule019LinearPowerOverLinearInProductLogOfLinearSubstitution.heads, Heads.productLog],
    fun E hE => rubi08_09Rule019LinearPowerOverLinearInProductLogOfLinearSubstitutionWithExactPowerScaling_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (PowerAlgebraLaws.complex_with_heads E) (PositiveScaleLaws.complexWithHeads E)
      (Section08_09.ProductLogarithmDerivativeLaws.complex (hE.of_single_head (by simp [rubi08_09Rule019LinearPowerOverLinearInProductLogOfLinearSubstitutionWithExactPowerScaling.heads, rubi08_09Rule019LinearPowerOverLinearInProductLogOfLinearSubstitution.heads])))⟩

open OSR.Calculus in
/-- `rubi08_09Rule019LinearPowerOverLinearInProductLogOfLinearSubstitutionWithExactPowerScaling`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi08_09Rule019LinearPowerOverLinearInProductLogOfLinearSubstitutionWithExactPowerScalingWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi08_09Rule019LinearPowerOverLinearInProductLogOfLinearSubstitutionWithExactPowerScaling.withConstantsOffCut with id := "integration.rubi08_09Rule019LinearPowerOverLinearInProductLogOfLinearSubstitutionWithExactPowerScalingWithConstantsOffCut" }

/-- The heads of `rubi08_09Rule019LinearPowerOverLinearInProductLogOfLinearSubstitutionWithExactPowerScalingWithConstantsOffCut`. -/
noncomputable def rubi08_09Rule019LinearPowerOverLinearInProductLogOfLinearSubstitutionWithExactPowerScalingWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi08_09Rule019LinearPowerOverLinearInProductLogOfLinearSubstitutionWithExactPowerScaling.heads

theorem rubi08_09Rule019LinearPowerOverLinearInProductLogOfLinearSubstitutionWithExactPowerScalingWithConstantsOffCut_holds_complex : OSR.Rubi.rubi08_09Rule019LinearPowerOverLinearInProductLogOfLinearSubstitutionWithExactPowerScalingWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi08_09Rule019LinearPowerOverLinearInProductLogOfLinearSubstitutionWithExactPowerScalingWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi08_09Rule019LinearPowerOverLinearInProductLogOfLinearSubstitutionWithExactPowerScaling.heads, rubi08_09Rule019LinearPowerOverLinearInProductLogOfLinearSubstitution.heads] <;> decide) rubi08_09Rule019LinearPowerOverLinearInProductLogOfLinearSubstitutionWithExactPowerScaling_holds_off_all_cuts

/-- The affine substitution where its extracted scale agrees with the written power, including constant bases. -/
def rubi08_09Rule020LinearPowerTimesPowerOfProductLogOfLinearOverLinearInProductLogOfLinearSubstitutionWithExactPowerScaling : CalculusRule := { rubi08_09Rule020LinearPowerTimesPowerOfProductLogOfLinearOverLinearInProductLogOfLinearSubstitution with
  id := "integration.rubi08_09Rule020LinearPowerTimesPowerOfProductLogOfLinearOverLinearInProductLogOfLinearSubstitutionWithExactPowerScaling"
  conditions := [.ne (.var "b") (.int 0), .or (.or (.int (.var "m")) (.gt (.var "b") (.int 0))) (.eq (.var "f") (.int 0)),
    .or (.or (.int (.var "m")) (.gt (.var "b") (.int 0)))
        (.eq (.pow (.app2 .mul (.var "b") (.var "e")) (.var "m"))
          (.app2 .mul (.pow (.var "b") (.var "m")) (.pow (.var "e") (.var "m"))))] }

noncomputable def rubi08_09Rule020LinearPowerTimesPowerOfProductLogOfLinearOverLinearInProductLogOfLinearSubstitutionWithExactPowerScaling.heads : List HeadSemantics := rubi08_09Rule020LinearPowerTimesPowerOfProductLogOfLinearOverLinearInProductLogOfLinearSubstitution.heads

theorem rubi08_09Rule020LinearPowerTimesPowerOfProductLogOfLinearOverLinearInProductLogOfLinearSubstitutionWithExactPowerScaling_holds_of_laws (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P) (S : PositiveScaleLaws I P) (wc : Section08_09.ProductLogarithmDerivativeLaws I W D) :
    SubstitutionHoldsForAllExponents I P "x" rubi08_09Rule020LinearPowerTimesPowerOfProductLogOfLinearOverLinearInProductLogOfLinearSubstitutionWithExactPowerScaling.conditions rubi08_09Rule020LinearPowerTimesPowerOfProductLogOfLinearOverLinearInProductLogOfLinearSubstitutionWithExactPowerScaling.body rubi08_09Rule020LinearPowerTimesPowerOfProductLogOfLinearOverLinearInProductLogOfLinearSubstitutionWithExactPowerScaling.result rubi08_09Rule020LinearPowerTimesPowerOfProductLogOfLinearOverLinearInProductLogOfLinearSubstitutionWithExactPowerScaling.integrals
        rubi08_09Rule020LinearPowerTimesPowerOfProductLogOfLinearOverLinearInProductLogOfLinearSubstitutionWithExactPowerScaling.substs := by
  intro env hcs t hF
  simp [rubi08_09Rule020LinearPowerTimesPowerOfProductLogOfLinearOverLinearInProductLogOfLinearSubstitutionWithExactPowerScaling, rubi08_09Rule020LinearPowerTimesPowerOfProductLogOfLinearOverLinearInProductLogOfLinearSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers,
    wc.head, wc.dom, I.toInt?_eq, K.pow_neg_one] at hcs hF ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "c" = c, env "a" = a, env "b" = b, env "p" =
      p, env "d" = d at *
  obtain ⟨hb, hf, hfactor⟩ := hcs
  have hp : ∀ᶠ x in 𝓝 t, P.powDefined (e + f * x) m := by tauto
  obtain ⟨hd, h5, h6, hsplit⟩ := scale_affine_power K A S (a := a) hb hf hfactor hp.self_of_nhds
  have h2 := K.defined_affine_nhds hd
  have h1 : D ∈ 𝓝 (a + b * t) := nhds_affine hb (by tauto)
  have h3 := nhds_affine hb (Q := fun u => P.powDefined (c * W u) p) (by tauto)
  have h4 := nhds_affine hb (Q := fun u => ¬d + d * W u = 0 ∨ P.powDefined (d + d * W u) (-1)) (by tauto)
  refine ⟨by from_hyps, fun Φ H1 => ⟨by from_hyps, ?_⟩⟩
  refine ((H1.comp t hasDerivAt_const_add_const_mul).const_mul (P.pow b (m + 1))⁻¹).congr_deriv ?_
  linear_combination (P.pow (c * W (a + b * t)) p * (d + d * W (a + b * t))⁻¹) * hsplit

theorem rubi08_09Rule020LinearPowerTimesPowerOfProductLogOfLinearOverLinearInProductLogOfLinearSubstitutionWithExactPowerScaling_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_09Rule020LinearPowerTimesPowerOfProductLogOfLinearOverLinearInProductLogOfLinearSubstitutionWithExactPowerScaling.heads rubi08_09Rule020LinearPowerTimesPowerOfProductLogOfLinearOverLinearInProductLogOfLinearSubstitutionWithExactPowerScaling .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_09Rule020LinearPowerTimesPowerOfProductLogOfLinearOverLinearInProductLogOfLinearSubstitutionWithExactPowerScaling.heads, rubi08_09Rule020LinearPowerTimesPowerOfProductLogOfLinearOverLinearInProductLogOfLinearSubstitution.heads, Heads.productLog],
    fun E hE => rubi08_09Rule020LinearPowerTimesPowerOfProductLogOfLinearOverLinearInProductLogOfLinearSubstitutionWithExactPowerScaling_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (PowerAlgebraLaws.real_with_heads E) (PositiveScaleLaws.realWithHeads E)
      (Section08_09.ProductLogarithmDerivativeLaws.real (hE.of_single_head (by simp [rubi08_09Rule020LinearPowerTimesPowerOfProductLogOfLinearOverLinearInProductLogOfLinearSubstitutionWithExactPowerScaling.heads, rubi08_09Rule020LinearPowerTimesPowerOfProductLogOfLinearOverLinearInProductLogOfLinearSubstitution.heads])))⟩

theorem rubi08_09Rule020LinearPowerTimesPowerOfProductLogOfLinearOverLinearInProductLogOfLinearSubstitutionWithExactPowerScaling_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi08_09Rule020LinearPowerTimesPowerOfProductLogOfLinearOverLinearInProductLogOfLinearSubstitutionWithExactPowerScaling.heads rubi08_09Rule020LinearPowerTimesPowerOfProductLogOfLinearOverLinearInProductLogOfLinearSubstitutionWithExactPowerScaling .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_09Rule020LinearPowerTimesPowerOfProductLogOfLinearOverLinearInProductLogOfLinearSubstitutionWithExactPowerScaling.heads, rubi08_09Rule020LinearPowerTimesPowerOfProductLogOfLinearOverLinearInProductLogOfLinearSubstitution.heads, Heads.productLog],
    fun E hE => rubi08_09Rule020LinearPowerTimesPowerOfProductLogOfLinearOverLinearInProductLogOfLinearSubstitutionWithExactPowerScaling_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (PowerAlgebraLaws.complex_with_heads E) (PositiveScaleLaws.complexWithHeads E)
      (Section08_09.ProductLogarithmDerivativeLaws.complex (hE.of_single_head (by simp [rubi08_09Rule020LinearPowerTimesPowerOfProductLogOfLinearOverLinearInProductLogOfLinearSubstitutionWithExactPowerScaling.heads, rubi08_09Rule020LinearPowerTimesPowerOfProductLogOfLinearOverLinearInProductLogOfLinearSubstitution.heads])))⟩

open OSR.Calculus in
/-- `rubi08_09Rule020LinearPowerTimesPowerOfProductLogOfLinearOverLinearInProductLogOfLinearSubstitutionWithExactPowerScaling`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi08_09Rule020LinearPowerTimesPowerOfProductLogOfLinearOverLinearInProductLogOfLinearSubstitutionWithExactPowerScalingWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi08_09Rule020LinearPowerTimesPowerOfProductLogOfLinearOverLinearInProductLogOfLinearSubstitutionWithExactPowerScaling.withConstantsOffCut with id := "integration.rubi08_09Rule020LinearPowerTimesPowerOfProductLogOfLinearOverLinearInProductLogOfLinearSubstitutionWithExactPowerScalingWithConstantsOffCut" }

/-- The heads of `rubi08_09Rule020LinearPowerTimesPowerOfProductLogOfLinearOverLinearInProductLogOfLinearSubstitutionWithExactPowerScalingWithConstantsOffCut`. -/
noncomputable def rubi08_09Rule020LinearPowerTimesPowerOfProductLogOfLinearOverLinearInProductLogOfLinearSubstitutionWithExactPowerScalingWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi08_09Rule020LinearPowerTimesPowerOfProductLogOfLinearOverLinearInProductLogOfLinearSubstitutionWithExactPowerScaling.heads

theorem rubi08_09Rule020LinearPowerTimesPowerOfProductLogOfLinearOverLinearInProductLogOfLinearSubstitutionWithExactPowerScalingWithConstantsOffCut_holds_complex : OSR.Rubi.rubi08_09Rule020LinearPowerTimesPowerOfProductLogOfLinearOverLinearInProductLogOfLinearSubstitutionWithExactPowerScalingWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi08_09Rule020LinearPowerTimesPowerOfProductLogOfLinearOverLinearInProductLogOfLinearSubstitutionWithExactPowerScalingWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi08_09Rule020LinearPowerTimesPowerOfProductLogOfLinearOverLinearInProductLogOfLinearSubstitutionWithExactPowerScaling.heads, rubi08_09Rule020LinearPowerTimesPowerOfProductLogOfLinearOverLinearInProductLogOfLinearSubstitution.heads] <;> decide) rubi08_09Rule020LinearPowerTimesPowerOfProductLogOfLinearOverLinearInProductLogOfLinearSubstitutionWithExactPowerScaling_holds_off_all_cuts

end OSR.Rubi
