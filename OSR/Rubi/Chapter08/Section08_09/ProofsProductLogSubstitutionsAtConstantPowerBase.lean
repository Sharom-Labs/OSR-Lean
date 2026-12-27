module

public import OSR.FractionalPower.PrincipalValues.RulesWithCutConditions
public import OSR.Rubi.Chapter08.Section08_09.Lemmas
public import OSR.Rubi.Chapter08.Section08_09.StatedRules001To043
import Mathlib.Data.String.Basic
import OSR.FractionalPower.WithExt
import OSR.Rubi.Stated.Common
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


/-- The affine substitution where its extracted scale agrees with the written power. -/
def rubi08_09Rule003LinearPowerTimesPowerOfProductLogOfLinearSubstitutionWithConstantPowerBase : CalculusRule := { rubi08_09Rule003LinearPowerTimesPowerOfProductLogOfLinearSubstitution with
  id := "integration.rubi08_09Rule003LinearPowerTimesPowerOfProductLogOfLinearSubstitutionWithConstantPowerBase"
  conditions := [.eq (.var "f") (.int 0),
    .eq (.pow (.app2 .mul (.var "b") (.var "e")) (.var "m"))
      (.app2 .mul (.pow (.var "b") (.var "m")) (.pow (.var "e") (.var "m")))] }

noncomputable def rubi08_09Rule003LinearPowerTimesPowerOfProductLogOfLinearSubstitutionWithConstantPowerBase.heads : List HeadSemantics := rubi08_09Rule003LinearPowerTimesPowerOfProductLogOfLinearSubstitution.heads

theorem rubi08_09Rule003LinearPowerTimesPowerOfProductLogOfLinearSubstitutionWithConstantPowerBase_holds_of_laws (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P) (wc : Section08_09.ProductLogarithmDerivativeLaws I W D) :
    SubstitutionHoldsForAllExponents I P "x" rubi08_09Rule003LinearPowerTimesPowerOfProductLogOfLinearSubstitutionWithConstantPowerBase.conditions rubi08_09Rule003LinearPowerTimesPowerOfProductLogOfLinearSubstitutionWithConstantPowerBase.body rubi08_09Rule003LinearPowerTimesPowerOfProductLogOfLinearSubstitutionWithConstantPowerBase.result rubi08_09Rule003LinearPowerTimesPowerOfProductLogOfLinearSubstitutionWithConstantPowerBase.integrals
        rubi08_09Rule003LinearPowerTimesPowerOfProductLogOfLinearSubstitutionWithConstantPowerBase.substs := by
  intro env hcs t hF
  simp [rubi08_09Rule003LinearPowerTimesPowerOfProductLogOfLinearSubstitutionWithConstantPowerBase, rubi08_09Rule003LinearPowerTimesPowerOfProductLogOfLinearSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers, wc.head,
    wc.dom, I.toInt?_eq, K.pow_neg_one] at hcs hF ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "c" = c, env "a" = a, env "b" = b, env "p" =
      p at *
  obtain ⟨rfl, hbe, ⟨hbpow, _⟩, hsplit⟩ := hcs
  simp only [mul_zero, neg_zero, zero_mul, add_zero] at *
  have hb := K.ne_zero _ _ hbpow
  have h2 : ∀ᶠ _ in 𝓝 (a + b * t), P.powDefined (b * e) m := .of_forall fun _ => hbe
  have h5 := K.defined_of_eq_add_int 1 hbpow (show m + 1 = m + ((1 : ℤ) : 𝕜) by simp)
  have h6 := A.ne_zero _ _ h5
  have h1 : D ∈ 𝓝 (a + b * t) := nhds_affine hb (by tauto)
  have h3 := nhds_affine hb (Q := fun u => P.powDefined (c * W u) p) (by tauto)
  refine ⟨by from_hyps, fun Φ H1 => ⟨by from_hyps, ?_⟩⟩
  refine ((H1.comp t hasDerivAt_const_add_const_mul).const_mul (P.pow b (m + 1))⁻¹).congr_deriv ?_
  rw [hsplit, K.pow_add_one _ hb]
  have hn := A.ne_zero _ _ hbpow
  field_simp

theorem rubi08_09Rule003LinearPowerTimesPowerOfProductLogOfLinearSubstitutionWithConstantPowerBase_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_09Rule003LinearPowerTimesPowerOfProductLogOfLinearSubstitutionWithConstantPowerBase.heads rubi08_09Rule003LinearPowerTimesPowerOfProductLogOfLinearSubstitutionWithConstantPowerBase .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_09Rule003LinearPowerTimesPowerOfProductLogOfLinearSubstitutionWithConstantPowerBase.heads, rubi08_09Rule003LinearPowerTimesPowerOfProductLogOfLinearSubstitution.heads, Heads.productLog],
    fun E hE => rubi08_09Rule003LinearPowerTimesPowerOfProductLogOfLinearSubstitutionWithConstantPowerBase_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (PowerAlgebraLaws.real_with_heads E)
      (Section08_09.ProductLogarithmDerivativeLaws.real (hE.of_single_head (by simp [rubi08_09Rule003LinearPowerTimesPowerOfProductLogOfLinearSubstitutionWithConstantPowerBase.heads, rubi08_09Rule003LinearPowerTimesPowerOfProductLogOfLinearSubstitution.heads])))⟩

theorem rubi08_09Rule003LinearPowerTimesPowerOfProductLogOfLinearSubstitutionWithConstantPowerBase_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi08_09Rule003LinearPowerTimesPowerOfProductLogOfLinearSubstitutionWithConstantPowerBase.heads rubi08_09Rule003LinearPowerTimesPowerOfProductLogOfLinearSubstitutionWithConstantPowerBase .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_09Rule003LinearPowerTimesPowerOfProductLogOfLinearSubstitutionWithConstantPowerBase.heads, rubi08_09Rule003LinearPowerTimesPowerOfProductLogOfLinearSubstitution.heads, Heads.productLog],
    fun E hE => rubi08_09Rule003LinearPowerTimesPowerOfProductLogOfLinearSubstitutionWithConstantPowerBase_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (PowerAlgebraLaws.complex_with_heads E)
      (Section08_09.ProductLogarithmDerivativeLaws.complex (hE.of_single_head (by simp [rubi08_09Rule003LinearPowerTimesPowerOfProductLogOfLinearSubstitutionWithConstantPowerBase.heads, rubi08_09Rule003LinearPowerTimesPowerOfProductLogOfLinearSubstitution.heads])))⟩

open OSR.Calculus in
/-- `rubi08_09Rule003LinearPowerTimesPowerOfProductLogOfLinearSubstitutionWithConstantPowerBase`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi08_09Rule003LinearPowerTimesPowerOfProductLogOfLinearSubstitutionWithConstantPowerBaseWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi08_09Rule003LinearPowerTimesPowerOfProductLogOfLinearSubstitutionWithConstantPowerBase.withConstantsOffCut with id := "integration.rubi08_09Rule003LinearPowerTimesPowerOfProductLogOfLinearSubstitutionWithConstantPowerBaseWithConstantsOffCut" }

/-- The heads of `rubi08_09Rule003LinearPowerTimesPowerOfProductLogOfLinearSubstitutionWithConstantPowerBaseWithConstantsOffCut`. -/
noncomputable def rubi08_09Rule003LinearPowerTimesPowerOfProductLogOfLinearSubstitutionWithConstantPowerBaseWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi08_09Rule003LinearPowerTimesPowerOfProductLogOfLinearSubstitutionWithConstantPowerBase.heads

theorem rubi08_09Rule003LinearPowerTimesPowerOfProductLogOfLinearSubstitutionWithConstantPowerBaseWithConstantsOffCut_holds_complex : OSR.Rubi.rubi08_09Rule003LinearPowerTimesPowerOfProductLogOfLinearSubstitutionWithConstantPowerBaseWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi08_09Rule003LinearPowerTimesPowerOfProductLogOfLinearSubstitutionWithConstantPowerBaseWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi08_09Rule003LinearPowerTimesPowerOfProductLogOfLinearSubstitutionWithConstantPowerBase.heads, rubi08_09Rule003LinearPowerTimesPowerOfProductLogOfLinearSubstitution.heads] <;> decide) rubi08_09Rule003LinearPowerTimesPowerOfProductLogOfLinearSubstitutionWithConstantPowerBase_holds_off_all_cuts

/-- The affine substitution where its extracted scale agrees with the written power. -/
def rubi08_09Rule019LinearPowerOverLinearInProductLogOfLinearSubstitutionWithConstantPowerBase : CalculusRule := { rubi08_09Rule019LinearPowerOverLinearInProductLogOfLinearSubstitution with
  id := "integration.rubi08_09Rule019LinearPowerOverLinearInProductLogOfLinearSubstitutionWithConstantPowerBase"
  conditions := [.eq (.var "f") (.int 0),
    .eq (.pow (.app2 .mul (.var "b") (.var "e")) (.var "m"))
      (.app2 .mul (.pow (.var "b") (.var "m")) (.pow (.var "e") (.var "m")))] }

noncomputable def rubi08_09Rule019LinearPowerOverLinearInProductLogOfLinearSubstitutionWithConstantPowerBase.heads : List HeadSemantics := rubi08_09Rule019LinearPowerOverLinearInProductLogOfLinearSubstitution.heads

theorem rubi08_09Rule019LinearPowerOverLinearInProductLogOfLinearSubstitutionWithConstantPowerBase_holds_of_laws (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P) (wc : Section08_09.ProductLogarithmDerivativeLaws I W D) :
    SubstitutionHoldsForAllExponents I P "x" rubi08_09Rule019LinearPowerOverLinearInProductLogOfLinearSubstitutionWithConstantPowerBase.conditions rubi08_09Rule019LinearPowerOverLinearInProductLogOfLinearSubstitutionWithConstantPowerBase.body rubi08_09Rule019LinearPowerOverLinearInProductLogOfLinearSubstitutionWithConstantPowerBase.result rubi08_09Rule019LinearPowerOverLinearInProductLogOfLinearSubstitutionWithConstantPowerBase.integrals
        rubi08_09Rule019LinearPowerOverLinearInProductLogOfLinearSubstitutionWithConstantPowerBase.substs := by
  intro env hcs t hF
  simp [rubi08_09Rule019LinearPowerOverLinearInProductLogOfLinearSubstitutionWithConstantPowerBase, rubi08_09Rule019LinearPowerOverLinearInProductLogOfLinearSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers,
    wc.head, wc.dom, I.toInt?_eq, K.pow_neg_one] at hcs hF ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "d" = d, env "a" = a, env "b" = b at *
  obtain ⟨rfl, hbe, ⟨hbpow, _⟩, hsplit⟩ := hcs
  simp only [mul_zero, neg_zero, zero_mul, add_zero] at *
  have hb := K.ne_zero _ _ hbpow
  have h2 : ∀ᶠ _ in 𝓝 (a + b * t), P.powDefined (b * e) m := .of_forall fun _ => hbe
  have h5 := K.defined_of_eq_add_int 1 hbpow (show m + 1 = m + ((1 : ℤ) : 𝕜) by simp)
  have h6 := A.ne_zero _ _ h5
  have h1 : D ∈ 𝓝 (a + b * t) := nhds_affine hb (by tauto)
  have h4 := nhds_affine hb (Q := fun u => ¬d + d * W u = 0 ∨ P.powDefined (d + d * W u) (-1)) (by tauto)
  refine ⟨by from_hyps, fun Φ H1 => ⟨by from_hyps, ?_⟩⟩
  refine ((H1.comp t hasDerivAt_const_add_const_mul).const_mul (P.pow b (m + 1))⁻¹).congr_deriv ?_
  rw [hsplit, K.pow_add_one _ hb]
  have hn := A.ne_zero _ _ hbpow
  field_simp

theorem rubi08_09Rule019LinearPowerOverLinearInProductLogOfLinearSubstitutionWithConstantPowerBase_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_09Rule019LinearPowerOverLinearInProductLogOfLinearSubstitutionWithConstantPowerBase.heads rubi08_09Rule019LinearPowerOverLinearInProductLogOfLinearSubstitutionWithConstantPowerBase .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_09Rule019LinearPowerOverLinearInProductLogOfLinearSubstitutionWithConstantPowerBase.heads, rubi08_09Rule019LinearPowerOverLinearInProductLogOfLinearSubstitution.heads, Heads.productLog],
    fun E hE => rubi08_09Rule019LinearPowerOverLinearInProductLogOfLinearSubstitutionWithConstantPowerBase_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (PowerAlgebraLaws.real_with_heads E)
      (Section08_09.ProductLogarithmDerivativeLaws.real (hE.of_single_head (by simp [rubi08_09Rule019LinearPowerOverLinearInProductLogOfLinearSubstitutionWithConstantPowerBase.heads, rubi08_09Rule019LinearPowerOverLinearInProductLogOfLinearSubstitution.heads])))⟩

theorem rubi08_09Rule019LinearPowerOverLinearInProductLogOfLinearSubstitutionWithConstantPowerBase_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi08_09Rule019LinearPowerOverLinearInProductLogOfLinearSubstitutionWithConstantPowerBase.heads rubi08_09Rule019LinearPowerOverLinearInProductLogOfLinearSubstitutionWithConstantPowerBase .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_09Rule019LinearPowerOverLinearInProductLogOfLinearSubstitutionWithConstantPowerBase.heads, rubi08_09Rule019LinearPowerOverLinearInProductLogOfLinearSubstitution.heads, Heads.productLog],
    fun E hE => rubi08_09Rule019LinearPowerOverLinearInProductLogOfLinearSubstitutionWithConstantPowerBase_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (PowerAlgebraLaws.complex_with_heads E)
      (Section08_09.ProductLogarithmDerivativeLaws.complex (hE.of_single_head (by simp [rubi08_09Rule019LinearPowerOverLinearInProductLogOfLinearSubstitutionWithConstantPowerBase.heads, rubi08_09Rule019LinearPowerOverLinearInProductLogOfLinearSubstitution.heads])))⟩

open OSR.Calculus in
/-- `rubi08_09Rule019LinearPowerOverLinearInProductLogOfLinearSubstitutionWithConstantPowerBase`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi08_09Rule019LinearPowerOverLinearInProductLogOfLinearSubstitutionWithConstantPowerBaseWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi08_09Rule019LinearPowerOverLinearInProductLogOfLinearSubstitutionWithConstantPowerBase.withConstantsOffCut with id := "integration.rubi08_09Rule019LinearPowerOverLinearInProductLogOfLinearSubstitutionWithConstantPowerBaseWithConstantsOffCut" }

/-- The heads of `rubi08_09Rule019LinearPowerOverLinearInProductLogOfLinearSubstitutionWithConstantPowerBaseWithConstantsOffCut`. -/
noncomputable def rubi08_09Rule019LinearPowerOverLinearInProductLogOfLinearSubstitutionWithConstantPowerBaseWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi08_09Rule019LinearPowerOverLinearInProductLogOfLinearSubstitutionWithConstantPowerBase.heads

theorem rubi08_09Rule019LinearPowerOverLinearInProductLogOfLinearSubstitutionWithConstantPowerBaseWithConstantsOffCut_holds_complex : OSR.Rubi.rubi08_09Rule019LinearPowerOverLinearInProductLogOfLinearSubstitutionWithConstantPowerBaseWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi08_09Rule019LinearPowerOverLinearInProductLogOfLinearSubstitutionWithConstantPowerBaseWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi08_09Rule019LinearPowerOverLinearInProductLogOfLinearSubstitutionWithConstantPowerBase.heads, rubi08_09Rule019LinearPowerOverLinearInProductLogOfLinearSubstitution.heads] <;> decide) rubi08_09Rule019LinearPowerOverLinearInProductLogOfLinearSubstitutionWithConstantPowerBase_holds_off_all_cuts

/-- The affine substitution where its extracted scale agrees with the written power. -/
def rubi08_09Rule020LinearPowerTimesPowerOfProductLogOfLinearOverLinearInProductLogOfLinearSubstitutionWithConstantPowerBase : CalculusRule := { rubi08_09Rule020LinearPowerTimesPowerOfProductLogOfLinearOverLinearInProductLogOfLinearSubstitution with
  id := "integration.rubi08_09Rule020LinearPowerTimesPowerOfProductLogOfLinearOverLinearInProductLogOfLinearSubstitutionWithConstantPowerBase"
  conditions := [.eq (.var "f") (.int 0),
    .eq (.pow (.app2 .mul (.var "b") (.var "e")) (.var "m"))
      (.app2 .mul (.pow (.var "b") (.var "m")) (.pow (.var "e") (.var "m")))] }

noncomputable def rubi08_09Rule020LinearPowerTimesPowerOfProductLogOfLinearOverLinearInProductLogOfLinearSubstitutionWithConstantPowerBase.heads : List HeadSemantics := rubi08_09Rule020LinearPowerTimesPowerOfProductLogOfLinearOverLinearInProductLogOfLinearSubstitution.heads

theorem rubi08_09Rule020LinearPowerTimesPowerOfProductLogOfLinearOverLinearInProductLogOfLinearSubstitutionWithConstantPowerBase_holds_of_laws (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P) (wc : Section08_09.ProductLogarithmDerivativeLaws I W D) :
    SubstitutionHoldsForAllExponents I P "x" rubi08_09Rule020LinearPowerTimesPowerOfProductLogOfLinearOverLinearInProductLogOfLinearSubstitutionWithConstantPowerBase.conditions rubi08_09Rule020LinearPowerTimesPowerOfProductLogOfLinearOverLinearInProductLogOfLinearSubstitutionWithConstantPowerBase.body rubi08_09Rule020LinearPowerTimesPowerOfProductLogOfLinearOverLinearInProductLogOfLinearSubstitutionWithConstantPowerBase.result rubi08_09Rule020LinearPowerTimesPowerOfProductLogOfLinearOverLinearInProductLogOfLinearSubstitutionWithConstantPowerBase.integrals
        rubi08_09Rule020LinearPowerTimesPowerOfProductLogOfLinearOverLinearInProductLogOfLinearSubstitutionWithConstantPowerBase.substs := by
  intro env hcs t hF
  simp [rubi08_09Rule020LinearPowerTimesPowerOfProductLogOfLinearOverLinearInProductLogOfLinearSubstitutionWithConstantPowerBase, rubi08_09Rule020LinearPowerTimesPowerOfProductLogOfLinearOverLinearInProductLogOfLinearSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers,
    wc.head, wc.dom, I.toInt?_eq, K.pow_neg_one] at hcs hF ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "c" = c, env "a" = a, env "b" = b, env "p" =
      p, env "d" = d at *
  obtain ⟨rfl, hbe, ⟨hbpow, _⟩, hsplit⟩ := hcs
  simp only [mul_zero, neg_zero, zero_mul, add_zero] at *
  have hb := K.ne_zero _ _ hbpow
  have h2 : ∀ᶠ _ in 𝓝 (a + b * t), P.powDefined (b * e) m := .of_forall fun _ => hbe
  have h5 := K.defined_of_eq_add_int 1 hbpow (show m + 1 = m + ((1 : ℤ) : 𝕜) by simp)
  have h6 := A.ne_zero _ _ h5
  have h1 : D ∈ 𝓝 (a + b * t) := nhds_affine hb (by tauto)
  have h3 := nhds_affine hb (Q := fun u => P.powDefined (c * W u) p) (by tauto)
  have h4 := nhds_affine hb (Q := fun u => ¬d + d * W u = 0 ∨ P.powDefined (d + d * W u) (-1)) (by tauto)
  refine ⟨by from_hyps, fun Φ H1 => ⟨by from_hyps, ?_⟩⟩
  refine ((H1.comp t hasDerivAt_const_add_const_mul).const_mul (P.pow b (m + 1))⁻¹).congr_deriv ?_
  rw [hsplit, K.pow_add_one _ hb]
  have hn := A.ne_zero _ _ hbpow
  field_simp

theorem rubi08_09Rule020LinearPowerTimesPowerOfProductLogOfLinearOverLinearInProductLogOfLinearSubstitutionWithConstantPowerBase_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_09Rule020LinearPowerTimesPowerOfProductLogOfLinearOverLinearInProductLogOfLinearSubstitutionWithConstantPowerBase.heads rubi08_09Rule020LinearPowerTimesPowerOfProductLogOfLinearOverLinearInProductLogOfLinearSubstitutionWithConstantPowerBase .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_09Rule020LinearPowerTimesPowerOfProductLogOfLinearOverLinearInProductLogOfLinearSubstitutionWithConstantPowerBase.heads, rubi08_09Rule020LinearPowerTimesPowerOfProductLogOfLinearOverLinearInProductLogOfLinearSubstitution.heads, Heads.productLog],
    fun E hE => rubi08_09Rule020LinearPowerTimesPowerOfProductLogOfLinearOverLinearInProductLogOfLinearSubstitutionWithConstantPowerBase_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (PowerAlgebraLaws.real_with_heads E)
      (Section08_09.ProductLogarithmDerivativeLaws.real (hE.of_single_head (by simp [rubi08_09Rule020LinearPowerTimesPowerOfProductLogOfLinearOverLinearInProductLogOfLinearSubstitutionWithConstantPowerBase.heads, rubi08_09Rule020LinearPowerTimesPowerOfProductLogOfLinearOverLinearInProductLogOfLinearSubstitution.heads])))⟩

theorem rubi08_09Rule020LinearPowerTimesPowerOfProductLogOfLinearOverLinearInProductLogOfLinearSubstitutionWithConstantPowerBase_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi08_09Rule020LinearPowerTimesPowerOfProductLogOfLinearOverLinearInProductLogOfLinearSubstitutionWithConstantPowerBase.heads rubi08_09Rule020LinearPowerTimesPowerOfProductLogOfLinearOverLinearInProductLogOfLinearSubstitutionWithConstantPowerBase .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_09Rule020LinearPowerTimesPowerOfProductLogOfLinearOverLinearInProductLogOfLinearSubstitutionWithConstantPowerBase.heads, rubi08_09Rule020LinearPowerTimesPowerOfProductLogOfLinearOverLinearInProductLogOfLinearSubstitution.heads, Heads.productLog],
    fun E hE => rubi08_09Rule020LinearPowerTimesPowerOfProductLogOfLinearOverLinearInProductLogOfLinearSubstitutionWithConstantPowerBase_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (PowerAlgebraLaws.complex_with_heads E)
      (Section08_09.ProductLogarithmDerivativeLaws.complex (hE.of_single_head (by simp [rubi08_09Rule020LinearPowerTimesPowerOfProductLogOfLinearOverLinearInProductLogOfLinearSubstitutionWithConstantPowerBase.heads, rubi08_09Rule020LinearPowerTimesPowerOfProductLogOfLinearOverLinearInProductLogOfLinearSubstitution.heads])))⟩

open OSR.Calculus in
/-- `rubi08_09Rule020LinearPowerTimesPowerOfProductLogOfLinearOverLinearInProductLogOfLinearSubstitutionWithConstantPowerBase`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi08_09Rule020LinearPowerTimesPowerOfProductLogOfLinearOverLinearInProductLogOfLinearSubstitutionWithConstantPowerBaseWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi08_09Rule020LinearPowerTimesPowerOfProductLogOfLinearOverLinearInProductLogOfLinearSubstitutionWithConstantPowerBase.withConstantsOffCut with id := "integration.rubi08_09Rule020LinearPowerTimesPowerOfProductLogOfLinearOverLinearInProductLogOfLinearSubstitutionWithConstantPowerBaseWithConstantsOffCut" }

/-- The heads of `rubi08_09Rule020LinearPowerTimesPowerOfProductLogOfLinearOverLinearInProductLogOfLinearSubstitutionWithConstantPowerBaseWithConstantsOffCut`. -/
noncomputable def rubi08_09Rule020LinearPowerTimesPowerOfProductLogOfLinearOverLinearInProductLogOfLinearSubstitutionWithConstantPowerBaseWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi08_09Rule020LinearPowerTimesPowerOfProductLogOfLinearOverLinearInProductLogOfLinearSubstitutionWithConstantPowerBase.heads

theorem rubi08_09Rule020LinearPowerTimesPowerOfProductLogOfLinearOverLinearInProductLogOfLinearSubstitutionWithConstantPowerBaseWithConstantsOffCut_holds_complex : OSR.Rubi.rubi08_09Rule020LinearPowerTimesPowerOfProductLogOfLinearOverLinearInProductLogOfLinearSubstitutionWithConstantPowerBaseWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi08_09Rule020LinearPowerTimesPowerOfProductLogOfLinearOverLinearInProductLogOfLinearSubstitutionWithConstantPowerBaseWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi08_09Rule020LinearPowerTimesPowerOfProductLogOfLinearOverLinearInProductLogOfLinearSubstitutionWithConstantPowerBase.heads, rubi08_09Rule020LinearPowerTimesPowerOfProductLogOfLinearOverLinearInProductLogOfLinearSubstitution.heads] <;> decide) rubi08_09Rule020LinearPowerTimesPowerOfProductLogOfLinearOverLinearInProductLogOfLinearSubstitutionWithConstantPowerBase_holds_off_all_cuts

end OSR.Rubi
