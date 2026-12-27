module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter08.Section08_09.Lemmas
public import OSR.Rubi.Chapter08.Section08_09.StatedRules001To043
public import OSR.Toolkit.ReductionScale
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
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



/-- The affine substitution where its extracted scale agrees with the written power. -/
def rubi08_09Rule003LinearPowerTimesPowerOfProductLogOfLinearSubstitutionWithPowerScaling : CalculusRule := { rubi08_09Rule003LinearPowerTimesPowerOfProductLogOfLinearSubstitution with
  id := "integration.rubi08_09Rule003LinearPowerTimesPowerOfProductLogOfLinearSubstitutionWithPowerScaling"
  conditions := [.ne (.var "b") (.int 0), .or (.int (.var "m")) (.gt (.var "b") (.int 0))] }

noncomputable def rubi08_09Rule003LinearPowerTimesPowerOfProductLogOfLinearSubstitutionWithPowerScaling.heads : List HeadSemantics := rubi08_09Rule003LinearPowerTimesPowerOfProductLogOfLinearSubstitution.heads

theorem rubi08_09Rule003LinearPowerTimesPowerOfProductLogOfLinearSubstitutionWithPowerScaling_holds_of_laws (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P) (S : PositiveScaleLaws I P) (wc : Section08_09.ProductLogarithmDerivativeLaws I W D) :
    SubstitutionHoldsForAllExponents I P "x" rubi08_09Rule003LinearPowerTimesPowerOfProductLogOfLinearSubstitutionWithPowerScaling.conditions rubi08_09Rule003LinearPowerTimesPowerOfProductLogOfLinearSubstitutionWithPowerScaling.body rubi08_09Rule003LinearPowerTimesPowerOfProductLogOfLinearSubstitutionWithPowerScaling.result rubi08_09Rule003LinearPowerTimesPowerOfProductLogOfLinearSubstitutionWithPowerScaling.integrals
        rubi08_09Rule003LinearPowerTimesPowerOfProductLogOfLinearSubstitutionWithPowerScaling.substs := by
  intro env hcs t hF
  simp [rubi08_09Rule003LinearPowerTimesPowerOfProductLogOfLinearSubstitutionWithPowerScaling, rubi08_09Rule003LinearPowerTimesPowerOfProductLogOfLinearSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers, wc.head,
    wc.dom, I.toInt?_eq, K.pow_neg_one] at hcs hF ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "c" = c, env "a" = a, env "b" = b, env "p" =
      p at *
  obtain ⟨hb, hscale⟩ := hcs
  have hp : ∀ᶠ x in 𝓝 t, P.powDefined (e + f * x) m := by tauto
  obtain ⟨hd, h5, h6, hsplit⟩ := scale_affine_power K A S (a := a) hb hscale hp.self_of_nhds
  have h2 := K.defined_affine_nhds hd
  have h1 : D ∈ 𝓝 (a + b * t) := nhds_affine hb (by tauto)
  have h3 := nhds_affine hb (Q := fun u => P.powDefined (c * W u) p) (by tauto)
  refine ⟨by from_hyps, fun Φ H1 => ⟨by from_hyps, ?_⟩⟩
  refine ((H1.comp t hasDerivAt_const_add_const_mul).const_mul (P.pow b (m + 1))⁻¹).congr_deriv ?_
  linear_combination (P.pow (c * W (a + b * t)) p) * hsplit

theorem rubi08_09Rule003LinearPowerTimesPowerOfProductLogOfLinearSubstitutionWithPowerScaling_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_09Rule003LinearPowerTimesPowerOfProductLogOfLinearSubstitutionWithPowerScaling.heads rubi08_09Rule003LinearPowerTimesPowerOfProductLogOfLinearSubstitutionWithPowerScaling .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_09Rule003LinearPowerTimesPowerOfProductLogOfLinearSubstitutionWithPowerScaling.heads, rubi08_09Rule003LinearPowerTimesPowerOfProductLogOfLinearSubstitution.heads, Heads.productLog],
    fun E hE => rubi08_09Rule003LinearPowerTimesPowerOfProductLogOfLinearSubstitutionWithPowerScaling_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (PowerAlgebraLaws.real_with_heads E) (PositiveScaleLaws.realWithHeads E)
      (Section08_09.ProductLogarithmDerivativeLaws.real (hE.of_single_head (by simp [rubi08_09Rule003LinearPowerTimesPowerOfProductLogOfLinearSubstitutionWithPowerScaling.heads, rubi08_09Rule003LinearPowerTimesPowerOfProductLogOfLinearSubstitution.heads])))⟩

theorem rubi08_09Rule003LinearPowerTimesPowerOfProductLogOfLinearSubstitutionWithPowerScaling_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_09Rule003LinearPowerTimesPowerOfProductLogOfLinearSubstitutionWithPowerScaling.heads rubi08_09Rule003LinearPowerTimesPowerOfProductLogOfLinearSubstitutionWithPowerScaling .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_09Rule003LinearPowerTimesPowerOfProductLogOfLinearSubstitutionWithPowerScaling.heads, rubi08_09Rule003LinearPowerTimesPowerOfProductLogOfLinearSubstitution.heads, Heads.productLog],
    fun E hE => rubi08_09Rule003LinearPowerTimesPowerOfProductLogOfLinearSubstitutionWithPowerScaling_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (PowerAlgebraLaws.complex_with_heads E) (PositiveScaleLaws.complexWithHeads E)
      (Section08_09.ProductLogarithmDerivativeLaws.complex (hE.of_single_head (by simp [rubi08_09Rule003LinearPowerTimesPowerOfProductLogOfLinearSubstitutionWithPowerScaling.heads, rubi08_09Rule003LinearPowerTimesPowerOfProductLogOfLinearSubstitution.heads])))⟩

/-- The affine substitution where its extracted scale agrees with the written power. -/
def rubi08_09Rule019LinearPowerOverLinearInProductLogOfLinearSubstitutionWithPowerScaling : CalculusRule := { rubi08_09Rule019LinearPowerOverLinearInProductLogOfLinearSubstitution with
  id := "integration.rubi08_09Rule019LinearPowerOverLinearInProductLogOfLinearSubstitutionWithPowerScaling"
  conditions := [.ne (.var "b") (.int 0), .or (.int (.var "m")) (.gt (.var "b") (.int 0))] }

noncomputable def rubi08_09Rule019LinearPowerOverLinearInProductLogOfLinearSubstitutionWithPowerScaling.heads : List HeadSemantics := rubi08_09Rule019LinearPowerOverLinearInProductLogOfLinearSubstitution.heads

theorem rubi08_09Rule019LinearPowerOverLinearInProductLogOfLinearSubstitutionWithPowerScaling_holds_of_laws (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P) (S : PositiveScaleLaws I P) (wc : Section08_09.ProductLogarithmDerivativeLaws I W D) :
    SubstitutionHoldsForAllExponents I P "x" rubi08_09Rule019LinearPowerOverLinearInProductLogOfLinearSubstitutionWithPowerScaling.conditions rubi08_09Rule019LinearPowerOverLinearInProductLogOfLinearSubstitutionWithPowerScaling.body rubi08_09Rule019LinearPowerOverLinearInProductLogOfLinearSubstitutionWithPowerScaling.result rubi08_09Rule019LinearPowerOverLinearInProductLogOfLinearSubstitutionWithPowerScaling.integrals
        rubi08_09Rule019LinearPowerOverLinearInProductLogOfLinearSubstitutionWithPowerScaling.substs := by
  intro env hcs t hF
  simp [rubi08_09Rule019LinearPowerOverLinearInProductLogOfLinearSubstitutionWithPowerScaling, rubi08_09Rule019LinearPowerOverLinearInProductLogOfLinearSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers,
    wc.head, wc.dom, I.toInt?_eq, K.pow_neg_one] at hcs hF ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "d" = d, env "a" = a, env "b" = b at *
  obtain ⟨hb, hscale⟩ := hcs
  have hp : ∀ᶠ x in 𝓝 t, P.powDefined (e + f * x) m := by tauto
  obtain ⟨hd, h5, h6, hsplit⟩ := scale_affine_power K A S (a := a) hb hscale hp.self_of_nhds
  have h2 := K.defined_affine_nhds hd
  have h1 : D ∈ 𝓝 (a + b * t) := nhds_affine hb (by tauto)
  have h4 := nhds_affine hb (Q := fun u => ¬d + d * W u = 0 ∨ P.powDefined (d + d * W u) (-1)) (by tauto)
  refine ⟨by from_hyps, fun Φ H1 => ⟨by from_hyps, ?_⟩⟩
  refine ((H1.comp t hasDerivAt_const_add_const_mul).const_mul (P.pow b (m + 1))⁻¹).congr_deriv ?_
  linear_combination ((d + d * W (a + b * t))⁻¹) * hsplit

theorem rubi08_09Rule019LinearPowerOverLinearInProductLogOfLinearSubstitutionWithPowerScaling_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_09Rule019LinearPowerOverLinearInProductLogOfLinearSubstitutionWithPowerScaling.heads rubi08_09Rule019LinearPowerOverLinearInProductLogOfLinearSubstitutionWithPowerScaling .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_09Rule019LinearPowerOverLinearInProductLogOfLinearSubstitutionWithPowerScaling.heads, rubi08_09Rule019LinearPowerOverLinearInProductLogOfLinearSubstitution.heads, Heads.productLog],
    fun E hE => rubi08_09Rule019LinearPowerOverLinearInProductLogOfLinearSubstitutionWithPowerScaling_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (PowerAlgebraLaws.real_with_heads E) (PositiveScaleLaws.realWithHeads E)
      (Section08_09.ProductLogarithmDerivativeLaws.real (hE.of_single_head (by simp [rubi08_09Rule019LinearPowerOverLinearInProductLogOfLinearSubstitutionWithPowerScaling.heads, rubi08_09Rule019LinearPowerOverLinearInProductLogOfLinearSubstitution.heads])))⟩

theorem rubi08_09Rule019LinearPowerOverLinearInProductLogOfLinearSubstitutionWithPowerScaling_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_09Rule019LinearPowerOverLinearInProductLogOfLinearSubstitutionWithPowerScaling.heads rubi08_09Rule019LinearPowerOverLinearInProductLogOfLinearSubstitutionWithPowerScaling .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_09Rule019LinearPowerOverLinearInProductLogOfLinearSubstitutionWithPowerScaling.heads, rubi08_09Rule019LinearPowerOverLinearInProductLogOfLinearSubstitution.heads, Heads.productLog],
    fun E hE => rubi08_09Rule019LinearPowerOverLinearInProductLogOfLinearSubstitutionWithPowerScaling_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (PowerAlgebraLaws.complex_with_heads E) (PositiveScaleLaws.complexWithHeads E)
      (Section08_09.ProductLogarithmDerivativeLaws.complex (hE.of_single_head (by simp [rubi08_09Rule019LinearPowerOverLinearInProductLogOfLinearSubstitutionWithPowerScaling.heads, rubi08_09Rule019LinearPowerOverLinearInProductLogOfLinearSubstitution.heads])))⟩

/-- The affine substitution where its extracted scale agrees with the written power. -/
def rubi08_09Rule020LinearPowerTimesPowerOfProductLogOfLinearOverLinearInProductLogOfLinearSubstitutionWithPowerScaling : CalculusRule := { rubi08_09Rule020LinearPowerTimesPowerOfProductLogOfLinearOverLinearInProductLogOfLinearSubstitution with
  id := "integration.rubi08_09Rule020LinearPowerTimesPowerOfProductLogOfLinearOverLinearInProductLogOfLinearSubstitutionWithPowerScaling"
  conditions := [.ne (.var "b") (.int 0), .or (.int (.var "m")) (.gt (.var "b") (.int 0))] }

noncomputable def rubi08_09Rule020LinearPowerTimesPowerOfProductLogOfLinearOverLinearInProductLogOfLinearSubstitutionWithPowerScaling.heads : List HeadSemantics := rubi08_09Rule020LinearPowerTimesPowerOfProductLogOfLinearOverLinearInProductLogOfLinearSubstitution.heads

theorem rubi08_09Rule020LinearPowerTimesPowerOfProductLogOfLinearOverLinearInProductLogOfLinearSubstitutionWithPowerScaling_holds_of_laws (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P) (S : PositiveScaleLaws I P) (wc : Section08_09.ProductLogarithmDerivativeLaws I W D) :
    SubstitutionHoldsForAllExponents I P "x" rubi08_09Rule020LinearPowerTimesPowerOfProductLogOfLinearOverLinearInProductLogOfLinearSubstitutionWithPowerScaling.conditions rubi08_09Rule020LinearPowerTimesPowerOfProductLogOfLinearOverLinearInProductLogOfLinearSubstitutionWithPowerScaling.body rubi08_09Rule020LinearPowerTimesPowerOfProductLogOfLinearOverLinearInProductLogOfLinearSubstitutionWithPowerScaling.result rubi08_09Rule020LinearPowerTimesPowerOfProductLogOfLinearOverLinearInProductLogOfLinearSubstitutionWithPowerScaling.integrals
        rubi08_09Rule020LinearPowerTimesPowerOfProductLogOfLinearOverLinearInProductLogOfLinearSubstitutionWithPowerScaling.substs := by
  intro env hcs t hF
  simp [rubi08_09Rule020LinearPowerTimesPowerOfProductLogOfLinearOverLinearInProductLogOfLinearSubstitutionWithPowerScaling, rubi08_09Rule020LinearPowerTimesPowerOfProductLogOfLinearOverLinearInProductLogOfLinearSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers,
    wc.head, wc.dom, I.toInt?_eq, K.pow_neg_one] at hcs hF ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "c" = c, env "a" = a, env "b" = b, env "p" =
      p, env "d" = d at *
  obtain ⟨hb, hscale⟩ := hcs
  have hp : ∀ᶠ x in 𝓝 t, P.powDefined (e + f * x) m := by tauto
  obtain ⟨hd, h5, h6, hsplit⟩ := scale_affine_power K A S (a := a) hb hscale hp.self_of_nhds
  have h2 := K.defined_affine_nhds hd
  have h1 : D ∈ 𝓝 (a + b * t) := nhds_affine hb (by tauto)
  have h3 := nhds_affine hb (Q := fun u => P.powDefined (c * W u) p) (by tauto)
  have h4 := nhds_affine hb (Q := fun u => ¬d + d * W u = 0 ∨ P.powDefined (d + d * W u) (-1)) (by tauto)
  refine ⟨by from_hyps, fun Φ H1 => ⟨by from_hyps, ?_⟩⟩
  refine ((H1.comp t hasDerivAt_const_add_const_mul).const_mul (P.pow b (m + 1))⁻¹).congr_deriv ?_
  linear_combination (P.pow (c * W (a + b * t)) p * (d + d * W (a + b * t))⁻¹) * hsplit

theorem rubi08_09Rule020LinearPowerTimesPowerOfProductLogOfLinearOverLinearInProductLogOfLinearSubstitutionWithPowerScaling_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_09Rule020LinearPowerTimesPowerOfProductLogOfLinearOverLinearInProductLogOfLinearSubstitutionWithPowerScaling.heads rubi08_09Rule020LinearPowerTimesPowerOfProductLogOfLinearOverLinearInProductLogOfLinearSubstitutionWithPowerScaling .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_09Rule020LinearPowerTimesPowerOfProductLogOfLinearOverLinearInProductLogOfLinearSubstitutionWithPowerScaling.heads, rubi08_09Rule020LinearPowerTimesPowerOfProductLogOfLinearOverLinearInProductLogOfLinearSubstitution.heads, Heads.productLog],
    fun E hE => rubi08_09Rule020LinearPowerTimesPowerOfProductLogOfLinearOverLinearInProductLogOfLinearSubstitutionWithPowerScaling_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (PowerAlgebraLaws.real_with_heads E) (PositiveScaleLaws.realWithHeads E)
      (Section08_09.ProductLogarithmDerivativeLaws.real (hE.of_single_head (by simp [rubi08_09Rule020LinearPowerTimesPowerOfProductLogOfLinearOverLinearInProductLogOfLinearSubstitutionWithPowerScaling.heads, rubi08_09Rule020LinearPowerTimesPowerOfProductLogOfLinearOverLinearInProductLogOfLinearSubstitution.heads])))⟩

theorem rubi08_09Rule020LinearPowerTimesPowerOfProductLogOfLinearOverLinearInProductLogOfLinearSubstitutionWithPowerScaling_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_09Rule020LinearPowerTimesPowerOfProductLogOfLinearOverLinearInProductLogOfLinearSubstitutionWithPowerScaling.heads rubi08_09Rule020LinearPowerTimesPowerOfProductLogOfLinearOverLinearInProductLogOfLinearSubstitutionWithPowerScaling .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_09Rule020LinearPowerTimesPowerOfProductLogOfLinearOverLinearInProductLogOfLinearSubstitutionWithPowerScaling.heads, rubi08_09Rule020LinearPowerTimesPowerOfProductLogOfLinearOverLinearInProductLogOfLinearSubstitution.heads, Heads.productLog],
    fun E hE => rubi08_09Rule020LinearPowerTimesPowerOfProductLogOfLinearOverLinearInProductLogOfLinearSubstitutionWithPowerScaling_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (PowerAlgebraLaws.complex_with_heads E) (PositiveScaleLaws.complexWithHeads E)
      (Section08_09.ProductLogarithmDerivativeLaws.complex (hE.of_single_head (by simp [rubi08_09Rule020LinearPowerTimesPowerOfProductLogOfLinearOverLinearInProductLogOfLinearSubstitutionWithPowerScaling.heads, rubi08_09Rule020LinearPowerTimesPowerOfProductLogOfLinearOverLinearInProductLogOfLinearSubstitution.heads])))⟩

end OSR.Rubi
