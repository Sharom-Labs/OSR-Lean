module

public import OSR.Rubi.Chapter08.Section08_06.Lemmas
public import OSR.Rubi.Chapter08.Section08_09.LemmasProductLogPositivityAndOpenMap
public import OSR.Rubi.Chapter08.Section08_09.StatedRules001To043
public import OSR.Rubi.Chapter08.Section08_09.StatedRules014To042
public import OSR.Toolkit.ErrorIntegrals
public import OSR.Toolkit.IntegralFunctions
public import OSR.Toolkit.PowerSubstitution
import OSR.FractionalPower.WithExt
import OSR.Rubi.Chapter08.Section08_03.Lemmas
import OSR.Rubi.Chapter08.Section08_09.ProofsRules001To027ByReduction
import OSR.Rubi.Stated.Common
import OSR.Toolkit.ElementaryDerivatives
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Real logarithm of a product logarithm -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
  {W Ei GE GEi : 𝕜 → 𝕜} {D DE : Set 𝕜} {Γ₂ : 𝕜 → 𝕜 → 𝕜} {DG : 𝕜 → Set 𝕜}

/-- The real logarithm needs a positive multiplier and a power that cannot be negative. -/
def rubi08_09Rule033OneOverProductOfXAndLinearInProductLogOfXPowerClosedFormPositiveLogarithmArgument : CalculusRule := { rubi08_09Rule033OneOverProductOfXAndLinearInProductLogOfXPowerClosedForm with
  id := "integration.rubi08_09Rule033OneOverProductOfXAndLinearInProductLogOfXPowerClosedFormPositiveLogarithmArgument"
  conditions := [.ne (.var "n") (.int 0), .gt (.var "a") (.int 0),
    .or (.nint (.var "n")) (.int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))))]
  offCutComplex := [] }

/-- The product logarithm with its standard meaning. -/
noncomputable def rubi08_09Rule033OneOverProductOfXAndLinearInProductLogOfXPowerClosedFormPositiveLogarithmArgument.heads : List HeadSemantics := rubi08_09Rule033OneOverProductOfXAndLinearInProductLogOfXPowerClosedForm.heads

/-- RUBI 8.9 #33 with the exact real-logarithm condition, in any interpretation with these laws. -/
theorem rubi08_09Rule033OneOverProductOfXAndLinearInProductLogOfXPowerClosedFormPositiveLogarithmArgument_holds_of_laws (K : PowerDerivativeLaws I P) (L : LogDerivativeLaws I) (wc : Section08_09.ProductLogarithmDerivativeLaws I W D)
    (hl : ∀ a n x : 𝕜, I.lt 0 a → ((∀ k : ℤ, ¬n = k) ∨ (∃ k : ℤ, n * 2⁻¹ = k)) → P.powDefined x n → a * P.pow x n ∈ D →
      I.lnDefined (W (a * P.pow x n))) :
    AntiderivativeHoldsForAllExponents I P "x" rubi08_09Rule033OneOverProductOfXAndLinearInProductLogOfXPowerClosedFormPositiveLogarithmArgument.conditions rubi08_09Rule033OneOverProductOfXAndLinearInProductLogOfXPowerClosedFormPositiveLogarithmArgument.body
        rubi08_09Rule033OneOverProductOfXAndLinearInProductLogOfXPowerClosedFormPositiveLogarithmArgument.result := by
  intro env hcs t hF
  simp [rubi08_09Rule033OneOverProductOfXAndLinearInProductLogOfXPowerClosedFormPositiveLogarithmArgument, rubi08_09Rule033OneOverProductOfXAndLinearInProductLogOfXPowerClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, wc.head,
    wc.dom, I.toInt?_eq, K.pow_neg_one, mul_ne_zero_iff] at hcs hF ⊢
  generalize env "d" = d, env "a" = a, env "n" = n at *
  casesm* _ ∧ _
  have hn : ∀ᶠ x in 𝓝 t, P.powDefined x n := ‹_›
  have hD : ∀ᶠ x in 𝓝 t, a * P.pow x n ∈ D := ‹_›
  have hden : ∀ᶠ x in 𝓝 t, x * (d + d * W (a * P.pow x n)) ≠ 0 :=
    (‹∀ᶠ x in 𝓝 t, (x ≠ 0 ∧ d + d * W (a * P.pow x n) ≠ 0) ∨ P.powDefined (x * (d + d * W (a * P.pow x n))) (-1)›).mono
      fun _ h => h.elim (fun h => mul_ne_zero h.1 h.2) (K.ne_zero _ _)
  have hd : d ≠ 0 := fun h => hden.self_of_nhds (by simp [h])
  have hn0 : n ≠ 0 := ‹_›
  have he : (∀ k : ℤ, ¬n = k) ∨ (∃ k : ℤ, n * 2⁻¹ = k) := by tauto
  have h1 : ∀ᶠ x in 𝓝 t, I.lnDefined (W (a * P.pow x n)) :=
    (hn.and hD).mono fun x h => hl _ _ _ ‹I.lt 0 a› he h.1 h.2
  have h0 := K.ne_zero _ _ hn.self_of_nhds
  have hw := L.ln_ne _ h1.self_of_nhds
  have hw1 := wc.one_add_ne _ hD.self_of_nhds
  have hz := wc.arg_ne _ hD.self_of_nhds hw
  have ha := left_ne_zero_of_mul hz
  have hT := right_ne_zero_of_mul hz
  have H := (L.ln _ h1.self_of_nhds).comp t ((wc.deriv _ hD.self_of_nhds hw).comp t
    ((K.hasDerivAt_pow_div hn.self_of_nhds).const_mul a))
  refine ⟨by from_hyps, (H.mul_const (n⁻¹ * d⁻¹)).congr_deriv ?_⟩
  rw [show d + d * W (a * P.pow t n) = d * (1 + W (a * P.pow t n)) by ring]
  field_simp

/-- RUBI 8.9 #33 with the exact real-logarithm condition, over ℝ. -/
theorem rubi08_09Rule033OneOverProductOfXAndLinearInProductLogOfXPowerClosedFormPositiveLogarithmArgument_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_09Rule033OneOverProductOfXAndLinearInProductLogOfXPowerClosedFormPositiveLogarithmArgument.heads
    rubi08_09Rule033OneOverProductOfXAndLinearInProductLogOfXPowerClosedFormPositiveLogarithmArgument .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_09Rule033OneOverProductOfXAndLinearInProductLogOfXPowerClosedFormPositiveLogarithmArgument.heads, rubi08_09Rule033OneOverProductOfXAndLinearInProductLogOfXPowerClosedForm.heads, Heads.productLog],
    fun E hE => rubi08_09Rule033OneOverProductOfXAndLinearInProductLogOfXPowerClosedFormPositiveLogarithmArgument_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (LogDerivativeLaws.real_with_heads E)
      (Section08_09.ProductLogarithmDerivativeLaws.real (hE.of_single_head (by simp [rubi08_09Rule033OneOverProductOfXAndLinearInProductLogOfXPowerClosedFormPositiveLogarithmArgument.heads, rubi08_09Rule033OneOverProductOfXAndLinearInProductLogOfXPowerClosedForm.heads])))
      fun a n x ha hn hx _ => Section08_09.realProductLog_pos (mul_pos ha (by
        rcases hx with hx | ⟨hx, k, hk⟩
        · exact Real.rpow_pos_of_pos hx _
        · rcases hn with hn | ⟨j, hj⟩
          · exact (hn k hk).elim
          · have e : n = (2 * j : ℤ) := by push_cast; linarith
            change x ^ n > 0
            rw [e, Real.rpow_intCast, mul_comm, zpow_mul, zpow_ofNat]
            exact sq_pos_of_ne_zero (zpow_ne_zero _ hx)))⟩

end

end OSR.Rubi
