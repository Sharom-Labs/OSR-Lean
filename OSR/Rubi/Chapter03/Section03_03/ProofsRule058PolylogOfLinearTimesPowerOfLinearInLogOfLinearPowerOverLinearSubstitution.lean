module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_03.StatedRules003To058
public import OSR.Toolkit.PolyLog
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Rubi.Stated.Common
import OSR.Toolkit.ElementaryDerivatives
import OSR.Toolkit.IntegralFunctionsAffine
import OSR.Toolkit.PowerSubstitution

@[expose] public section
noncomputable section

/-! # Rubi section 3.3: proofs (core v2 layout, docs/core-v2.md)

The substitution `u = d + e x` in an integrand with `PolyLog`. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
  {Lis : 𝕜 → 𝕜 → 𝕜} {DLis : Set 𝕜}

/-- RUBI 3.3 #48, in any interpretation with these laws. -/
theorem rubi03_03Rule058PolylogOfLinearTimesPowerOfLinearInLogOfLinearPowerOverLinearSubstitution_holds_of_laws [CharZero 𝕜] (K : PowerDerivativeLaws I P) (pl : PolyLogDerivativeLaws I Lis DLis) :
    SubstitutionHoldsForAllExponents I P "x" rubi03_03Rule058PolylogOfLinearTimesPowerOfLinearInLogOfLinearPowerOverLinearSubstitution.conditions rubi03_03Rule058PolylogOfLinearTimesPowerOfLinearInLogOfLinearPowerOverLinearSubstitution.body rubi03_03Rule058PolylogOfLinearTimesPowerOfLinearInLogOfLinearPowerOverLinearSubstitution.result rubi03_03Rule058PolylogOfLinearTimesPowerOfLinearInLogOfLinearPowerOverLinearSubstitution.integrals
        rubi03_03Rule058PolylogOfLinearTimesPowerOfLinearInLogOfLinearPowerOverLinearSubstitution.substs := by
  intro env hcs t hF
  simp [rubi03_03Rule058PolylogOfLinearTimesPowerOfLinearInLogOfLinearPowerOverLinearSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers,
    pl.head, pl.dom, I.toInt?_eq, K.pow_neg_one] at hcs hF ⊢
  generalize env "k" = k, env "h" = h, env "i" = i, env "a" = a, env "b" = b, env "c" = c, env "d" =
      d, env "e" = e, env "n" = n, env "p" = p, env "f" = f, env "g" = g at *
  casesm* _ ∧ _
  have he : e ≠ 0 := ‹_›
  have hd : d ≠ 0 := ‹_›
  have hg : g ≠ 0 := ‹_›
  have hf : f ≠ 0 := ‹_›
  have hx : ∀ x, h + i * x = h * (d + e * x) * d⁻¹ := fun x => by
    field_simp
    refine mul_left_cancel₀ hf ?_
    linear_combination -d * x * ‹g * h + -(f * i) = 0› - h * x * ‹e * f + -(d * g) = 0›
  have hy : f + g * t = g * (d + e * t) * e⁻¹ := by
    field_simp
    linear_combination ‹e * f + -(d * g) = 0›
  have h1 : ∀ᶠ x in 𝓝 (d + e * t), h * x * d⁻¹ ∈ DLis := by
    refine nhds_affine he (Q := fun u => h * u * d⁻¹ ∈ DLis) ?_
    simpa only [hx] using ‹∀ᶠ x in 𝓝 t, h + i * x ∈ DLis›
  have h2 := nhds_affine he (Q := fun u => P.powDefined u n) ‹_›
  have h3 := nhds_affine he (Q := fun u => I.lnDefined (c * P.pow u n)) ‹_›
  have h4 := nhds_affine he (Q := fun u => P.powDefined (a + b * I.ln (c * P.pow u n)) p) ‹_›
  have hu := K.ne_zero _ _ h2.self_of_nhds
  have h5 : ∀ᶠ x in 𝓝 (d + e * t), ¬x = 0 ∨ P.powDefined x (-1) :=
    h2.mono fun x h => .inl (K.ne_zero _ _ h)
  refine ⟨by from_hyps, fun Φ H1 => ⟨by from_hyps, ?_⟩⟩
  refine ((H1.comp t (hasDerivAt_const_add_const_mul_id d e t)).const_mul g⁻¹).congr_deriv ?_
  rw [hx, hy]
  field_simp

/-- RUBI 3.3 #48, over ℝ. -/
theorem rubi03_03Rule058PolylogOfLinearTimesPowerOfLinearInLogOfLinearPowerOverLinearSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_03Rule058PolylogOfLinearTimesPowerOfLinearInLogOfLinearPowerOverLinearSubstitution.heads rubi03_03Rule058PolylogOfLinearTimesPowerOfLinearInLogOfLinearPowerOverLinearSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_03Rule058PolylogOfLinearTimesPowerOfLinearInLogOfLinearPowerOverLinearSubstitution.heads, Heads.polyLog],
    fun E hE => rubi03_03Rule058PolylogOfLinearTimesPowerOfLinearInLogOfLinearPowerOverLinearSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
      (PolyLogDerivativeLaws.real (hE.of_single_head (by simp [rubi03_03Rule058PolylogOfLinearTimesPowerOfLinearInLogOfLinearPowerOverLinearSubstitution.heads])))⟩

/-- RUBI 3.3 #48, over ℂ. -/
theorem rubi03_03Rule058PolylogOfLinearTimesPowerOfLinearInLogOfLinearPowerOverLinearSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_03Rule058PolylogOfLinearTimesPowerOfLinearInLogOfLinearPowerOverLinearSubstitution.heads rubi03_03Rule058PolylogOfLinearTimesPowerOfLinearInLogOfLinearPowerOverLinearSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi03_03Rule058PolylogOfLinearTimesPowerOfLinearInLogOfLinearPowerOverLinearSubstitution.heads, Heads.polyLog],
    fun E hE => rubi03_03Rule058PolylogOfLinearTimesPowerOfLinearInLogOfLinearPowerOverLinearSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
      (PolyLogDerivativeLaws.complex (hE.of_single_head (by simp [rubi03_03Rule058PolylogOfLinearTimesPowerOfLinearInLogOfLinearPowerOverLinearSubstitution.heads])))⟩

end

end OSR.Rubi
