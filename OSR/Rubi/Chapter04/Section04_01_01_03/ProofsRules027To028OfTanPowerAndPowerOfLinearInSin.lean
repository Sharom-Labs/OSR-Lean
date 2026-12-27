module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter04.Section04_01_01_03.StatedRules001To028
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter04.Section04.Lemmas
import OSR.Rubi.Chapter04.Section04_01.Lemmas
import OSR.Toolkit.RealPowerValues

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.1.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 4.1.1.3 #27: rewriting as the same integral. -/
theorem rubi04_01_01_03Rule028TanPowerTimesPowerOfLinearInSinUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_01_03Rule028TanPowerTimesPowerOfLinearInSinUnevaluated.conditions
      rubi04_01_01_03Rule028TanPowerTimesPowerOfLinearInSinUnevaluated.body rubi04_01_01_03Rule028TanPowerTimesPowerOfLinearInSinUnevaluated.result
      rubi04_01_01_03Rule028TanPowerTimesPowerOfLinearInSinUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi04_01_01_03Rule028TanPowerTimesPowerOfLinearInSinUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "g" = g, env "m" = m, env
    "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi04_01_01_03Rule028TanPowerTimesPowerOfLinearInSinUnevaluated_holds_real : rubi04_01_01_03Rule028TanPowerTimesPowerOfLinearInSinUnevaluated.HoldsForAllExponents .real :=
  rubi04_01_01_03Rule028TanPowerTimesPowerOfLinearInSinUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi04_01_01_03Rule028TanPowerTimesPowerOfLinearInSinUnevaluated_holds_complex : rubi04_01_01_03Rule028TanPowerTimesPowerOfLinearInSinUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_01_03Rule028TanPowerTimesPowerOfLinearInSinUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- 4.1.1.3 #26: `tan^p = sin^p / (1 - sin²)^(p/2)` for `p/2` an integer. -/
theorem rubi04_01_01_03Rule027TanPowerTimesPowerOfLinearInSinRewriting_holds_real : rubi04_01_01_03Rule027TanPowerTimesPowerOfLinearInSinRewriting.HoldsForAllExponents .real := by
  have K := PowerDerivativeLaws.real
  change ReductionHoldsForAllExponents FieldInterpretation.real PowerExtension.real "x" rubi04_01_01_03Rule027TanPowerTimesPowerOfLinearInSinRewriting.conditions
    rubi04_01_01_03Rule027TanPowerTimesPowerOfLinearInSinRewriting.body rubi04_01_01_03Rule027TanPowerTimesPowerOfLinearInSinRewriting.result
      rubi04_01_01_03Rule027TanPowerTimesPowerOfLinearInSinRewriting.integrals
  intro env hcs t hF
  simp [rubi04_01_01_03Rule027TanPowerTimesPowerOfLinearInSinRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m,
    env "p" = p at *
  simp only [K.pow_neg_one, K.pow_two, Toolkit.real_pow_eq, Toolkit.real_pow_defined_iff, Section04_01.real_sin_eq, Section04_01.real_tan_eq, Section04_01.real_tanDefined_iff] at *
  obtain ⟨-, ⟨j, hj⟩, ⟨k, hk⟩⟩ := hcs
  rw [FieldInterpretation.real.toInt?_eq] at hj hk
  subst hj
  obtain rfl : p = 2 * (k : ℝ) := by linarith
  obtain ⟨⟨hC, hT⟩, hA⟩ := hF
  have hs : ∀ x, Real.cos x ≠ 0 → Real.tan x ≠ 0 → Real.sin x ≠ 0 := fun x hc ht hs => by
    rw [Real.tan_eq_sin_div_cos, hs, zero_div] at ht; exact ht rfl
  have hc2 : ∀ x, Real.cos x ≠ 0 → 0 < 1 + -Real.sin x ^ 2 := fun x hc => by
    rw [Section04_01.one_sub_sin_sq]; exact lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hc))
  have hs' : ∀ᶠ x in 𝓝 t, Real.sin (e + f * x) ≠ 0 :=
    (hC.and hT).mono fun x h => hs _ h.1 (Toolkit.base_ne_zero_of_pow_defined h.2)
  have hq : ∀ᶠ x in 𝓝 t, 0 < 1 + -Real.sin (e + f * x) ^ 2 := hC.mono fun x h => hc2 _ h
  refine ⟨⟨⟨hs'.mono fun x h => Or.inr ⟨h, 2 * k, by push_cast; ring⟩, hA⟩,
    hq.mono fun x h => Or.inl h, hq.mono fun x h => Or.inl (Real.rpow_pos_of_pos h _).ne'⟩,
    fun Φ i1 => i1.congr_deriv ?_⟩
  have hc := hC.self_of_nhds
  have hsn := hs'.self_of_nhds
  rw [Section04_01.one_sub_sin_sq, show 2 * (k : ℝ) * 2⁻¹ = k by ring, Section04.rpow_two_mul_intCast (Real.sin _),
    Section04.rpow_two_mul_intCast (Real.tan _), Real.tan_eq_sin_div_cos, div_pow]
  simp only [Real.rpow_intCast]
  rw [div_zpow]
  have := zpow_ne_zero k (pow_ne_zero 2 hc)
  field_simp

end

end OSR.Rubi
