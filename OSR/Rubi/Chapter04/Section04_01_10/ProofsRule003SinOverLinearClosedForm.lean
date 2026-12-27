module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_10.StatedRules003To006
public import OSR.Toolkit.IntegralFunctions
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Rubi.Chapter08.Section08_05.Lemmas
import OSR.Rubi.Stated.Common
import OSR.Toolkit.ErrorIntegrals
import OSR.Toolkit.IntegralFunctionsAffine
import OSR.Toolkit.PowerSubstitution

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.10: proofs (core v2 layout, docs/core-v2.md)

`sin (i z) = i sinh z`, with `SinhIntegral`. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
  {Shi : 𝕜 → 𝕜} {DS : Set 𝕜} {ι : 𝕜}

/-- RUBI 4.1.10 #3, in any interpretation with these laws. -/
theorem rubi04_01_10Rule003SinOverLinearClosedForm_holds_of_laws [CharZero 𝕜] (K : PowerDerivativeLaws I P) (hi : I.ext.head ⟨"nums1", "i"⟩ [] = ι) (hid :
    I.ext.headDefined ⟨"nums1", "i"⟩ []) (shi : IntegralFunctionDerivativeLaws I ⟨"rubi1", "SinhIntegral"⟩ Shi (I.fn
    .sinh) DS) (hDS : ∀ z, z ∈ DS) (hsin : ∀ z, I.sin (ι * z) = ι * I.fn .sinh z) :
    AntiderivativeHoldsForAllExponents I P "x" rubi04_01_10Rule003SinOverLinearClosedForm.conditions rubi04_01_10Rule003SinOverLinearClosedForm.body rubi04_01_10Rule003SinOverLinearClosedForm.result := by
  intro env hcs t hF
  simp [rubi04_01_10Rule003SinOverLinearClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hi, hid, shi.head, shi.dom,
    K.pow_neg_one] at hcs hF ⊢
  generalize env "e" = e, env "f" = f, env "fz" = fz, env "c" = c, env "d" = d at *
  obtain ⟨hde, hf, hd⟩ := hcs
  have hu : c + d * t ≠ 0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hF.self_of_nhds
  refine ⟨⟨⟨.inl hd, .of_forall fun x => hDS _⟩, .inl hd⟩, ?_⟩
  obtain ⟨G', hG, hG'⟩ := shi.exists_hasDerivAt_affine_mul_eq (hDS (c * f * fz * d⁻¹ + f * fz * t))
  refine ((hG.const_mul ι).mul_const d⁻¹).congr_deriv ?_
  have e1 : e + f * (fz * ι) * t = ι * (c * f * fz * d⁻¹ + f * fz * t) := by
    field_simp
    linear_combination hde
  have e2 : c * f * fz * d⁻¹ + f * fz * t = f * fz * (c + d * t) * d⁻¹ := by field_simp
  rw [e1, hsin, ← hG', e2]
  field_simp

/-- RUBI 4.1.10 #3, over ℂ. -/
theorem rubi04_01_10Rule003SinOverLinearClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_10Rule003SinOverLinearClosedForm.heads rubi04_01_10Rule003SinOverLinearClosedForm .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_10Rule003SinOverLinearClosedForm.heads, Heads.imaginaryUnit, Heads.sinhIntegral],
    fun E hE => rubi04_01_10Rule003SinOverLinearClosedForm_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
      (imaginaryUnit_complex (by simp [rubi04_01_10Rule003SinOverLinearClosedForm.heads]) hE).1 (imaginaryUnit_complex (by simp
          [rubi04_01_10Rule003SinOverLinearClosedForm.heads]) hE).2 (Section08_05.sinhIntegral_derivativeLaws_complex (hE.of_single_head (by simp [rubi04_01_10Rule003SinOverLinearClosedForm.heads])))
      (fun _ => Set.mem_univ _)
      (fun z => by
        change Complex.sin (Complex.I * z) = Complex.I * Complex.sinh z
        rw [mul_comm, Complex.sin_mul_I, mul_comm])⟩

end

end OSR.Rubi
