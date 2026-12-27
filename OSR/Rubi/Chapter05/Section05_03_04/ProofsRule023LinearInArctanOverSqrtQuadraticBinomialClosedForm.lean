module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_04.StatedRules023To092
public import OSR.Toolkit.SqrtRatio
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Rubi.Stated.Common
import OSR.Toolkit.ElementaryDerivatives
import OSR.Toolkit.ErrorIntegrals
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.PowerSubstitution

@[expose] public section
noncomputable section

/-! # Rubi section 5.3.4: proofs (core v2 layout, docs/core-v2.md)

Products with `(d + e x²)^(-1/2)` whose integrals have `√(1 + u) / √(1 - u)` with `u = i c x`. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
  {Lis : 𝕜 → 𝕜 → 𝕜} {DLis : Set 𝕜} {i : 𝕜}

/-- RUBI 5.3.4 #17, in any interpretation with these laws. -/
theorem rubi05_03_04Rule023LinearInArctanOverSqrtQuadraticBinomialClosedForm_holds_of_laws [CharZero 𝕜] (K : PowerDerivativeLaws I P) (ic : InverseFunctionDerivativeLaws I)
    (pl : PolyLogDerivativeLaws I Lis DLis) (R : SqrtRatioDerivativeLaws I Lis DLis i)
    (hi : I.ext.head ⟨"nums1", "i"⟩ [] = i ∧ I.ext.headDefined ⟨"nums1", "i"⟩ []) :
    AntiderivativeHoldsForAllExponents I P "x" rubi05_03_04Rule023LinearInArctanOverSqrtQuadraticBinomialClosedForm.conditions rubi05_03_04Rule023LinearInArctanOverSqrtQuadraticBinomialClosedForm.body rubi05_03_04Rule023LinearInArctanOverSqrtQuadraticBinomialClosedForm.result := by
  intro env hcs t hF
  simp [rubi05_03_04Rule023LinearInArctanOverSqrtQuadraticBinomialClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, pl.head, pl.dom, K.pow_neg_one,
    K.pow_two, hi.1, hi.2] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨he, hd, -, hc, -⟩ := hcs
  obtain ⟨ha, hr, hq⟩ := hF
  obtain ⟨⟨r1, r2⟩, ho, e1⟩ := R.near (κ := i * c) K hd (by
    linear_combination he + c ^ 2 * d * R.i_sq) hr hq
  have key : ∀ v, I.root (1 + i * c * v) 2 * (I.root (1 + -(i * c * v)) 2)⁻¹ =
      sqrtRatio I (i * c * v) := fun v => rfl
  have h1 := ho.mono fun _ h => h.1.1
  have h2 := ho.mono fun _ h => h.2.1
  have h3 : ∀ᶠ v in 𝓝 t, ¬I.root (1 + -(i * c * v)) 2 = 0 ∨
      P.powDefined (I.root (1 + -(i * c * v)) 2) (-1) := ho.mono fun _ h => .inl h.2.2
  have key' : ∀ v, i * I.root (1 + i * c * v) 2 * (I.root (1 + -(i * c * v)) 2)⁻¹ =
      i * sqrtRatio I (i * c * v) := fun v => by rw [mul_assoc, key]
  simp only [key, key'] at *
  have h4 := ho.mono fun _ h => (R.arctan _ h).1
  have h5 := ho.mono fun _ h => (R.arctan _ h).2.2.1
  have h6 := ho.mono fun _ h => (R.arctan _ h).2.2.2.1
  have hk : ¬c = 0 ∧ ¬I.root d 2 = 0 ∨ P.powDefined (c * I.root d 2) (-1) := .inl ⟨hc, r2⟩
  obtain ⟨H1, H2⟩ := R.hasDerivAt_arctan_and_polylog_sqrtRatio pl ic two_ne_zero ho.self_of_nhds
  have H3 : HasDerivAt (fun v => I.arctan (c * v)) (c * (1 - (i * c * t) ^ 2)⁻¹) t :=
    ((R.arctan_at (c * t) (by rw [← mul_assoc]; exact ho.self_of_nhds)).comp t
      hasDerivAt_const_mul_self).congr_deriv (by
      rw [show 1 - (i * c * t) ^ 2 = 1 + (c * t) ^ 2 by linear_combination -(c * t) ^ 2 * R.i_sq,
        mul_comm])
  refine ⟨by repeat' apply And.intro
             all_goals first | assumption, ?_⟩
  refine (((((H3.const_mul b).const_add a).fun_mul H1).const_mul
    (-(2 * i * ((I.root d 2)⁻¹ * c⁻¹)))).fun_add
    (H2.const_mul (i * b * ((I.root d 2)⁻¹ * c⁻¹)))).congr_deriv ?_ |>.congr_of_eventuallyEq
      (.of_forall fun v => ?_)
  swap
  · ring
  rw [e1, mul_inv (I.root d 2)]
  generalize (1 - (i * c * t) ^ 2)⁻¹ = W
  generalize (I.root (1 + i * c * t) 2 * I.root (1 + -(i * c * t)) 2)⁻¹ = V
  have hcc : c * c⁻¹ = 1 := mul_inv_cancel₀ hc
  linear_combination (-(i ^ 2 * (a + b * I.arctan (c * t)) * (I.root d 2)⁻¹ * V) -
    2 * i * (I.root d 2)⁻¹ * b * W * I.arctan (sqrtRatio I (i * c * t)) * (1 + i ^ 2)) * hcc -
    (2 * i * (I.root d 2)⁻¹ * b * W * I.arctan (sqrtRatio I (i * c * t)) +
      (a + b * I.arctan (c * t)) * (I.root d 2)⁻¹ * V) * R.i_sq

/-- RUBI 5.3.4 #17, over ℂ. -/
theorem rubi05_03_04Rule023LinearInArctanOverSqrtQuadraticBinomialClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule023LinearInArctanOverSqrtQuadraticBinomialClosedForm.heads rubi05_03_04Rule023LinearInArctanOverSqrtQuadraticBinomialClosedForm .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule023LinearInArctanOverSqrtQuadraticBinomialClosedForm.heads, Heads.polyLog, Heads.imaginaryUnit],
    fun E hE => by
      have pl := PolyLogDerivativeLaws.complex (hE.of_single_head (by simp [rubi05_03_04Rule023LinearInArctanOverSqrtQuadraticBinomialClosedForm.heads]))
      exact rubi05_03_04Rule023LinearInArctanOverSqrtQuadraticBinomialClosedForm_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (inverseFunctionDerivativeLaws_complexWithHeads E) pl
        (.complex E pl rfl)
        (imaginaryUnit_complex (by simp [rubi05_03_04Rule023LinearInArctanOverSqrtQuadraticBinomialClosedForm.heads]) hE)⟩

end

end OSR.Rubi
