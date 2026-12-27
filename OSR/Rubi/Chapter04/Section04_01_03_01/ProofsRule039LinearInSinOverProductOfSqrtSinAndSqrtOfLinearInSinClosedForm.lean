module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_03_01.StatedRule039
import OSR.FractionalPower.WithExt
import OSR.Rubi.Stated.Common
import OSR.Toolkit.EllipticPi
import OSR.Toolkit.EllipticReal
import OSR.Toolkit.EllipticRoot

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.3.1: proofs (core v2 layout, docs/core-v2.md)

Results in elliptic integrals, over ℝ: the derivative of the amplitude times the integrand of the
elliptic integral, with the algebraic factors of the result locally constant. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

/-- RUBI 4.1.3.1 #39, over ℝ. -/
theorem rubi04_01_03_01Rule039LinearInSinOverProductOfSqrtSinAndSqrtOfLinearInSinClosedForm_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_03_01Rule039LinearInSinOverProductOfSqrtSinAndSqrtOfLinearInSinClosedForm.heads rubi04_01_03_01Rule039LinearInSinOverProductOfSqrtSinAndSqrtOfLinearInSinClosedForm .real := by
  refine ⟨ellipticPi_allHeadsHaveMeaning_real, fun E hE env hcs t hF => ?_⟩
  have K := PowerDerivativeLaws.realWithHeads E
  have hvPi : ∀ n φ m, E.head ⟨"rubi1", "EllipticPi"⟩ [n, φ, m] = Heads.realEllipticPi n φ m :=
    fun n φ m => (ReadsPi.real hE n φ m).1
  have hdPi : ∀ n φ m, E.headDefined ⟨"rubi1", "EllipticPi"⟩ [n, φ, m] ↔
    Heads.RealEllipticPiDomain n φ m := fun n φ m => (ReadsPi.real hE n φ m).2
  simp [rubi04_01_03_01Rule039LinearInSinOverProductOfSqrtSinAndSqrtOfLinearInSinClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hvPi, hdPi, K.pow_two,
    K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, intValue?_two_real, intValue?_neg_one_real]
    at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "e" = e, env "f" = f at *
  obtain ⟨hb, hab, hAB, A0, B0, f0, a0, -⟩ := hcs
  subst hAB
  have hab0 : 0 < a + b := by linarith [(abs_lt.1 ((sq_lt_sq.1 hab).trans_eq (abs_of_pos hb))).1]
  have h : ∀ᶠ v in 𝓝 t, 0 < Real.sin (e + f * v) ∧ 0 < a + b * Real.sin (e + f * v) :=
    hF.2.mono fun v hv => by
      have := ne_zero_of_or_pow_neg_one_defined_real hv fun h => mul_ne_zero h.1 h.2
      exact ⟨pos_of_sqrt_ne (left_ne_zero_of_mul this), pos_of_sqrt_ne (right_ne_zero_of_mul this)⟩
  have o1 : ∀ v, 0 < Real.sin (e + f * v) → 0 < 1 * Real.sin (e + f * v) := fun v h => by
    rwa [one_mul]
  have hl := h.mono fun v hv => cos_div_one_add_sign_mul_sin_mem_Icc (.inl rfl) (o1 v hv.1)
  have hdF := h.mono fun v hv => realEllipticDomain_arcsin_cos_div_one_add_sin (a := a) (b := b) (.inl rfl) (o1 v hv.1) hab0
    (by rw [one_mul]; exact hv.2)
  have dg := hasDerivAt_arcsin_cos_div_one_add_sin (.inl rfl) (o1 t h.self_of_nhds.1)
  have hS := one_sub_mul_sin_arcsin_cos_div_sq (a := a) (b := b) (.inl rfl) (o1 t h.self_of_nhds.1) hab0
  simp only [one_mul] at hl hdF dg hS
  have hl1 := hl.mono fun v hv => hv.1
  have hl2 := hl.mono fun v hv => hv.2
  have hdE := hdF.mono fun v h => (Or.inr h : Heads.RealEllipticEDomain _ _)
  have h' := h.mono fun v hv => (⟨hv, by linarith [hv.1]⟩ : _ ∧ 0 < 1 + Real.sin (e + f * v))
  obtain ⟨pS, pA⟩ := h.self_of_nhds
  have hN : ∀ v, 0 < Real.sin (e + f * v) → 1 - -1 * Real.sin (-Real.arcsin (Real.cos (e + f * v) *
      (1 + Real.sin (e + f * v))⁻¹)) ^ 2 = 2 / (1 + Real.sin (e + f * v)) := fun v hv => by
    have := sin_sq_arcsin_cos_div_one_add_sin (σ := 1) (.inl rfl) (by rwa [one_mul])
    simp only [one_mul] at this
    rw [Real.sin_neg, neg_sq, this]; field_simp; ring
  have hdP : ∀ᶠ v in 𝓝 t, Heads.RealEllipticPiDomain (-1) (-Real.arcsin (Real.cos (e + f * v) *
      (1 + Real.sin (e + f * v))⁻¹)) ((b + -a) * (a + b)⁻¹) := by
    filter_upwards [h', hdF] with v hv hd
    refine ⟨fun s hs => ?_, ?_, fun h => absurd h (by norm_num)⟩
    · have := hd s hs
      rwa [mul_neg, Real.sin_neg, neg_sq]
    · rw [hN v hv.1.1]; have := hv.2; positivity
  rw [← neg_sq, ← Real.sin_neg] at hS
  have p1 : 0 < 1 + Real.sin (e + f * t) := by linarith
  refine ⟨by ell_dom h', ?_⟩
  refine ((hasDerivAt_realEllipticPi_comp (g := fun v => -Real.arcsin (Real.cos (e + f * v) * (1 + Real.sin (e + f * v))⁻¹))
    hdP.self_of_nhds dg.fun_neg hS (hN t pS)).const_mul
    (4 * A * ((√(a + b))⁻¹ * f⁻¹))).congr_deriv ?_ |>.congr_of_eventuallyEq
      (.of_forall fun v => rfl)
  rw [Real.sqrt_div (by positivity), Real.sqrt_mul zero_le_two, Real.sqrt_mul hab0.le]
  have q1 := Real.sq_sqrt p1.le
  have r1 := Real.sqrt_pos.2 p1
  have r2 := Real.sqrt_pos.2 pS
  have r3 := Real.sqrt_pos.2 pA
  have r4 := Real.sqrt_pos.2 hab0
  nth_rw 1 [← q1]
  generalize √(a + b * Real.sin (e + f * t)) = Y at *
  generalize √(a + b) = Z at *
  generalize √(1 + Real.sin (e + f * t)) = X at *
  field_simp
  rw [q1, Real.sq_sqrt zero_le_two]; ring

end

end OSR.Rubi
