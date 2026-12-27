module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_01_06.StatedRules005To009
public import OSR.Toolkit.HalfAnglesImaginary
public import OSR.Toolkit.SlitCoefficient
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.HalfAnglePairExamples

@[expose] public section
noncomputable section

/-! # Rubi section 7.1.6: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
  {GS GC GE GEi : 𝕜 → 𝕜}

/-- RUBI 7.1.6 #5 with the added condition, in any interpretation with these laws. -/
theorem rubi07_01_06Rule005SqrtOfLinearInArcsinhOfQuadraticBinomialClosedFormNondegenerate_holds_of_laws (K : PowerDerivativeLaws I P) (C : HalfPowerDerivativeLaws I P) (U : ImaginaryUnitRootLaws I P)
    (hS : FresnelSHeadHasItsMeaning I GS) (hC : FresnelCHeadHasItsMeaning I GC) :
    AntiderivativeHoldsForAllExponents I P "x" rubi07_01_06Rule005SqrtOfLinearInArcsinhOfQuadraticBinomialClosedFormNondegenerate.conditions rubi07_01_06Rule005SqrtOfLinearInArcsinhOfQuadraticBinomialClosedFormNondegenerate.body
      rubi07_01_06Rule005SqrtOfLinearInArcsinhOfQuadraticBinomialClosedFormNondegenerate.result := by
  intro env hcs t hF
  have h02 := HalfAnglePairLaws.two_ne_zero_of_laws C
  simp [rubi07_01_06Rule005SqrtOfLinearInArcsinhOfQuadraticBinomialClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hS.head,
    hS.dom, hC.head, hC.dom, C.sign.pi_ne, h02,
    C.fn.cosh_def, C.fn.sinh_def, K.pow_neg_one, K.pow_two] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨hc, hb0, hc0, hd, hb⟩ := hcs
  obtain ⟨ha, hr⟩ := hF
  have ht : t ≠ 0 := by
    rintro rfl
    exact (C.inv.arcsinh_root _ ha.self_of_nhds).2 (by linear_combination hc)
  have hv := eventually_ne_nhds ht
  have H := C.halfAnglePairLaws_arcsinh_of_sq_eq_neg_one ht hd hc ha
  obtain ⟨θ, hθ⟩ : ∃ θ : 𝕜 → 𝕜, ∀ v, θ v = I.fn .arcsinh (c + d * v ^ 2) := ⟨_, fun _ => rfl⟩
  simp only [← hθ] at *
  have hu := H.linear_in_angle_ne_zero C hb0 h02 hr
  have hU := U.root _ _ hc hb
  simp only [neg_mul] at hU
  obtain ⟨c1, c2, k1, c4⟩ := hU
  have k2 := C.inv.root_sq _ c1.1
  have k3 := C.inv.root_sq _ c2
  have hpi := C.sign.rootPi
  refine ⟨?_, ?_⟩
  · repeat' apply And.intro
    all_goals first
      | assumption
      | solve | simp [hb0, c1]
      | (filter_upwards [hv, H.eventually_p_ne_zero, hr] with v h1 h2 h3
         solve | simp_all)
  have hR := H.hasDerivAt_root_linear (a := a) (b := b) C hr.self_of_nhds hu
  have e1 := C.hasDerivAt_fresnel_combinations_of_sq_eq_neg_one hS hC (U.trig _ hc) hb0 hc
    (by rw [k3]; have := C.sign.pi_ne; field_simp) hR (C.inv.root_sq _ hr.self_of_nhds)
  have h := H.hasDerivAt_antiderivative_root (g := c * d⁻¹) hR
    (hasDerivAt_const_mul_of_factorization (l := c * d⁻¹ * I.root I.pi 2 * (I.root (-(c * b⁻¹)) 2)⁻¹) e1 (by
      rw [show c * d⁻¹ * I.root I.pi 2 * (I.root (-(c * b⁻¹)) 2)⁻¹ *
        I.root (-(c * (b⁻¹ * I.pi⁻¹))) 2 = c * d⁻¹ *
          (I.root I.pi 2 * I.root (-(c * (b⁻¹ * I.pi⁻¹))) 2) * (I.root (-(c * b⁻¹)) 2)⁻¹ by ring,
        k1]
      exact mul_inv_cancel_right₀ c1.2 _))
    (by field_simp; linear_combination hc)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [hv, H.eventually_div_p_eq_mul_p_div] with v h4 h6
  have h7 : v * (I.fn .cosh (θ v * 2⁻¹) + c * I.fn .sinh (θ v * 2⁻¹))⁻¹ =
      -(c * d⁻¹) * ((I.fn .cosh (θ v * 2⁻¹) + c * I.fn .sinh (θ v * 2⁻¹)) * v⁻¹) := by
    rw [h6]
    have h8 : (c * d)⁻¹ = -(c * d⁻¹) := by
      field_simp
      linear_combination hc
    rw [h8]
  linear_combination -(I.root I.pi 2 * (I.root (-(c * b⁻¹)) 2)⁻¹ *
    ((I.fn .cosh (a * (b⁻¹ * 2⁻¹)) + -(c * I.fn .sinh (a * (b⁻¹ * 2⁻¹)))) *
        GC (I.root (-(c * (b⁻¹ * I.pi⁻¹))) 2 * I.root (a + b * θ v) 2) -
      (I.fn .cosh (a * (b⁻¹ * 2⁻¹)) + c * I.fn .sinh (a * (b⁻¹ * 2⁻¹))) *
        GS (I.root (-(c * (b⁻¹ * I.pi⁻¹))) 2 * I.root (a + b * θ v) 2))) * h7

/-- RUBI 7.1.6 #8 with the added condition, in any interpretation with these laws. -/
theorem rubi07_01_06Rule008OneOverSqrtOfLinearInArcsinhOfQuadraticBinomialClosedFormNondegenerate_holds_of_laws (K : PowerDerivativeLaws I P) (C : HalfPowerDerivativeLaws I P)
    (S : RadicandDerivativeLaws I P)
    (hE : ErfHeadHasItsMeaning I GE) (hEi : ErfiHeadHasItsMeaning I GEi) :
    AntiderivativeHoldsForAllExponents I P "x" rubi07_01_06Rule008OneOverSqrtOfLinearInArcsinhOfQuadraticBinomialClosedFormNondegenerate.conditions rubi07_01_06Rule008OneOverSqrtOfLinearInArcsinhOfQuadraticBinomialClosedFormNondegenerate.body
      rubi07_01_06Rule008OneOverSqrtOfLinearInArcsinhOfQuadraticBinomialClosedFormNondegenerate.result := by
  intro env hcs t hF
  have h02 := HalfAnglePairLaws.two_ne_zero_of_laws C
  simp [rubi07_01_06Rule008OneOverSqrtOfLinearInArcsinhOfQuadraticBinomialClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hE.head, hE.dom,
    hEi.head, hEi.dom, h02,
    C.fn.cosh_def, C.fn.sinh_def, K.pow_neg_one, K.pow_two] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨hc, hb0, hc0, hd, hb⟩ := hcs
  have hb : SquareRootDefinedAndNonzero I b := ⟨hb.1, hb0⟩
  obtain ⟨⟨ha, hr⟩, hi⟩ := hF
  have ht : t ≠ 0 := by
    rintro rfl
    exact (C.inv.arcsinh_root _ ha.self_of_nhds).2 (by linear_combination hc)
  have hv := eventually_ne_nhds ht
  have H := C.halfAnglePairLaws_arcsinh_of_sq_eq_neg_one ht hd hc ha
  obtain ⟨θ, hθ⟩ : ∃ θ : 𝕜 → 𝕜, ∀ v, θ v = I.fn .arcsinh (c + d * v ^ 2) := ⟨_, fun _ => rfl⟩
  simp only [← hθ] at *
  have hr1 := hi.mono fun _ h => h.elim id (K.ne_zero _ _)
  have hu : ∀ᶠ v in 𝓝 t, a + b * θ v ≠ 0 := by
    filter_upwards [hr, hr1] with v h1 h2 h0
    have := C.inv.root_sq _ h1
    rw [h0] at this
    exact h2 (h0 ▸ (pow_eq_zero_iff two_ne_zero).1 this)
  have c1 := S.rootDefined_and_root_ne_zero hb
  have c2 := S.rootDefined_and_root_ne_zero (S.mul C.two_pos hb).1
  have c3 := C.root_pos _ (C.pos.mul _ _ C.pi_pos (C.pos.inv _ C.two_pos))
  have k2 := C.inv.root_sq _ c1.1
  refine ⟨?_, ?_⟩
  · repeat' apply And.intro
    all_goals first
      | assumption
      | solve | simp [hb0, c1, c2, c3]
      | (filter_upwards [hv, H.eventually_p_ne_zero, hr, hr1] with v h1 h2 h3 h4
         solve | simp_all)
  have hR := H.hasDerivAt_root_linear (a := a) (b := b) C hr.self_of_nhds hu.self_of_nhds
  obtain ⟨e1, e2⟩ := S.hasDerivAt_erfi_and_erf_of_linear_root C hE hEi hb hR (C.inv.root_sq _ hr.self_of_nhds)
  have e3 := ((e1.const_mul (c + 1)).fun_add (e2.const_mul (c + -1))).const_mul
    (-(c * d⁻¹) * (2⁻¹ * (I.root b 2)⁻¹))
  have h7 : (I.root b 2)⁻¹ * (I.root b 2)⁻¹ = b⁻¹ := by rw [← mul_inv, ← pow_two, k2]
  have h8 := C.fn.half
  have h := H.hasDerivAt_antiderivative_inv_root C (b := b) (g := d⁻¹ * b⁻¹) hr1.self_of_nhds (e3.congr_deriv (by
      generalize 2⁻¹ * (I.root (a + b * θ t) 2)⁻¹ * (b * _) = X
      generalize I.fn .cosh (θ t * 2⁻¹) = p, I.fn .sinh (θ t * 2⁻¹) = q
      linear_combination -(c * d⁻¹ * 2⁻¹ * X * (2 * c * p + 2 * q)) * h7 -
        c * d⁻¹ * b⁻¹ * X * (c * p + q) * h8 - d⁻¹ * b⁻¹ * X * p * hc))
    (by field_simp)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [hv, H.eventually_div_p_eq_mul_p_div] with v h4 h6
  have h7 : v * (I.fn .cosh (θ v * 2⁻¹) + c * I.fn .sinh (θ v * 2⁻¹))⁻¹ =
      -(c * d⁻¹) * ((I.fn .cosh (θ v * 2⁻¹) + c * I.fn .sinh (θ v * 2⁻¹)) * v⁻¹) := by
    rw [h6]
    have h8 : (c * d)⁻¹ = -(c * d⁻¹) := by
      field_simp
      linear_combination hc
    rw [h8]
  linear_combination (2⁻¹ * (I.root b 2)⁻¹ * I.root (I.pi * 2⁻¹) 2 *
    ((c + 1) * ((I.fn .cosh (a * (b⁻¹ * 2⁻¹)) + -I.fn .sinh (a * (b⁻¹ * 2⁻¹))) *
        GEi (I.root (a + b * θ v) 2 * (I.root (2 * b) 2)⁻¹)) +
      (c + -1) * ((I.fn .cosh (a * (b⁻¹ * 2⁻¹)) + I.fn .sinh (a * (b⁻¹ * 2⁻¹))) *
        GE (I.root (a + b * θ v) 2 * (I.root (2 * b) 2)⁻¹)))) * h7

/-- RUBI 7.1.6 #9 with the added condition, in any interpretation with these laws. -/
theorem rubi07_01_06Rule009OneOverThreeHalvesPowerOfLinearInArcsinhOfQuadraticBinomialClosedFormNondegenerate_holds_of_laws (K : PowerDerivativeLaws I P) (C : HalfPowerDerivativeLaws I P) (U : ImaginaryUnitRootLaws I P)
    (hS : FresnelSHeadHasItsMeaning I GS) (hC : FresnelCHeadHasItsMeaning I GC) :
    AntiderivativeHoldsForAllExponents I P "x" rubi07_01_06Rule009OneOverThreeHalvesPowerOfLinearInArcsinhOfQuadraticBinomialClosedFormNondegenerate.conditions rubi07_01_06Rule009OneOverThreeHalvesPowerOfLinearInArcsinhOfQuadraticBinomialClosedFormNondegenerate.body
      rubi07_01_06Rule009OneOverThreeHalvesPowerOfLinearInArcsinhOfQuadraticBinomialClosedFormNondegenerate.result := by
  intro env hcs t hF
  have h02 := HalfAnglePairLaws.two_ne_zero_of_laws C
  simp [rubi07_01_06Rule009OneOverThreeHalvesPowerOfLinearInArcsinhOfQuadraticBinomialClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hS.head,
    hS.dom, hC.head, hC.dom, C.sign.pi_ne, h02,
    C.fn.cosh_def, C.fn.sinh_def, K.pow_neg_one, K.pow_two, I.toInt?_eq, pow_four_eq K] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨hc, hb0, hc0, hd, hb⟩ := hcs
  obtain ⟨⟨ha, hp⟩, hi⟩ := hF
  have ht : t ≠ 0 := by
    rintro rfl
    exact (C.inv.arcsinh_root _ ha.self_of_nhds).2 (by linear_combination hc)
  have hv := eventually_ne_nhds ht
  have H := C.halfAnglePairLaws_arcsinh_of_sq_eq_neg_one ht hd hc ha
  have hq : ∀ᶠ v in 𝓝 t, I.rootDefined (2 * c * d * v ^ 2 + d ^ 2 * v ^ 4) 2 ∧
      I.root (2 * c * d * v ^ 2 + d ^ 2 * v ^ 4) 2 =
        I.fn .cosh (I.fn .arcsinh (c + d * v ^ 2)) := ha.mono fun v h => by
    rw [C.val.cosh_arcsinh _ h, show 2 * c * d * v ^ 2 + d ^ 2 * v ^ 4 = 1 + (c + d * v ^ 2) ^ 2 by
      linear_combination -hc]
    exact ⟨(C.inv.arcsinh_root _ h).1, rfl⟩
  obtain ⟨θ, hθ⟩ : ∃ θ : 𝕜 → 𝕜, ∀ v, θ v = I.fn .arcsinh (c + d * v ^ 2) := ⟨_, fun _ => rfl⟩
  simp only [← hθ] at *
  have hu : ∀ᶠ v in 𝓝 t, a + b * θ v ≠ 0 := by
    filter_upwards [hp, hi] with v h1 h2 h0
    refine h2.elim (fun h => h ?_) fun h => K.ne_zero _ _ h ?_ <;>
      rw [(C.three_half _ (h1.resolve_left fun ⟨n, h, _⟩ => C.not_int n h)).2, h0, zero_mul]
  have hr3 := hp.mono fun v h => C.three_half _ (h.resolve_left fun ⟨n, h, _⟩ => C.not_int n h)
  have hr := hr3.mono fun _ h => h.1
  have hr1 : ∀ᶠ v in 𝓝 t, I.root (a + b * θ v) 2 ≠ 0 := by
    filter_upwards [hr, hu] with v h1 h2 using C.inv.root_ne_zero h1 h2
  have hU := U.root _ _ hc hb
  simp only [neg_mul] at hU
  obtain ⟨c1, c2, k1, c4⟩ := hU
  have k2 := C.inv.root_sq _ c1.1
  have k3 := C.inv.root_sq _ c2
  have hpi := C.sign.rootPi
  refine ⟨?_, ?_⟩
  · repeat' apply And.intro
    all_goals first
      | assumption
      | solve | simp [hb0, hd, hc0, c4]
      | (filter_upwards [hv, H.eventually_p_ne_zero, hr, hr1, hq] with v h1 h2 h3 h4 h9
         solve | simp_all)
  have hR := H.hasDerivAt_root_linear (a := a) (b := b) C hr.self_of_nhds hu.self_of_nhds
  have e1 := C.hasDerivAt_fresnel_combinations_of_sq_eq_neg_one hS hC (U.trig _ hc) hb0 hc
    (by rw [k3]; have := C.sign.pi_ne; field_simp) hR (C.inv.root_sq _ hr.self_of_nhds)
  have h := H.hasDerivAt_antiderivative_inv_three_halves C (g := -(c * d⁻¹ * (b⁻¹ * b⁻¹))) (h := -(d⁻¹ * b⁻¹)) hb0
      hr.self_of_nhds hu.self_of_nhds
    (hasDerivAt_const_mul_of_factorization (l := c * d⁻¹ * (-(c * b⁻¹) * I.root (-(c * b⁻¹)) 2) * I.root I.pi 2) e1 (by
      linear_combination -(c ^ 2 * d⁻¹ * b⁻¹ * I.root (-(c * b⁻¹)) 2) * k1 -
        c ^ 2 * d⁻¹ * b⁻¹ * k2 + c * d⁻¹ * b⁻¹ * b⁻¹ * hc))
    (by field_simp) (by field_simp)
  rw [← hr3.self_of_nhds.2] at h
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [hv, hq, H.eventually_div_p_eq_mul_p_div] with v h4 h5 h6
  have h7 : v * (I.fn .cosh (θ v * 2⁻¹) + c * I.fn .sinh (θ v * 2⁻¹))⁻¹ =
      -(c * d⁻¹) * ((I.fn .cosh (θ v * 2⁻¹) + c * I.fn .sinh (θ v * 2⁻¹)) * v⁻¹) := by
    rw [h6]
    have h8 : (c * d)⁻¹ = -(c * d⁻¹) := by
      field_simp
      linear_combination hc
    rw [h8]
  have h10 : I.fn .cosh (θ v) = (I.fn .cosh (θ v * 2⁻¹) + c * I.fn .sinh (θ v * 2⁻¹)) *
      (I.fn .cosh (θ v * 2⁻¹) + -(c * I.fn .sinh (θ v * 2⁻¹))) := by
    linear_combination (C.cosh_sinh_cos_sin_eq_half_angle (θ v)).1.1 - C.fn.hsq (θ v * 2⁻¹) +
      I.fn .sinh (θ v * 2⁻¹) ^ 2 * hc
  have h11 := h5.2.trans h10
  rw [(C.three_half _ c4).2]
  linear_combination -((I.root (a + b * θ v) 2)⁻¹ * (v⁻¹ * (d⁻¹ * b⁻¹))) * h11 -
    (-(c * b⁻¹) * I.root (-(c * b⁻¹)) 2 * I.root I.pi 2 *
    ((I.fn .cosh (a * (b⁻¹ * 2⁻¹)) + -(c * I.fn .sinh (a * (b⁻¹ * 2⁻¹)))) *
        GC (I.root (-(c * (b⁻¹ * I.pi⁻¹))) 2 * I.root (a + b * θ v) 2) -
      (I.fn .cosh (a * (b⁻¹ * 2⁻¹)) + c * I.fn .sinh (a * (b⁻¹ * 2⁻¹))) *
        GS (I.root (-(c * (b⁻¹ * I.pi⁻¹))) 2 * I.root (a + b * θ v) 2))) * h7

/-- RUBI 7.1.6 #5 with the added condition, over ℂ. -/
theorem rubi07_01_06Rule005SqrtOfLinearInArcsinhOfQuadraticBinomialClosedFormNondegenerate_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_06Rule005SqrtOfLinearInArcsinhOfQuadraticBinomialClosedFormNondegenerate.heads
    rubi07_01_06Rule005SqrtOfLinearInArcsinhOfQuadraticBinomialClosedFormNondegenerate .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_06Rule005SqrtOfLinearInArcsinhOfQuadraticBinomialClosedFormNondegenerate.heads, rubi07_01_06Rule005SqrtOfLinearInArcsinhOfQuadraticBinomialClosedForm.heads, Heads.fresnelS, Heads.fresnelC],
    fun E hE => rubi07_01_06Rule005SqrtOfLinearInArcsinhOfQuadraticBinomialClosedFormNondegenerate_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (HalfPowerDerivativeLaws.complex E)
      (ImaginaryUnitRootLaws.complex E)
      (FresnelSHeadHasItsMeaning.complex (by simp [rubi07_01_06Rule005SqrtOfLinearInArcsinhOfQuadraticBinomialClosedFormNondegenerate.heads, rubi07_01_06Rule005SqrtOfLinearInArcsinhOfQuadraticBinomialClosedForm.heads]) hE)
      (FresnelCHeadHasItsMeaning.complex (by simp [rubi07_01_06Rule005SqrtOfLinearInArcsinhOfQuadraticBinomialClosedFormNondegenerate.heads, rubi07_01_06Rule005SqrtOfLinearInArcsinhOfQuadraticBinomialClosedForm.heads]) hE)⟩

/-- RUBI 7.1.6 #8 with the added condition, over ℂ. -/
theorem rubi07_01_06Rule008OneOverSqrtOfLinearInArcsinhOfQuadraticBinomialClosedFormNondegenerate_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi07_01_06Rule008OneOverSqrtOfLinearInArcsinhOfQuadraticBinomialClosedFormNondegenerate.heads
    rubi07_01_06Rule008OneOverSqrtOfLinearInArcsinhOfQuadraticBinomialClosedFormNondegenerate .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_06Rule008OneOverSqrtOfLinearInArcsinhOfQuadraticBinomialClosedFormNondegenerate.heads, rubi07_01_06Rule008OneOverSqrtOfLinearInArcsinhOfQuadraticBinomialClosedForm.heads, Heads.erf, Heads.erfi],
    fun E hE => rubi07_01_06Rule008OneOverSqrtOfLinearInArcsinhOfQuadraticBinomialClosedFormNondegenerate_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (HalfPowerDerivativeLaws.complex E) (RadicandDerivativeLaws.complex E)
      (ErfHeadHasItsMeaning.complex (by simp [rubi07_01_06Rule008OneOverSqrtOfLinearInArcsinhOfQuadraticBinomialClosedFormNondegenerate.heads, rubi07_01_06Rule008OneOverSqrtOfLinearInArcsinhOfQuadraticBinomialClosedForm.heads]) hE)
      (ErfiHeadHasItsMeaning.complex (by simp [rubi07_01_06Rule008OneOverSqrtOfLinearInArcsinhOfQuadraticBinomialClosedFormNondegenerate.heads, rubi07_01_06Rule008OneOverSqrtOfLinearInArcsinhOfQuadraticBinomialClosedForm.heads]) hE)⟩

/-- RUBI 7.1.6 #9 with the added condition, over ℂ. -/
theorem rubi07_01_06Rule009OneOverThreeHalvesPowerOfLinearInArcsinhOfQuadraticBinomialClosedFormNondegenerate_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_06Rule009OneOverThreeHalvesPowerOfLinearInArcsinhOfQuadraticBinomialClosedFormNondegenerate.heads
    rubi07_01_06Rule009OneOverThreeHalvesPowerOfLinearInArcsinhOfQuadraticBinomialClosedFormNondegenerate .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_06Rule009OneOverThreeHalvesPowerOfLinearInArcsinhOfQuadraticBinomialClosedFormNondegenerate.heads, rubi07_01_06Rule009OneOverThreeHalvesPowerOfLinearInArcsinhOfQuadraticBinomialClosedForm.heads, Heads.fresnelS, Heads.fresnelC],
    fun E hE => rubi07_01_06Rule009OneOverThreeHalvesPowerOfLinearInArcsinhOfQuadraticBinomialClosedFormNondegenerate_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (HalfPowerDerivativeLaws.complex E)
      (ImaginaryUnitRootLaws.complex E)
      (FresnelSHeadHasItsMeaning.complex (by simp [rubi07_01_06Rule009OneOverThreeHalvesPowerOfLinearInArcsinhOfQuadraticBinomialClosedFormNondegenerate.heads, rubi07_01_06Rule009OneOverThreeHalvesPowerOfLinearInArcsinhOfQuadraticBinomialClosedForm.heads]) hE)
      (FresnelCHeadHasItsMeaning.complex (by simp [rubi07_01_06Rule009OneOverThreeHalvesPowerOfLinearInArcsinhOfQuadraticBinomialClosedFormNondegenerate.heads, rubi07_01_06Rule009OneOverThreeHalvesPowerOfLinearInArcsinhOfQuadraticBinomialClosedForm.heads]) hE)⟩

end OSR.Rubi
