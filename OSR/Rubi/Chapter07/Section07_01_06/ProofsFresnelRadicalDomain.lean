module

public import OSR.FractionalPower.PrincipalValues.RulesWithCutConditions
public import OSR.Rubi.Chapter07.Section07_01_06.StatedRules005To009
import OSR.FractionalPower.WithExt
import OSR.Toolkit.HalfAnglePairExamples
import OSR.Toolkit.HalfAnglesImaginary
import OSR.Toolkit.UniqueSquareRoots

@[expose] public section
noncomputable section

/-! # Rubi section 7.1.6: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
  {GS GC : 𝕜 → 𝕜}

/-- The two constant roots are the same principal root up to the positive scale √π. -/
private theorem fresnel_radical_complex (E : HeadInterpretation ℂ) (z : ℂ) (hz : z ∈ Complex.slitPlane) :
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    (I.rootDefined z 2 ∧ I.root z 2 ≠ 0) ∧ I.rootDefined (z * I.pi⁻¹) 2 ∧
      I.root I.pi 2 * I.root (z * I.pi⁻¹) 2 = I.root z 2 ∧ P.powDefined z (3 * 2⁻¹) := by
  obtain ⟨hscale, heq⟩ := complex_sqrt_pi_mul_sqrt_div_pi hz
  have h0 := complex_sqrt_re_pos hz
  exact ⟨⟨⟨(intValue?_eq_some_iff _ _).2 (by norm_num), .inl hz⟩, fun e => by
    change ComplexFunctions.sqrt z = 0 at e
    rw [e] at h0
    exact lt_irrefl _ h0⟩, ⟨(intValue?_eq_some_iff _ _).2 (by norm_num), .inl hscale⟩, heq, .inl hz⟩

/-- Require the principal Fresnel radical itself to be defined, rather than taking `b` real. -/
def rubi07_01_06Rule005SqrtOfLinearInArcsinhOfQuadraticBinomialClosedFormWithDefinedFresnelRadical : CalculusRule :=
  { rubi07_01_06Rule005SqrtOfLinearInArcsinhOfQuadraticBinomialClosedForm with
    id := "integration.rubi07_01_06Rule005SqrtOfLinearInArcsinhOfQuadraticBinomialClosedFormWithDefinedFresnelRadical"
    conditions := [.eq (.pow (.var "c") (.int 2)) (.int (-1)),
      .ne (.var "d") (.int 0),
      .defined (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "c"))
        (.pow (.var "b") (.int (-1)))) (.int 2))]
    description := "Use the Fresnel closed form when its constant principal radical is defined" }

noncomputable def rubi07_01_06Rule005SqrtOfLinearInArcsinhOfQuadraticBinomialClosedFormWithDefinedFresnelRadical.heads : List HeadSemantics := rubi07_01_06Rule005SqrtOfLinearInArcsinhOfQuadraticBinomialClosedForm.heads

private theorem rubi07_01_06Rule005SqrtOfLinearInArcsinhOfQuadraticBinomialClosedFormWithDefinedFresnelRadical_holds_of_laws (K : PowerDerivativeLaws I P) (C : HalfPowerDerivativeLaws I P) (U : ImaginaryUnitRootLaws I P)
    (S : ∀ z, I.rootDefined z 2 → z ≠ 0 →
      (I.rootDefined z 2 ∧ I.root z 2 ≠ 0) ∧ I.rootDefined (z * I.pi⁻¹) 2 ∧
      I.root I.pi 2 * I.root (z * I.pi⁻¹) 2 = I.root z 2 ∧ P.powDefined z (3 * 2⁻¹))
    (hS : FresnelSHeadHasItsMeaning I GS) (hC : FresnelCHeadHasItsMeaning I GC) :
    AntiderivativeHoldsForAllExponents I P "x" rubi07_01_06Rule005SqrtOfLinearInArcsinhOfQuadraticBinomialClosedFormWithDefinedFresnelRadical.conditions rubi07_01_06Rule005SqrtOfLinearInArcsinhOfQuadraticBinomialClosedFormWithDefinedFresnelRadical.body
      rubi07_01_06Rule005SqrtOfLinearInArcsinhOfQuadraticBinomialClosedFormWithDefinedFresnelRadical.result := by
  intro env hcs t hF
  have h02 := HalfAnglePairLaws.two_ne_zero_of_laws C
  simp [rubi07_01_06Rule005SqrtOfLinearInArcsinhOfQuadraticBinomialClosedFormWithDefinedFresnelRadical, rubi07_01_06Rule005SqrtOfLinearInArcsinhOfQuadraticBinomialClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hS.head,
    hS.dom, hC.head, hC.dom, C.sign.pi_ne, h02,
    C.fn.cosh_def, C.fn.sinh_def, K.pow_neg_one, K.pow_two] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨hc, hd, hb, hz⟩ := hcs
  have hc0 : c ≠ 0 := by rintro rfl; simp at hc
  have hb0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hb
  have hz0 : -(c * b⁻¹) ≠ 0 := neg_ne_zero.2 (mul_ne_zero hc0 (inv_ne_zero hb0))
  obtain ⟨ha, hr⟩ := hF
  have ht : t ≠ 0 := by
    rintro rfl
    exact (C.inv.arcsinh_root _ ha.self_of_nhds).2 (by linear_combination hc)
  have hv := eventually_ne_nhds ht
  have H := C.halfAnglePairLaws_arcsinh_of_sq_eq_neg_one ht hd hc ha
  obtain ⟨θ, hθ⟩ : ∃ θ : 𝕜 → 𝕜, ∀ v, θ v = I.fn .arcsinh (c + d * v ^ 2) := ⟨_, fun _ => rfl⟩
  simp only [← hθ] at *
  have hu := H.linear_in_angle_ne_zero C hb0 h02 hr
  have hU := S _ (by simpa only [neg_mul] using hz) hz0
  rw [show -(c * b⁻¹) * I.pi⁻¹ = -(c * (b⁻¹ * I.pi⁻¹)) by ring] at hU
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

theorem rubi07_01_06Rule005SqrtOfLinearInArcsinhOfQuadraticBinomialClosedFormWithDefinedFresnelRadical_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi07_01_06Rule005SqrtOfLinearInArcsinhOfQuadraticBinomialClosedFormWithDefinedFresnelRadical.heads
    rubi07_01_06Rule005SqrtOfLinearInArcsinhOfQuadraticBinomialClosedFormWithDefinedFresnelRadical .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_06Rule005SqrtOfLinearInArcsinhOfQuadraticBinomialClosedFormWithDefinedFresnelRadical.heads, rubi07_01_06Rule005SqrtOfLinearInArcsinhOfQuadraticBinomialClosedForm.heads, Heads.fresnelS, Heads.fresnelC],
    fun E hE => rubi07_01_06Rule005SqrtOfLinearInArcsinhOfQuadraticBinomialClosedFormWithDefinedFresnelRadical_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (HalfPowerDerivativeLaws.complex E)
      (ImaginaryUnitRootLaws.complex E)
      (fun z hz hz0 => fresnel_radical_complex E z (hz.2.resolve_right hz0))
      (FresnelSHeadHasItsMeaning.complex (by simp [rubi07_01_06Rule005SqrtOfLinearInArcsinhOfQuadraticBinomialClosedFormWithDefinedFresnelRadical.heads, rubi07_01_06Rule005SqrtOfLinearInArcsinhOfQuadraticBinomialClosedForm.heads]) hE)
      (FresnelCHeadHasItsMeaning.complex (by simp [rubi07_01_06Rule005SqrtOfLinearInArcsinhOfQuadraticBinomialClosedFormWithDefinedFresnelRadical.heads, rubi07_01_06Rule005SqrtOfLinearInArcsinhOfQuadraticBinomialClosedForm.heads]) hE)⟩

open OSR.Calculus in
/-- `rubi07_01_06Rule005SqrtOfLinearInArcsinhOfQuadraticBinomialClosedFormWithDefinedFresnelRadical`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi07_01_06Rule005SqrtOfLinearInArcsinhOfQuadraticBinomialClosedFormWithDefinedFresnelRadicalWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi07_01_06Rule005SqrtOfLinearInArcsinhOfQuadraticBinomialClosedFormWithDefinedFresnelRadical.withConstantsOffCut with id := "integration.rubi07_01_06Rule005SqrtOfLinearInArcsinhOfQuadraticBinomialClosedFormWithDefinedFresnelRadicalWithConstantsOffCut" }

/-- The heads of `rubi07_01_06Rule005SqrtOfLinearInArcsinhOfQuadraticBinomialClosedFormWithDefinedFresnelRadicalWithConstantsOffCut`. -/
noncomputable def rubi07_01_06Rule005SqrtOfLinearInArcsinhOfQuadraticBinomialClosedFormWithDefinedFresnelRadicalWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi07_01_06Rule005SqrtOfLinearInArcsinhOfQuadraticBinomialClosedFormWithDefinedFresnelRadical.heads

theorem rubi07_01_06Rule005SqrtOfLinearInArcsinhOfQuadraticBinomialClosedFormWithDefinedFresnelRadicalWithConstantsOffCut_holds_complex : OSR.Rubi.rubi07_01_06Rule005SqrtOfLinearInArcsinhOfQuadraticBinomialClosedFormWithDefinedFresnelRadicalWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi07_01_06Rule005SqrtOfLinearInArcsinhOfQuadraticBinomialClosedFormWithDefinedFresnelRadicalWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi07_01_06Rule005SqrtOfLinearInArcsinhOfQuadraticBinomialClosedFormWithDefinedFresnelRadical.heads, rubi07_01_06Rule005SqrtOfLinearInArcsinhOfQuadraticBinomialClosedForm.heads] <;> decide) rubi07_01_06Rule005SqrtOfLinearInArcsinhOfQuadraticBinomialClosedFormWithDefinedFresnelRadical_holds_off_all_cuts

/-- Require the principal Fresnel radical itself to be defined, rather than taking `b` real. -/
def rubi07_01_06Rule009OneOverThreeHalvesPowerOfLinearInArcsinhOfQuadraticBinomialClosedFormWithDefinedFresnelRadical : CalculusRule :=
  { rubi07_01_06Rule009OneOverThreeHalvesPowerOfLinearInArcsinhOfQuadraticBinomialClosedForm with
    id := "integration.rubi07_01_06Rule009OneOverThreeHalvesPowerOfLinearInArcsinhOfQuadraticBinomialClosedFormWithDefinedFresnelRadical"
    conditions := [.eq (.pow (.var "c") (.int 2)) (.int (-1)),
      .ne (.var "d") (.int 0),
      .defined (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "c"))
        (.pow (.var "b") (.int (-1)))) (.int 2))]
    description := "Use the Fresnel closed form when its constant principal radical is defined" }

noncomputable def rubi07_01_06Rule009OneOverThreeHalvesPowerOfLinearInArcsinhOfQuadraticBinomialClosedFormWithDefinedFresnelRadical.heads : List HeadSemantics := rubi07_01_06Rule009OneOverThreeHalvesPowerOfLinearInArcsinhOfQuadraticBinomialClosedForm.heads

private theorem rubi07_01_06Rule009OneOverThreeHalvesPowerOfLinearInArcsinhOfQuadraticBinomialClosedFormWithDefinedFresnelRadical_holds_of_laws (K : PowerDerivativeLaws I P) (C : HalfPowerDerivativeLaws I P) (U : ImaginaryUnitRootLaws I P)
    (S : ∀ z, I.rootDefined z 2 → z ≠ 0 →
      (I.rootDefined z 2 ∧ I.root z 2 ≠ 0) ∧ I.rootDefined (z * I.pi⁻¹) 2 ∧
      I.root I.pi 2 * I.root (z * I.pi⁻¹) 2 = I.root z 2 ∧ P.powDefined z (3 * 2⁻¹))
    (hS : FresnelSHeadHasItsMeaning I GS) (hC : FresnelCHeadHasItsMeaning I GC) :
    AntiderivativeHoldsForAllExponents I P "x" rubi07_01_06Rule009OneOverThreeHalvesPowerOfLinearInArcsinhOfQuadraticBinomialClosedFormWithDefinedFresnelRadical.conditions rubi07_01_06Rule009OneOverThreeHalvesPowerOfLinearInArcsinhOfQuadraticBinomialClosedFormWithDefinedFresnelRadical.body
      rubi07_01_06Rule009OneOverThreeHalvesPowerOfLinearInArcsinhOfQuadraticBinomialClosedFormWithDefinedFresnelRadical.result := by
  intro env hcs t hF
  have h02 := HalfAnglePairLaws.two_ne_zero_of_laws C
  simp [rubi07_01_06Rule009OneOverThreeHalvesPowerOfLinearInArcsinhOfQuadraticBinomialClosedFormWithDefinedFresnelRadical, rubi07_01_06Rule009OneOverThreeHalvesPowerOfLinearInArcsinhOfQuadraticBinomialClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hS.head,
    hS.dom, hC.head, hC.dom, C.sign.pi_ne, h02,
    C.fn.cosh_def, C.fn.sinh_def, K.pow_neg_one, K.pow_two, I.toInt?_eq, pow_four_eq K] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨hc, hd, hb, hz⟩ := hcs
  have hc0 : c ≠ 0 := by rintro rfl; simp at hc
  have hb0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hb
  have hz0 : -(c * b⁻¹) ≠ 0 := neg_ne_zero.2 (mul_ne_zero hc0 (inv_ne_zero hb0))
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
  have hU := S _ (by simpa only [neg_mul] using hz) hz0
  rw [show -(c * b⁻¹) * I.pi⁻¹ = -(c * (b⁻¹ * I.pi⁻¹)) by ring] at hU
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

theorem rubi07_01_06Rule009OneOverThreeHalvesPowerOfLinearInArcsinhOfQuadraticBinomialClosedFormWithDefinedFresnelRadical_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi07_01_06Rule009OneOverThreeHalvesPowerOfLinearInArcsinhOfQuadraticBinomialClosedFormWithDefinedFresnelRadical.heads
    rubi07_01_06Rule009OneOverThreeHalvesPowerOfLinearInArcsinhOfQuadraticBinomialClosedFormWithDefinedFresnelRadical .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_06Rule009OneOverThreeHalvesPowerOfLinearInArcsinhOfQuadraticBinomialClosedFormWithDefinedFresnelRadical.heads, rubi07_01_06Rule009OneOverThreeHalvesPowerOfLinearInArcsinhOfQuadraticBinomialClosedForm.heads, Heads.fresnelS, Heads.fresnelC],
    fun E hE => rubi07_01_06Rule009OneOverThreeHalvesPowerOfLinearInArcsinhOfQuadraticBinomialClosedFormWithDefinedFresnelRadical_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (HalfPowerDerivativeLaws.complex E)
      (ImaginaryUnitRootLaws.complex E)
      (fun z hz hz0 => fresnel_radical_complex E z (hz.2.resolve_right hz0))
      (FresnelSHeadHasItsMeaning.complex (by simp [rubi07_01_06Rule009OneOverThreeHalvesPowerOfLinearInArcsinhOfQuadraticBinomialClosedFormWithDefinedFresnelRadical.heads, rubi07_01_06Rule009OneOverThreeHalvesPowerOfLinearInArcsinhOfQuadraticBinomialClosedForm.heads]) hE)
      (FresnelCHeadHasItsMeaning.complex (by simp [rubi07_01_06Rule009OneOverThreeHalvesPowerOfLinearInArcsinhOfQuadraticBinomialClosedFormWithDefinedFresnelRadical.heads, rubi07_01_06Rule009OneOverThreeHalvesPowerOfLinearInArcsinhOfQuadraticBinomialClosedForm.heads]) hE)⟩

open OSR.Calculus in
/-- `rubi07_01_06Rule009OneOverThreeHalvesPowerOfLinearInArcsinhOfQuadraticBinomialClosedFormWithDefinedFresnelRadical`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi07_01_06Rule009OneOverThreeHalvesPowerOfLinearInArcsinhOfQuadraticBinomialClosedFormWithDefinedFresnelRadicalWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi07_01_06Rule009OneOverThreeHalvesPowerOfLinearInArcsinhOfQuadraticBinomialClosedFormWithDefinedFresnelRadical.withConstantsOffCut with id := "integration.rubi07_01_06Rule009OneOverThreeHalvesPowerOfLinearInArcsinhOfQuadraticBinomialClosedFormWithDefinedFresnelRadicalWithConstantsOffCut" }

/-- The heads of `rubi07_01_06Rule009OneOverThreeHalvesPowerOfLinearInArcsinhOfQuadraticBinomialClosedFormWithDefinedFresnelRadicalWithConstantsOffCut`. -/
noncomputable def rubi07_01_06Rule009OneOverThreeHalvesPowerOfLinearInArcsinhOfQuadraticBinomialClosedFormWithDefinedFresnelRadicalWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi07_01_06Rule009OneOverThreeHalvesPowerOfLinearInArcsinhOfQuadraticBinomialClosedFormWithDefinedFresnelRadical.heads

theorem rubi07_01_06Rule009OneOverThreeHalvesPowerOfLinearInArcsinhOfQuadraticBinomialClosedFormWithDefinedFresnelRadicalWithConstantsOffCut_holds_complex : OSR.Rubi.rubi07_01_06Rule009OneOverThreeHalvesPowerOfLinearInArcsinhOfQuadraticBinomialClosedFormWithDefinedFresnelRadicalWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi07_01_06Rule009OneOverThreeHalvesPowerOfLinearInArcsinhOfQuadraticBinomialClosedFormWithDefinedFresnelRadicalWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi07_01_06Rule009OneOverThreeHalvesPowerOfLinearInArcsinhOfQuadraticBinomialClosedFormWithDefinedFresnelRadical.heads, rubi07_01_06Rule009OneOverThreeHalvesPowerOfLinearInArcsinhOfQuadraticBinomialClosedForm.heads] <;> decide) rubi07_01_06Rule009OneOverThreeHalvesPowerOfLinearInArcsinhOfQuadraticBinomialClosedFormWithDefinedFresnelRadical_holds_off_all_cuts

end OSR.Rubi
