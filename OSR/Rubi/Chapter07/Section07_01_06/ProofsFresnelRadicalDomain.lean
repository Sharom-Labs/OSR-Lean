module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_01_06.StatedRules005To009
import OSR.FractionalPower.HalfPowers
import OSR.FractionalPower.WithExt
import OSR.Toolkit.HalfAnglePairExamples
import OSR.Toolkit.HalfAnglesImaginary

@[expose] public section
noncomputable section

/-! # Rubi section 7.1.6: proofs (principal constant Fresnel radicals) -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

private theorem fresnel_root_sq (E : HeadInterpretation ℂ) (z : ℂ) :
    (FieldInterpretation.complex.withHeadInterpretation E).root z 2 ^ 2 = z := by
  change ComplexFunctions.sqrt z ^ 2 = z
  simp [ComplexFunctions.sqrt]

private theorem fresnel_root_scale (E : HeadInterpretation ℂ) (z : ℂ) :
    let I := FieldInterpretation.complex.withHeadInterpretation E
    I.root I.pi 2 * I.root (z * I.pi⁻¹) 2 = I.root z 2 := by
  intro I
  have h : I.root (I.pi * (z * I.pi⁻¹)) 2 =
      I.root I.pi 2 * I.root (z * I.pi⁻¹) 2 :=
    Complex.mul_cpow (by
      change (Real.pi : ℂ).arg + (z * (Real.pi : ℂ)⁻¹).arg ∈ _
      rw [Complex.arg_ofReal_of_nonneg Real.pi_pos.le, zero_add]
      exact Complex.arg_mem_Ioc _) _
  have hpi : I.pi ≠ 0 := (HalfPowerDerivativeLaws.complex E).sign.pi_ne
  simpa only [show I.pi * (z * I.pi⁻¹) = z by rw [mul_left_comm, mul_inv_cancel₀ hpi, mul_one]] using h.symm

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

theorem rubi07_01_06Rule005SqrtOfLinearInArcsinhOfQuadraticBinomialClosedFormWithDefinedFresnelRadical_holds_complex :
    rubi07_01_06Rule005SqrtOfLinearInArcsinhOfQuadraticBinomialClosedFormWithDefinedFresnelRadical.HoldsForAllExponentsWithHeads rubi07_01_06Rule005SqrtOfLinearInArcsinhOfQuadraticBinomialClosedFormWithDefinedFresnelRadical.heads .complex := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi07_01_06Rule005SqrtOfLinearInArcsinhOfQuadraticBinomialClosedFormWithDefinedFresnelRadical.heads, rubi07_01_06Rule005SqrtOfLinearInArcsinhOfQuadraticBinomialClosedForm.heads, Heads.fresnelS, Heads.fresnelC], fun E hE => ?_⟩
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  let C := HalfPowerDerivativeLaws.complex E
  let K := PowerDerivativeLaws.complexWithHeads E
  let U := ImaginaryUnitRootLaws.complex E
  have hS := FresnelSHeadHasItsMeaning.complex (by simp [rubi07_01_06Rule005SqrtOfLinearInArcsinhOfQuadraticBinomialClosedFormWithDefinedFresnelRadical.heads, rubi07_01_06Rule005SqrtOfLinearInArcsinhOfQuadraticBinomialClosedForm.heads]) hE
  have hC := FresnelCHeadHasItsMeaning.complex (by simp [rubi07_01_06Rule005SqrtOfLinearInArcsinhOfQuadraticBinomialClosedFormWithDefinedFresnelRadical.heads, rubi07_01_06Rule005SqrtOfLinearInArcsinhOfQuadraticBinomialClosedForm.heads]) hE
  refine ⟨fun h => (h rfl).elim, fun _ _ _ _ e he => (List.not_mem_nil he).elim, ?_⟩
  intro env hcs t hF
  have h02 := HalfAnglePairLaws.two_ne_zero_of_laws C
  simp [rubi07_01_06Rule005SqrtOfLinearInArcsinhOfQuadraticBinomialClosedFormWithDefinedFresnelRadical, rubi07_01_06Rule005SqrtOfLinearInArcsinhOfQuadraticBinomialClosedForm, ConditionHoldsWithPrincipalValues, HasValueOffCuts, ArgumentsHaveValuesOffCuts, Expr.variesWith, Expr.varList, PrincipalDomain.complex, undefinedOnBranchCutsOf, undefinedAtZerosOf, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, evalWithPowers, evalArgumentsWithPowers, hS.head,
    hS.dom, hC.head, hC.dom, C.sign.pi_ne, h02,
    C.fn.cosh_def, C.fn.sinh_def, K.pow_neg_one, K.pow_two] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨hc, hd, hb⟩ := hcs
  have hc0 : c ≠ 0 := by rintro rfl; simp at hc
  have hb0 := hb.1
  have hz0 : -(c * b⁻¹) ≠ 0 := neg_ne_zero.2 (mul_ne_zero hc0 (inv_ne_zero hb0))
  obtain ⟨ha, hr⟩ := hF
  have ht : t ≠ 0 := by
    rintro rfl
    exact (C.inv.arcsinh_root _ ha.self_of_nhds).2 (by linear_combination hc)
  have hv := eventually_ne_nhds ht
  have H := C.halfAnglePairLaws_arcsinh_of_sq_eq_neg_one ht hd hc ha
  obtain ⟨θ, hθ⟩ : ∃ θ : ℂ → ℂ, ∀ v, θ v = I.fn .arcsinh (c + d * v ^ 2) := ⟨_, fun _ => rfl⟩
  dsimp only [I] at hθ
  simp only [← hθ] at *
  have hu := H.linear_in_angle_ne_zero C hb0 h02 hr
  have k1 := fresnel_root_scale E (-(c * b⁻¹))
  change I.root I.pi 2 * I.root (-(c * b⁻¹) * I.pi⁻¹) 2 = _ at k1
  rw [show -(c * b⁻¹) * I.pi⁻¹ = -(c * (b⁻¹ * I.pi⁻¹)) by ring] at k1
  have k2 : I.root (-(c * b⁻¹)) 2 ^ 2 = -(c * b⁻¹) := fresnel_root_sq E _
  have k3 : I.root (-(c * (b⁻¹ * I.pi⁻¹))) 2 ^ 2 = -(c * (b⁻¹ * I.pi⁻¹)) := fresnel_root_sq E _
  have hzroot : I.root (-(c * b⁻¹)) 2 ≠ 0 := by
    intro h
    exact hz0 (by simpa [h] using k2.symm)
  change (FieldInterpretation.complex.withHeadInterpretation E).root (-(c * b⁻¹)) 2 ≠ 0 at hzroot
  refine ⟨?_, ?_⟩
  · repeat' apply And.intro
    all_goals first
      | assumption
      | exact trivial
      | solve | simp [hb0, hzroot, intValue?_two_complex]
      | (filter_upwards [hv, H.eventually_p_ne_zero, hr] with v h1 h2 h3
         solve | simp_all)
  have hR := H.hasDerivAt_root_linear (a := a) (b := b) C hr.self_of_nhds hu
  have e1 := C.hasDerivAt_fresnel_combinations_of_sq_eq_neg_one hS hC (U.trig _ hc) hb0 hc
    (by rw [k3]; dsimp only [I]; have hp := C.sign.pi_ne; field_simp) hR (C.inv.root_sq _ hr.self_of_nhds)
  have h := H.hasDerivAt_antiderivative_root (g := c * d⁻¹) hR
    (hasDerivAt_const_mul_of_factorization (l := c * d⁻¹ * I.root I.pi 2 * (I.root (-(c * b⁻¹)) 2)⁻¹) e1 (by
      rw [show c * d⁻¹ * I.root I.pi 2 * (I.root (-(c * b⁻¹)) 2)⁻¹ *
        I.root (-(c * (b⁻¹ * I.pi⁻¹))) 2 = c * d⁻¹ *
          (I.root I.pi 2 * I.root (-(c * (b⁻¹ * I.pi⁻¹))) 2) * (I.root (-(c * b⁻¹)) 2)⁻¹ by ring,
        k1]
      exact mul_inv_cancel_right₀ hzroot _))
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
  dsimp only [I] at h7 ⊢
  simp only [mul_assoc] at *
  linear_combination -(I.root I.pi 2 * (I.root (-(c * b⁻¹)) 2)⁻¹ *
    ((I.fn .cosh (a * (b⁻¹ * 2⁻¹)) + -(c * I.fn .sinh (a * (b⁻¹ * 2⁻¹)))) *
        Heads.complexFresnelC (I.root (-(c * (b⁻¹ * I.pi⁻¹))) 2 * I.root (a + b * θ v) 2) -
      (I.fn .cosh (a * (b⁻¹ * 2⁻¹)) + c * I.fn .sinh (a * (b⁻¹ * 2⁻¹))) *
        Heads.complexFresnelS (I.root (-(c * (b⁻¹ * I.pi⁻¹))) 2 * I.root (a + b * θ v) 2))) * h7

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

theorem rubi07_01_06Rule009OneOverThreeHalvesPowerOfLinearInArcsinhOfQuadraticBinomialClosedFormWithDefinedFresnelRadical_holds_complex :
    rubi07_01_06Rule009OneOverThreeHalvesPowerOfLinearInArcsinhOfQuadraticBinomialClosedFormWithDefinedFresnelRadical.HoldsForAllExponentsWithHeads rubi07_01_06Rule009OneOverThreeHalvesPowerOfLinearInArcsinhOfQuadraticBinomialClosedFormWithDefinedFresnelRadical.heads .complex := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi07_01_06Rule009OneOverThreeHalvesPowerOfLinearInArcsinhOfQuadraticBinomialClosedFormWithDefinedFresnelRadical.heads, rubi07_01_06Rule009OneOverThreeHalvesPowerOfLinearInArcsinhOfQuadraticBinomialClosedForm.heads, Heads.fresnelS, Heads.fresnelC], fun E hE => ?_⟩
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  let C := HalfPowerDerivativeLaws.complex E
  let K := PowerDerivativeLaws.complexWithHeads E
  let U := ImaginaryUnitRootLaws.complex E
  have hS := FresnelSHeadHasItsMeaning.complex (by simp [rubi07_01_06Rule009OneOverThreeHalvesPowerOfLinearInArcsinhOfQuadraticBinomialClosedFormWithDefinedFresnelRadical.heads, rubi07_01_06Rule009OneOverThreeHalvesPowerOfLinearInArcsinhOfQuadraticBinomialClosedForm.heads]) hE
  have hC := FresnelCHeadHasItsMeaning.complex (by simp [rubi07_01_06Rule009OneOverThreeHalvesPowerOfLinearInArcsinhOfQuadraticBinomialClosedFormWithDefinedFresnelRadical.heads, rubi07_01_06Rule009OneOverThreeHalvesPowerOfLinearInArcsinhOfQuadraticBinomialClosedForm.heads]) hE
  refine ⟨fun h => (h rfl).elim, fun _ _ _ _ e he => (List.not_mem_nil he).elim, ?_⟩
  intro env hcs t hF
  have h02 := HalfAnglePairLaws.two_ne_zero_of_laws C
  simp [rubi07_01_06Rule009OneOverThreeHalvesPowerOfLinearInArcsinhOfQuadraticBinomialClosedFormWithDefinedFresnelRadical, rubi07_01_06Rule009OneOverThreeHalvesPowerOfLinearInArcsinhOfQuadraticBinomialClosedForm, ConditionHoldsWithPrincipalValues, HasValueOffCuts, ArgumentsHaveValuesOffCuts, Expr.variesWith, Expr.varList, PrincipalDomain.complex, undefinedOnBranchCutsOf, undefinedAtZerosOf, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, evalWithPowers, evalArgumentsWithPowers, hS.head,
    hS.dom, hC.head, hC.dom, C.sign.pi_ne, h02,
    C.fn.cosh_def, C.fn.sinh_def, K.pow_neg_one, K.pow_two, I.toInt?_eq, pow_four_eq K] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨hc, hd, hb⟩ := hcs
  have hc0 : c ≠ 0 := by rintro rfl; simp at hc
  have hb0 := hb.1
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
  dsimp only [I] at hq
  obtain ⟨θ, hθ⟩ : ∃ θ : ℂ → ℂ, ∀ v, θ v = I.fn .arcsinh (c + d * v ^ 2) := ⟨_, fun _ => rfl⟩
  dsimp only [I] at hθ
  simp only [← hθ] at *
  have hu : ∀ᶠ v in 𝓝 t, a + b * θ v ≠ 0 := by
    filter_upwards [hp, hi] with v h1 h2 h0
    refine h2.elim (fun h => h ?_) fun h => K.ne_zero _ _ h ?_ <;>
      rw [(C.three_half _ (h1.resolve_left fun ⟨n, h, _⟩ => C.not_int n ((I.toInt?_eq _ _).1 h))).2, h0, zero_mul]
  have hr3 := hp.mono fun v h => C.three_half _ (h.resolve_left fun ⟨n, h, _⟩ => C.not_int n ((I.toInt?_eq _ _).1 h))
  have hr := hr3.mono fun _ h => h.1
  have hr1 : ∀ᶠ v in 𝓝 t, I.root (a + b * θ v) 2 ≠ 0 := by
    filter_upwards [hr, hu] with v h1 h2 using C.inv.root_ne_zero h1 h2
  dsimp only [I] at hr1
  have k1 := fresnel_root_scale E (-(c * b⁻¹))
  change I.root I.pi 2 * I.root (-(c * b⁻¹) * I.pi⁻¹) 2 = _ at k1
  rw [show -(c * b⁻¹) * I.pi⁻¹ = -(c * (b⁻¹ * I.pi⁻¹)) by ring] at k1
  have k2 : I.root (-(c * b⁻¹)) 2 ^ 2 = -(c * b⁻¹) := fresnel_root_sq E _
  have k3 : I.root (-(c * (b⁻¹ * I.pi⁻¹))) 2 ^ 2 = -(c * (b⁻¹ * I.pi⁻¹)) := fresnel_root_sq E _
  have hzroot : I.root (-(c * b⁻¹)) 2 ≠ 0 := by
    intro h
    exact hz0 (by simpa [h] using k2.symm)
  change (FieldInterpretation.complex.withHeadInterpretation E).root (-(c * b⁻¹)) 2 ≠ 0 at hzroot
  refine ⟨?_, ?_⟩
  · repeat' apply And.intro
    all_goals first
      | assumption
      | exact trivial
      | solve | simp [hb0, hd, hc0, hz0, intValue?_two_complex]
      | (filter_upwards [hv, H.eventually_p_ne_zero, hr, hr1, hq] with v h1 h2 h3 h4 h9; rcases h9 with ⟨h9, _⟩
         solve | simp_all)
  have hR := H.hasDerivAt_root_linear (a := a) (b := b) C hr.self_of_nhds hu.self_of_nhds
  have e1 := C.hasDerivAt_fresnel_combinations_of_sq_eq_neg_one hS hC (U.trig _ hc) hb0 hc
    (by rw [k3]; dsimp only [I]; have hp := C.sign.pi_ne; field_simp) hR (C.inv.root_sq _ hr.self_of_nhds)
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
  have hpow : P.pow (-(c * b⁻¹)) (3 * 2⁻¹) = -(c * b⁻¹) * I.root (-(c * b⁻¹)) 2 := by
    have h := HalfIntegerPowerLaws.complex.pow_three (-(c * b⁻¹))
    change P.pow (-(c * b⁻¹)) (3 * 2⁻¹) = I.root (-(c * b⁻¹)) 2 ^ 3 at h
    rw [h]
    rw [pow_succ, k2]
  dsimp only [I, P] at hpow h7 h11 ⊢
  rw [hpow]
  simp only [mul_assoc] at *
  linear_combination -((I.root (a + b * θ v) 2)⁻¹ * (v⁻¹ * (d⁻¹ * b⁻¹))) * h11 -
    (-(c * b⁻¹) * I.root (-(c * b⁻¹)) 2 * I.root I.pi 2 *
    ((I.fn .cosh (a * (b⁻¹ * 2⁻¹)) + -(c * I.fn .sinh (a * (b⁻¹ * 2⁻¹)))) *
        Heads.complexFresnelC (I.root (-(c * (b⁻¹ * I.pi⁻¹))) 2 * I.root (a + b * θ v) 2) -
      (I.fn .cosh (a * (b⁻¹ * 2⁻¹)) + c * I.fn .sinh (a * (b⁻¹ * 2⁻¹))) *
        Heads.complexFresnelS (I.root (-(c * (b⁻¹ * I.pi⁻¹))) 2 * I.root (a + b * θ v) 2))) * h7

/-- A source point on the ordinary branch whose constant Fresnel scale is −1. -/
def fresnelNegativeScaleSample (s : String) : ℂ :=
  if s = "a" then 1 - Complex.I * FieldInterpretation.complex.fn .arcsinh (1 + Complex.I)
  else if s = "b" || s = "c" then Complex.I else 1

private theorem fresnel_sample_angle_defined : FieldInterpretation.complex.fnDefined .arcsinh (1 + Complex.I) := by
  change (1 + Complex.I) ^ 2 + 1 ∈ Complex.slitPlane
  apply Or.inl
  norm_num [pow_two, Complex.add_re, Complex.mul_re, Complex.add_im]

theorem rubi07_01_06Rule005SqrtOfLinearInArcsinhOfQuadraticBinomialClosedFormWithDefinedFresnelRadical_instance_complex :
    let r := rubi07_01_06Rule005SqrtOfLinearInArcsinhOfQuadraticBinomialClosedFormWithDefinedFresnelRadical
    let I := FieldInterpretation.complex
    let P := PowerExtension.complex
    let env := fresnelNegativeScaleSample
    (∀ c ∈ r.conditions, ConditionHoldsWithPrincipalValues I P .complex env c) ∧
      HasValueOffCuts I P .complex r.varyingVariables (Function.update env "x" 1) r.body := by
  have K := PowerDerivativeLaws.complex
  have hr : (1 - Complex.I * FieldInterpretation.complex.fn .arcsinh (1 + Complex.I)) +
      Complex.I * FieldInterpretation.complex.fn .arcsinh (1 + Complex.I) = 1 := sub_add_cancel _ _
  norm_num [rubi07_01_06Rule005SqrtOfLinearInArcsinhOfQuadraticBinomialClosedFormWithDefinedFresnelRadical, rubi07_01_06Rule005SqrtOfLinearInArcsinhOfQuadraticBinomialClosedForm,
    fresnelNegativeScaleSample, ConditionHoldsWithPrincipalValues, HasValueOffCuts, PrincipalDomain.complex,
    CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
    evalWithPowers, K.pow_neg_one, K.pow_two, intValue?_two_complex, add_comm Complex.I 1,
    Complex.I_sq, fresnel_sample_angle_defined, hr]
  exact ⟨intValue?_two_complex, Or.inl Complex.one_mem_slitPlane⟩

theorem rubi07_01_06Rule009OneOverThreeHalvesPowerOfLinearInArcsinhOfQuadraticBinomialClosedFormWithDefinedFresnelRadical_instance_complex :
    let r := rubi07_01_06Rule009OneOverThreeHalvesPowerOfLinearInArcsinhOfQuadraticBinomialClosedFormWithDefinedFresnelRadical
    let I := FieldInterpretation.complex
    let P := PowerExtension.complex
    let env := fresnelNegativeScaleSample
    (∀ c ∈ r.conditions, ConditionHoldsWithPrincipalValues I P .complex env c) ∧
      HasValueOffCuts I P .complex r.varyingVariables (Function.update env "x" 1) r.body := by
  have K := PowerDerivativeLaws.complex
  have hr : (1 - Complex.I * FieldInterpretation.complex.fn .arcsinh (1 + Complex.I)) +
      Complex.I * FieldInterpretation.complex.fn .arcsinh (1 + Complex.I) = 1 := sub_add_cancel _ _
  norm_num [rubi07_01_06Rule009OneOverThreeHalvesPowerOfLinearInArcsinhOfQuadraticBinomialClosedFormWithDefinedFresnelRadical, rubi07_01_06Rule009OneOverThreeHalvesPowerOfLinearInArcsinhOfQuadraticBinomialClosedForm,
    fresnelNegativeScaleSample, ConditionHoldsWithPrincipalValues, HasValueOffCuts, PrincipalDomain.complex,
    CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
    evalWithPowers, K.pow_neg_one, K.pow_two, intValue?_two_complex, add_comm Complex.I 1,
    Complex.I_sq, fresnel_sample_angle_defined, hr]
  refine ⟨Or.inr (Or.inl Complex.one_mem_slitPlane), Or.inl ?_⟩
  exact fun h => one_ne_zero ((Complex.one_cpow _).symm.trans h)

end OSR.Rubi
