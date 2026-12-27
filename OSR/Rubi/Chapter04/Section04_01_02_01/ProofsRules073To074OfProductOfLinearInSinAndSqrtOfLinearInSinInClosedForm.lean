module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_02_01.StatedRules073To081
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.Elliptic
import OSR.Toolkit.EllipticPiComplex

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.2.1: proofs (core v2 layout, docs/core-v2.md)

Results in `EllipticPi`, over ℂ, off the cuts of the result. -/

namespace OSR.Rubi
section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The derivative for #72; #73 is the same with `-b`, `-d`, and `e + π`. -/
theorem rubi04_01_02_01Rule073OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedForm_ellipticPi_hasDerivAt {a b c d e f t : ℂ} {r : ℝ} (hr : 0 < r) (hcd : c + d = r) (hab : a + b ≠ 0)
    (h1 : a ≠ b) (h2 : c ≠ d) (h3 : b * c ≠ a * d)
    (hF : ∀ᶠ v in 𝓝 t, c + d * Complex.sin (e + f * v) ∈ Complex.slitPlane ∧
      (a + b * Complex.sin (e + f * v)) * (a + b)⁻¹ ∈ Complex.slitPlane) :
    (∀ᶠ v in 𝓝 t, Heads.ComplexEllipticPiDomain (2 * b * (a + b)⁻¹)
        (2⁻¹ * (e + -(Real.pi * 2⁻¹) + f * v)) (2 * d * (c + d)⁻¹)) ∧
      HasDerivAt (fun v => Heads.complexEllipticPi (2 * b * (a + b)⁻¹)
          (2⁻¹ * (e + -(Real.pi * 2⁻¹) + f * v)) (2 * d * (c + d)⁻¹))
        ((a + b) * ComplexFunctions.sqrt (c + d) * ((a + b * Complex.sin (e + f * t)) *
          ComplexFunctions.sqrt (c + d * Complex.sin (e + f * t)))⁻¹ * (2⁻¹ * f)) t := by
  have r0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hs : ∀ v, Complex.sin (e + f * v) =
      1 - 2 * Complex.sin (2⁻¹ * (e + -(Real.pi * 2⁻¹) + f * v)) ^ 2 := fun v => by
    have := (EllipticIntegralDerivativeLaws.complex .none).sin_sub (e + f * v)
    simp only [FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex] at this
    rw [this]; ring_nf
  have hm : ∀ v, c + d * Complex.sin (e + f * v) =
      r * ((c + d * Complex.sin (e + f * v)) * (c + d)⁻¹) := fun v => by rw [hcd]; field_simp
  rw [hcd] at hm ⊢
  obtain ⟨p1, p2⟩ := hasDerivAt_ellipticPi_linear_amplitude_complex (n := 2 * b * (a + b)⁻¹) (m := 2 * d * (r : ℂ)⁻¹)
    (e := 2⁻¹ * (e + -(Real.pi * 2⁻¹))) (f := 2⁻¹ * f) (t := t)
    (g := fun v => 2⁻¹ * (e + -(Real.pi * 2⁻¹) + f * v))
    (M := fun v => (c + d * Complex.sin (e + f * v)) * (r : ℂ)⁻¹)
    (N := fun v => (a + b * Complex.sin (e + f * v)) * (a + b)⁻¹)
    (fun h => h1 (by rw [← div_eq_mul_inv, div_eq_one_iff_eq hab] at h; linear_combination -h))
    (fun h => h2 (by
      rw [← div_eq_mul_inv, div_eq_one_iff_eq r0] at h; linear_combination hcd - h))
    (fun h => h3 (by
      rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_eq_div_iff hab r0] at h
      linear_combination h / 2 + b * hcd))
    (fun v => by ring)
    (hF.mono fun v h => ⟨(mem_slitPlane_and_sqrt_of_pos_mul hr (hm v) h.1).1, h.2⟩)
    (fun v => by rw [hs v]; generalize Complex.sin _ = s; field_simp; linear_combination hcd)
    (fun v => by rw [hs v]; generalize Complex.sin _ = s; field_simp; ring)
  refine ⟨p1, p2.congr_deriv ?_⟩
  have h0 := hF.self_of_nhds
  have q1 := complex_sqrt_ne_zero (ofReal_mem_slitPlane_of_pos hr)
  have q2 := complex_sqrt_ne_zero (mem_slitPlane_and_sqrt_of_pos_mul hr (hm t) h0.1).1
  have q3 : a + b * Complex.sin (e + f * t) ≠ 0 :=
    left_ne_zero_of_mul (Complex.slitPlane_ne_zero h0.2)
  conv_rhs => rw [(mem_slitPlane_and_sqrt_of_pos_mul hr (hm t) h0.1).2]
  field_simp

theorem rubi04_01_02_01Rule073OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedForm_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_01_02_01Rule073OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedForm.conditions rubi04_01_02_01Rule073OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedForm.body rubi04_01_02_01Rule073OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedForm.offCutComplex := by
  refine branchCutsAreThin_of_hasNonzeroDerivativeNear_or_mem_slitPlane fun env hcs t hF e he => ?_
  have K := PowerDerivativeLaws.complexWithHeads E
  simp [rubi04_01_02_01Rule073OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_two, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, intValue?_two_complex] at hcs
  obtain ⟨-, h1, -, -, b0, f0, -⟩ := hcs
  have hab : env "a" + env "b" ≠ 0 := fun h => h1 (by linear_combination (env "a" - env "b") * h)
  simp only [rubi04_01_02_01Rule073OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedForm, List.mem_cons, List.not_mem_nil, or_false] at he
  subst he
  exact ⟨.of_forall fun v => by simp [DefinedWithPowers, evalWithPowers, hab, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex],
    .inl ((((sine_hasNonzeroDerivativeNear (e := env "e") f0 t).const_mul (mul_ne_zero (inv_ne_zero hab) b0)).const_add
      ((env "a" + env "b")⁻¹ * env "a")).congr fun v => by
        simp [evalWithPowers, K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex]; ring)⟩

/-- RUBI 4.1.2.1 #72, over ℂ. -/
theorem rubi04_01_02_01Rule073OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_02_01Rule073OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedForm.heads rubi04_01_02_01Rule073OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedForm .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_of_complex_antiderivative rfl rfl (by simp [rubi04_01_02_01Rule073OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedForm]) ellipticPi_allHeadsHaveMeaning_complex
    (fun E _ => rubi04_01_02_01Rule073OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedForm_branch_cuts_thin_complex E) fun E hE env hcs t hF hC => ?_
  have K := PowerDerivativeLaws.complexWithHeads E
  have hv : ∀ n φ m, E.head ⟨"rubi1", "EllipticPi"⟩ [n, φ, m] = _ :=
    fun n φ m => (ReadsPi.complex hE n φ m).1
  have hd : ∀ n φ m, E.headDefined ⟨"rubi1", "EllipticPi"⟩ [n, φ, m] ↔ _ :=
    fun n φ m => (ReadsPi.complex hE n φ m).2
  simp [rubi04_01_02_01Rule073OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hv, hd, K.pow_two,
    K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, intValue?_two_complex,
    intValue?_neg_one_complex] at hcs hF hC ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨h1, h2, h3, ⟨h4, h5⟩, b0, f0, d0⟩ := hcs
  obtain ⟨r, r0, hr⟩ := exists_real_pos_eq_of_im_eq_zero (u := c + d) (by simpa using h4) (by simpa using h5)
  have hab : a + b ≠ 0 := fun h => h2 (by linear_combination (a - b) * h)
  have hs : c + d ∈ Complex.slitPlane := hr ▸ ofReal_mem_slitPlane_of_pos r0
  obtain ⟨p1, p2⟩ := rubi04_01_02_01Rule073OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedForm_ellipticPi_hasDerivAt (e := e) (f := f) (t := t) r0 hr hab
    (fun h => h2 (by rw [h]; ring)) (fun h => h3 (by rw [h]; ring))
    (fun h => h1 (by linear_combination h)) (by
      filter_upwards [hF.1, hF.2, hC] with v l1 l2 l3
      exact ⟨mem_slitPlane_of_sqrt_ne_zero l1 (right_ne_zero_of_mul
        (K.ne_zero_of_ne_zero_or_powDefined_neg_one (l2.imp_left fun h => mul_ne_zero h.1 h.2))), l3⟩)
  have q := complex_sqrt_ne_zero hs
  refine ⟨⟨⟨.inl hs, .inl ⟨⟨f0, hab⟩, q⟩⟩, ⟨.inl hab, .inl (Complex.slitPlane_ne_zero hs)⟩, p1⟩,
    (p2.const_mul _).congr_deriv ?_⟩
  field_simp

theorem rubi04_01_02_01Rule074OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedForm_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_01_02_01Rule074OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedForm.conditions rubi04_01_02_01Rule074OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedForm.body rubi04_01_02_01Rule074OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedForm.offCutComplex := by
  refine branchCutsAreThin_of_hasNonzeroDerivativeNear_or_mem_slitPlane fun env hcs t hF e he => ?_
  have K := PowerDerivativeLaws.complexWithHeads E
  simp [rubi04_01_02_01Rule074OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_two, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, intValue?_two_complex] at hcs
  obtain ⟨-, h1, -, -, b0, f0, -⟩ := hcs
  have hab : env "a" + -env "b" ≠ 0 := fun h => h1 (by linear_combination (env "a" + env "b") * h)
  simp only [rubi04_01_02_01Rule074OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedForm, List.mem_cons, List.not_mem_nil, or_false] at he
  subst he
  exact ⟨.of_forall fun v => by simp [DefinedWithPowers, evalWithPowers, hab, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex],
    .inl ((((sine_hasNonzeroDerivativeNear (e := env "e") f0 t).const_mul (mul_ne_zero (inv_ne_zero hab) b0)).const_add
      ((env "a" + -env "b")⁻¹ * env "a")).congr fun v => by
        simp [evalWithPowers, K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex]; ring)⟩

/-- RUBI 4.1.2.1 #73, over ℂ. -/
theorem rubi04_01_02_01Rule074OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_02_01Rule074OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedForm.heads rubi04_01_02_01Rule074OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedForm .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_of_complex_antiderivative rfl rfl (by simp [rubi04_01_02_01Rule074OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedForm]) ellipticPi_allHeadsHaveMeaning_complex
    (fun E _ => rubi04_01_02_01Rule074OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedForm_branch_cuts_thin_complex E) fun E hE env hcs t hF hC => ?_
  have K := PowerDerivativeLaws.complexWithHeads E
  have hv : ∀ n φ m, E.head ⟨"rubi1", "EllipticPi"⟩ [n, φ, m] = _ :=
    fun n φ m => (ReadsPi.complex hE n φ m).1
  have hd : ∀ n φ m, E.headDefined ⟨"rubi1", "EllipticPi"⟩ [n, φ, m] ↔ _ :=
    fun n φ m => (ReadsPi.complex hE n φ m).2
  simp [rubi04_01_02_01Rule074OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hv, hd, K.pow_two,
    K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, intValue?_two_complex,
    intValue?_neg_one_complex] at hcs hF hC ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨h1, h2, h3, ⟨h4, h5⟩, b0, f0, d0⟩ := hcs
  obtain ⟨r, r0, hr⟩ := exists_real_pos_eq_of_im_eq_zero (u := c + -d) (by simpa using h4) (by simpa using h5)
  have hab : a + -b ≠ 0 := fun h => h2 (by linear_combination (a + b) * h)
  have hs : c + -d ∈ Complex.slitPlane := hr ▸ ofReal_mem_slitPlane_of_pos r0
  have hp : ∀ v, Complex.sin (e + Real.pi + f * v) = -Complex.sin (e + f * v) := fun v => by
    rw [show e + Real.pi + f * v = e + f * v + Real.pi by ring, Complex.sin_add_pi]
  obtain ⟨p1, p2⟩ := rubi04_01_02_01Rule073OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedForm_ellipticPi_hasDerivAt (a := a) (b := -b) (c := c) (d := -d) (e := e + Real.pi) (f := f)
    (t := t) r0 hr hab
    (fun h => h2 (by rw [h]; ring)) (fun h => h3 (by rw [h]; ring))
    (fun h => h1 (by linear_combination -h)) (by
      filter_upwards [hF.1, hF.2, hC] with v l1 l2 l3
      rw [hp, neg_mul_neg, neg_mul_neg]
      exact ⟨mem_slitPlane_of_sqrt_ne_zero l1 (right_ne_zero_of_mul
        (K.ne_zero_of_ne_zero_or_powDefined_neg_one (l2.imp_left fun h => mul_ne_zero h.1 h.2))), l3⟩)
  have q := complex_sqrt_ne_zero hs
  have hg : ∀ v : ℂ, e + Real.pi + -(Real.pi * 2⁻¹) + f * v = e + Real.pi * 2⁻¹ + f * v := fun v => by
    ring
  simp only [hg, hp, mul_neg, neg_mul] at p1 p2
  refine ⟨⟨⟨.inl hs, .inl ⟨⟨f0, hab⟩, q⟩⟩, ⟨.inl hab, .inl (Complex.slitPlane_ne_zero hs)⟩, p1⟩,
    (p2.const_mul _).congr_deriv ?_⟩
  field_simp

end
end OSR.Rubi
