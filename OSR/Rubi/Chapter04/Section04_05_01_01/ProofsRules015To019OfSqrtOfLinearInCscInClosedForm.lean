module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_01_01.StatedRules015To019
import OSR.FractionalPower.WithExt
import OSR.Toolkit.EllipticPiComplex
import OSR.Toolkit.EllipticPiFactor
import OSR.Toolkit.EllipticRoot

@[expose] public section
noncomputable section

/-! # RUBI 4.5.1.1 #14 and #18 over ℂ: EllipticPi -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi04_05_01_01Rule015SqrtOfLinearInCscClosedForm_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_05_01_01Rule015SqrtOfLinearInCscClosedForm.conditions rubi04_05_01_01Rule015SqrtOfLinearInCscClosedForm.body rubi04_05_01_01Rule015SqrtOfLinearInCscClosedForm.offCutComplex := by
  refine branchCutsAreThin_of_hasNonzeroDerivativeNear_or_mem_slitPlane fun env hcs t hF e he => ?_
  have K := PowerDerivativeLaws.complexWithHeads E
  simp [rubi04_05_01_01Rule015SqrtOfLinearInCscClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_two, K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex,
    intValue?_two_complex] at hcs hF
  generalize ha : env "a" = a, hb : env "b" = b, hc : env "c" = e', hd : env "d" = f at *
  obtain ⟨h1, a0, b0, f0, -⟩ := hcs
  have hab : a + b ≠ 0 := fun h => h1 (by linear_combination (a - b) * h)
  have hab' : a + -b ≠ 0 := fun h => h1 (by linear_combination (a + b) * h)
  have hs := hF.1
  have hk := cosecant_hasNonzeroDerivativeNear f0 hs
  have hA : ∀ᶠ v in 𝓝 t, a + b * ComplexFunctions.csc (e' + f * v) ≠ 0 := by
    filter_upwards [hF.2.eventually_nhds, hs.eventually_nhds] with s h1 h3
    exact Complex.slitPlane_ne_zero ((((cosecant_hasNonzeroDerivativeNear f0 h3).const_mul b0).const_add a).mem_slitPlane_of_sqrt_defined
      (h3.mono fun v hv => ((cosecant_deriv hv).differentiableAt.const_mul b).const_add a) h1)
  simp only [rubi04_05_01_01Rule015SqrtOfLinearInCscClosedForm, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl <;>
    refine ⟨(hA.and hs).mono fun v hv => by
      simp [DefinedWithPowers, evalWithPowers, K.pow_two, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, intValue?_two_complex, hv.1, hv.2, ha, hb, hc, hd], .inl ?_⟩
  · refine ((hk.ratio (α := 1) (β := -1) (γ := a) (δ := b) (fun h => hab (by linear_combination -h)) hA).const_mul (neg_ne_zero.2 b0)).congr fun v => ?_
    simp [evalWithPowers, K.pow_two, K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, ha, hb, hc, hd]; ring
  · refine ((hk.ratio (α := 1) (β := 1) (γ := a) (δ := b) (fun h => hab' (by linear_combination h)) hA).const_mul b0).congr fun v => ?_
    simp [evalWithPowers, K.pow_two, K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, ha, hb, hc, hd]; ring
  · refine ((hk.ratio (α := 0) (β := 1) (γ := a) (δ := b) (fun h => a0 (by linear_combination h)) hA).const_mul b0).congr fun v => ?_
    simp [evalWithPowers, K.pow_two, K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, ha, hb, hc, hd]; ring

/-- RUBI 4.5.1.1 #14, over ℂ. -/
theorem rubi04_05_01_01Rule015SqrtOfLinearInCscClosedForm_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi04_05_01_01Rule015SqrtOfLinearInCscClosedForm.heads rubi04_05_01_01Rule015SqrtOfLinearInCscClosedForm .complex := by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_of_complex_antiderivative rfl rfl (by simp [rubi04_05_01_01Rule015SqrtOfLinearInCscClosedForm]) ellipticPi_allHeadsHaveMeaning_complex
    (fun E _ => rubi04_05_01_01Rule015SqrtOfLinearInCscClosedForm_branch_cuts_thin_complex E) fun E hE env hcs t hF hC => ?_
  have K := PowerDerivativeLaws.complexWithHeads E
  have hv : ∀ n φ m, E.head ⟨"rubi1", "EllipticPi"⟩ [n, φ, m] = _ :=
    fun n φ m => (ReadsPi.complex hE n φ m).1
  have hd : ∀ n φ m, E.headDefined ⟨"rubi1", "EllipticPi"⟩ [n, φ, m] ↔ _ :=
    fun n φ m => (ReadsPi.complex hE n φ m).2
  simp [rubi04_05_01_01Rule015SqrtOfLinearInCscClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hv, hd, K.pow_two,
    K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, intValue?_two_complex,
    intValue?_neg_one_complex] at hcs hF hC ⊢
  generalize env "a" = a, env "b" = b, env "c" = e, env "d" = f at *
  obtain ⟨h1, a0, b0, f0, h3, h4⟩ := hcs
  have hab : a + b ≠ 0 := fun h => h1 (by linear_combination (a - b) * h)
  have hab' : a + -b ≠ 0 := fun h => h1 (by linear_combination (a + b) * h)
  have hr := mem_slitPlane_of_sqrt_ne_zero h3 h4
  have sq : ∀ u : ℂ, ComplexFunctions.sqrt u ^ 2 = u := fun u => by simp [ComplexFunctions.sqrt]
  have S : ∀ᶠ v in 𝓝 t, a + b * ComplexFunctions.csc (e + f * v) ∈ Complex.slitPlane ∧
      Complex.cos (e + f * v) ≠ 0 ∧ Complex.sin (e + f * v) ≠ 0 := by
    filter_upwards [hF.1, hF.2, hC.1, hC.2.1] with v l1 l2 l3 l4
    refine ⟨l2.resolve_right fun h0 => Complex.slitPlane_ne_zero l3 (by simp [h0]), fun h0 => ?_, l1⟩
    have h2 := csc_sq_eq_one_of_cos_eq_zero h0
    refine mul_ne_zero (Complex.slitPlane_ne_zero l3) (Complex.slitPlane_ne_zero l4) ?_
    linear_combination (b ^ 2 * (a + b * ComplexFunctions.csc (e + f * v))⁻¹ ^ 2) * h2
  have S0 := S.self_of_nhds
  have hk := cosecant_deriv S0.2.2
  have hAd := (hk.const_mul b).const_add a
  have A0 := Complex.slitPlane_ne_zero S0.1
  have qA := complex_sqrt_ne_zero S0.1
  have hg : DifferentiableAt ℂ (fun v => Complex.tan (e + f * v)) t :=
    DifferentiableAt.comp (g := Complex.tan) (f := fun v => e + f * v) t
      (Complex.differentiableAt_tan.2 S0.2.1) (by fun_prop)
  have hg0 : Complex.tan (e + f * t) ≠ 0 := by
    rw [Complex.tan_eq_sin_div_cos]; exact div_ne_zero S0.2.2 S0.2.1
  have hW' : HasDerivAt (fun v => (a + b) * (a + b * ComplexFunctions.csc (e + f * v))⁻¹) _ t :=
    (hAd.fun_inv A0).const_mul (a + b)
  have hW : ∀ v, (ComplexFunctions.sqrt (a + b) * (ComplexFunctions.sqrt (a + b * ComplexFunctions.csc (e + f * v)))⁻¹) ^ 2 =
      (a + b) * (a + b * ComplexFunctions.csc (e + f * v))⁻¹ := fun v => by rw [mul_pow, inv_pow, sq, sq]
  obtain ⟨p1, p2⟩ := hasDerivAt_sqrt_factors_mul_ellipticPi_arcsin_complex (n := a * (a + b)⁻¹) (m := (a + -b) * (a + b)⁻¹)
    (P := fun v => 2 * ((ComplexFunctions.sqrt (a + b))⁻¹ * f⁻¹) * (a + b * ComplexFunctions.csc (e + f * v)) *
      Complex.tan (e + f * v))
    (M₁ := fun v => -(b * (1 + -ComplexFunctions.csc (e + f * v)) * (a + b * ComplexFunctions.csc (e + f * v))⁻¹))
    (M₂ := fun v => b * (1 + ComplexFunctions.csc (e + f * v)) * (a + b * ComplexFunctions.csc (e + f * v))⁻¹)
    (C := 4 * b ^ 2 * ((a + b)⁻¹ * f⁻¹ ^ 2))
    ((hAd.differentiableAt.const_mul _).fun_mul hg)
    (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (mul_ne_zero (inv_ne_zero h4)
      (inv_ne_zero f0))) A0) hg0)
    ((complex_sqrt_differentiable (u := fun v => a + b * ComplexFunctions.csc (e + f * v)) S0.1
      hAd.differentiableAt).fun_inv qA |>.const_mul (ComplexFunctions.sqrt (a + b))) hW hW'
    (mul_ne_zero h4 (inv_ne_zero qA)) (by
      filter_upwards [S, hC.1, hC.2.1, hC.2.2] with v l1 l2 l3 l4
      have hv := Complex.slitPlane_ne_zero l1.1
      refine ⟨l2, l3, ?_, by field_simp; ring, by field_simp; ring, ?_⟩
      · convert l4 using 1
        field_simp; ring
      · have h2 := tan_sq_mul_one_sub_csc_sq l1.2.1 l1.2.2
        simp only [mul_pow, inv_pow, sq]
        field_simp
        linear_combination -4 * h2)
  have hw1 : ∀ᶠ v in 𝓝 t, 1 - (ComplexFunctions.sqrt (a + b) *
      (ComplexFunctions.sqrt (a + b * ComplexFunctions.csc (e + f * v)))⁻¹) ^ 2 ∈ Complex.slitPlane := by
    filter_upwards [S, hC.1] with v l1 l2
    have hv := Complex.slitPlane_ne_zero l1.1
    rw [hW]
    convert l2 using 1
    field_simp; ring
  refine ⟨?_, (p2.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by ring)⟩
  · repeat' apply And.intro
    all_goals first
      | exact p1
      | exact hw1
      | exact .inl hr
      | exact hF.1
      | exact hC.1.mono fun v hv => .inl hv
      | exact hC.2.1.mono fun v hv => .inl hv
      | exact S.mono fun v hv => .inl hv.1
      | (simp [hab]; done)
      | exact S.mono fun v hv => by
          simp [f0, h4, complex_cot_ne hv.2.1 hv.2.2, Complex.slitPlane_ne_zero hv.1, complex_sqrt_ne_zero hv.1]
  · have hc := S0.2.1
    have hs := S0.2.2
    have e1 := sq (a + b * ComplexFunctions.csc (e + f * t))
    have e2 := sq (a + b)
    have hN : 1 - a * (a + b)⁻¹ * ((a + b) * (a + b * ComplexFunctions.csc (e + f * t))⁻¹) =
        b * ComplexFunctions.csc (e + f * t) * (a + b * ComplexFunctions.csc (e + f * t))⁻¹ := by field_simp; ring
    rw [hN]
    generalize ComplexFunctions.sqrt (a + b * ComplexFunctions.csc (e + f * t)) = A at *
    generalize ComplexFunctions.sqrt (a + b) = r at *
    rw [← e1, ← e2]
    simp only [ComplexFunctions.csc, Complex.tan_eq_sin_div_cos]
    field_simp

theorem rubi04_05_01_01Rule019OneOverSqrtOfLinearInCscClosedForm_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_05_01_01Rule019OneOverSqrtOfLinearInCscClosedForm.conditions rubi04_05_01_01Rule019OneOverSqrtOfLinearInCscClosedForm.body rubi04_05_01_01Rule019OneOverSqrtOfLinearInCscClosedForm.offCutComplex := by
  refine branchCutsAreThin_of_hasNonzeroDerivativeNear_or_mem_slitPlane fun env hcs t hF e he => ?_
  have K := PowerDerivativeLaws.complexWithHeads E
  simp [rubi04_05_01_01Rule019OneOverSqrtOfLinearInCscClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_two, K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex,
    intValue?_two_complex] at hcs hF
  generalize ha : env "a" = a, hb : env "b" = b, hc : env "c" = e', hd : env "d" = f at *
  obtain ⟨h1, a0, b0, f0, -⟩ := hcs
  have hab : a + b ≠ 0 := fun h => h1 (by linear_combination (a - b) * h)
  have hab' : a + -b ≠ 0 := fun h => h1 (by linear_combination (a + b) * h)
  have hs := hF.1.1
  have hk := cosecant_hasNonzeroDerivativeNear f0 hs
  simp only [rubi04_05_01_01Rule019OneOverSqrtOfLinearInCscClosedForm, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl <;>
    refine ⟨hs.mono fun v hv => by
      simp [DefinedWithPowers, evalWithPowers, K.pow_two, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, intValue?_two_complex, hv, ha, hb, hc, hd, hab, hab', a0], .inl ?_⟩
  · refine ((hk.const_mul (c := -(b * (a + b)⁻¹)) (neg_ne_zero.2 (mul_ne_zero b0 (inv_ne_zero hab)))).const_add (b * (a + b)⁻¹)).congr fun v => ?_
    simp [evalWithPowers, K.pow_two, K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, ha, hb, hc, hd]; ring
  · refine ((hk.const_mul (c := -(b * (a + -b)⁻¹)) (neg_ne_zero.2 (mul_ne_zero b0 (inv_ne_zero hab')))).const_add (-(b * (a + -b)⁻¹))).congr fun v => ?_
    simp [evalWithPowers, K.pow_two, K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, ha, hb, hc, hd]; ring
  · refine ((hk.const_mul (c := -(b * a⁻¹)) (neg_ne_zero.2 (mul_ne_zero b0 (inv_ne_zero a0)))).const_add (0)).congr fun v => ?_
    simp [evalWithPowers, K.pow_two, K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, ha, hb, hc, hd]; ring

/-- RUBI 4.5.1.1 #18, over ℂ. -/
theorem rubi04_05_01_01Rule019OneOverSqrtOfLinearInCscClosedForm_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi04_05_01_01Rule019OneOverSqrtOfLinearInCscClosedForm.heads rubi04_05_01_01Rule019OneOverSqrtOfLinearInCscClosedForm .complex := by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_of_complex_antiderivative rfl rfl (by simp [rubi04_05_01_01Rule019OneOverSqrtOfLinearInCscClosedForm]) ellipticPi_allHeadsHaveMeaning_complex
    (fun E _ => rubi04_05_01_01Rule019OneOverSqrtOfLinearInCscClosedForm_branch_cuts_thin_complex E) fun E hE env hcs t hF hC => ?_
  have K := PowerDerivativeLaws.complexWithHeads E
  have hv : ∀ n φ m, E.head ⟨"rubi1", "EllipticPi"⟩ [n, φ, m] = _ :=
    fun n φ m => (ReadsPi.complex hE n φ m).1
  have hd : ∀ n φ m, E.headDefined ⟨"rubi1", "EllipticPi"⟩ [n, φ, m] ↔ _ :=
    fun n φ m => (ReadsPi.complex hE n φ m).2
  simp [rubi04_05_01_01Rule019OneOverSqrtOfLinearInCscClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hv, hd, K.pow_two,
    K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, intValue?_two_complex,
    intValue?_neg_one_complex] at hcs hF hC ⊢
  generalize env "a" = a, env "b" = b, env "c" = e, env "d" = f at *
  obtain ⟨h1, a0, b0, f0, h3, h4⟩ := hcs
  have hab : a + b ≠ 0 := fun h => h1 (by linear_combination (a - b) * h)
  have hab' : a + -b ≠ 0 := fun h => h1 (by linear_combination (a + b) * h)
  have hr := mem_slitPlane_of_sqrt_ne_zero h3 h4
  have sq : ∀ u : ℂ, ComplexFunctions.sqrt u ^ 2 = u := fun u => by simp [ComplexFunctions.sqrt]
  have S : ∀ᶠ v in 𝓝 t, a + b * ComplexFunctions.csc (e + f * v) ∈ Complex.slitPlane ∧
      Complex.cos (e + f * v) ≠ 0 ∧ Complex.sin (e + f * v) ≠ 0 := by
    filter_upwards [hF.1.1, hF.1.2, hF.2, hC.1, hC.2.1] with v l1 l2 l5 l3 l4
    refine ⟨mem_slitPlane_of_sqrt_ne_zero l2 (K.ne_zero_of_ne_zero_or_powDefined_neg_one l5), fun h0 => ?_, l1⟩
    have h2 := csc_sq_eq_one_of_cos_eq_zero h0
    refine mul_ne_zero (Complex.slitPlane_ne_zero l3) (Complex.slitPlane_ne_zero l4) ?_
    linear_combination (b ^ 2 * (a + b)⁻¹ * (a + -b)⁻¹) * h2
  have S0 := S.self_of_nhds
  have hk := cosecant_deriv S0.2.2
  have hAd := (hk.const_mul b).const_add a
  have qA := complex_sqrt_ne_zero S0.1
  have hg : DifferentiableAt ℂ (fun v => Complex.tan (e + f * v)) t :=
    DifferentiableAt.comp (g := Complex.tan) (f := fun v => e + f * v) t
      (Complex.differentiableAt_tan.2 S0.2.1) (by fun_prop)
  have hg0 : Complex.tan (e + f * t) ≠ 0 := by
    rw [Complex.tan_eq_sin_div_cos]; exact div_ne_zero S0.2.2 S0.2.1
  have hW' : HasDerivAt (fun v => (a + b * ComplexFunctions.csc (e + f * v)) * (a + b)⁻¹) _ t :=
    hAd.mul_const (a + b)⁻¹
  have hW : ∀ v, (ComplexFunctions.sqrt (a + b * ComplexFunctions.csc (e + f * v)) * (ComplexFunctions.sqrt (a + b))⁻¹) ^ 2 =
      (a + b * ComplexFunctions.csc (e + f * v)) * (a + b)⁻¹ := fun v => by rw [mul_pow, inv_pow, sq, sq]
  obtain ⟨p1, p2⟩ := hasDerivAt_sqrt_factors_mul_ellipticPi_arcsin_complex (n := (a + b) * a⁻¹) (m := (a + b) * (a + -b)⁻¹)
    (P := fun v => 2 * ComplexFunctions.sqrt (a + b) * (f⁻¹ * a⁻¹) * Complex.tan (e + f * v))
    (M₁ := fun v => b * (1 + -ComplexFunctions.csc (e + f * v)) * (a + b)⁻¹)
    (M₂ := fun v => -(b * (1 + ComplexFunctions.csc (e + f * v)) * (a + -b)⁻¹))
    (C := 4 * b ^ 2 * (f⁻¹ ^ 2 * a⁻¹ ^ 2 * (a + -b)⁻¹))
    (hg.const_mul _)
    (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero h4)
      (mul_ne_zero (inv_ne_zero f0) (inv_ne_zero a0))) hg0)
    ((complex_sqrt_differentiable (u := fun v => a + b * ComplexFunctions.csc (e + f * v)) S0.1
      hAd.differentiableAt).mul_const _) hW hW'
    (mul_ne_zero qA (inv_ne_zero h4)) (by
      filter_upwards [S, hC.1, hC.2.1, hC.2.2] with v l1 l2 l3 l4
      refine ⟨l2, l3, ?_, by field_simp; ring, by field_simp; ring, ?_⟩
      · convert l4 using 1
        field_simp; ring
      · have h2 := tan_sq_mul_one_sub_csc_sq l1.2.1 l1.2.2
        simp only [mul_pow, inv_pow, sq]
        field_simp
        linear_combination -4 * h2)
  have hw1 : ∀ᶠ v in 𝓝 t, 1 - (ComplexFunctions.sqrt (a + b * ComplexFunctions.csc (e + f * v)) *
      (ComplexFunctions.sqrt (a + b))⁻¹) ^ 2 ∈ Complex.slitPlane := by
    filter_upwards [hC.1] with v l2
    rw [hW]
    convert l2 using 1
    field_simp; ring
  refine ⟨?_, (p2.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by ring)⟩
  · repeat' apply And.intro
    all_goals first
      | exact p1
      | exact hw1
      | exact .inl hr
      | exact hF.1.1
      | exact hC.1.mono fun v hv => .inl hv
      | exact hC.2.1.mono fun v hv => .inl hv
      | exact S.mono fun v hv => .inl hv.1
      | (simp [hab, hab', a0, h4]; done)
      | exact S.mono fun v hv => by simp [f0, a0, complex_cot_ne hv.2.1 hv.2.2]
  · have hc := S0.2.1
    have hs := S0.2.2
    have e2 := sq (a + b)
    have hN : 1 - (a + b) * a⁻¹ * ((a + b * ComplexFunctions.csc (e + f * t)) * (a + b)⁻¹) =
        -(b * ComplexFunctions.csc (e + f * t) * a⁻¹) := by field_simp; ring
    rw [hN]
    generalize ComplexFunctions.sqrt (a + b * ComplexFunctions.csc (e + f * t)) = A at *
    generalize ComplexFunctions.sqrt (a + b) = r at *
    rw [← e2]
    simp only [ComplexFunctions.csc, Complex.tan_eq_sin_div_cos]
    field_simp

end OSR.Rubi
