module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_02_01.StatedRules073To081
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.ComplexSquareRoots
import OSR.Toolkit.EllipticPiComplex
import OSR.Toolkit.EllipticPiFactor
import OSR.Toolkit.EllipticRoot

@[expose] public section
noncomputable section

/-! # RUBI 4.1.2.1 #75, #76, and #78 over ℂ: EllipticPi -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The derivative for #76; #75 has the same result with its positive factors written differently. -/
theorem rubi04_01_02_01Rule077SqrtSinOverSqrtOfLinearInSinClosedForm_ellipticPi_hasDerivAt {b c d e f t : ℂ} (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (hf : f ≠ 0)
    (hcd : c + d ≠ 0) (hcd' : c + -d ≠ 0) (hr : (c + d) * b⁻¹ ∈ Complex.slitPlane)
    (S : ∀ᶠ v in 𝓝 t, b * Complex.sin (e + f * v) ∈ Complex.slitPlane ∧
      c + d * Complex.sin (e + f * v) ∈ Complex.slitPlane ∧
      c * (1 + -ComplexFunctions.csc (e + f * v)) * (c + d)⁻¹ ∈ Complex.slitPlane ∧
      c * (1 + ComplexFunctions.csc (e + f * v)) * (c + -d)⁻¹ ∈ Complex.slitPlane ∧
      -(c * ComplexFunctions.csc (e + f * v) * d⁻¹) ∈ Complex.slitPlane) :
    (∀ᶠ v in 𝓝 t, Complex.sin (e + f * v) ≠ 0 ∧ Complex.cos (e + f * v) ≠ 0) ∧
    (∀ᶠ v in 𝓝 t, 1 - (ComplexFunctions.sqrt (c + d * Complex.sin (e + f * v)) *
      (ComplexFunctions.sqrt (b * Complex.sin (e + f * v)))⁻¹ * (ComplexFunctions.sqrt ((c + d) * b⁻¹))⁻¹) ^ 2 ∈
        Complex.slitPlane) ∧
    (∀ᶠ v in 𝓝 t, Heads.ComplexEllipticPiDomain ((c + d) * d⁻¹)
      (ComplexFunctions.arcsin (ComplexFunctions.sqrt (c + d * Complex.sin (e + f * v)) *
        (ComplexFunctions.sqrt (b * Complex.sin (e + f * v)))⁻¹ * (ComplexFunctions.sqrt ((c + d) * b⁻¹))⁻¹))
      ((-d + -c) * (c + -d)⁻¹)) ∧
    HasDerivAt (fun v => 2 * b * Complex.tan (e + f * v) * (f⁻¹ * d⁻¹) * ComplexFunctions.sqrt ((c + d) * b⁻¹) *
        ComplexFunctions.sqrt (c * (1 + ComplexFunctions.csc (e + f * v)) * (c + -d)⁻¹) *
        ComplexFunctions.sqrt (c * (1 + -ComplexFunctions.csc (e + f * v)) * (c + d)⁻¹) *
        Heads.complexEllipticPi ((c + d) * d⁻¹)
          (ComplexFunctions.arcsin (ComplexFunctions.sqrt (c + d * Complex.sin (e + f * v)) *
            (ComplexFunctions.sqrt (b * Complex.sin (e + f * v)))⁻¹ * (ComplexFunctions.sqrt ((c + d) * b⁻¹))⁻¹))
          ((-d + -c) * (c + -d)⁻¹))
      (ComplexFunctions.sqrt (b * Complex.sin (e + f * t)) * (ComplexFunctions.sqrt (c + d * Complex.sin (e + f * t)))⁻¹) t := by
  have sq : ∀ u : ℂ, ComplexFunctions.sqrt u ^ 2 = u := fun u => by simp [ComplexFunctions.sqrt]
  have qr := complex_sqrt_ne_zero hr
  have hsc : ∀ᶠ v in 𝓝 t, Complex.sin (e + f * v) ≠ 0 ∧ Complex.cos (e + f * v) ≠ 0 := by
    filter_upwards [S] with v l
    refine ⟨right_ne_zero_of_mul (Complex.slitPlane_ne_zero l.1), fun h0 => ?_⟩
    have h2 := csc_sq_eq_one_of_cos_eq_zero h0
    refine mul_ne_zero (Complex.slitPlane_ne_zero l.2.2.1) (Complex.slitPlane_ne_zero l.2.2.2.1) ?_
    linear_combination -(c ^ 2 * (c + d)⁻¹ * (c + -d)⁻¹) * h2
  have S0 := S.self_of_nhds
  have hs0 := hsc.self_of_nhds.1
  have hc0 := hsc.self_of_nhds.2
  have hk : HasDerivAt (fun v => Complex.sin (e + f * v)) (f * Complex.cos (e + f * t)) t := by
    simpa [mul_comm] using (((hasDerivAt_id t).const_mul f).const_add e).csin
  have hg : DifferentiableAt ℂ (fun v => Complex.tan (e + f * v)) t :=
    DifferentiableAt.comp (g := Complex.tan) (f := fun v => e + f * v) t
      (Complex.differentiableAt_tan.2 hc0) (by fun_prop)
  have hg0 : Complex.tan (e + f * t) ≠ 0 := by
    rw [Complex.tan_eq_sin_div_cos]; exact div_ne_zero hs0 hc0
  have q1 := complex_sqrt_ne_zero S0.1
  have q2 := complex_sqrt_ne_zero S0.2.1
  have hW : ∀ v, (ComplexFunctions.sqrt (c + d * Complex.sin (e + f * v)) *
      (ComplexFunctions.sqrt (b * Complex.sin (e + f * v)))⁻¹ * (ComplexFunctions.sqrt ((c + d) * b⁻¹))⁻¹) ^ 2 =
      (c + d * Complex.sin (e + f * v)) * (b * Complex.sin (e + f * v))⁻¹ * ((c + d) * b⁻¹)⁻¹ :=
    fun v => by rw [mul_pow, mul_pow, inv_pow, inv_pow, sq, sq, sq]
  have hW' := (((hk.const_mul d).const_add c).fun_mul
    ((hk.const_mul b).fun_inv (mul_ne_zero hb hs0))).mul_const ((c + d) * b⁻¹)⁻¹
  have hM : ∀ᶠ v in 𝓝 t, c * (1 + -ComplexFunctions.csc (e + f * v)) * (c + d)⁻¹ = 1 -
      (c + d * Complex.sin (e + f * v)) * (b * Complex.sin (e + f * v))⁻¹ * ((c + d) * b⁻¹)⁻¹ := by
    filter_upwards [hsc] with v hv
    have hs := hv.1
    simp only [ComplexFunctions.csc]; field_simp; ring
  obtain ⟨p1, p2⟩ := hasDerivAt_sqrt_factors_mul_ellipticPi_arcsin_complex (n := (c + d) * d⁻¹) (m := (-d + -c) * (c + -d)⁻¹)
    (P := fun v => 2 * b * (f⁻¹ * d⁻¹) * ComplexFunctions.sqrt ((c + d) * b⁻¹) * Complex.tan (e + f * v))
    (M₁ := fun v => c * (1 + -ComplexFunctions.csc (e + f * v)) * (c + d)⁻¹)
    (M₂ := fun v => c * (1 + ComplexFunctions.csc (e + f * v)) * (c + -d)⁻¹)
    (C := -(4 * b * c ^ 2 * (f⁻¹ ^ 2 * d⁻¹ ^ 2 * (c + -d)⁻¹)))
    (hg.const_mul _)
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hb)
      (mul_ne_zero (inv_ne_zero hf) (inv_ne_zero hd))) qr) hg0)
    (((complex_sqrt_differentiable (u := fun v => c + d * Complex.sin (e + f * v)) S0.2.1
      (by fun_prop)).fun_mul ((complex_sqrt_differentiable (u := fun v => b * Complex.sin (e + f * v))
        S0.1 (by fun_prop)).fun_inv q1)).mul_const _) hW hW'
    (mul_ne_zero (mul_ne_zero q2 (inv_ne_zero q1)) (inv_ne_zero qr)) (by
      filter_upwards [S, hsc, hM] with v l hv l1
      have hs := hv.1
      refine ⟨l.2.2.1, l.2.2.2.1, ?_, l1, ?_, ?_⟩
      · convert l.2.2.2.2 using 1
        simp only [ComplexFunctions.csc]; field_simp; ring
      · simp only [ComplexFunctions.csc]; field_simp; ring
      · have h2 := tan_sq_mul_one_sub_csc_sq hv.2 hs
        simp only [mul_pow, inv_pow, sq]
        field_simp
        linear_combination 4 * h2)
  refine ⟨hsc, ?_, p1, (p2.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by ring)⟩
  · filter_upwards [S, hM] with v l l1
    rw [hW, ← l1]; exact l.2.2.1
  · have hN : 1 - (c + d) * d⁻¹ * ((c + d * Complex.sin (e + f * t)) *
        (b * Complex.sin (e + f * t))⁻¹ * ((c + d) * b⁻¹)⁻¹) = -(c * (d * Complex.sin (e + f * t))⁻¹) := by
      field_simp; ring
    rw [hN]
    have e1 := sq (b * Complex.sin (e + f * t))
    have e3 := sq ((c + d) * b⁻¹)
    generalize ComplexFunctions.sqrt (b * Complex.sin (e + f * t)) = B at *
    generalize ComplexFunctions.sqrt (c + d * Complex.sin (e + f * t)) = Q at *
    generalize ComplexFunctions.sqrt ((c + d) * b⁻¹) = r at *
    simp only [Complex.tan_eq_sin_div_cos]
    have hB : (d * (f * Complex.cos (e + f * t)) * (b * Complex.sin (e + f * t))⁻¹ +
        (c + d * Complex.sin (e + f * t)) * (-(b * (f * Complex.cos (e + f * t))) /
          (b * Complex.sin (e + f * t)) ^ 2)) = -(c * f * Complex.cos (e + f * t)) /
            (b * Complex.sin (e + f * t) ^ 2) := by field_simp; ring
    rw [hB, ← e3]
    field_simp

theorem rubi04_01_02_01Rule077SqrtSinOverSqrtOfLinearInSinClosedForm_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_01_02_01Rule077SqrtSinOverSqrtOfLinearInSinClosedForm.conditions rubi04_01_02_01Rule077SqrtSinOverSqrtOfLinearInSinClosedForm.body rubi04_01_02_01Rule077SqrtSinOverSqrtOfLinearInSinClosedForm.offCutComplex := by
  refine branchCutsAreThin_of_hasNonzeroDerivativeNear_or_mem_slitPlane fun env hcs t hF e he => ?_
  have K := PowerDerivativeLaws.complexWithHeads E
  simp [rubi04_01_02_01Rule077SqrtSinOverSqrtOfLinearInSinClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_two, K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex,
    intValue?_two_complex] at hcs hF
  generalize hb : env "b" = b, hc : env "c" = c, hd : env "d" = d, he' : env "e" = e', hf : env "f" = f at *
  obtain ⟨h3, -, b0, f0, c0, d0⟩ := hcs
  have hcd : c + d ≠ 0 := fun h => h3 (by linear_combination (c - d) * h)
  have hcd' : c + -d ≠ 0 := fun h => h3 (by linear_combination (c + d) * h)
  have hs : ∀ᶠ v in 𝓝 t, Complex.sin (e' + f * v) ≠ 0 := by
    filter_upwards [hF.1.eventually_nhds] with s h1
    exact right_ne_zero_of_mul (Complex.slitPlane_ne_zero (((sine_hasNonzeroDerivativeNear (e := e') f0 s).const_mul b0).mem_slitPlane_of_sqrt_defined
      (.of_forall fun v => by fun_prop) (h1.mono fun v hv => hv.imp_right mul_eq_zero.2)))
  have hk := cosecant_hasNonzeroDerivativeNear f0 hs
  simp only [rubi04_01_02_01Rule077SqrtSinOverSqrtOfLinearInSinClosedForm, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl <;>
    refine ⟨hs.mono fun v hv => by
      simp [DefinedWithPowers, evalWithPowers, K.pow_two, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, intValue?_two_complex, hv, hb, hc, hd, he', hf, hcd, hcd', d0], .inl ?_⟩
  · refine ((hk.const_mul (c := -(c * (c + d)⁻¹)) (neg_ne_zero.2 (mul_ne_zero c0 (inv_ne_zero hcd)))).const_add (c * (c + d)⁻¹)).congr fun v => ?_
    simp [evalWithPowers, K.pow_two, K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, hb, hc, hd, he', hf]; ring
  · refine ((hk.const_mul (c := c * (c + -d)⁻¹) (mul_ne_zero c0 (inv_ne_zero hcd'))).const_add (c * (c + -d)⁻¹)).congr fun v => ?_
    simp [evalWithPowers, K.pow_two, K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, hb, hc, hd, he', hf]; ring
  · refine ((hk.const_mul (c := -(c * d⁻¹)) (neg_ne_zero.2 (mul_ne_zero c0 (inv_ne_zero d0)))).const_add (0)).congr fun v => ?_
    simp [evalWithPowers, K.pow_two, K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, hb, hc, hd, he', hf]; ring

/-- RUBI 4.1.2.1 #76, over ℂ. -/
theorem rubi04_01_02_01Rule077SqrtSinOverSqrtOfLinearInSinClosedForm_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi04_01_02_01Rule077SqrtSinOverSqrtOfLinearInSinClosedForm.heads rubi04_01_02_01Rule077SqrtSinOverSqrtOfLinearInSinClosedForm .complex := by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_of_complex_antiderivative rfl rfl (by simp [rubi04_01_02_01Rule077SqrtSinOverSqrtOfLinearInSinClosedForm]) ellipticPi_allHeadsHaveMeaning_complex
    (fun E _ => rubi04_01_02_01Rule077SqrtSinOverSqrtOfLinearInSinClosedForm_branch_cuts_thin_complex E) fun E hE env hcs t hF hC => ?_
  have K := PowerDerivativeLaws.complexWithHeads E
  have hv : ∀ n φ m, E.head ⟨"rubi1", "EllipticPi"⟩ [n, φ, m] = _ :=
    fun n φ m => (ReadsPi.complex hE n φ m).1
  have hd : ∀ n φ m, E.headDefined ⟨"rubi1", "EllipticPi"⟩ [n, φ, m] ↔ _ :=
    fun n φ m => (ReadsPi.complex hE n φ m).2
  simp [rubi04_01_02_01Rule077SqrtSinOverSqrtOfLinearInSinClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hv, hd, K.pow_two,
    K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, intValue?_two_complex,
    intValue?_neg_one_complex] at hcs hF hC ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨h3, h, b0, f0, c0, d0⟩ := hcs
  have hcd : c + d ≠ 0 := fun h => h3 (by linear_combination (c - d) * h)
  have hcd' : c + -d ≠ 0 := fun h => h3 (by linear_combination (c + d) * h)
  have hr : (c + d) * b⁻¹ ∈ Complex.slitPlane := by
    refine mem_slitPlane_of_sqrt_ne_zero (h.1.2.imp_right fun h => ?_) h.2
    rcases h with h | h <;> simp [h]
  have hs := hF.1.eventually_nhds.mono fun s h1 => (((sine_hasNonzeroDerivativeNear (e := e) f0 s).const_mul b0).mem_slitPlane_of_sqrt_defined
      (.of_forall fun v => by fun_prop) (h1.mono fun v hv => hv.imp_right mul_eq_zero.2))
  have S := hs.and ((hF.2.1.and hF.2.2).mono fun v hv =>
    mem_slitPlane_of_sqrt_ne_zero hv.1 (K.ne_zero_of_ne_zero_or_powDefined_neg_one hv.2)) |>.and (hC.1.and (hC.2.1.and hC.2.2))
  have qr := complex_sqrt_ne_zero hr
  obtain ⟨g1, g2, g3, g4⟩ := rubi04_01_02_01Rule077SqrtSinOverSqrtOfLinearInSinClosedForm_ellipticPi_hasDerivAt (e := e) (t := t) b0 c0 d0 f0 hcd hcd' hr
    (S.mono fun v hv => ⟨hv.1.1, hv.1.2, hv.2.1, hv.2.2.1, hv.2.2.2⟩)
  refine ⟨?_, g4⟩
  repeat' apply And.intro
  all_goals first
    | exact g3
    | exact g2
    | exact .inl hr
    | exact hC.1.mono fun v hv => .inl hv
    | exact hC.2.1.mono fun v hv => .inl hv
    | exact S.mono fun v hv => .inl hv.1.1
    | exact S.mono fun v hv => .inl hv.1.2
    | exact g1.mono fun v hv => hv.1
    | exact g1.mono fun v hv => hv.2
    | (simp [hcd, hcd', b0, d0, f0, qr]; done)
    | exact S.mono fun v hv => .inl (complex_sqrt_ne_zero hv.1.1)

/-- The constant factors of #75 and #76 agree for real `c` and `d`. -/
theorem rubi04_01_02_01Rule076SqrtSinOverSqrtOfLinearInSinClosedForm_constant_factor_eq_of_radicand_pos {c d r : ℝ} (hr : 0 < r) (hc : c ≠ 0) (hcd : d ^ 2 < c ^ 2) :
    0 < c / (c + d) ∧ 0 < c / (c - d) ∧
      c * √((c + d) / r * (c + d)) * (√(c ^ 2 - d ^ 2))⁻¹ =
        (c + d) / r * √r * (√(c / (c + d)) * √(c / (c - d))) := by
  have hd := abs_lt.1 (sq_lt_sq.1 hcd)
  have h : 0 < c / (c + d) ∧ 0 < c / (c - d) ∧ c * |c + d| = (c + d) * |c| := by
    rcases lt_or_gt_of_ne hc with h | h
    · rw [abs_of_neg h] at hd ⊢
      have h1 : c + d < 0 := by linarith
      exact ⟨div_pos_of_neg_of_neg h h1, div_pos_of_neg_of_neg h (by linarith), by
        rw [abs_of_neg h1]; ring⟩
    · rw [abs_of_pos h] at hd ⊢
      have h1 : 0 < c + d := by linarith
      exact ⟨div_pos h h1, div_pos h (by linarith), by rw [abs_of_pos h1]; ring⟩
  refine ⟨h.1, h.2.1, ?_⟩
  have h1 : c + d ≠ 0 := fun h0 => by rw [h0, div_zero] at h; exact lt_irrefl _ h.1
  have h2 : c - d ≠ 0 := fun h0 => by rw [h0, div_zero] at h; exact lt_irrefl _ h.2.1
  have hD : 0 < c ^ 2 - d ^ 2 := by linarith
  rw [← Real.sqrt_mul h.1.le, show c / (c + d) * (c / (c - d)) = c ^ 2 / (c ^ 2 - d ^ 2) by
    field_simp; ring, Real.sqrt_div (sq_nonneg c), Real.sqrt_sq_eq_abs,
    show (c + d) / r * (c + d) = (c + d) ^ 2 / r by ring, Real.sqrt_div (sq_nonneg _),
    Real.sqrt_sq_eq_abs]
  have q1 := (Real.sqrt_pos.2 hr).ne'
  have q2 := (Real.sqrt_pos.2 hD).ne'
  have q3 := Real.sq_sqrt hr.le
  field_simp
  rw [q3]
  linear_combination r * h.2.2

theorem rubi04_01_02_01Rule076SqrtSinOverSqrtOfLinearInSinClosedForm_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_01_02_01Rule076SqrtSinOverSqrtOfLinearInSinClosedForm.conditions rubi04_01_02_01Rule076SqrtSinOverSqrtOfLinearInSinClosedForm.body rubi04_01_02_01Rule076SqrtSinOverSqrtOfLinearInSinClosedForm.offCutComplex := by
  refine branchCutsAreThin_of_hasNonzeroDerivativeNear_or_mem_slitPlane fun env hcs t hF e he => ?_
  have K := PowerDerivativeLaws.complexWithHeads E
  simp [rubi04_01_02_01Rule076SqrtSinOverSqrtOfLinearInSinClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_two, K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex,
    intValue?_two_complex] at hcs hF
  generalize hb : env "b" = b, hc : env "c" = c, hd : env "d" = d, he' : env "e" = e', hf : env "f" = f at *
  obtain ⟨⟨h1, h2⟩, -, -, b0, f0, c0, d0, -⟩ := hcs
  have h3 : c ^ 2 + -d ^ 2 ≠ 0 := fun h => by
    have : c ^ 2 = d ^ 2 := by linear_combination h
    rw [this] at h2; exact lt_irrefl _ h2
  have hcd : c + d ≠ 0 := fun h => h3 (by linear_combination (c - d) * h)
  have hcd' : c + -d ≠ 0 := fun h => h3 (by linear_combination (c + d) * h)
  have hs : ∀ᶠ v in 𝓝 t, Complex.sin (e' + f * v) ≠ 0 := by
    filter_upwards [hF.1.eventually_nhds] with s h1
    exact right_ne_zero_of_mul (Complex.slitPlane_ne_zero (((sine_hasNonzeroDerivativeNear (e := e') f0 s).const_mul b0).mem_slitPlane_of_sqrt_defined
      (.of_forall fun v => by fun_prop) (h1.mono fun v hv => hv.imp_right mul_eq_zero.2)))
  have hk := cosecant_hasNonzeroDerivativeNear f0 hs
  simp only [rubi04_01_02_01Rule076SqrtSinOverSqrtOfLinearInSinClosedForm, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl <;>
    refine ⟨hs.mono fun v hv => by
      simp [DefinedWithPowers, evalWithPowers, K.pow_two, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, intValue?_two_complex, hv, hb, hc, hd, he', hf, hcd, hcd', d0], .inl ?_⟩
  · refine ((hk.const_mul (c := 1) (one_ne_zero)).const_add (1)).congr fun v => ?_
    simp [evalWithPowers, K.pow_two, K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, hb, hc, hd, he', hf]; try ring
  · refine ((hk.const_mul (c := -1) (neg_ne_zero.2 one_ne_zero)).const_add (1)).congr fun v => ?_
    simp [evalWithPowers, K.pow_two, K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, hb, hc, hd, he', hf]; try ring
  · refine ((hk.const_mul (c := -(c * (c + d)⁻¹)) (neg_ne_zero.2 (mul_ne_zero c0 (inv_ne_zero hcd)))).const_add (c * (c + d)⁻¹)).congr fun v => ?_
    simp [evalWithPowers, K.pow_two, K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, hb, hc, hd, he', hf]; ring
  · refine ((hk.const_mul (c := c * (c + -d)⁻¹) (mul_ne_zero c0 (inv_ne_zero hcd'))).const_add (c * (c + -d)⁻¹)).congr fun v => ?_
    simp [evalWithPowers, K.pow_two, K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, hb, hc, hd, he', hf]; ring
  · refine ((hk.const_mul (c := -(c * d⁻¹)) (neg_ne_zero.2 (mul_ne_zero c0 (inv_ne_zero d0)))).const_add (0)).congr fun v => ?_
    simp [evalWithPowers, K.pow_two, K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, hb, hc, hd, he', hf]; ring

/-- RUBI 4.1.2.1 #75, over ℂ for real `d`. -/
theorem rubi04_01_02_01Rule076SqrtSinOverSqrtOfLinearInSinClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_02_01Rule076SqrtSinOverSqrtOfLinearInSinClosedForm.heads rubi04_01_02_01Rule076SqrtSinOverSqrtOfLinearInSinClosedForm .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_of_complex_antiderivative rfl rfl (by simp [rubi04_01_02_01Rule076SqrtSinOverSqrtOfLinearInSinClosedForm]) ellipticPi_allHeadsHaveMeaning_complex
    (fun E _ => rubi04_01_02_01Rule076SqrtSinOverSqrtOfLinearInSinClosedForm_branch_cuts_thin_complex E) fun E hE env hcs t hF hC => ?_
  have K := PowerDerivativeLaws.complexWithHeads E
  have hv : ∀ n φ m, E.head ⟨"rubi1", "EllipticPi"⟩ [n, φ, m] = _ :=
    fun n φ m => (ReadsPi.complex hE n φ m).1
  have hd : ∀ n φ m, E.headDefined ⟨"rubi1", "EllipticPi"⟩ [n, φ, m] ↔ _ :=
    fun n φ m => (ReadsPi.complex hE n φ m).2
  simp [rubi04_01_02_01Rule076SqrtSinOverSqrtOfLinearInSinClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hv, hd, K.pow_two,
    K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, intValue?_two_complex,
    intValue?_neg_one_complex] at hcs hF hC ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨⟨h1, h2⟩, h, ⟨h5, h6⟩, b0, f0, c0, d0, h7, h8⟩ := hcs
  obtain ⟨C, rfl⟩ := real_of_sq_pos h5 h6
  obtain ⟨D, rfl⟩ := real_of_sq_pos h7 h8
  have hCD : D ^ 2 < C ^ 2 := by
    have : ((D : ℂ) ^ 2).re < ((C : ℂ) ^ 2).re := h2
    exact_mod_cast this
  have C0 : C ≠ 0 := by exact_mod_cast c0
  obtain ⟨r, r0, hr'⟩ := exists_real_pos_eq_of_im_eq_zero (u := (C + D : ℂ) * b⁻¹)
    (by simpa [div_eq_mul_inv, Complex.inv_re, Complex.inv_im] using h.2.1)
    (by have := h.2.2
        simp [div_eq_mul_inv, Complex.inv_re, Complex.inv_im] at this ⊢; linarith)
  obtain ⟨r1, r2, r3⟩ := rubi04_01_02_01Rule076SqrtSinOverSqrtOfLinearInSinClosedForm_constant_factor_eq_of_radicand_pos r0 C0 hCD
  have h3 : (C : ℂ) ^ 2 + -(D : ℂ) ^ 2 ≠ 0 := by
    have : C ^ 2 + -D ^ 2 ≠ 0 := by linarith [hCD] |> fun h : 0 < C ^ 2 + -D ^ 2 => h.ne'
    exact_mod_cast this
  have hcd : (C + D : ℂ) ≠ 0 := fun h => h3 (by linear_combination (C - D : ℂ) * h)
  have hcd' : (C + -D : ℂ) ≠ 0 := fun h => h3 (by linear_combination (C + D : ℂ) * h)
  have hcd'' : (C - D : ℂ) ≠ 0 := by simpa [sub_eq_add_neg] using hcd'
  have hr : (C + D : ℂ) * b⁻¹ ∈ Complex.slitPlane := hr' ▸ ofReal_mem_slitPlane_of_pos r0
  have hb : b = (((C + D) / r : ℝ) : ℂ) := by
    have : (r : ℂ) ≠ 0 := by exact_mod_cast r0.ne'
    push_cast; rw [← hr']; field_simp
  have hs := hF.1.eventually_nhds.mono fun s h1 => (((sine_hasNonzeroDerivativeNear (e := e) f0 s).const_mul b0).mem_slitPlane_of_sqrt_defined
      (.of_forall fun v => by fun_prop) (h1.mono fun v hv => hv.imp_right mul_eq_zero.2))
  have S := hs.and ((hF.2.1.and hF.2.2).mono fun v hv =>
    mem_slitPlane_of_sqrt_ne_zero hv.1 (K.ne_zero_of_ne_zero_or_powDefined_neg_one hv.2)) |>.and
      ((hC.1.and hC.2.1).and (hC.2.2.1.and (hC.2.2.2.1.and hC.2.2.2.2)))
  have qr := complex_sqrt_ne_zero hr
  obtain ⟨g1, g2, g3, g4⟩ := rubi04_01_02_01Rule077SqrtSinOverSqrtOfLinearInSinClosedForm_ellipticPi_hasDerivAt (e := e) (t := t) b0 c0 d0 f0 hcd hcd' hr
    (S.mono fun v hv => ⟨hv.1.1, hv.1.2, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2⟩)
  have k1 : (0 : ℝ) < (C + D) / r * (C + D) := by
    have : C + D ≠ 0 := by exact_mod_cast hcd
    rw [show (C + D) / r * (C + D) = (C + D) ^ 2 / r by ring]; positivity
  have k2 : 0 < C ^ 2 - D ^ 2 := by linarith
  have e1 : b * (C + D : ℂ) = (((C + D) / r * (C + D) : ℝ) : ℂ) := by rw [hb]; push_cast; ring
  have e2 : (C : ℂ) ^ 2 + -(D : ℂ) ^ 2 = ((C ^ 2 - D ^ 2 : ℝ) : ℂ) := by push_cast; ring
  have k3 : (C : ℂ) * ComplexFunctions.sqrt (b * (C + D)) * (ComplexFunctions.sqrt ((C : ℂ) ^ 2 + -(D : ℂ) ^ 2))⁻¹ =
      b * ComplexFunctions.sqrt ((C + D : ℂ) * b⁻¹) * (ComplexFunctions.sqrt ((C / (C + D) : ℝ) : ℂ) *
        ComplexFunctions.sqrt ((C / (C - D) : ℝ) : ℂ)) := by
    rw [e1, e2, hr', complex_sqrt_ofReal k1.le, complex_sqrt_ofReal k2.le, complex_sqrt_ofReal r0.le,
      complex_sqrt_ofReal r1.le, complex_sqrt_ofReal r2.le, hb]
    exact_mod_cast r3
  have q1 : (b * (C + D : ℂ)) ∈ Complex.slitPlane := e1 ▸ ofReal_mem_slitPlane_of_pos k1
  have q2 : (C : ℂ) ^ 2 + -(D : ℂ) ^ 2 ∈ Complex.slitPlane := e2 ▸ ofReal_mem_slitPlane_of_pos k2
  have q3 := complex_sqrt_ne_zero q2
  refine ⟨?_, g4.congr_of_eventuallyEq (S.mono fun v hv => ?_)⟩
  · repeat' apply And.intro
    all_goals first
      | exact g3
      | exact g2
      | exact .inl hr
      | exact .inl q1
      | exact .inl q2
      | exact hC.1.mono fun v hv => .inl hv
      | exact hC.2.1.mono fun v hv => .inl hv
      | exact S.mono fun v hv => .inl hv.1.1
      | exact S.mono fun v hv => .inl hv.1.2
      | exact g1.mono fun v hv => hv.1
      | exact g1.mono fun v hv => hv.2
      | (simp [hcd, hcd', b0, d0, f0, qr, q3]; done)
      | exact S.mono fun v hv => .inl (complex_sqrt_ne_zero hv.1.1)
  · have l1 := (mem_slitPlane_and_sqrt_of_pos_mul r2 (u := 1 + ComplexFunctions.csc (e + f * v))
      (v := C * (1 + ComplexFunctions.csc (e + f * v)) * (C + -D : ℂ)⁻¹) (by push_cast; field_simp [hcd'']; try ring)
      hv.2.2.2.1).2
    have l2 := (mem_slitPlane_and_sqrt_of_pos_mul r1 (u := 1 + -ComplexFunctions.csc (e + f * v))
      (v := C * (1 + -ComplexFunctions.csc (e + f * v)) * (C + D : ℂ)⁻¹) (by push_cast; field_simp)
      hv.2.2.1).2
    dsimp only
    rw [l1, l2]
    linear_combination (2 * Complex.tan (e + f * v) * ComplexFunctions.sqrt (1 + ComplexFunctions.csc (e + f * v)) *
      ComplexFunctions.sqrt (1 + -ComplexFunctions.csc (e + f * v)) * (f⁻¹ * (D : ℂ)⁻¹) *
      Heads.complexEllipticPi ((C + D : ℂ) * (D : ℂ)⁻¹)
          (ComplexFunctions.arcsin (ComplexFunctions.sqrt (C + D * Complex.sin (e + f * v)) *
            (ComplexFunctions.sqrt (b * Complex.sin (e + f * v)))⁻¹ * (ComplexFunctions.sqrt ((C + D : ℂ) * b⁻¹))⁻¹))
          ((-D + -C : ℂ) * (C + -D : ℂ)⁻¹)) * k3

theorem rubi04_01_02_01Rule081SqrtOfLinearInSinOverSqrtOfLinearInSinClosedForm_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_01_02_01Rule081SqrtOfLinearInSinOverSqrtOfLinearInSinClosedForm.conditions rubi04_01_02_01Rule081SqrtOfLinearInSinOverSqrtOfLinearInSinClosedForm.body rubi04_01_02_01Rule081SqrtOfLinearInSinOverSqrtOfLinearInSinClosedForm.offCutComplex := by
  refine branchCutsAreThin_of_hasNonzeroDerivativeNear_or_mem_slitPlane fun env hcs t hF e he => ?_
  have K := PowerDerivativeLaws.complexWithHeads E
  simp [rubi04_01_02_01Rule081SqrtOfLinearInSinOverSqrtOfLinearInSinClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_two, K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex,
    intValue?_two_complex] at hcs hF
  generalize ha : env "a" = a, hb : env "b" = b, hc : env "c" = c, hd : env "d" = d, he' : env "e" = e',
    hf : env "f" = f at *
  obtain ⟨h1, h2, h3, h⟩ := hcs
  have a0 : a ≠ 0 := by simp_all
  have b0 : b ≠ 0 := by simp_all
  have f0 : f ≠ 0 := by simp_all
  have n0 : d ≠ 0 := by simp_all
  have hdet : b * c + -(a * d) ≠ 0 := h1
  have hab : a + b ≠ 0 := fun h => h2 (by linear_combination (a - b) * h)
  have hab' : a + -b ≠ 0 := fun h => h2 (by linear_combination (a + b) * h)
  have hcd : c + d ≠ 0 := fun h => h3 (by linear_combination (c - d) * h)
  have hcd' : c + -d ≠ 0 := fun h => h3 (by linear_combination (c + d) * h)
  have hk := sine_hasNonzeroDerivativeNear (e := e') f0
  have hA : ∀ᶠ v in 𝓝 t, a + b * Complex.sin (e' + f * v) ≠ 0 := by
    filter_upwards [hF.1.eventually_nhds] with s hs
    exact Complex.slitPlane_ne_zero ((((hk s).const_mul b0).const_add a).mem_slitPlane_of_sqrt_defined
      (.of_forall fun v => by fun_prop) hs)
  simp only [rubi04_01_02_01Rule081SqrtOfLinearInSinOverSqrtOfLinearInSinClosedForm, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl <;>
    refine ⟨hA.mono fun v hv => by
      simp [DefinedWithPowers, evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, ha, hb, hc, hd, he', hf, hv, hcd, hcd', n0], .inl ?_⟩
  · refine (((hk t).ratio (α := 1) (β := -1) (γ := a) (δ := b) (fun h => hab (by linear_combination -h))
      hA).const_mul (mul_ne_zero hdet (neg_ne_zero.2 (inv_ne_zero hcd)))).congr fun v => ?_
    simp [evalWithPowers, K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, ha, hb, hc, hd, he', hf]; ring
  · refine (((hk t).ratio (α := 1) (β := 1) (γ := a) (δ := b) (fun h => hab' (by linear_combination h))
      hA).const_mul (mul_ne_zero hdet (inv_ne_zero hcd'))).congr fun v => ?_
    simp [evalWithPowers, K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, ha, hb, hc, hd, he', hf]; ring
  · refine (((hk t).ratio (α := 1) (β := 0) (γ := a) (δ := b) (fun h => b0 (by linear_combination -h))
      hA).const_mul (mul_ne_zero hdet (neg_ne_zero.2 (inv_ne_zero n0)))).congr fun v => ?_
    simp [evalWithPowers, K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, ha, hb, hc, hd, he', hf]; ring

/-- RUBI 4.1.2.1 #78, over ℂ. -/
theorem rubi04_01_02_01Rule081SqrtOfLinearInSinOverSqrtOfLinearInSinClosedForm_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi04_01_02_01Rule081SqrtOfLinearInSinOverSqrtOfLinearInSinClosedForm.heads rubi04_01_02_01Rule081SqrtOfLinearInSinOverSqrtOfLinearInSinClosedForm .complex := by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_of_complex_antiderivative rfl rfl (by simp [rubi04_01_02_01Rule081SqrtOfLinearInSinOverSqrtOfLinearInSinClosedForm]) ellipticPi_allHeadsHaveMeaning_complex
    (fun E _ => rubi04_01_02_01Rule081SqrtOfLinearInSinOverSqrtOfLinearInSinClosedForm_branch_cuts_thin_complex E) fun E hE env hcs t hF hC => ?_
  have K := PowerDerivativeLaws.complexWithHeads E
  have hv : ∀ n φ m, E.head ⟨"rubi1", "EllipticPi"⟩ [n, φ, m] = _ :=
    fun n φ m => (ReadsPi.complex hE n φ m).1
  have hd : ∀ n φ m, E.headDefined ⟨"rubi1", "EllipticPi"⟩ [n, φ, m] ↔ _ :=
    fun n φ m => (ReadsPi.complex hE n φ m).2
  simp [rubi04_01_02_01Rule081SqrtOfLinearInSinOverSqrtOfLinearInSinClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hv, hd, K.pow_two,
    K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, intValue?_two_complex,
    intValue?_neg_one_complex] at hcs hF hC ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨h1, h2, h3, h⟩ := hcs
  have f0 : f ≠ 0 := by simp_all
  have n0 : d ≠ 0 := by simp_all
  have hdet : a * d + -(b * c) ≠ 0 := fun h => h1 (by linear_combination -h)
  have hab : a + b ≠ 0 := fun h => h2 (by linear_combination (a - b) * h)
  have hab' : a + -b ≠ 0 := fun h => h2 (by linear_combination (a + b) * h)
  have hcd : c + d ≠ 0 := fun h => h3 (by linear_combination (c - d) * h)
  have hcd' : c + -d ≠ 0 := fun h => h3 (by linear_combination (c + d) * h)
  have hr : (a + b) * (c + d)⁻¹ ∈ Complex.slitPlane := by
    refine mem_slitPlane_of_sqrt_ne_zero (h.1.1.2.imp_right fun h => ?_) h.1.2
    rcases h with h | h <;> simp [h]
  have qr := complex_sqrt_ne_zero hr
  have sq : ∀ u : ℂ, ComplexFunctions.sqrt u ^ 2 = u := fun u => by simp [ComplexFunctions.sqrt]
  have S : ∀ᶠ v in 𝓝 t, a + b * Complex.sin (e + f * v) ∈ Complex.slitPlane ∧
      c + d * Complex.sin (e + f * v) ∈ Complex.slitPlane ∧ Complex.cos (e + f * v) ≠ 0 := by
    filter_upwards [hF.1, hF.2.1, hF.2.2, hC.1, hC.2.1, hC.2.2] with v l1 l2 l3 l4 l5 l6
    have l3 := K.ne_zero_of_ne_zero_or_powDefined_neg_one l3
    refine ⟨l1.resolve_right fun h0 => Complex.slitPlane_ne_zero l4 (by simp [h0]),
      mem_slitPlane_of_sqrt_ne_zero l2 l3, fun h0 => ?_⟩
    have := Complex.sin_sq_add_cos_sq (e + f * v)
    refine mul_ne_zero (Complex.slitPlane_ne_zero l4) (Complex.slitPlane_ne_zero l5) ?_
    rw [h0] at this
    linear_combination -((a * d + -(b * c)) * (b * c + -(a * d)) * ((a + b * Complex.sin (e + f * v))⁻¹ *
      (c + d)⁻¹) * ((a + b * Complex.sin (e + f * v))⁻¹ * (c + -d)⁻¹)) * this
  have S0 := S.self_of_nhds
  have hk : HasDerivAt (fun v => Complex.sin (e + f * v)) (f * Complex.cos (e + f * t)) t := by
    simpa [mul_comm] using (((hasDerivAt_id t).const_mul f).const_add e).csin
  have hw : DifferentiableAt ℂ (fun v => ComplexFunctions.sqrt ((a + b) * (c + d)⁻¹) *
      ComplexFunctions.sqrt (c + d * Complex.sin (e + f * v)) * (ComplexFunctions.sqrt (a + b * Complex.sin (e + f * v)))⁻¹) t :=
    ((complex_sqrt_differentiable (u := fun v => c + d * Complex.sin (e + f * v)) S0.2.1
      (by fun_prop)).const_mul _).fun_mul ((complex_sqrt_differentiable
        (u := fun v => a + b * Complex.sin (e + f * v)) S0.1 (by fun_prop)).fun_inv
          (complex_sqrt_ne_zero S0.1))
  have hW : ∀ v, (ComplexFunctions.sqrt ((a + b) * (c + d)⁻¹) * ComplexFunctions.sqrt (c + d * Complex.sin (e + f * v)) *
      (ComplexFunctions.sqrt (a + b * Complex.sin (e + f * v)))⁻¹) ^ 2 =
      (a + b) * (c + d)⁻¹ * (c + d * Complex.sin (e + f * v)) * (a + b * Complex.sin (e + f * v))⁻¹ :=
    fun v => by rw [mul_pow, mul_pow, inv_pow, sq, sq, sq]
  have hN : ∀ v, a + b * Complex.sin (e + f * v) ≠ 0 → 1 - b * (c + d) * ((a + b)⁻¹ * d⁻¹) * ((a + b) *
      (c + d)⁻¹ * (c + d * Complex.sin (e + f * v)) * (a + b * Complex.sin (e + f * v))⁻¹) =
      (a * d + -(b * c)) * ((a + b * Complex.sin (e + f * v))⁻¹ * d⁻¹) := fun v hv => by
    field_simp; ring
  obtain ⟨p1, p2⟩ := hasDerivAt_ellipticPi_arcsin_sqrt_linear_ratio_complex (n := b * (c + d) * ((a + b)⁻¹ * d⁻¹)) (σ := 1)
    (c₁ := (2 * ((ComplexFunctions.sqrt ((a + b) * (c + d)⁻¹))⁻¹ * (f⁻¹ * d⁻¹))))
    (g := fun v => (Complex.cos (e + f * v))⁻¹) rfl hab hab' hcd hcd' hdet
    (mul_ne_zero two_ne_zero (mul_ne_zero (inv_ne_zero qr) (mul_ne_zero (inv_ne_zero f0) (inv_ne_zero n0))))
    hk (DifferentiableAt.fun_inv (by fun_prop) S0.2.2) (inv_ne_zero S0.2.2) hw hW (by
      filter_upwards [S, hC.1, hC.2.1, hC.2.2] with v l1 l2 l3 l4
      refine ⟨Complex.slitPlane_ne_zero l1.2.1, ?_, l2, l3, ?_⟩
      · have := Complex.sin_sq_add_cos_sq (e + f * v)
        have hc := l1.2.2
        field_simp
        linear_combination -this
      · rw [hN v (Complex.slitPlane_ne_zero l1.1)]; exact l4)
  have hw1 : ∀ᶠ v in 𝓝 t, 1 - (ComplexFunctions.sqrt ((a + b) * (c + d)⁻¹) *
      ComplexFunctions.sqrt (c + d * Complex.sin (e + f * v)) * (ComplexFunctions.sqrt (a + b * Complex.sin (e + f * v)))⁻¹) ^ 2 ∈
        Complex.slitPlane := by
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
      | exact hC.1.mono fun v hv => .inl hv
      | exact hC.2.1.mono fun v hv => .inl hv
      | exact S.mono fun v hv => .inl hv.1
      | exact S.mono fun v hv => .inl hv.2.1
      | (simp [hab, hab', hcd, hcd', n0]; done)
      | exact S.mono fun v hv => by
          simp [hab, hab', hcd, hcd', n0, f0, qr, hv.2.2, Complex.slitPlane_ne_zero hv.1,
            complex_sqrt_ne_zero hv.1, complex_sqrt_ne_zero hv.2.1]
  · have A0 := Complex.slitPlane_ne_zero S0.1
    have qA := complex_sqrt_ne_zero S0.1
    have qC := complex_sqrt_ne_zero S0.2.1
    have hc := S0.2.2
    skip
    rw [hN t A0]
    have e1 := sq (a + b * Complex.sin (e + f * t))
    have e2 := sq ((a + b) * (c + d)⁻¹)
    generalize ComplexFunctions.sqrt (a + b * Complex.sin (e + f * t)) = A at *
    generalize ComplexFunctions.sqrt (c + d * Complex.sin (e + f * t)) = Q at *
    generalize ComplexFunctions.sqrt ((a + b) * (c + d)⁻¹) = r at *
    rw [← e1, ← e2]
    have hD : b * c + -(a * d) = -(a * d + -(b * c)) := by ring
    try rw [hD]
    generalize a * d + -(b * c) = D at *
    field_simp

end OSR.Rubi
