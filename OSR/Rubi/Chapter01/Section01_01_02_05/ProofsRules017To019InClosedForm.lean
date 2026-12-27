module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_05.StatedRules017To019
import OSR.FractionalPower.WithExt
import OSR.Rubi.Chapter01.Section01_01_02_05.ProofsRule017OneOverProductOfQuadraticBinomialAndTwoSqrtsOfQuadraticBinomialClosedForm -- shake: keep (proof discovery)
import OSR.Rubi.Stated.Common
import OSR.Toolkit.EllipticPiComplex
import OSR.Toolkit.EllipticRoot

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.5: proofs (core v2 layout, docs/core-v2.md)

Results in `EllipticPi`, over ℂ, off the cuts of the result. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

theorem rubi01_01_02_05Rule017OneOverProductOfQuadraticBinomialAndTwoSqrtsOfQuadraticBinomialClosedForm_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_01_02_05Rule017OneOverProductOfQuadraticBinomialAndTwoSqrtsOfQuadraticBinomialClosedForm.conditions rubi01_01_02_05Rule017OneOverProductOfQuadraticBinomialAndTwoSqrtsOfQuadraticBinomialClosedForm.body rubi01_01_02_05Rule017OneOverProductOfQuadraticBinomialAndTwoSqrtsOfQuadraticBinomialClosedForm.offCutComplex := by
  refine branchCutsAreThin_of_hasNonzeroDerivativeNear_or_mem_slitPlane fun env hcs t _ e he => ?_
  obtain rfl := List.mem_singleton.1 he
  simp [rubi01_01_02_05Rule017OneOverProductOfQuadraticBinomialAndTwoSqrtsOfQuadraticBinomialClosedForm, ConditionHoldsWithPowers, evalWithPowers] at hcs
  have a0 : env "a" ≠ 0 := hcs.2.2.2.2.2
  refine ⟨.of_forall fun v => by simp [DefinedWithPowers, evalWithPowers, a0], ?_⟩
  simp only [evalWithPowers, Function.update_self, ne_eq, String.reduceEq, not_false_eq_true,
    Function.update_of_ne, (PowerDerivativeLaws.complexWithHeads E).pow_two, (PowerDerivativeLaws.complexWithHeads E).pow_neg_one,
    Int.cast_ofNat, Int.cast_neg, Int.cast_one]
  by_cases b0 : env "b" = 0
  · exact .inr (.of_forall fun v => by simp [b0, a0])
  · exact .inl (quadratic_hasNonzeroDerivativeNear (A := 1) (mul_ne_zero b0 (inv_ne_zero a0)) fun v => by field_simp)

/-- RUBI 1.1.3.5 #17, over ℂ. -/
theorem rubi01_01_02_05Rule017OneOverProductOfQuadraticBinomialAndTwoSqrtsOfQuadraticBinomialClosedForm_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_01_02_05Rule017OneOverProductOfQuadraticBinomialAndTwoSqrtsOfQuadraticBinomialClosedForm.heads rubi01_01_02_05Rule017OneOverProductOfQuadraticBinomialAndTwoSqrtsOfQuadraticBinomialClosedForm .complex := by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_of_complex_antiderivative rfl rfl (by simp [rubi01_01_02_05Rule017OneOverProductOfQuadraticBinomialAndTwoSqrtsOfQuadraticBinomialClosedForm]) ellipticPi_allHeadsHaveMeaning_complex
    (fun E _ => rubi01_01_02_05Rule017OneOverProductOfQuadraticBinomialAndTwoSqrtsOfQuadraticBinomialClosedForm_branch_cuts_thin_complex E) fun E hE env hcs t hF hC => ?_
  have K := PowerDerivativeLaws.complexWithHeads E
  have hv : ∀ n φ m, E.head ⟨"rubi1", "EllipticPi"⟩ [n, φ, m] = _ :=
    fun n φ m => (ReadsPi.complex hE n φ m).1
  have hd : ∀ n φ m, E.headDefined ⟨"rubi1", "EllipticPi"⟩ [n, φ, m] ↔ _ :=
    fun n φ m => (ReadsPi.complex hE n φ m).2
  simp [rubi01_01_02_05Rule017OneOverProductOfQuadraticBinomialAndTwoSqrtsOfQuadraticBinomialClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hv, hd, K.pow_two,
    K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, intValue?_two_complex,
    intValue?_neg_one_complex] at hcs hF hC ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨⟨⟨-, h1⟩, h2⟩, ⟨h3, h4⟩, ⟨h5, h6⟩, a0⟩ := hcs
  obtain ⟨k, hk⟩ : ∃ k, -(d * c⁻¹) = k := ⟨_, rfl⟩
  have k0 : k ∈ Complex.slitPlane := hk ▸ mem_slitPlane_of_sqrt_ne_zero
    (h1.imp_right fun h => by rcases h with rfl | rfl <;> simp) h2
  have k1 : k ≠ 0 := Complex.slitPlane_ne_zero k0
  obtain ⟨C, C0, rfl⟩ := exists_real_pos_eq_of_im_eq_zero h3 h4
  obtain ⟨D, D0, rfl⟩ := exists_real_pos_eq_of_im_eq_zero h5 h6
  have C1 : (C : ℂ) ≠ 0 := by exact_mod_cast C0.ne'
  have D1 : (D : ℂ) ≠ 0 := by exact_mod_cast D0.ne'
  obtain rfl : d = -(k * C) := by rw [← hk]; field_simp
  rw [show -(-(k * C : ℂ) * (C : ℂ)⁻¹) = k by field_simp] at *
  have q2 : ComplexFunctions.sqrt (k : ℂ) ^ 2 = k := by simp [ComplexFunctions.sqrt]
  have q0 := complex_sqrt_ne_zero k0
  obtain ⟨⟨g1, g2⟩, g3⟩ := hF
  have e1 : ∀ v : ℂ, C + -(k * C) * v ^ 2 = C * (1 - (ComplexFunctions.sqrt k * v) ^ 2) := fun v => by
    rw [mul_pow, q2]; ring
  have e2 : ∀ v : ℂ, D + f * v ^ 2 =
      D * (1 - C * f * ((D : ℂ)⁻¹ * (-(k * C : ℂ))⁻¹) * (ComplexFunctions.sqrt k * v) ^ 2) := fun v => by
    rw [mul_pow, q2]; field_simp; ring
  have e3 : ∀ v : ℂ, 1 - b * C * ((-(k * C : ℂ))⁻¹ * a⁻¹) * (ComplexFunctions.sqrt k * v) ^ 2 =
      (a + b * v ^ 2) * a⁻¹ := fun v => by
    rw [mul_pow, q2]; field_simp; ring
  have h : ∀ᶠ v : ℂ in 𝓝 t, C + -(k * C) * v ^ 2 ∈ Complex.slitPlane ∧ D + f * v ^ 2 ∈ Complex.slitPlane := by
    filter_upwards [g1, g2, g3] with v l1 l2 l3
    have l4 := K.ne_zero_of_ne_zero_or_powDefined_neg_one (l3.imp_left fun h => mul_ne_zero (mul_ne_zero h.1.1 h.1.2) h.2)
    exact ⟨mem_slitPlane_of_sqrt_ne_zero l1 (right_ne_zero_of_mul (left_ne_zero_of_mul l4)),
      mem_slitPlane_of_sqrt_ne_zero l2 (right_ne_zero_of_mul l4)⟩
  have hw : HasDerivAt (fun v => ComplexFunctions.sqrt (k : ℂ) * v) (ComplexFunctions.sqrt k) t := by
    simpa using (hasDerivAt_id t).const_mul (ComplexFunctions.sqrt (k : ℂ))
  have hs : ∀ᶠ v : ℂ in 𝓝 t, 1 - (ComplexFunctions.sqrt k * v) ^ 2 ∈ Complex.slitPlane ∧
      1 - C * f * ((D : ℂ)⁻¹ * (-(k * C : ℂ))⁻¹) * (ComplexFunctions.sqrt k * v) ^ 2 ∈ Complex.slitPlane ∧
      1 - b * C * ((-(k * C : ℂ))⁻¹ * a⁻¹) * (ComplexFunctions.sqrt k * v) ^ 2 ∈ Complex.slitPlane := by
    filter_upwards [h, hC] with v l1 l2
    exact ⟨(mem_slitPlane_and_sqrt_of_pos_mul C0 (e1 v) l1.1).1, (mem_slitPlane_and_sqrt_of_pos_mul D0 (e2 v) l1.2).1, by rw [e3]; exact l2⟩
  obtain ⟨p1, p2⟩ := hasDerivAt_ellipticPi_arcsin_complex hs hw
  have c1 := complex_sqrt_ne_zero (ofReal_mem_slitPlane_of_pos C0)
  have c2 := complex_sqrt_ne_zero (ofReal_mem_slitPlane_of_pos D0)
  have d1 : -(k * C : ℂ) ≠ 0 := neg_ne_zero.2 (mul_ne_zero k1 C1)
  refine ⟨⟨⟨⟨⟨.inl (ofReal_mem_slitPlane_of_pos C0), .inl (ofReal_mem_slitPlane_of_pos D0)⟩, .inl C1, .inl k0⟩,
      .inl ⟨⟨⟨a0, c1⟩, c2⟩, q0⟩⟩, ⟨.inl ⟨a0, d1⟩, ⟨⟨.inl C1, .inl k0⟩, hs.mono fun v h => h.1⟩,
      .inl ⟨d1, D1⟩⟩, p1⟩, (p2.const_mul _).congr_deriv ?_⟩
  have h0 := h.self_of_nhds
  have s0 := hs.self_of_nhds
  rw [(mem_slitPlane_and_sqrt_of_pos_mul C0 (e1 t) h0.1).2, (mem_slitPlane_and_sqrt_of_pos_mul D0 (e2 t) h0.2).2, e3]
  have r1 := complex_sqrt_ne_zero s0.1
  have r2 := complex_sqrt_ne_zero s0.2.1
  have r3 : a + b * t ^ 2 ≠ 0 := left_ne_zero_of_mul (Complex.slitPlane_ne_zero hC.self_of_nhds)
  field_simp

theorem rubi01_01_02_05Rule019ThreeQuadraticBinomialPowersClosedForm_radicand_ratio_eq {c e f k v : ℂ} (hc : c ≠ 0) (he : e ≠ 0) (hk : k ≠ 0) (hv : 1 + k * v ^ 2 ≠ 0) :
    c * (e + f * v ^ 2) * ((c * (1 + k * v ^ 2))⁻¹ * e⁻¹) =
      1 - (1 + -(c * f * (e⁻¹ * (k * c)⁻¹))) * (k * v ^ 2 / (1 + k * v ^ 2)) := by
  have h : k * v ^ 2 = (1 + k * v ^ 2) - 1 := by ring
  have h2 : f * v ^ 2 = f * k⁻¹ * ((1 + k * v ^ 2) - 1) := by field_simp; ring
  rw [h2]
  generalize 1 + k * v ^ 2 = q at *
  rw [h]; field_simp; ring

theorem rubi01_01_02_05Rule019ThreeQuadraticBinomialPowersClosedForm_constant_factor_sq_eq {c e a k P Q q z x y : ℂ} (hc : c ≠ 0) (he : e ≠ 0) (hk : k ≠ 0) (ha : a ≠ 0) (hP : P ≠ 0) (hQ : Q ≠ 0)
    (hq : q ^ 2 = k) (hz : z ^ 2 = P) (hy : y ^ 2 = Q) (hx : x ^ 2 = c * Q * (P⁻¹ * e⁻¹)) :
    (c * y * (x⁻¹ * (z⁻¹ * (q⁻¹ * (e⁻¹ * a⁻¹))))) ^ 2 = c / (k * e * a ^ 2) := by
  simp only [mul_pow, inv_pow, hq, hz, hy, hx]
  field_simp

theorem rubi01_01_02_05Rule019ThreeQuadraticBinomialPowersClosedForm_constant_factor_mul_derivative_eq {c e a P Q N q z x y D : ℂ} (hc : c ≠ 0) (he : e ≠ 0) (ha : a ≠ 0) (hP : P ≠ 0) (hQ : Q ≠ 0)
    (hN : N ≠ 0) (hq0 : q ≠ 0) (hz : z ^ 2 = P) (hy : y ^ 2 = Q) (hx : x ^ 2 = c * Q * (P⁻¹ * e⁻¹)) (hD : D = P / c) :
    c * y * (x⁻¹ * (z⁻¹ * (q⁻¹ * (e⁻¹ * a⁻¹)))) * ((c * N * (P⁻¹ * a⁻¹) * x)⁻¹ * (D⁻¹ * q)) = z * (N * y)⁻¹ := by
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz; exact hP hz.symm
  have hy0 : y ≠ 0 := by rintro rfl; simp at hy; exact hQ hy.symm
  have hx0 : x ≠ 0 := by rintro rfl; simp at hx; simp_all
  have : c * y * (x⁻¹ * (z⁻¹ * (q⁻¹ * (e⁻¹ * a⁻¹)))) * ((c * N * (P⁻¹ * a⁻¹) * x)⁻¹ * (D⁻¹ * q))
     = c * y * z⁻¹ * e⁻¹ * N⁻¹ * (x ^ 2)⁻¹ := by
    rw [hD]; field_simp
  rw [this, hx, ← hz, ← hy]; field_simp

theorem rubi01_01_02_05Rule019ThreeQuadraticBinomialPowersClosedForm_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_01_02_05Rule019ThreeQuadraticBinomialPowersClosedForm.conditions rubi01_01_02_05Rule019ThreeQuadraticBinomialPowersClosedForm.body rubi01_01_02_05Rule019ThreeQuadraticBinomialPowersClosedForm.offCutComplex := by
  refine branchCutsAreThin_of_hasNonzeroDerivativeNear_or_mem_slitPlane fun env hcs t hF e he => ?_
  have K := PowerDerivativeLaws.complexWithHeads E
  simp [rubi01_01_02_05Rule019ThreeQuadraticBinomialPowersClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_two, K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex,
    intValue?_two_complex, intValue?_neg_one_complex] at hcs hF
  simp only [rubi01_01_02_05Rule019ThreeQuadraticBinomialPowersClosedForm, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain ⟨-, c0, d0, a0, b0, e0, f0⟩ := hcs
  have h := (eventually_quadratic_mem_slitPlane c0 d0 hF.1).mono fun v hv => Complex.slitPlane_ne_zero hv
  rcases he with rfl | rfl | rfl
  · refine ⟨.of_forall fun v => by simp [DefinedWithPowers, evalWithPowers, c0], .inl (quadratic_hasNonzeroDerivativeNear (A := 1)
      (mul_ne_zero d0 (inv_ne_zero c0)) fun v => by simp [evalWithPowers, K.pow_two, K.pow_neg_one])⟩
  · exact ⟨h.mono fun v hv => by simp [DefinedWithPowers, evalWithPowers, a0, hv, K.pow_two, K.pow_neg_one],
      quadratic_ratio_varies_or_mem_slitPlane (q := env "b") c0 a0 h fun v => by simp [evalWithPowers, K.pow_two, K.pow_neg_one]⟩
  · exact ⟨h.mono fun v hv => by simp [DefinedWithPowers, evalWithPowers, e0, hv, K.pow_two, K.pow_neg_one],
      quadratic_ratio_varies_or_mem_slitPlane (q := env "f") c0 e0 h fun v => by simp [evalWithPowers, K.pow_two, K.pow_neg_one]⟩

/-- RUBI 1.1.3.5 #19, over ℂ. -/
theorem rubi01_01_02_05Rule019ThreeQuadraticBinomialPowersClosedForm_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_01_02_05Rule019ThreeQuadraticBinomialPowersClosedForm.heads rubi01_01_02_05Rule019ThreeQuadraticBinomialPowersClosedForm .complex := by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_of_complex_antiderivative rfl rfl (by simp [rubi01_01_02_05Rule019ThreeQuadraticBinomialPowersClosedForm]) ellipticPi_allHeadsHaveMeaning_complex
    (fun E _ => rubi01_01_02_05Rule019ThreeQuadraticBinomialPowersClosedForm_branch_cuts_thin_complex E) fun E hE env hcs t hF hC => ?_
  have K := PowerDerivativeLaws.complexWithHeads E
  have hv : ∀ n φ m, E.head ⟨"rubi1", "EllipticPi"⟩ [n, φ, m] = _ :=
    fun n φ m => (ReadsPi.complex hE n φ m).1
  have hd : ∀ n φ m, E.headDefined ⟨"rubi1", "EllipticPi"⟩ [n, φ, m] ↔ _ :=
    fun n φ m => (ReadsPi.complex hE n φ m).2
  simp [rubi01_01_02_05Rule019ThreeQuadraticBinomialPowersClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hv, hd, K.pow_two,
    K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, intValue?_two_complex,
    intValue?_neg_one_complex] at hcs hF hC ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨⟨⟨-, h1⟩, h2⟩, c0, d0, a0, b0, e0, f0⟩ := hcs
  obtain ⟨k, hk⟩ : ∃ k, d * c⁻¹ = k := ⟨_, rfl⟩
  have k0 : k ∈ Complex.slitPlane := hk ▸ mem_slitPlane_of_sqrt_ne_zero
    (h1.imp_right fun h => by rcases h with rfl | rfl <;> simp) h2
  have k1 : k ≠ 0 := Complex.slitPlane_ne_zero k0
  obtain rfl : d = k * c := by rw [← hk]; field_simp
  rw [hk] at *
  have q2 : ComplexFunctions.sqrt (k : ℂ) ^ 2 = k := by simp [ComplexFunctions.sqrt]
  have q0 := complex_sqrt_ne_zero k0
  obtain ⟨g1, g2, g3⟩ := hF
  obtain ⟨g4, g5, g6⟩ := hC
  have hw : HasDerivAt (fun v => ComplexFunctions.sqrt (k : ℂ) * v) (ComplexFunctions.sqrt k) t := by
    simpa using (hasDerivAt_id t).const_mul (ComplexFunctions.sqrt (k : ℂ))
  have hP := eventually_quadratic_mem_slitPlane c0 d0 g1
  have hQ : ∀ᶠ v : ℂ in 𝓝 t, e + f * v ^ 2 ∈ Complex.slitPlane := by
    filter_upwards [g2, g3] with v l1 l2
    exact mem_slitPlane_of_sqrt_ne_zero l1 (right_ne_zero_of_mul
      (K.ne_zero_of_ne_zero_or_powDefined_neg_one (l2.imp_left fun h => mul_ne_zero h.1 h.2)))
  have e1 : ∀ v : ℂ, 1 + (ComplexFunctions.sqrt k * v) ^ 2 = 1 + k * v ^ 2 := fun v => by rw [mul_pow, q2]
  have e2 : ∀ v : ℂ, c + k * c * v ^ 2 = c * (1 + k * v ^ 2) := fun v => by ring
  have hs : ∀ᶠ v : ℂ in 𝓝 t, 1 + (ComplexFunctions.sqrt k * v) ^ 2 ∈ Complex.slitPlane ∧
      c * (e + f * v ^ 2) * ((c + k * c * v ^ 2)⁻¹ * e⁻¹) ∈ Complex.slitPlane ∧
      c * (a + b * v ^ 2) * ((c + k * c * v ^ 2)⁻¹ * a⁻¹) ∈ Complex.slitPlane := by
    filter_upwards [g4, g5, g6] with v l1 l2 l3
    exact ⟨by rw [e1]; rwa [mul_inv_cancel_right₀ c0] at l1, l3, l2⟩
  obtain ⟨p1, p2⟩ := hasDerivAt_ellipticPi_arctan_complex (m := 1 + -(c * f * (e⁻¹ * (k * c)⁻¹)))
    (n := 1 + -(b * c * ((k * c)⁻¹ * a⁻¹))) hs
    (fun v hv => by rw [e1] at hv ⊢; rw [mul_pow, q2, e2]; exact rubi01_01_02_05Rule019ThreeQuadraticBinomialPowersClosedForm_radicand_ratio_eq c0 e0 k1 hv)
    (fun v hv => by
      rw [e1] at hv ⊢
      rw [mul_pow, q2, e2, mul_comm b c, mul_comm (k * c : ℂ)⁻¹]
      exact rubi01_01_02_05Rule019ThreeQuadraticBinomialPowersClosedForm_radicand_ratio_eq c0 a0 k1 hv) hw
  have sq : ∀ u : ℂ, ComplexFunctions.sqrt u ^ 2 = u := fun u => by simp [ComplexFunctions.sqrt]
  have hK : ∀ v : ℂ, c + k * c * v ^ 2 ∈ Complex.slitPlane → e + f * v ^ 2 ∈ Complex.slitPlane →
      (c * ComplexFunctions.sqrt (e + f * v ^ 2) * ((ComplexFunctions.sqrt (c * (e + f * v ^ 2) * ((c + k * c * v ^ 2)⁻¹ * e⁻¹)))⁻¹ *
        ((ComplexFunctions.sqrt (c + k * c * v ^ 2))⁻¹ * ((ComplexFunctions.sqrt k)⁻¹ * (e⁻¹ * a⁻¹))))) ^ 2 = c / (k * e * a ^ 2) := by
    exact fun v l1 l2 => rubi01_01_02_05Rule019ThreeQuadraticBinomialPowersClosedForm_constant_factor_sq_eq c0 e0 k1 a0 (Complex.slitPlane_ne_zero l1)
      (Complex.slitPlane_ne_zero l2) q2 (sq _) (sq _) (sq _)
  have p0 := hP.self_of_nhds
  have p3 := hQ.self_of_nhds
  obtain ⟨s1, s2, s3⟩ := hs.self_of_nhds
  have r0 := complex_sqrt_ne_zero p0
  have r1 := complex_sqrt_ne_zero p3
  have r2 := complex_sqrt_ne_zero s2
  refine ⟨?_, (hasDerivAt_mul_of_sq_eventually_const ?_ ((hP.and hQ).mono fun v hv => hK v hv.1 hv.2) ?_ p2).congr_deriv ?_⟩
  · refine ⟨⟨hQ.mono fun _ h => .inl h, ⟨⟨⟨.inl c0, .inl k0⟩, hP.mono fun _ h => .inl h⟩,
      hP.mono fun _ h => .inl ⟨e0, Complex.slitPlane_ne_zero h⟩, hs.mono fun _ h => .inl h.2.1⟩,
      (hP.and hs).mono fun v hv => .inl ⟨⟨⟨⟨a0, e0⟩, q0⟩, complex_sqrt_ne_zero hv.1⟩,
        complex_sqrt_ne_zero hv.2.2.1⟩⟩, ⟨.inl ⟨a0, d0⟩, ⟨⟨.inl c0, .inl k0⟩, hs.mono fun v hv => ?_⟩,
        .inl ⟨d0, e0⟩⟩, p1⟩
    simpa using hv.1
  · have hu : DifferentiableAt ℂ (fun v : ℂ => e + f * v ^ 2) t := by fun_prop
    have hv : DifferentiableAt ℂ (fun v : ℂ => c + k * c * v ^ 2) t := by fun_prop
    exact ((complex_sqrt_differentiable (u := fun v : ℂ => e + f * v ^ 2) p3 hu).const_mul c).fun_mul
      (((complex_sqrt_differentiable (u := fun v : ℂ => c * (e + f * v ^ 2) * ((c + k * c * v ^ 2)⁻¹ * e⁻¹)) s2 ((hu.const_mul c).fun_mul
        ((hv.fun_inv (Complex.slitPlane_ne_zero p0)).mul_const _))).fun_inv r2).fun_mul
        (((complex_sqrt_differentiable (u := fun v : ℂ => c + k * c * v ^ 2) p0 hv).fun_inv r0).mul_const _))
  · simp [c0, r0, r1, r2, q0, e0, a0]
  · have hA : a + b * t ^ 2 ≠ 0 := fun h => Complex.slitPlane_ne_zero s3 (by simp [h])
    exact (rubi01_01_02_05Rule019ThreeQuadraticBinomialPowersClosedForm_constant_factor_mul_derivative_eq c0 e0 a0 (Complex.slitPlane_ne_zero p0) (Complex.slitPlane_ne_zero p3) hA q0
      (sq _) (sq _) (sq _) ((e1 t).trans (by rw [e2]; field_simp))).trans
        (by rw [mul_inv_rev])

end

end OSR.Rubi
