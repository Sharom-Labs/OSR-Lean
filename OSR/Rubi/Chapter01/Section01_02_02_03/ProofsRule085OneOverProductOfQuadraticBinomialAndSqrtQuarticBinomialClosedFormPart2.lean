module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_03.StatedRule085
import OSR.FractionalPower.WithExt
import OSR.Rubi.Chapter01.Section01_02_02_03.ProofsRule085OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm -- shake: keep (proof discovery)
import OSR.Toolkit.EllipticPiComplex
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.SlitRoots

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.2.3: proofs (core v2 layout, docs/core-v2.md)

Results in `EllipticPi`, over ℂ, off the cuts of the result. -/

namespace OSR.Rubi
section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi01_02_02_03Rule085OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_02_02_03Rule085OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm.conditions rubi01_02_02_03Rule085OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm.body rubi01_02_02_03Rule085OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm.offCutComplex := by
  refine branchCutsAreThin_of_hasNonzeroDerivativeNear_or_mem_slitPlane fun env hcs t hF e he => ?_
  have K := PowerDerivativeLaws.complexWithHeads E
  have d0 : env "d" ≠ 0 := by
    have := hcs (.ne (.var "d") (.int 0)) (by simp [rubi01_02_02_03Rule085OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm])
    simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using this
  simp only [rubi01_02_02_03Rule085OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm, List.mem_cons, List.not_mem_nil, or_false] at he
  subst he
  refine ⟨.of_forall fun v => by
    simp [DefinedWithPowers, evalWithPowers, d0, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, intValue?_two_complex], ?_⟩
  by_cases e0 : env "e" = 0
  · refine .inr (.of_forall fun v => ?_)
    simp [evalWithPowers, e0, d0, K.pow_two, K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex]
  · exact .inl (quadratic_hasNonzeroDerivativeNear (A := 1) (B := env "e" * (env "d")⁻¹)
      (mul_ne_zero e0 (inv_ne_zero d0)) fun v => by
        simp [evalWithPowers, K.pow_two, K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex]; field_simp)

/-- RUBI 1.2.2.3 #98, over ℂ. -/
theorem rubi01_02_02_03Rule085OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_02_02_03Rule085OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm.heads rubi01_02_02_03Rule085OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm .complex := by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_of_complex_antiderivative rfl rfl (by simp [rubi01_02_02_03Rule085OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm]) ellipticPi_allHeadsHaveMeaning_complex
    (fun E _ => rubi01_02_02_03Rule085OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm_branch_cuts_thin_complex E) fun E hE env hcs t hF hC => ?_
  have K := PowerDerivativeLaws.complexWithHeads E
  have R := EllipticRadicandLaws.complex E
  have T := BranchCutPointLaws.complex E
  have hv : ∀ n φ m, E.head ⟨"rubi1", "EllipticPi"⟩ [n, φ, m] = _ :=
    fun n φ m => (ReadsPi.complex hE n φ m).1
  have hd : ∀ n φ m, E.headDefined ⟨"rubi1", "EllipticPi"⟩ [n, φ, m] ↔ _ :=
    fun n φ m => (ReadsPi.complex hE n φ m).2
  have p4 : ∀ u : ℂ, (PowerExtension.complexWithHeads E).pow u 4 = u ^ 4 := fun u => by
    simpa using K.pow_int u 4
  simp [rubi01_02_02_03Rule085OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hv, hd, K.pow_two, p4,
    K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, intValue?_two_complex,
    intValue?_neg_one_complex] at hcs hF hC ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨⟨⟨-, h1⟩, h2⟩, ⟨h3, h4⟩, d0⟩ := hcs
  obtain ⟨k, hk⟩ : ∃ k, -(c * a⁻¹) = k := ⟨_, rfl⟩
  have k0 : k ∈ Complex.slitPlane := hk ▸ mem_slitPlane_of_sqrt_ne_zero
    (h1.imp_right fun h => by rcases h with rfl | rfl <;> simp) h2
  have k1 : k ≠ 0 := Complex.slitPlane_ne_zero k0
  obtain ⟨A, A0, rfl⟩ := exists_real_pos_eq_of_im_eq_zero h3 h4
  have A1 : (A : ℂ) ≠ 0 := by exact_mod_cast A0.ne'
  have hr : (FieldInterpretation.complex.withHeadInterpretation E).rootDefined (k : ℂ) 2 :=
    ⟨intValue?_two_complex, .inl k0⟩
  obtain ⟨s, s0, -, -, -, s4, hs⟩ := R.exists_fourth_root_pow_eq_zpow (PowerAlgebraLaws.complex_with_heads E) hr k1
  have h5 := hs 1
  have h6 := R.defined (k : ℂ) 4⁻¹ hr k1
  simp only [Int.cast_one, one_mul, zpow_one] at h5
  have hk' := hk
  rw [hk, h5]
  have hc : c = -(s ^ 4 * A) := by rw [← s4, ← hk']; field_simp
  subst hc
  have q := complex_sqrt_ne_zero (ofReal_mem_slitPlane_of_pos A0)
  have e1 : ∀ v : ℂ, A + -(s ^ 4 * A) * v ^ 4 =
      A * ((1 - 1 * (s * v) ^ 2) * (1 + 1 * (s * v) ^ 2)) := fun v => by ring
  have h : ∀ᶠ v : ℂ in 𝓝 t, A + -(s ^ 4 * A) * v ^ 4 ∈ Complex.slitPlane := by
    filter_upwards [hF.1.2, hF.2] with v l1 l2
    exact mem_slitPlane_of_sqrt_ne_zero l1 (right_ne_zero_of_mul
      (K.ne_zero_of_ne_zero_or_powDefined_neg_one (l2.imp_left fun h => mul_ne_zero h.1 h.2)))
  have hm : ∀ v : ℂ, A + -(s ^ 4 * A) * v ^ 4 ∈ Complex.slitPlane →
      1 - 1 * (s * v) ^ 2 ∈ Complex.slitPlane ∧ 1 + 1 * (s * v) ^ 2 ∈ Complex.slitPlane ∧
        ComplexFunctions.sqrt (A + -(s ^ 4 * A) * v ^ 4) =
          ComplexFunctions.sqrt A * (ComplexFunctions.sqrt (1 - 1 * (s * v) ^ 2) * ComplexFunctions.sqrt (1 + 1 * (s * v) ^ 2)) := by
    intro v hv
    obtain ⟨l1, l2⟩ := mem_slitPlane_and_sqrt_of_pos_mul A0 (e1 v) hv
    obtain ⟨m1, m2, m3⟩ := T.mul 1 1 ((s * v) ^ 2) R.one_pos R.one_pos
      ⟨⟨intValue?_two_complex, .inl l1⟩, Complex.slitPlane_ne_zero l1⟩
    exact ⟨m1.1.2.resolve_right m1.2, m2.1.2.resolve_right m2.2, by rw [l2]; congr 1⟩
  have hw : HasDerivAt (fun v => s * v) s t := by
    simpa using (hasDerivAt_id t).const_mul s
  have e3 : ∀ v : ℂ, 1 - -(e * ((s ^ 2)⁻¹ * d⁻¹)) * (s * v) ^ 2 = (d + e * v ^ 2) * d⁻¹ := fun v => by
    field_simp; ring
  have hs' : ∀ᶠ v : ℂ in 𝓝 t, 1 - (s * v) ^ 2 ∈ Complex.slitPlane ∧
      1 - -1 * (s * v) ^ 2 ∈ Complex.slitPlane ∧
      1 - -(e * ((s ^ 2)⁻¹ * d⁻¹)) * (s * v) ^ 2 ∈ Complex.slitPlane := by
    filter_upwards [h, hC] with v l1 l2
    obtain ⟨m1, m2, -⟩ := hm v l1
    exact ⟨by simpa using m1, by simpa using m2, by rw [e3]; exact l2⟩
  obtain ⟨p1, p2⟩ := hasDerivAt_ellipticPi_arcsin_complex hs' hw
  have hd : ((∃ n, intValue? (4⁻¹ : ℂ) = some n ∧ (n < 0 → ¬-(s ^ 4 * (A : ℂ)) = 0 ∧ ¬(A : ℂ) = 0)) ∨
      (PowerExtension.complexWithHeads E).powDefined (k : ℂ) 4⁻¹) := .inr h6
  refine ⟨⟨⟨⟨.inl (ofReal_mem_slitPlane_of_pos A0), .inl A1, by simpa using hd⟩, .inl ⟨⟨d0, q⟩, s0⟩⟩,
    ⟨⟨⟨.inl A1, by simpa using hd⟩, .inl ⟨d0, s0⟩⟩, ⟨.inl A1, by simpa using hd⟩, hs'.mono fun v h => h.1⟩, p1⟩,
    (p2.const_mul _).congr_deriv ?_⟩
  obtain ⟨m1, m2, m3⟩ := hm t h.self_of_nhds
  rw [m3, e3]
  have r1 := complex_sqrt_ne_zero m1
  have r2 := complex_sqrt_ne_zero m2
  have r3 : d + e * t ^ 2 ≠ 0 := left_ne_zero_of_mul (Complex.slitPlane_ne_zero hC.self_of_nhds)
  simp only [neg_mul, one_mul, sub_neg_eq_add] at r1 r2 ⊢
  field_simp

end
end OSR.Rubi
