module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_07.StatedRules013To016AndUnreleasedRules031To032
import OSR.FractionalPower.WithExt
import OSR.Rubi.Chapter01.Section01_02_02_07.ProofsRules013To015AndUnreleasedRules031To032 -- shake: keep (proof discovery)
import OSR.Toolkit.EllipticPiComplex
import OSR.Toolkit.EllipticPiQuartic
import OSR.Toolkit.EllipticRoot

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.2.7: proofs (core v2 layout, docs/core-v2.md)

Rules #13 to #16 of the release, over ℂ: results in `EllipticPi`, off the cuts of the result. -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi01_02_02_07Rule013QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedForm_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_02_02_07Rule013QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedForm.conditions rubi01_02_02_07Rule013QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedForm.body rubi01_02_02_07Rule013QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedForm.offCutComplex := by
  refine branchCutsAreThin_of_punctured_hasNonzeroDerivativeNear_or_mem_slitPlane fun env hcs t => ?_
  have K := PowerDerivativeLaws.complexWithHeads E
  have p4 : ∀ u : ℂ, (PowerExtension.complexWithHeads E).pow u 4 = u ^ 4 := fun u => by simpa using K.pow_int u 4
  simp [rubi01_02_02_07Rule013QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_two, K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex,
    intValue?_two_complex] at hcs
  generalize hA : env "A" = A, hB : env "B" = B, ha : env "a" = a, hb : env "b" = b, hc : env "c" = c, hd : env "d" = d, he' : env "e" = e' at *
  obtain ⟨-, -, -, -, A0, B0, d0, e0, a0, -, -, -⟩ := hcs
  filter_upwards [eventually_quartic_radicands_avoid_cuts (b := b) (c := c) A0 B0 a0 d0 e0 t] with s hs e he
  obtain ⟨h1, h2, h3, h4, h5⟩ := hs
  simp only [rubi01_02_02_07Rule013QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedForm, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl <;>
    refine ⟨h1.mono fun v hv => ?_, ?_⟩
  any_goals
    simp [DefinedWithPowers, evalWithPowers, K.pow_two, p4, K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, intValue?_two_complex,
      hA, hB, ha, hb, hc, hd, he', A0, a0, d0, e0, hv.1, hv.2]
    done
  · refine .inl (h2.congr fun v => ?_)
    simp [evalWithPowers, K.pow_two, K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, hA, hB, ha, hb, hc, hd, he']
  · refine h3.imp (fun h => h.congr fun v => ?_) fun h => h.mono fun v hv => ?_
    · simp [evalWithPowers, K.pow_two, p4, K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, hA, hB, ha, hb, hc, hd, he']
      try ring
    · convert hv using 1
      simp [evalWithPowers, K.pow_two, p4, K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, hA, hB, ha, hb, hc, hd, he']
      try ring
  · refine h4.imp (fun h => h.congr fun v => ?_) fun h => h.mono fun v hv => ?_
    · simp [evalWithPowers, K.pow_two, p4, K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, hA, hB, ha, hb, hc, hd, he']
      try ring
    · convert hv using 1
      simp [evalWithPowers, K.pow_two, p4, K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, hA, hB, ha, hb, hc, hd, he']
      try ring
  · refine h5.imp (fun h => h.congr fun v => ?_) fun h => h.mono fun v hv => ?_
    · simp [evalWithPowers, K.pow_two, p4, K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, hA, hB, ha, hb, hc, hd, he']
      try ring
    · convert hv using 1
      simp [evalWithPowers, K.pow_two, p4, K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, hA, hB, ha, hb, hc, hd, he']
      try ring

/-- RUBI 1.2.2.7 #13, over ℂ. -/
theorem rubi01_02_02_07Rule013QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedForm_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_02_02_07Rule013QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedForm.heads rubi01_02_02_07Rule013QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedForm .complex := by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_of_complex_antiderivative rfl rfl (by simp [rubi01_02_02_07Rule013QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedForm]) ellipticPi_allHeadsHaveMeaning_complex
    (fun E _ => rubi01_02_02_07Rule013QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedForm_branch_cuts_thin_complex E) fun E hE env hcs t hF hC => ?_
  have K := PowerDerivativeLaws.complexWithHeads E
  have hv : ∀ n φ m, E.head ⟨"rubi1", "EllipticPi"⟩ [n, φ, m] = _ :=
    fun n φ m => (ReadsPi.complex hE n φ m).1
  have hd : ∀ n φ m, E.headDefined ⟨"rubi1", "EllipticPi"⟩ [n, φ, m] ↔ _ :=
    fun n φ m => (ReadsPi.complex hE n φ m).2
  have p4 : ∀ u : ℂ, (PowerExtension.complexWithHeads E).pow u 4 = u ^ 4 := fun u => by simpa using K.pow_int u 4
  simp [rubi01_02_02_07Rule013QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hv, hd, K.pow_two, p4,
    K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, intValue?_two_complex,
    intValue?_neg_one_complex] at hcs hF hC ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨hcd, hc, ⟨⟨-, u1⟩, u2⟩, ⟨⟨-, u3⟩, u4⟩, A0, B0, d0, e0, a0, -, c0, hbA⟩ := hcs
  have hBA := mem_slitPlane_of_sqrt_ne_zero (u1.imp_right fun h => by rcases h with h | h <;> simp [h]) u2
  have hP := mem_slitPlane_of_sqrt_ne_zero u3 u4
  have sq : ∀ u : ℂ, ComplexFunctions.sqrt u ^ 2 = u := fun u => by simp [ComplexFunctions.sqrt]
  have qP := complex_sqrt_ne_zero hP
  have qB := complex_sqrt_ne_zero hBA
  have hnm : c * d ^ 2 + -(b * d * e) + a * e ^ 2 ≠ 0 := fun h => Complex.slitPlane_ne_zero hP (by
    field_simp; linear_combination h)
  have hbA : b * A + 2 * a * B ≠ 0 := hbA
  have hS : ∀ᶠ v in 𝓝 t, a + b * v ^ 2 + c * v ^ 4 ∈ Complex.slitPlane := by
    filter_upwards [hF.1.2, hC.2.1] with v l1 l2
    exact l1.resolve_right (left_ne_zero_of_mul (Complex.slitPlane_ne_zero l2))
  have hM : ∀ v : ℂ, (a + b * v ^ 2 + c * v ^ 4) * (((1 + B * A⁻¹ * v ^ 2) ^ 2)⁻¹ * a⁻¹) =
      (a + b * v ^ 2 + c * v ^ 4) * (a * (1 + B * A⁻¹ * v ^ 2) ^ 2)⁻¹ := fun v => by
    rw [mul_inv, mul_comm a⁻¹]
  have hC3 := hC.2.2.1.self_of_nhds
  have hC4 : (d + e * t ^ 2) * (a * e + c * d * t ^ 2) * (d * e * (a + b * t ^ 2 + c * t ^ 4))⁻¹ ∈ Complex.slitPlane := by
    convert hC.2.2.2.self_of_nhds using 1; simp only [mul_inv]; ring
  have hy := hC.2.2.2.and hS |>.mono fun v hv => (hasDerivAt_arctan_mul_div_sqrt_quartic (t := v) (a := a) (b := b) (c := c) (d := d) (e := e)
    (S := fun v => a + b * v ^ 2 + c * v ^ 4) (fun v => by ring) d0 e0 (p := ComplexFunctions.sqrt (-b + c * d * e⁻¹ + a * e * d⁻¹)) (by rw [sq]) hv.2
      (by convert hv.1 using 1; simp only [mul_inv]; ring))
  obtain ⟨g1, g2, g3⟩ := hasDerivAt_ellipticPi_quartic_complex_in_elliptic_pi_quartic (A := A) (B := B) (a := a) (b := b) (c := c) (d := d) (e := e)
    (S := fun v => a + b * v ^ 2 + c * v ^ 4) (M := fun v => (a + b * v ^ 2 + c * v ^ 4) * (((1 + B * A⁻¹ * v ^ 2) ^ 2)⁻¹ * a⁻¹))
    (n := -((e + -(d * (B * A⁻¹))) ^ 2 * ((B * A⁻¹)⁻¹ * (e⁻¹ * (d⁻¹ * 4⁻¹))))) (m := 2⁻¹ + -(b * ((B * A⁻¹)⁻¹ * (a⁻¹ * 4⁻¹))))
    (p := ComplexFunctions.sqrt (-b + c * d * e⁻¹ + a * e * d⁻¹)) (fun v => by ring) hc A0 B0 a0 d0 e0 qP hcd hbA hnm
    (by field_simp; try ring) (by field_simp) hM (by
      filter_upwards [hC.1, hS, hC.2.1, hC.2.2.1] with v l1 l2 l3 l4
      exact ⟨l1, l2, by exact l3, by convert l4 using 1; simp only [mul_inv]; ring⟩) hy.self_of_nhds.2
  simp only [sq (B * A⁻¹)]
  refine ⟨?_, (g3.congr_deriv (by rw [mul_inv]; ring)).congr_of_eventuallyEq (.of_forall fun v => ?_)⟩
  · have hQ : ∀ᶠ v : ℂ in 𝓝 t, 1 + B * A⁻¹ * v ^ 2 ≠ 0 := hC.1.mono fun v hv => Complex.slitPlane_ne_zero hv
    repeat' apply And.intro
    all_goals first
      | exact g2
      | exact hF.1.1
      | exact .inl hBA
      | exact .inl hP
      | exact hS.mono fun v hv => .inl hv
      | exact hS.mono fun v hv => .inl (complex_sqrt_ne_zero hv)
      | exact g1
      | exact hy.mono fun v hv => hv.1
      | exact hC.2.1.mono fun v hv => .inl hv
      | exact hQ.mono fun v hv => .inl ⟨a0, hv⟩
      | (simp [A0, B0, a0, d0, e0, qP, qB]; done)
      | exact hS.mono fun v hv => .inl ⟨by simp [A0, d0, e0, qB], complex_sqrt_ne_zero hv⟩
  · ring

theorem rubi01_02_02_07Rule014QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_02_02_07Rule014QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm.conditions rubi01_02_02_07Rule014QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm.body rubi01_02_02_07Rule014QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm.offCutComplex := by
  refine branchCutsAreThin_of_punctured_hasNonzeroDerivativeNear_or_mem_slitPlane fun env hcs t => ?_
  have K := PowerDerivativeLaws.complexWithHeads E
  have p4 : ∀ u : ℂ, (PowerExtension.complexWithHeads E).pow u 4 = u ^ 4 := fun u => by simpa using K.pow_int u 4
  simp [rubi01_02_02_07Rule014QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_two, K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex,
    intValue?_two_complex] at hcs
  generalize hA : env "A" = A, hB : env "B" = B, ha : env "a" = a, hc : env "c" = c, hd : env "d" = d, he' : env "e" = e' at *
  obtain ⟨-, -, -, -, A0, B0, d0, e0, a0, -⟩ := hcs
  filter_upwards [eventually_quartic_radicands_avoid_cuts (b := 0) (c := c) A0 B0 a0 d0 e0 t] with s hs e he
  obtain ⟨h1, h2, h3, h4, h5⟩ := hs
  simp only [zero_mul, add_zero] at h1 h3 h5
  simp only [rubi01_02_02_07Rule014QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl <;>
    refine ⟨h1.mono fun v hv => ?_, ?_⟩
  any_goals
    simp [DefinedWithPowers, evalWithPowers, K.pow_two, p4, K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, intValue?_two_complex,
      hA, hB, ha, hc, hd, he', A0, a0, d0, e0, hv.1, hv.2]
    done
  · refine .inl (h2.congr fun v => ?_)
    simp [evalWithPowers, K.pow_two, K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, hA, hB, ha, hc, hd, he']
  · refine h3.imp (fun h => h.congr fun v => ?_) fun h => h.mono fun v hv => ?_
    · simp [evalWithPowers, K.pow_two, p4, K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, hA, hB, ha, hc, hd, he']
      try ring
    · convert hv using 1
      simp [evalWithPowers, K.pow_two, p4, K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, hA, hB, ha, hc, hd, he']
      try ring
  · refine h4.imp (fun h => h.congr fun v => ?_) fun h => h.mono fun v hv => ?_
    · simp [evalWithPowers, K.pow_two, p4, K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, hA, hB, ha, hc, hd, he']
      try ring
    · convert hv using 1
      simp [evalWithPowers, K.pow_two, p4, K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, hA, hB, ha, hc, hd, he']
      try ring
  · refine h5.imp (fun h => h.congr fun v => ?_) fun h => h.mono fun v hv => ?_
    · simp [evalWithPowers, K.pow_two, p4, K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, hA, hB, ha, hc, hd, he']
      try ring
    · convert hv using 1
      simp [evalWithPowers, K.pow_two, p4, K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, hA, hB, ha, hc, hd, he']
      try ring

/-- RUBI 1.2.2.7 #14, over ℂ. -/
theorem rubi01_02_02_07Rule014QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_02_02_07Rule014QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm.heads rubi01_02_02_07Rule014QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm .complex := by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_of_complex_antiderivative rfl rfl (by simp [rubi01_02_02_07Rule014QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm]) ellipticPi_allHeadsHaveMeaning_complex
    (fun E _ => rubi01_02_02_07Rule014QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm_branch_cuts_thin_complex E) fun E hE env hcs t hF hC => ?_
  have K := PowerDerivativeLaws.complexWithHeads E
  have hv : ∀ n φ m, E.head ⟨"rubi1", "EllipticPi"⟩ [n, φ, m] = _ :=
    fun n φ m => (ReadsPi.complex hE n φ m).1
  have hd : ∀ n φ m, E.headDefined ⟨"rubi1", "EllipticPi"⟩ [n, φ, m] ↔ _ :=
    fun n φ m => (ReadsPi.complex hE n φ m).2
  have p4 : ∀ u : ℂ, (PowerExtension.complexWithHeads E).pow u 4 = u ^ 4 := fun u => by simpa using K.pow_int u 4
  simp [rubi01_02_02_07Rule014QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hv, hd, K.pow_two, p4,
    K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, intValue?_two_complex,
    intValue?_neg_one_complex] at hcs hF hC ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨hcd, hc, ⟨⟨-, u1⟩, u2⟩, ⟨⟨-, u3⟩, u4⟩, A0, B0, d0, e0, a0, c0⟩ := hcs
  have hBA := mem_slitPlane_of_sqrt_ne_zero (u1.imp_right fun h => by rcases h with h | h <;> simp [h]) u2
  have hP := mem_slitPlane_of_sqrt_ne_zero u3 u4
  have sq : ∀ u : ℂ, ComplexFunctions.sqrt u ^ 2 = u := fun u => by simp [ComplexFunctions.sqrt]
  have qP := complex_sqrt_ne_zero hP
  have qB := complex_sqrt_ne_zero hBA
  have hnm : c * d ^ 2 + -(0 * d * e) + a * e ^ 2 ≠ 0 := fun h => Complex.slitPlane_ne_zero hP (by
    field_simp; linear_combination h)
  have hbA : (0 : ℂ) * A + 2 * a * B ≠ 0 := by simp [a0, B0]
  have hS : ∀ᶠ v in 𝓝 t, a + c * v ^ 4 ∈ Complex.slitPlane := by
    filter_upwards [hF.1.2, hC.2.1] with v l1 l2
    exact l1.resolve_right (left_ne_zero_of_mul (Complex.slitPlane_ne_zero l2))
  have hM : ∀ v : ℂ, (a + c * v ^ 4) * (((1 + B * A⁻¹ * v ^ 2) ^ 2)⁻¹ * a⁻¹) =
      (a + c * v ^ 4) * (a * (1 + B * A⁻¹ * v ^ 2) ^ 2)⁻¹ := fun v => by
    rw [mul_inv, mul_comm a⁻¹]
  have hC3 := hC.2.2.1.self_of_nhds
  have hC4 : (d + e * t ^ 2) * (a * e + c * d * t ^ 2) * (d * e * (a + c * t ^ 4))⁻¹ ∈ Complex.slitPlane := by
    convert hC.2.2.2.self_of_nhds using 1; simp only [mul_inv]; ring
  have hy := hC.2.2.2.and hS |>.mono fun v hv => (hasDerivAt_arctan_mul_div_sqrt_quartic (t := v) (a := a) (b := 0) (c := c) (d := d) (e := e)
    (S := fun v => a + c * v ^ 4) (fun v => by ring) d0 e0 (p := ComplexFunctions.sqrt (c * d * e⁻¹ + a * e * d⁻¹)) (by rw [sq]; ring) hv.2
      (by convert hv.1 using 1; simp only [mul_inv]; ring))
  obtain ⟨g1, g2, g3⟩ := hasDerivAt_ellipticPi_quartic_complex_in_elliptic_pi_quartic (A := A) (B := B) (a := a) (b := 0) (c := c) (d := d) (e := e)
    (S := fun v => a + c * v ^ 4) (M := fun v => (a + c * v ^ 4) * (((1 + B * A⁻¹ * v ^ 2) ^ 2)⁻¹ * a⁻¹))
    (n := -((e + -(d * (B * A⁻¹))) ^ 2 * ((B * A⁻¹)⁻¹ * (e⁻¹ * (d⁻¹ * 4⁻¹))))) (m := 2⁻¹)
    (p := ComplexFunctions.sqrt (c * d * e⁻¹ + a * e * d⁻¹)) (fun v => by ring) hc A0 B0 a0 d0 e0 qP hcd hbA hnm
    (by field_simp; try ring) (by ring) hM (by
      filter_upwards [hC.1, hS, hC.2.1, hC.2.2.1] with v l1 l2 l3 l4
      exact ⟨l1, l2, by exact l3, by convert l4 using 1; simp only [mul_inv]; ring⟩) hy.self_of_nhds.2
  simp only [sq (B * A⁻¹)]
  refine ⟨?_, (g3.congr_deriv (by rw [mul_inv]; ring)).congr_of_eventuallyEq (.of_forall fun v => ?_)⟩
  · have hQ : ∀ᶠ v : ℂ in 𝓝 t, 1 + B * A⁻¹ * v ^ 2 ≠ 0 := hC.1.mono fun v hv => Complex.slitPlane_ne_zero hv
    repeat' apply And.intro
    all_goals first
      | exact g2
      | exact hF.1.1
      | exact .inl hBA
      | exact .inl hP
      | exact hS.mono fun v hv => .inl hv
      | exact hS.mono fun v hv => .inl (complex_sqrt_ne_zero hv)
      | exact g1
      | exact hy.mono fun v hv => hv.1
      | exact hC.2.1.mono fun v hv => .inl hv
      | exact hQ.mono fun v hv => .inl ⟨a0, hv⟩
      | (simp [A0, B0, a0, d0, e0, qP, qB]; done)
      | exact hS.mono fun v hv => .inl ⟨by simp [A0, d0, e0, qB], complex_sqrt_ne_zero hv⟩
  · ring

theorem rubi01_02_02_07Rule015QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedForm_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_02_02_07Rule015QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedForm.conditions rubi01_02_02_07Rule015QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedForm.body rubi01_02_02_07Rule015QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedForm.offCutComplex := by
  refine branchCutsAreThin_of_punctured_hasNonzeroDerivativeNear_or_mem_slitPlane fun env hcs t => ?_
  have K := PowerDerivativeLaws.complexWithHeads E
  have p4 : ∀ u : ℂ, (PowerExtension.complexWithHeads E).pow u 4 = u ^ 4 := fun u => by simpa using K.pow_int u 4
  simp [rubi01_02_02_07Rule015QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_two, K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex,
    intValue?_two_complex] at hcs
  generalize hA : env "A" = A, hB : env "B" = B, ha : env "a" = a, hb : env "b" = b, hc : env "c" = c, hd : env "d" = d, he' : env "e" = e' at *
  obtain ⟨-, -, -, -, A0, B0, d0, e0, a0, -, -, -⟩ := hcs
  filter_upwards [eventually_quartic_radicands_avoid_cuts (b := b) (c := c) A0 B0 a0 d0 e0 t] with s hs e he
  obtain ⟨h1, h2, h3, h4, h5⟩ := hs
  simp only [rubi01_02_02_07Rule015QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedForm, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl <;>
    refine ⟨h1.mono fun v hv => ?_, ?_⟩
  any_goals
    simp [DefinedWithPowers, evalWithPowers, K.pow_two, p4, K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, intValue?_two_complex,
      hA, hB, ha, hb, hc, hd, he', A0, a0, d0, e0, hv.1, hv.2]
    done
  · refine .inl (h2.congr fun v => ?_)
    simp [evalWithPowers, K.pow_two, K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, hA, hB, ha, hb, hc, hd, he']
  · refine h3.imp (fun h => h.congr fun v => ?_) fun h => h.mono fun v hv => ?_
    · simp [evalWithPowers, K.pow_two, p4, K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, hA, hB, ha, hb, hc, hd, he']
      try ring
    · convert hv using 1
      simp [evalWithPowers, K.pow_two, p4, K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, hA, hB, ha, hb, hc, hd, he']
      try ring
  · refine h4.imp (fun h => h.congr fun v => ?_) fun h => h.mono fun v hv => ?_
    · simp [evalWithPowers, K.pow_two, p4, K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, hA, hB, ha, hb, hc, hd, he']
      try ring
    · convert hv using 1
      simp [evalWithPowers, K.pow_two, p4, K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, hA, hB, ha, hb, hc, hd, he']
      try ring
  · refine h5.imp (fun h => h.congr fun v => ?_) fun h => h.mono fun v hv => ?_
    · simp [evalWithPowers, K.pow_two, p4, K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, hA, hB, ha, hb, hc, hd, he']
      try ring
    · convert hv using 1
      simp [evalWithPowers, K.pow_two, p4, K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, hA, hB, ha, hb, hc, hd, he']
      try ring

/-- RUBI 1.2.2.7 #15, over ℂ. -/
theorem rubi01_02_02_07Rule015QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedForm_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_02_02_07Rule015QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedForm.heads rubi01_02_02_07Rule015QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedForm .complex := by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_of_complex_antiderivative rfl rfl (by simp [rubi01_02_02_07Rule015QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedForm]) ellipticPi_allHeadsHaveMeaning_complex
    (fun E _ => rubi01_02_02_07Rule015QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedForm_branch_cuts_thin_complex E) fun E hE env hcs t hF hC => ?_
  have K := PowerDerivativeLaws.complexWithHeads E
  have hv : ∀ n φ m, E.head ⟨"rubi1", "EllipticPi"⟩ [n, φ, m] = _ :=
    fun n φ m => (ReadsPi.complex hE n φ m).1
  have hd : ∀ n φ m, E.headDefined ⟨"rubi1", "EllipticPi"⟩ [n, φ, m] ↔ _ :=
    fun n φ m => (ReadsPi.complex hE n φ m).2
  have p4 : ∀ u : ℂ, (PowerExtension.complexWithHeads E).pow u 4 = u ^ 4 := fun u => by simpa using K.pow_int u 4
  simp [rubi01_02_02_07Rule015QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hv, hd, K.pow_two, p4,
    K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, intValue?_two_complex,
    intValue?_neg_one_complex] at hcs hF hC ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨hcd, hc, ⟨⟨-, u1⟩, u2⟩, ⟨⟨-, u3⟩, u4⟩, A0, B0, d0, e0, a0, -, c0, hbA⟩ := hcs
  have hBA := mem_slitPlane_of_sqrt_ne_zero (u1.imp_right fun h => by rcases h with h | h <;> simp [h]) u2
  have hP := mem_slitPlane_of_sqrt_ne_zero u3 u4
  have sq : ∀ u : ℂ, ComplexFunctions.sqrt u ^ 2 = u := fun u => by simp [ComplexFunctions.sqrt]
  have qP := complex_sqrt_ne_zero hP
  have qB := complex_sqrt_ne_zero hBA
  have hnm : c * d ^ 2 + -(b * d * e) + a * e ^ 2 ≠ 0 := fun h => Complex.slitPlane_ne_zero hP (by
    field_simp; linear_combination -h)
  have hbA : b * A + 2 * a * B ≠ 0 := hbA
  have hS : ∀ᶠ v in 𝓝 t, a + b * v ^ 2 + c * v ^ 4 ∈ Complex.slitPlane := by
    filter_upwards [hF.1.2, hC.2.1] with v l1 l2
    exact l1.resolve_right (left_ne_zero_of_mul (Complex.slitPlane_ne_zero l2))
  have hM : ∀ v : ℂ, (a + b * v ^ 2 + c * v ^ 4) * (((1 + B * A⁻¹ * v ^ 2) ^ 2)⁻¹ * a⁻¹) =
      (a + b * v ^ 2 + c * v ^ 4) * (a * (1 + B * A⁻¹ * v ^ 2) ^ 2)⁻¹ := fun v => by
    rw [mul_inv, mul_comm a⁻¹]
  have hC3 := hC.2.2.1.self_of_nhds
  have hC4 : (d + e * t ^ 2) * (a * e + c * d * t ^ 2) * (d * e * (a + b * t ^ 2 + c * t ^ 4))⁻¹ ∈ Complex.slitPlane := by
    convert hC.2.2.2.self_of_nhds using 1; simp only [mul_inv]; ring
  have hy := hC.2.2.2.and hS |>.mono fun v hv => (hasDerivAt_arctanh_linear_div_sqrt_quartic (t := v) (a := a) (b := b) (c := c) (d := d) (e := e)
    (S := fun v => a + b * v ^ 2 + c * v ^ 4) (fun v => by ring) d0 e0 (p := ComplexFunctions.sqrt (b + -(c * d * e⁻¹) + -(a * e * d⁻¹))) (by rw [sq]) hv.2
      (by convert hv.1 using 1; simp only [mul_inv]; ring))
  obtain ⟨g1, g2, g3⟩ := hasDerivAt_ellipticPi_quartic_complex_in_elliptic_pi_quartic (A := A) (B := B) (a := a) (b := b) (c := c) (d := d) (e := e)
    (S := fun v => a + b * v ^ 2 + c * v ^ 4) (M := fun v => (a + b * v ^ 2 + c * v ^ 4) * (((1 + B * A⁻¹ * v ^ 2) ^ 2)⁻¹ * a⁻¹))
    (n := -((e + -(d * (B * A⁻¹))) ^ 2 * ((B * A⁻¹)⁻¹ * (e⁻¹ * (d⁻¹ * 4⁻¹))))) (m := 2⁻¹ + -(b * ((B * A⁻¹)⁻¹ * (a⁻¹ * 4⁻¹))))
    (p := ComplexFunctions.sqrt (b + -(c * d * e⁻¹) + -(a * e * d⁻¹))) (fun v => by ring) hc A0 B0 a0 d0 e0 qP hcd hbA hnm
    (by field_simp; try ring) (by field_simp) hM (by
      filter_upwards [hC.1, hS, hC.2.1, hC.2.2.1] with v l1 l2 l3 l4
      exact ⟨l1, l2, by exact l3, by convert l4 using 1; simp only [mul_inv]; ring⟩) hy.self_of_nhds.2
  simp only [sq (B * A⁻¹)]
  refine ⟨?_, (g3.congr_deriv (by rw [mul_inv]; ring)).congr_of_eventuallyEq (.of_forall fun v => ?_)⟩
  · have hQ : ∀ᶠ v : ℂ in 𝓝 t, 1 + B * A⁻¹ * v ^ 2 ≠ 0 := hC.1.mono fun v hv => Complex.slitPlane_ne_zero hv
    repeat' apply And.intro
    all_goals first
      | exact g2
      | exact hF.1.1
      | exact .inl hBA
      | exact .inl hP
      | exact hS.mono fun v hv => .inl hv
      | exact hS.mono fun v hv => .inl (complex_sqrt_ne_zero hv)
      | exact g1
      | exact hy.mono fun v hv => hv.1.1
      | exact hy.mono fun v hv => hv.1.2
      | exact hy.mono fun v hv => hv.1
      | exact hC.2.1.mono fun v hv => .inl hv
      | exact hQ.mono fun v hv => .inl ⟨a0, hv⟩
      | (simp [A0, B0, a0, d0, e0, qP, qB]; done)
      | exact hS.mono fun v hv => .inl ⟨by simp [A0, d0, e0, qB], complex_sqrt_ne_zero hv⟩
  · ring

theorem rubi01_02_02_07Rule016QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_02_02_07Rule016QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm.conditions rubi01_02_02_07Rule016QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm.body rubi01_02_02_07Rule016QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm.offCutComplex := by
  refine branchCutsAreThin_of_punctured_hasNonzeroDerivativeNear_or_mem_slitPlane fun env hcs t => ?_
  have K := PowerDerivativeLaws.complexWithHeads E
  have p4 : ∀ u : ℂ, (PowerExtension.complexWithHeads E).pow u 4 = u ^ 4 := fun u => by simpa using K.pow_int u 4
  simp [rubi01_02_02_07Rule016QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_two, K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex,
    intValue?_two_complex] at hcs
  generalize hA : env "A" = A, hB : env "B" = B, ha : env "a" = a, hc : env "c" = c, hd : env "d" = d, he' : env "e" = e' at *
  obtain ⟨-, -, -, -, A0, B0, d0, e0, a0, -⟩ := hcs
  filter_upwards [eventually_quartic_radicands_avoid_cuts (b := 0) (c := c) A0 B0 a0 d0 e0 t] with s hs e he
  obtain ⟨h1, h2, h3, h4, h5⟩ := hs
  simp only [zero_mul, add_zero] at h1 h3 h5
  simp only [rubi01_02_02_07Rule016QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl <;>
    refine ⟨h1.mono fun v hv => ?_, ?_⟩
  any_goals
    simp [DefinedWithPowers, evalWithPowers, K.pow_two, p4, K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, intValue?_two_complex,
      hA, hB, ha, hc, hd, he', A0, a0, d0, e0, hv.1, hv.2]
    done
  · refine .inl (h2.congr fun v => ?_)
    simp [evalWithPowers, K.pow_two, K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, hA, hB, ha, hc, hd, he']
  · refine h3.imp (fun h => h.congr fun v => ?_) fun h => h.mono fun v hv => ?_
    · simp [evalWithPowers, K.pow_two, p4, K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, hA, hB, ha, hc, hd, he']
      try ring
    · convert hv using 1
      simp [evalWithPowers, K.pow_two, p4, K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, hA, hB, ha, hc, hd, he']
      try ring
  · refine h4.imp (fun h => h.congr fun v => ?_) fun h => h.mono fun v hv => ?_
    · simp [evalWithPowers, K.pow_two, p4, K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, hA, hB, ha, hc, hd, he']
      try ring
    · convert hv using 1
      simp [evalWithPowers, K.pow_two, p4, K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, hA, hB, ha, hc, hd, he']
      try ring
  · refine h5.imp (fun h => h.congr fun v => ?_) fun h => h.mono fun v hv => ?_
    · simp [evalWithPowers, K.pow_two, p4, K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, hA, hB, ha, hc, hd, he']
      try ring
    · convert hv using 1
      simp [evalWithPowers, K.pow_two, p4, K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, hA, hB, ha, hc, hd, he']
      try ring

/-- RUBI 1.2.2.7 #16, over ℂ. -/
theorem rubi01_02_02_07Rule016QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_02_02_07Rule016QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm.heads rubi01_02_02_07Rule016QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm .complex := by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_of_complex_antiderivative rfl rfl (by simp [rubi01_02_02_07Rule016QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm]) ellipticPi_allHeadsHaveMeaning_complex
    (fun E _ => rubi01_02_02_07Rule016QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm_branch_cuts_thin_complex E) fun E hE env hcs t hF hC => ?_
  have K := PowerDerivativeLaws.complexWithHeads E
  have hv : ∀ n φ m, E.head ⟨"rubi1", "EllipticPi"⟩ [n, φ, m] = _ :=
    fun n φ m => (ReadsPi.complex hE n φ m).1
  have hd : ∀ n φ m, E.headDefined ⟨"rubi1", "EllipticPi"⟩ [n, φ, m] ↔ _ :=
    fun n φ m => (ReadsPi.complex hE n φ m).2
  have p4 : ∀ u : ℂ, (PowerExtension.complexWithHeads E).pow u 4 = u ^ 4 := fun u => by simpa using K.pow_int u 4
  simp [rubi01_02_02_07Rule016QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hv, hd, K.pow_two, p4,
    K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, intValue?_two_complex,
    intValue?_neg_one_complex] at hcs hF hC ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨hcd, hc, ⟨⟨-, u1⟩, u2⟩, ⟨⟨-, u3⟩, u4⟩, A0, B0, d0, e0, a0, c0⟩ := hcs
  have hBA := mem_slitPlane_of_sqrt_ne_zero (u1.imp_right fun h => by rcases h with h | h <;> simp [h]) u2
  have hP := mem_slitPlane_of_sqrt_ne_zero u3 u4
  have sq : ∀ u : ℂ, ComplexFunctions.sqrt u ^ 2 = u := fun u => by simp [ComplexFunctions.sqrt]
  have qP := complex_sqrt_ne_zero hP
  have qB := complex_sqrt_ne_zero hBA
  have hnm : c * d ^ 2 + -(0 * d * e) + a * e ^ 2 ≠ 0 := fun h => Complex.slitPlane_ne_zero hP (by
    field_simp; linear_combination -h)
  have hbA : (0 : ℂ) * A + 2 * a * B ≠ 0 := by simp [a0, B0]
  have hS : ∀ᶠ v in 𝓝 t, a + c * v ^ 4 ∈ Complex.slitPlane := by
    filter_upwards [hF.1.2, hC.2.1] with v l1 l2
    exact l1.resolve_right (left_ne_zero_of_mul (Complex.slitPlane_ne_zero l2))
  have hM : ∀ v : ℂ, (a + c * v ^ 4) * (((1 + B * A⁻¹ * v ^ 2) ^ 2)⁻¹ * a⁻¹) =
      (a + c * v ^ 4) * (a * (1 + B * A⁻¹ * v ^ 2) ^ 2)⁻¹ := fun v => by
    rw [mul_inv, mul_comm a⁻¹]
  have hC3 := hC.2.2.1.self_of_nhds
  have hC4 : (d + e * t ^ 2) * (a * e + c * d * t ^ 2) * (d * e * (a + c * t ^ 4))⁻¹ ∈ Complex.slitPlane := by
    convert hC.2.2.2.self_of_nhds using 1; simp only [mul_inv]; ring
  have hy := hC.2.2.2.and hS |>.mono fun v hv => (hasDerivAt_arctanh_linear_div_sqrt_quartic (t := v) (a := a) (b := 0) (c := c) (d := d) (e := e)
    (S := fun v => a + c * v ^ 4) (fun v => by ring) d0 e0 (p := ComplexFunctions.sqrt (-(c * d * e⁻¹) + -(a * e * d⁻¹))) (by rw [sq]; ring) hv.2
      (by convert hv.1 using 1; simp only [mul_inv]; ring))
  obtain ⟨g1, g2, g3⟩ := hasDerivAt_ellipticPi_quartic_complex_in_elliptic_pi_quartic (A := A) (B := B) (a := a) (b := 0) (c := c) (d := d) (e := e)
    (S := fun v => a + c * v ^ 4) (M := fun v => (a + c * v ^ 4) * (((1 + B * A⁻¹ * v ^ 2) ^ 2)⁻¹ * a⁻¹))
    (n := -((e + -(d * (B * A⁻¹))) ^ 2 * ((B * A⁻¹)⁻¹ * (e⁻¹ * (d⁻¹ * 4⁻¹))))) (m := 2⁻¹)
    (p := ComplexFunctions.sqrt (-(c * d * e⁻¹) + -(a * e * d⁻¹))) (fun v => by ring) hc A0 B0 a0 d0 e0 qP hcd hbA hnm
    (by field_simp; try ring) (by ring) hM (by
      filter_upwards [hC.1, hS, hC.2.1, hC.2.2.1] with v l1 l2 l3 l4
      exact ⟨l1, l2, by exact l3, by convert l4 using 1; simp only [mul_inv]; ring⟩) hy.self_of_nhds.2
  simp only [sq (B * A⁻¹)]
  refine ⟨?_, (g3.congr_deriv (by rw [mul_inv]; ring)).congr_of_eventuallyEq (.of_forall fun v => ?_)⟩
  · have hQ : ∀ᶠ v : ℂ in 𝓝 t, 1 + B * A⁻¹ * v ^ 2 ≠ 0 := hC.1.mono fun v hv => Complex.slitPlane_ne_zero hv
    repeat' apply And.intro
    all_goals first
      | exact g2
      | exact hF.1.1
      | exact .inl hBA
      | exact .inl hP
      | exact hS.mono fun v hv => .inl hv
      | exact hS.mono fun v hv => .inl (complex_sqrt_ne_zero hv)
      | exact g1
      | exact hy.mono fun v hv => hv.1.1
      | exact hy.mono fun v hv => hv.1.2
      | exact hy.mono fun v hv => hv.1
      | exact hC.2.1.mono fun v hv => .inl hv
      | exact hQ.mono fun v hv => .inl ⟨a0, hv⟩
      | (simp [A0, B0, a0, d0, e0, qP, qB]; done)
      | exact hS.mono fun v hv => .inl ⟨by simp [A0, d0, e0, qB], complex_sqrt_ne_zero hv⟩
  · ring

end OSR.Rubi
