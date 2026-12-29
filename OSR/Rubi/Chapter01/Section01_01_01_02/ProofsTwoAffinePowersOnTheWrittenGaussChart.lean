module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_01_02.StatedRules044To049AndVersion4_16Rules030To031
public import OSR.Toolkit.Hypergeometric2F1Calc
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.BinomialClosedFormsOffCut
import OSR.Toolkit.EllipticPiComplex

@[expose] public section
noncomputable section

/-! # Gauss primitives on the written affine chart

The sign of the normalized slope is unnecessary on the chart where the
written Gauss argument is off its cut.
-/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
  {F : 𝕜 → 𝕜 → 𝕜 → 𝕜 → 𝕜} {Off : 𝕜 → Prop}

/-- One minus the Gauss argument of the two-affine-power formula. -/
def twoAffinePowersGaussBase : Expr :=
  .app2 .add (.int 1) (.app2 .mul
    (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))
    (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c"))
      (.app2 .mul (.int (-1)) (.app2 .mul (.var "a") (.var "d")))) (.int (-1))))

/-- Keep the written affine factors and interpret Gauss off its cut. -/
def rubi01_01_01_02Rule048TwoLinearPowersClosedFormOnWrittenGaussChart : CalculusRule := { rubi01_01_01_02Rule048TwoLinearPowersClosedFormNondegenerate with
  id := "integration.rubi01_01_01_02Rule048TwoLinearPowersClosedFormOnWrittenGaussChart"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n.m:48"
  offCutReal := [twoAffinePowersGaussBase]
  offCutComplex := [twoAffinePowersGaussBase]
  conditions := [.nint (.var "m"),
    .int (.var "n"),
    .ne (.var "b") (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "a") (.var "d")))) (.int 0)] }


/-- The original Gauss head. -/
noncomputable def rubi01_01_01_02Rule048TwoLinearPowersClosedFormOnWrittenGaussChart.heads : List HeadSemantics := rubi01_01_01_02Rule048TwoLinearPowersClosedFormNondegenerate.heads

/-- Keep the written affine factors and interpret Gauss off its cut. -/
def rubi01_01_01_02Version4_16Rule030TwoLinearPowersClosedFormOnWrittenGaussChart : CalculusRule := { rubi01_01_01_02Version4_16Rule030TwoLinearPowersClosedFormNondegenerate with
  id := "integration.rubi01_01_01_02Version4_16Rule030TwoLinearPowersClosedFormOnWrittenGaussChart"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n:30"
  offCutReal := [twoAffinePowersGaussBase]
  offCutComplex := [twoAffinePowersGaussBase]
  conditions := [.nint (.var "m"),
    .int (.var "n"),
    .ne (.var "b") (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "a") (.var "d")))) (.int 0)] }


/-- The original Gauss head. -/
noncomputable def rubi01_01_01_02Version4_16Rule030TwoLinearPowersClosedFormOnWrittenGaussChart.heads : List HeadSemantics := rubi01_01_01_02Version4_16Rule030TwoLinearPowersClosedFormNondegenerate.heads

theorem rubi01_01_01_02Rule048TwoLinearPowersClosedFormOnWrittenGaussChart_at_point [CharZero 𝕜] (K : PowerDerivativeLaws I P) (H : Hypergeometric2F1DerivativeLaws I P F Off) (env : String → 𝕜)
    (hcs : ∀ c ∈ rubi01_01_01_02Rule048TwoLinearPowersClosedFormOnWrittenGaussChart.conditions, ConditionHoldsWithPowers I P env c) (t : 𝕜)
    (hF : ∀ᶠ x in 𝓝 t, DefinedWithPowers I P (Function.update env "x" x) rubi01_01_01_02Rule048TwoLinearPowersClosedFormOnWrittenGaussChart.body)
    (hcut : ∀ᶠ x in 𝓝 t, ∀ e ∈ rubi01_01_01_02Rule048TwoLinearPowersClosedFormOnWrittenGaussChart.offCutReal, Off (1 - evalWithPowers I P (Function.update env "x" x) e)) :
    (∀ᶠ x in 𝓝 t, DefinedWithPowers I P (Function.update env "x" x) rubi01_01_01_02Rule048TwoLinearPowersClosedFormOnWrittenGaussChart.result) ∧
      HasDerivAt (fun x => evalWithPowers I P (Function.update env "x" x) rubi01_01_01_02Rule048TwoLinearPowersClosedFormOnWrittenGaussChart.result)
        (evalWithPowers I P (Function.update env "x" t) rubi01_01_01_02Rule048TwoLinearPowersClosedFormOnWrittenGaussChart.body) t := by
  simp [rubi01_01_01_02Rule048TwoLinearPowersClosedFormOnWrittenGaussChart, rubi01_01_01_02Rule048TwoLinearPowersClosedFormNondegenerate, rubi01_01_01_02Rule048TwoLinearPowersClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, H.head, H.dom,
      I.toInt?_eq, twoAffinePowersGaussBase,
    K.pow_neg_one, sub_add_cancel_left] at hcs hF hcut ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  casesm* _ ∧ _
  have hm : ∀ k : ℤ, m ≠ k := by assumption
  obtain ⟨k, rfl⟩ : ∃ k : ℤ, n = k := by assumption
  have hb0 : b ≠ 0 := by assumption
  have hA : ∀ᶠ v in 𝓝 t, P.powDefined (a + b * v) m := by assumption
  have hC : ∀ᶠ v in 𝓝 t, P.powDefined (c + d * v) k := by assumption
  have hD : b * c + -(a * d) ≠ 0 := by assumption
  have hm1 : m + 1 ≠ 0 := fun h => hm (-1) (by push_cast; linear_combination h)
  have hb := Hypergeometric2F1DerivativeLaws.not_isNonpositiveInteger_of_ne_intCast (p := m + 1)
    fun k h => hm (k - 1) (by push_cast; linear_combination h)
  generalize eD : b * c + -(a * d) = D at *
  have p1 := hA.self_of_nhds
  have hA0 := K.ne_zero _ _ p1
  have d1 : P.powDefined D k := K.int_defined _ _ hD
  have d2 : P.powDefined b (k + 1) := by exact_mod_cast K.int_defined _ (k + 1) hb0
  have e1 : P.pow b (k + 1) = b ^ k * b := by rw [K.pow_add_one _ hb0, K.pow_int]
  have d3 : P.pow b (k + 1) ≠ 0 := by rw [e1]; exact mul_ne_zero (zpow_ne_zero _ hb0) hb0
  have hy := K.hasDerivAt_comp_div (f := fun v => a + b * v) (K.defined_add_one p1)
    (((hasDerivAt_id' t).const_mul b).const_add a)
  have hz : HasDerivAt (fun v => -(d * (a + b * v) * D⁻¹)) (-(d * b * D⁻¹)) t := by
    simpa using ((((hasDerivAt_id' t).const_mul b).const_add a).const_mul d |>.mul_const
        D⁻¹).fun_neg
  obtain ⟨F', h1, h2⟩ := H.deriv (-(k : 𝕜)) (m + 1) _ hb (.inl hcut.self_of_nhds)
  have e2 : 1 - -(d * (a + b * t) * D⁻¹) = b * (c + d * t) * D⁻¹ := by
    field_simp
    rw [← eD]; ring
  rw [e2, neg_neg, K.pow_int] at h2
  have hs : ∀ v, F (-(k : 𝕜)) (m + 1) (m + 2) v = F (-(k : 𝕜)) (m + 1) (m + 1 + 1) v := fun v => by
    rw [show m + 2 = m + 1 + 1 by ring]
  have hdom : ∀ᶠ v in 𝓝 t, Hypergeometric2F1Domain Off (-(k : 𝕜)) (m + 1) (m + 2)
      (-(d * (a + b * v) * D⁻¹)) := hcut.mono fun _ hv => Or.inl ⟨by ring, hb, .inl hv⟩
  refine ⟨by
    refine ⟨⟨⟨d1, hA.mono fun v hv => K.defined_add_one hv⟩, ?_⟩, ?_, hdom⟩ <;> simp_all, ?_⟩
  simp only [hs, e1]
  refine (((hy.const_mul _).mul_const _).fun_mul (h1.comp t hz)).congr_deriv ?_
  simp only [Function.comp, K.pow_add_one _ hA0, K.pow_int]
  simp only [mul_zpow, inv_zpow] at h2
  have z1 := zpow_ne_zero k hb0
  have z2 := zpow_ne_zero k hD
  generalize P.pow (a + b * t) m = X
  generalize F (-(k : 𝕜)) (m + 1) (m + 1 + 1) (-(d * (a + b * t) * D⁻¹)) = W at *
  generalize b ^ k = B₁, D ^ k = D₁, (c + d * t) ^ k = C₁ at *
  have h5 : X * D₁ * B₁⁻¹ * (m + 1)⁻¹ * ((m + 1) * (B₁ * C₁ * D₁⁻¹)) = X * C₁ := by field_simp
  rw [← h5, ← h2]
  field_simp
  ring


private theorem affine_gauss_chart_leaves_a_point (E : HeadInterpretation ℝ) :
    BranchCutsLeaveAPoint (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) "x" rubi01_01_01_02Rule048TwoLinearPowersClosedFormOnWrittenGaussChart.conditions
        rubi01_01_01_02Rule048TwoLinearPowersClosedFormOnWrittenGaussChart.body rubi01_01_01_02Rule048TwoLinearPowersClosedFormOnWrittenGaussChart.offCutReal := by
  intro env hcs ⟨t, ht⟩
  have K := PowerDerivativeLaws.realWithHeads E
  have p := ht.self_of_nhds
  simp only [rubi01_01_01_02Rule048TwoLinearPowersClosedFormOnWrittenGaussChart, definedWithPowers_undefinedOnBranchCutsOf_real]
  simp [rubi01_01_01_02Rule048TwoLinearPowersClosedFormOnWrittenGaussChart, rubi01_01_01_02Rule048TwoLinearPowersClosedFormNondegenerate, twoAffinePowersGaussBase, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, FieldInterpretation.toInt?_eq, K.pow_neg_one] at hcs p ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  obtain ⟨-, ⟨k, rfl⟩, hb, hD⟩ := hcs
  let D : ℝ := b * c + -(a * d)
  change D ≠ 0 at hD
  obtain ⟨u, hu⟩ := exists_affine_scaled_and_small hb (K.ne_zero _ _ p.1) (d * D⁻¹) (d * D⁻¹)
  refine ⟨u, ?_⟩
  have h : ∀ᶠ x in 𝓝 u, ((PowerExtension.realWithHeads E).powDefined (a + b * x) m ∧
      (PowerExtension.realWithHeads E).powDefined (c + d * x) (k : ℝ)) ∧
      0 < 1 + d * (a + b * x) * D⁻¹ := by
    refine hu.mono fun x ⟨⟨s, hs, hAx⟩, hZ, _⟩ => ?_
    have hA : (PowerExtension.realWithHeads E).powDefined (a + b * x) m := by
      rw [← hAx]
      exact (PowerOffCutLaws.real E).scale _ _ _ hs p.1
    have hbase : 1 + d * D⁻¹ * (a + b * x) = (c + d * x) * (b * D⁻¹) := by
      field_simp [hD]
      dsimp [D]
      ring
    have hC := left_ne_zero_of_mul (hbase ▸ hZ.ne')
    have hC' := K.int_defined (c + d * x) k hC
    exact ⟨⟨hA, hC'⟩, by rw [mul_right_comm] at hZ; exact hZ⟩
  exact ⟨⟨h.mono fun _ hx => hx.1.1, h.mono fun _ hx => hx.1.2⟩, .inl hD, h.mono fun _ hx => hx.2⟩

private theorem affine_gauss_chart_thin (E : HeadInterpretation ℂ) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) "x" rubi01_01_01_02Rule048TwoLinearPowersClosedFormOnWrittenGaussChart.conditions
        rubi01_01_01_02Rule048TwoLinearPowersClosedFormOnWrittenGaussChart.body rubi01_01_01_02Rule048TwoLinearPowersClosedFormOnWrittenGaussChart.offCutComplex := by
  refine branchCutsAreThin_of_hasNonzeroDerivativeNear_or_mem_slitPlane fun env hcs t _ e he => ?_
  obtain rfl := List.mem_singleton.1 he
  have K := PowerDerivativeLaws.complexWithHeads E
  simp [rubi01_01_01_02Rule048TwoLinearPowersClosedFormOnWrittenGaussChart, twoAffinePowersGaussBase, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.toInt?_eq, K.pow_neg_one] at hcs ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  obtain ⟨-, -, hb, hD⟩ := hcs
  refine ⟨.inl hD, ?_⟩
  by_cases hd : d = 0
  · exact .inr (.of_forall fun v => by simp [hd])
  · exact .inl (((((HasNonzeroDerivativeNear.var t).const_mul hb).const_add a).const_mul
      (mul_ne_zero hd (inv_ne_zero hD))).const_add 1 |>.congr fun v => by ring)

theorem rubi01_01_01_02Rule048TwoLinearPowersClosedFormOnWrittenGaussChart_holds_real :
    rubi01_01_01_02Rule048TwoLinearPowersClosedFormOnWrittenGaussChart.HoldsForAllExponentsWithHeads rubi01_01_01_02Rule048TwoLinearPowersClosedFormOnWrittenGaussChart.heads .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_off_cut_of_point rfl rfl (by simp [rubi01_01_01_02Rule048TwoLinearPowersClosedFormOnWrittenGaussChart])
    hypergeometric2F1_allHeadsHaveMeaning_real affine_gauss_chart_leaves_a_point
    fun E hE env hcs t hF ho => rubi01_01_01_02Rule048TwoLinearPowersClosedFormOnWrittenGaussChart_at_point (PowerDerivativeLaws.realWithHeads E)
      (Hypergeometric2F1DerivativeLaws.real (by simp [rubi01_01_01_02Rule048TwoLinearPowersClosedFormOnWrittenGaussChart.heads, rubi01_01_01_02Rule048TwoLinearPowersClosedFormNondegenerate.heads, rubi01_01_01_02Rule048TwoLinearPowersClosedForm.heads]) hE)
      env hcs t hF (ho.mono fun _ h e he => sub_lt_self 1 (h e he).2)

theorem rubi01_01_01_02Rule048TwoLinearPowersClosedFormOnWrittenGaussChart_holds_complex :
    rubi01_01_01_02Rule048TwoLinearPowersClosedFormOnWrittenGaussChart.HoldsForAllExponentsWithHeads rubi01_01_01_02Rule048TwoLinearPowersClosedFormOnWrittenGaussChart.heads .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_off_cut_of_point rfl rfl (by simp [rubi01_01_01_02Rule048TwoLinearPowersClosedFormOnWrittenGaussChart])
    hypergeometric2F1_allHeadsHaveMeaning_complex affine_gauss_chart_thin
    fun E hE env hcs t hF ho => rubi01_01_01_02Rule048TwoLinearPowersClosedFormOnWrittenGaussChart_at_point (PowerDerivativeLaws.complexWithHeads E)
      (Hypergeometric2F1DerivativeLaws.complex (by simp [rubi01_01_01_02Rule048TwoLinearPowersClosedFormOnWrittenGaussChart.heads, rubi01_01_01_02Rule048TwoLinearPowersClosedFormNondegenerate.heads, rubi01_01_01_02Rule048TwoLinearPowersClosedForm.heads]) hE)
      env hcs t hF (ho.mono fun _ h e he => by rw [sub_sub_cancel]; exact (h e he).2)

theorem rubi01_01_01_02Version4_16Rule030TwoLinearPowersClosedFormOnWrittenGaussChart_holds_real :
    rubi01_01_01_02Version4_16Rule030TwoLinearPowersClosedFormOnWrittenGaussChart.HoldsForAllExponentsWithHeads rubi01_01_01_02Version4_16Rule030TwoLinearPowersClosedFormOnWrittenGaussChart.heads .real :=
  rubi01_01_01_02Rule048TwoLinearPowersClosedFormOnWrittenGaussChart_holds_real

theorem rubi01_01_01_02Version4_16Rule030TwoLinearPowersClosedFormOnWrittenGaussChart_holds_complex :
    rubi01_01_01_02Version4_16Rule030TwoLinearPowersClosedFormOnWrittenGaussChart.HoldsForAllExponentsWithHeads rubi01_01_01_02Version4_16Rule030TwoLinearPowersClosedFormOnWrittenGaussChart.heads .complex :=
  rubi01_01_01_02Rule048TwoLinearPowersClosedFormOnWrittenGaussChart_holds_complex

theorem rubi01_01_01_02Rule048TwoLinearPowersClosedFormOnWrittenGaussChart_instance_real :
    let env : String → ℝ := fun k => if k = "n" ∨ k = "d" then -1 else if k = "m" then 1 / 2 else 1
    (∀ c ∈ rubi01_01_01_02Rule048TwoLinearPowersClosedFormOnWrittenGaussChart.conditions, ConditionHoldsWithPowers .real .real env c) ∧
      DefinedWithPowers .real .real (Function.update env "x" 0) rubi01_01_01_02Rule048TwoLinearPowersClosedFormOnWrittenGaussChart.body := by
  norm_num [rubi01_01_01_02Rule048TwoLinearPowersClosedFormOnWrittenGaussChart, rubi01_01_01_02Rule048TwoLinearPowersClosedFormNondegenerate, rubi01_01_01_02Rule048TwoLinearPowersClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.real, PowerExtension.real, Function.update, intValue?_eq_some_iff]
  rintro j hj
  have H : (2 * j : ℤ) = 1 := by
    exact_mod_cast (show (2 : ℝ) * j = 1 by linear_combination -2 * hj)
  omega

theorem rubi01_01_01_02Rule048TwoLinearPowersClosedFormOnWrittenGaussChart_instance_complex :
    let env : String → ℂ := fun k => if k = "n" ∨ k = "d" then -1 else if k = "m" then 1 / 2 else 1
    (∀ c ∈ rubi01_01_01_02Rule048TwoLinearPowersClosedFormOnWrittenGaussChart.conditions, ConditionHoldsWithPowers .complex .complex env c) ∧
      DefinedWithPowers .complex .complex (Function.update env "x" 0) rubi01_01_01_02Rule048TwoLinearPowersClosedFormOnWrittenGaussChart.body := by
  norm_num [rubi01_01_01_02Rule048TwoLinearPowersClosedFormOnWrittenGaussChart, rubi01_01_01_02Rule048TwoLinearPowersClosedFormNondegenerate, rubi01_01_01_02Rule048TwoLinearPowersClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.complex, PowerExtension.complex, Function.update, intValue?_eq_some_iff, Complex.mem_slitPlane_iff]
  rintro j hj
  have H : (2 * j : ℤ) = 1 := by
    exact_mod_cast (show (2 : ℂ) * j = 1 by linear_combination -2 * hj)
  omega

theorem rubi01_01_01_02Version4_16Rule030TwoLinearPowersClosedFormOnWrittenGaussChart_instance_real :
    let env : String → ℝ := fun k => if k = "n" ∨ k = "d" then -1 else if k = "m" then 1 / 2 else 1
    (∀ c ∈ rubi01_01_01_02Version4_16Rule030TwoLinearPowersClosedFormOnWrittenGaussChart.conditions, ConditionHoldsWithPowers .real .real env c) ∧
      DefinedWithPowers .real .real (Function.update env "x" 0) rubi01_01_01_02Version4_16Rule030TwoLinearPowersClosedFormOnWrittenGaussChart.body :=
  rubi01_01_01_02Rule048TwoLinearPowersClosedFormOnWrittenGaussChart_instance_real

theorem rubi01_01_01_02Version4_16Rule030TwoLinearPowersClosedFormOnWrittenGaussChart_instance_complex :
    let env : String → ℂ := fun k => if k = "n" ∨ k = "d" then -1 else if k = "m" then 1 / 2 else 1
    (∀ c ∈ rubi01_01_01_02Version4_16Rule030TwoLinearPowersClosedFormOnWrittenGaussChart.conditions, ConditionHoldsWithPowers .complex .complex env c) ∧
      DefinedWithPowers .complex .complex (Function.update env "x" 0) rubi01_01_01_02Version4_16Rule030TwoLinearPowersClosedFormOnWrittenGaussChart.body :=
  rubi01_01_01_02Rule048TwoLinearPowersClosedFormOnWrittenGaussChart_instance_complex

end OSR.Rubi
