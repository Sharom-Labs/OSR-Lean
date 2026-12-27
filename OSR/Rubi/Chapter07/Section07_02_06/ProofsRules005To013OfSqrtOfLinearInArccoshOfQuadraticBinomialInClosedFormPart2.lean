module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_02_06.StatedRules005To013
public import OSR.Toolkit.SlitCoefficient
import OSR.FractionalPower.WithExt
import OSR.Rubi.Stated.Common
import OSR.Toolkit.ExcludedPoints
import OSR.Toolkit.HalfAngleIntegralFunctions
import OSR.Toolkit.HalfAnglePairExamples
import OSR.Toolkit.VariableExcludedPoints

@[expose] public section
noncomputable section

/-! # Rubi section 7.2.6: powers of `a + b θ` with `Erf` and `Erfi`

`θ` is `arccosh (±1 + d x²)`.  The integrals are those of `OSR.Toolkit.HalfAngleIntegralFunctions`. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
  {GE GEi : 𝕜 → 𝕜}

/-- RUBI 7.2.6 #5 with the added condition, in any interpretation with these laws. -/
theorem rubi07_02_06Rule005SqrtOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate_holds_of_laws (K : PowerDerivativeLaws I P) (C : HalfPowerDerivativeLaws I P)
    (S : RadicandDerivativeLaws I P) (hE : ErfHeadHasItsMeaning I GE)
    (hEi : ErfiHeadHasItsMeaning I GEi) :
    rubi07_02_06Rule005SqrtOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate.HoldsAwayFromExcludedPointsWithPowers I P := by
  refine ⟨excludedPointsAreIsolated_var, antiderivativeHoldsForAllExponents_excludedExpressionsNonzero.2 fun env hcs t hF => ?_⟩
  have h02 := HalfAnglePairLaws.two_ne_zero_of_laws C
  simp [ExcludedExpressionsNonzeroNear, rubi07_02_06Rule005SqrtOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hE.head,
    hE.dom, hEi.head, hEi.dom, C.fn.sinh_def, C.fn.cosh_def, h02, K.pow_neg_one,
    K.pow_two] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d at *
  simp only [mul_comm (2 : 𝕜)⁻¹ (I.fn _ _), mul_comm (I.root (2 * b) 2)⁻¹]
  obtain ⟨hb0, hd, hb⟩ := hcs
  have hb : SquareRootDefinedAndNonzero I b := ⟨hb.1, hb0⟩
  obtain ⟨⟨ha, hr⟩, hv⟩ := hF
  have H := C.halfAnglePairLaws_arccosh_one_add hv.self_of_nhds hd ha
  obtain ⟨θ, hθ⟩ : ∃ θ : 𝕜 → 𝕜, ∀ v, θ v = I.fn .arccosh (1 + d * v ^ 2) := ⟨_, fun _ => rfl⟩
  simp only [← hθ] at *
  have hu := H.linear_in_angle_ne_zero C hb0 (one_ne_zero) hr
  have c1 := S.rootDefined_and_root_ne_zero (S.mul C.two_pos hb).1
  have c2 := S.rootDefined_and_root_ne_zero hb
  have c3 := C.root_pos _ (C.pos.mul _ _ C.pi_pos (C.pos.inv _ C.two_pos))
  refine ⟨?_, ?_⟩
  · repeat' apply And.intro
    all_goals first
      | assumption
      | solve | simp [hb0, hd, c1, c2, c3]
      | (filter_upwards [hv, H.eventually_p_ne_zero, hr] with v h1 h2 h3
         solve | simp_all)
  have hR := H.hasDerivAt_root_linear (a := a) (b := b) C hr.self_of_nhds hu
  obtain ⟨e1, e2⟩ := S.hasDerivAt_erfi_and_erf_of_linear_root C hE hEi hb hR (C.inv.root_sq _ hr.self_of_nhds)
  obtain ⟨e1, e2⟩ := hasDerivAt_add_and_sub_erf_terms e1 e2
  have h := H.hasDerivAt_antiderivative_root (g := -2 * d⁻¹) hR
    (hasDerivAt_const_mul_of_factorization (l := -(I.root b 2 * d⁻¹)) e2 (by
      have h5 := c2.2
      field_simp))
    (by field_simp)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [H.near, hv] with v h3 h4
  have h5 : I.fn .sinh (θ v * 2⁻¹) ^ 2 * (v⁻¹ * d⁻¹) = 2⁻¹ * v := by
    rw [h3]; field_simp
  linear_combination (2 * I.root (a + b * θ v) 2) * h5 + v * I.root (a + b * θ v) 2 * C.fn.half

/-- RUBI 7.2.6 #5 with the added condition, over ℝ. -/
theorem rubi07_02_06Rule005SqrtOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_06Rule005SqrtOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate.heads
    rubi07_02_06Rule005SqrtOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_06Rule005SqrtOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate.heads, rubi07_02_06Rule005SqrtOfLinearInArccoshOfQuadraticBinomialClosedForm.heads, Heads.erf, Heads.erfi],
    fun E hE => rubi07_02_06Rule005SqrtOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (HalfPowerDerivativeLaws.real E) (RadicandDerivativeLaws.real E)
      (ErfHeadHasItsMeaning.real (by simp [rubi07_02_06Rule005SqrtOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate.heads, rubi07_02_06Rule005SqrtOfLinearInArccoshOfQuadraticBinomialClosedForm.heads]) hE)
      (ErfiHeadHasItsMeaning.real (by simp [rubi07_02_06Rule005SqrtOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate.heads, rubi07_02_06Rule005SqrtOfLinearInArccoshOfQuadraticBinomialClosedForm.heads]) hE)⟩

/-- RUBI 7.2.6 #5 with the added condition, over ℂ. -/
theorem rubi07_02_06Rule005SqrtOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi07_02_06Rule005SqrtOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate.heads
    rubi07_02_06Rule005SqrtOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_06Rule005SqrtOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate.heads, rubi07_02_06Rule005SqrtOfLinearInArccoshOfQuadraticBinomialClosedForm.heads, Heads.erf, Heads.erfi],
    fun E hE => rubi07_02_06Rule005SqrtOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (HalfPowerDerivativeLaws.complex E) (RadicandDerivativeLaws.complex E)
      (ErfHeadHasItsMeaning.complex (by simp [rubi07_02_06Rule005SqrtOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate.heads, rubi07_02_06Rule005SqrtOfLinearInArccoshOfQuadraticBinomialClosedForm.heads]) hE)
      (ErfiHeadHasItsMeaning.complex (by simp [rubi07_02_06Rule005SqrtOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate.heads, rubi07_02_06Rule005SqrtOfLinearInArccoshOfQuadraticBinomialClosedForm.heads]) hE)⟩

/-- RUBI 7.2.6 #6 with the added condition, in any interpretation with these laws. -/
theorem rubi07_02_06Rule006SqrtOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate_holds_of_laws (K : PowerDerivativeLaws I P) (C : HalfPowerDerivativeLaws I P)
    (S : RadicandDerivativeLaws I P) (hE : ErfHeadHasItsMeaning I GE) (hEi :
    ErfiHeadHasItsMeaning I GEi) :
    AntiderivativeHoldsForAllExponents I P "x" rubi07_02_06Rule006SqrtOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate.conditions rubi07_02_06Rule006SqrtOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate.body
        rubi07_02_06Rule006SqrtOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate.result := by
  intro env hcs t hF
  have h02 := HalfAnglePairLaws.two_ne_zero_of_laws C
  simp [rubi07_02_06Rule006SqrtOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hE.head, hE.dom,
    hEi.head, hEi.dom, C.fn.sinh_def, C.fn.cosh_def, h02, K.pow_neg_one, K.pow_two] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d at *
  simp only [mul_comm (2 : 𝕜)⁻¹ (I.fn _ _), mul_comm (I.root (2 * b) 2)⁻¹]
  obtain ⟨hb0, hd, hb⟩ := hcs
  have hb : SquareRootDefinedAndNonzero I b := ⟨hb.1, hb0⟩
  obtain ⟨ha, hr⟩ := hF
  have H := C.halfAnglePairLaws_arccosh_neg_one_add hd ha
  have hv := H.eventually_variable_ne_zero
  obtain ⟨θ, hθ⟩ : ∃ θ : 𝕜 → 𝕜, ∀ v, θ v = I.fn .arccosh (-1 + d * v ^ 2) := ⟨_, fun _ => rfl⟩
  simp only [← hθ] at *
  have hu := H.linear_in_angle_ne_zero C hb0 (one_ne_zero) hr
  have c1 := S.rootDefined_and_root_ne_zero (S.mul C.two_pos hb).1
  have c2 := S.rootDefined_and_root_ne_zero hb
  have c3 := C.root_pos _ (C.pos.mul _ _ C.pi_pos (C.pos.inv _ C.two_pos))
  refine ⟨?_, ?_⟩
  · repeat' apply And.intro
    all_goals first
      | assumption
      | solve | simp [hb0, hd, c1, c2, c3]
      | (filter_upwards [hv, H.eventually_p_ne_zero, hr] with v h1 h2 h3
         solve | simp_all)
  have hR := H.hasDerivAt_root_linear (a := a) (b := b) C hr.self_of_nhds hu
  obtain ⟨e1, e2⟩ := S.hasDerivAt_erfi_and_erf_of_linear_root C hE hEi hb hR (C.inv.root_sq _ hr.self_of_nhds)
  obtain ⟨e1, e2⟩ := hasDerivAt_add_and_sub_erf_terms e1 e2
  have h := H.hasDerivAt_antiderivative_root (g := -2 * d⁻¹) hR
    (hasDerivAt_const_mul_of_factorization (l := -(I.root b 2 * d⁻¹)) e1 (by
      have h5 := c2.2
      field_simp))
    (by field_simp)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [H.near, hv] with v h3 h4
  have h5 : I.fn .cosh (θ v * 2⁻¹) ^ 2 * (v⁻¹ * d⁻¹) = 2⁻¹ * v := by
    rw [h3]; field_simp
  linear_combination (2 * I.root (a + b * θ v) 2) * h5 + v * I.root (a + b * θ v) 2 * C.fn.half

/-- RUBI 7.2.6 #6 with the added condition, over ℝ. -/
theorem rubi07_02_06Rule006SqrtOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_06Rule006SqrtOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate.heads
    rubi07_02_06Rule006SqrtOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_06Rule006SqrtOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate.heads, rubi07_02_06Rule006SqrtOfLinearInArccoshOfQuadraticBinomialClosedForm.heads, Heads.erf, Heads.erfi],
    fun E hE => rubi07_02_06Rule006SqrtOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (HalfPowerDerivativeLaws.real E) (RadicandDerivativeLaws.real E)
      (ErfHeadHasItsMeaning.real (by simp [rubi07_02_06Rule006SqrtOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate.heads, rubi07_02_06Rule006SqrtOfLinearInArccoshOfQuadraticBinomialClosedForm.heads]) hE)
      (ErfiHeadHasItsMeaning.real (by simp [rubi07_02_06Rule006SqrtOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate.heads, rubi07_02_06Rule006SqrtOfLinearInArccoshOfQuadraticBinomialClosedForm.heads]) hE)⟩

/-- RUBI 7.2.6 #6 with the added condition, over ℂ. -/
theorem rubi07_02_06Rule006SqrtOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi07_02_06Rule006SqrtOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate.heads
    rubi07_02_06Rule006SqrtOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_06Rule006SqrtOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate.heads, rubi07_02_06Rule006SqrtOfLinearInArccoshOfQuadraticBinomialClosedForm.heads, Heads.erf, Heads.erfi],
    fun E hE => rubi07_02_06Rule006SqrtOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (HalfPowerDerivativeLaws.complex E) (RadicandDerivativeLaws.complex E)
      (ErfHeadHasItsMeaning.complex (by simp [rubi07_02_06Rule006SqrtOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate.heads, rubi07_02_06Rule006SqrtOfLinearInArccoshOfQuadraticBinomialClosedForm.heads]) hE)
      (ErfiHeadHasItsMeaning.complex (by simp [rubi07_02_06Rule006SqrtOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate.heads, rubi07_02_06Rule006SqrtOfLinearInArccoshOfQuadraticBinomialClosedForm.heads]) hE)⟩

/-- RUBI 7.2.6 #10 with the added condition, in any interpretation with these laws. -/
theorem rubi07_02_06Rule010OneOverSqrtOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate_holds_of_laws (K : PowerDerivativeLaws I P) (C : HalfPowerDerivativeLaws I P)
    (S : RadicandDerivativeLaws I P) (hE : ErfHeadHasItsMeaning I GE)
    (hEi : ErfiHeadHasItsMeaning I GEi) :
    rubi07_02_06Rule010OneOverSqrtOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate.HoldsAwayFromExcludedPointsWithPowers I P := by
  refine ⟨excludedPointsAreIsolated_var, antiderivativeHoldsForAllExponents_excludedExpressionsNonzero.2 fun env hcs t hF => ?_⟩
  have h02 := HalfAnglePairLaws.two_ne_zero_of_laws C
  simp [ExcludedExpressionsNonzeroNear, rubi07_02_06Rule010OneOverSqrtOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hE.head,
    hE.dom, hEi.head, hEi.dom, C.fn.sinh_def, C.fn.cosh_def, h02, K.pow_neg_one,
    K.pow_two] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d at *
  obtain ⟨hb0, hd, hb⟩ := hcs
  have hb : SquareRootDefinedAndNonzero I b := ⟨hb.1, hb0⟩
  obtain ⟨⟨⟨ha, hr⟩, hi⟩, hv⟩ := hF
  have H := C.halfAnglePairLaws_arccosh_one_add hv.self_of_nhds hd ha
  obtain ⟨θ, hθ⟩ : ∃ θ : 𝕜 → 𝕜, ∀ v, θ v = I.fn .arccosh (1 + d * v ^ 2) := ⟨_, fun _ => rfl⟩
  simp only [← hθ] at *
  have hr1 := hi.mono fun _ h => h.elim id (K.ne_zero _ _)
  have hu : ∀ᶠ v in 𝓝 t, a + b * θ v ≠ 0 := by
    filter_upwards [hr, hr1] with v h1 h2 h0
    have := C.inv.root_sq _ h1
    rw [h0] at this
    exact h2 (h0 ▸ (pow_eq_zero_iff two_ne_zero).1 this)
  have c1 := S.rootDefined_and_root_ne_zero (S.mul C.two_pos hb).1
  have c2 := S.rootDefined_and_root_ne_zero hb
  have c3 := C.root_pos _ (C.pos.mul _ _ C.pi_pos (C.pos.inv _ C.two_pos))
  refine ⟨?_, ?_⟩
  · repeat' apply And.intro
    all_goals first
      | assumption
      | solve | simp [hb0, hd, c1, c2, c3]
      | (filter_upwards [hv, H.eventually_p_ne_zero, hr, hr1] with v h1 h2 h3 h4
         solve | simp_all)
  have hR := H.hasDerivAt_root_linear (a := a) (b := b) C hr.self_of_nhds hu.self_of_nhds
  obtain ⟨e1, e2⟩ := S.hasDerivAt_erfi_and_erf_of_linear_root C hE hEi hb hR (C.inv.root_sq _ hr.self_of_nhds)
  obtain ⟨e1, e2⟩ := hasDerivAt_add_and_sub_erf_terms e1 e2
  have h := H.hasDerivAt_antiderivative_inv_root C (g := 2 * d⁻¹ * b⁻¹) hr1.self_of_nhds
    (hasDerivAt_const_mul_of_factorization (l := d⁻¹ * (I.root b 2)⁻¹) e1 (by
      have h5 := c2.2
      have h6 := C.inv.root_sq _ c2.1
      field_simp
      linear_combination -h6))
    (by field_simp)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [H.near, hv] with v h3 h4
  ring

/-- RUBI 7.2.6 #10 with the added condition, over ℝ. -/
theorem rubi07_02_06Rule010OneOverSqrtOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_06Rule010OneOverSqrtOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate.heads
    rubi07_02_06Rule010OneOverSqrtOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_06Rule010OneOverSqrtOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate.heads, rubi07_02_06Rule010OneOverSqrtOfLinearInArccoshOfQuadraticBinomialClosedForm.heads, Heads.erf, Heads.erfi],
    fun E hE => rubi07_02_06Rule010OneOverSqrtOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (HalfPowerDerivativeLaws.real E) (RadicandDerivativeLaws.real E)
      (ErfHeadHasItsMeaning.real (by simp [rubi07_02_06Rule010OneOverSqrtOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate.heads, rubi07_02_06Rule010OneOverSqrtOfLinearInArccoshOfQuadraticBinomialClosedForm.heads]) hE)
      (ErfiHeadHasItsMeaning.real (by simp [rubi07_02_06Rule010OneOverSqrtOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate.heads, rubi07_02_06Rule010OneOverSqrtOfLinearInArccoshOfQuadraticBinomialClosedForm.heads]) hE)⟩

/-- RUBI 7.2.6 #10 with the added condition, over ℂ. -/
theorem rubi07_02_06Rule010OneOverSqrtOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi07_02_06Rule010OneOverSqrtOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate.heads
    rubi07_02_06Rule010OneOverSqrtOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_06Rule010OneOverSqrtOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate.heads, rubi07_02_06Rule010OneOverSqrtOfLinearInArccoshOfQuadraticBinomialClosedForm.heads, Heads.erf, Heads.erfi],
    fun E hE => rubi07_02_06Rule010OneOverSqrtOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (HalfPowerDerivativeLaws.complex E) (RadicandDerivativeLaws.complex E)
      (ErfHeadHasItsMeaning.complex (by simp [rubi07_02_06Rule010OneOverSqrtOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate.heads, rubi07_02_06Rule010OneOverSqrtOfLinearInArccoshOfQuadraticBinomialClosedForm.heads]) hE)
      (ErfiHeadHasItsMeaning.complex (by simp [rubi07_02_06Rule010OneOverSqrtOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate.heads, rubi07_02_06Rule010OneOverSqrtOfLinearInArccoshOfQuadraticBinomialClosedForm.heads]) hE)⟩

/-- RUBI 7.2.6 #11 with the added condition, in any interpretation with these laws. -/
theorem rubi07_02_06Rule011OneOverSqrtOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate_holds_of_laws (K : PowerDerivativeLaws I P) (C : HalfPowerDerivativeLaws I P)
    (S : RadicandDerivativeLaws I P) (hE : ErfHeadHasItsMeaning I GE) (hEi :
    ErfiHeadHasItsMeaning I GEi) :
    AntiderivativeHoldsForAllExponents I P "x" rubi07_02_06Rule011OneOverSqrtOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate.conditions rubi07_02_06Rule011OneOverSqrtOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate.body
        rubi07_02_06Rule011OneOverSqrtOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate.result := by
  intro env hcs t hF
  have h02 := HalfAnglePairLaws.two_ne_zero_of_laws C
  simp [rubi07_02_06Rule011OneOverSqrtOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hE.head, hE.dom,
    hEi.head, hEi.dom, C.fn.sinh_def, C.fn.cosh_def, h02, K.pow_neg_one, K.pow_two] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d at *
  obtain ⟨hb0, hd, hb⟩ := hcs
  have hb : SquareRootDefinedAndNonzero I b := ⟨hb.1, hb0⟩
  obtain ⟨⟨ha, hr⟩, hi⟩ := hF
  have H := C.halfAnglePairLaws_arccosh_neg_one_add hd ha
  have hv := H.eventually_variable_ne_zero
  obtain ⟨θ, hθ⟩ : ∃ θ : 𝕜 → 𝕜, ∀ v, θ v = I.fn .arccosh (-1 + d * v ^ 2) := ⟨_, fun _ => rfl⟩
  simp only [← hθ] at *
  have hr1 := hi.mono fun _ h => h.elim id (K.ne_zero _ _)
  have hu : ∀ᶠ v in 𝓝 t, a + b * θ v ≠ 0 := by
    filter_upwards [hr, hr1] with v h1 h2 h0
    have := C.inv.root_sq _ h1
    rw [h0] at this
    exact h2 (h0 ▸ (pow_eq_zero_iff two_ne_zero).1 this)
  have c1 := S.rootDefined_and_root_ne_zero (S.mul C.two_pos hb).1
  have c2 := S.rootDefined_and_root_ne_zero hb
  have c3 := C.root_pos _ (C.pos.mul _ _ C.pi_pos (C.pos.inv _ C.two_pos))
  refine ⟨?_, ?_⟩
  · repeat' apply And.intro
    all_goals first
      | assumption
      | solve | simp [hb0, hd, c1, c2, c3]
      | (filter_upwards [hv, H.eventually_p_ne_zero, hr, hr1] with v h1 h2 h3 h4
         solve | simp_all)
  have hR := H.hasDerivAt_root_linear (a := a) (b := b) C hr.self_of_nhds hu.self_of_nhds
  obtain ⟨e1, e2⟩ := S.hasDerivAt_erfi_and_erf_of_linear_root C hE hEi hb hR (C.inv.root_sq _ hr.self_of_nhds)
  obtain ⟨e1, e2⟩ := hasDerivAt_add_and_sub_erf_terms e1 e2
  have h := H.hasDerivAt_antiderivative_inv_root C (g := 2 * d⁻¹ * b⁻¹) hr1.self_of_nhds
    (hasDerivAt_const_mul_of_factorization (l := d⁻¹ * (I.root b 2)⁻¹) e2 (by
      have h5 := c2.2
      have h6 := C.inv.root_sq _ c2.1
      field_simp
      linear_combination -h6))
    (by field_simp)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [H.near, hv] with v h3 h4
  ring

/-- RUBI 7.2.6 #11 with the added condition, over ℝ. -/
theorem rubi07_02_06Rule011OneOverSqrtOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_06Rule011OneOverSqrtOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate.heads
    rubi07_02_06Rule011OneOverSqrtOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_06Rule011OneOverSqrtOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate.heads, rubi07_02_06Rule011OneOverSqrtOfLinearInArccoshOfQuadraticBinomialClosedForm.heads, Heads.erf, Heads.erfi],
    fun E hE => rubi07_02_06Rule011OneOverSqrtOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (HalfPowerDerivativeLaws.real E) (RadicandDerivativeLaws.real E)
      (ErfHeadHasItsMeaning.real (by simp [rubi07_02_06Rule011OneOverSqrtOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate.heads, rubi07_02_06Rule011OneOverSqrtOfLinearInArccoshOfQuadraticBinomialClosedForm.heads]) hE)
      (ErfiHeadHasItsMeaning.real (by simp [rubi07_02_06Rule011OneOverSqrtOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate.heads, rubi07_02_06Rule011OneOverSqrtOfLinearInArccoshOfQuadraticBinomialClosedForm.heads]) hE)⟩

/-- RUBI 7.2.6 #11 with the added condition, over ℂ. -/
theorem rubi07_02_06Rule011OneOverSqrtOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi07_02_06Rule011OneOverSqrtOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate.heads
    rubi07_02_06Rule011OneOverSqrtOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_06Rule011OneOverSqrtOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate.heads, rubi07_02_06Rule011OneOverSqrtOfLinearInArccoshOfQuadraticBinomialClosedForm.heads, Heads.erf, Heads.erfi],
    fun E hE => rubi07_02_06Rule011OneOverSqrtOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (HalfPowerDerivativeLaws.complex E) (RadicandDerivativeLaws.complex E)
      (ErfHeadHasItsMeaning.complex (by simp [rubi07_02_06Rule011OneOverSqrtOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate.heads, rubi07_02_06Rule011OneOverSqrtOfLinearInArccoshOfQuadraticBinomialClosedForm.heads]) hE)
      (ErfiHeadHasItsMeaning.complex (by simp [rubi07_02_06Rule011OneOverSqrtOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate.heads, rubi07_02_06Rule011OneOverSqrtOfLinearInArccoshOfQuadraticBinomialClosedForm.heads]) hE)⟩

/-- RUBI 7.2.6 #12 with the added condition, in any interpretation with these laws. -/
theorem rubi07_02_06Rule012OneOverThreeHalvesPowerOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate_holds_of_laws (K : PowerDerivativeLaws I P) (C : HalfPowerDerivativeLaws I P)
    (S : RadicandDerivativeLaws I P) (hE : ErfHeadHasItsMeaning I GE)
    (hEi : ErfiHeadHasItsMeaning I GEi) :
    rubi07_02_06Rule012OneOverThreeHalvesPowerOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate.HoldsAwayFromExcludedPointsWithPowers I P := by
  refine ⟨excludedPointsAreIsolated_var, antiderivativeHoldsForAllExponents_excludedExpressionsNonzero.2 fun env hcs t hF => ?_⟩
  have h02 := HalfAnglePairLaws.two_ne_zero_of_laws C
  simp [ExcludedExpressionsNonzeroNear, rubi07_02_06Rule012OneOverThreeHalvesPowerOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hE.head,
    hE.dom, hEi.head, hEi.dom, C.fn.sinh_def, C.fn.cosh_def, I.toInt?_eq, h02, K.pow_neg_one,
    K.pow_two] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d at *
  obtain ⟨hb0, hd, hb⟩ := hcs
  have hb : SquareRootDefinedAndNonzero I b := ⟨hb.1, hb0⟩
  obtain ⟨⟨⟨ha, hp⟩, hi⟩, hv⟩ := hF
  have H := C.halfAnglePairLaws_arccosh_one_add hv.self_of_nhds hd ha
  have hq : ∀ᶠ v in 𝓝 t, _ := ha.mono fun v h =>
    C.roots_eq_half_arccosh (r₁ := d * v ^ 2) (r₂ := 2 + d * v ^ 2) h (by ring) (by ring)
  obtain ⟨θ, hθ⟩ : ∃ θ : 𝕜 → 𝕜, ∀ v, θ v = I.fn .arccosh (1 + d * v ^ 2) := ⟨_, fun _ => rfl⟩
  simp only [← hθ] at *
  have hu : ∀ᶠ v in 𝓝 t, a + b * θ v ≠ 0 := by
    filter_upwards [hp, hi] with v h1 h2 h0
    refine h2.elim (fun h => h ?_) fun h => K.ne_zero _ _ h ?_ <;>
      rw [(C.three_half _ (h1.resolve_left fun ⟨n, h, _⟩ => C.not_int n h)).2, h0, zero_mul]
  have hr3 := hp.mono fun v h => C.three_half _ (h.resolve_left fun ⟨n, h, _⟩ => C.not_int n h)
  have hr := hr3.mono fun _ h => h.1
  have hr1 : ∀ᶠ v in 𝓝 t, I.root (a + b * θ v) 2 ≠ 0 := by
    filter_upwards [hr, hu] with v h1 h2 using C.inv.root_ne_zero h1 h2
  have c1 := S.rootDefined_and_root_ne_zero (S.mul C.two_pos hb).1
  have c2 := S.rootDefined_and_root_ne_zero hb
  have c3 := C.root_pos _ (C.pos.mul _ _ C.pi_pos (C.pos.inv _ C.two_pos))
  have c4 := S.powDefined_of_squareRootDefinedAndNonzero hb (3 * 2⁻¹)
  have c6 : P.pow b (3 * 2⁻¹) ≠ 0 := by
    rw [(C.three_half _ c4).2]; exact mul_ne_zero hb0 c2.2
  refine ⟨?_, ?_⟩
  · repeat' apply And.intro
    all_goals first
      | assumption
      | solve | simp [hb0, hd, c1, c3, c4, c6]
      | (filter_upwards [hv, H.eventually_p_ne_zero, hr, hr1, hq] with v h1 h2 h3 h4 h9
         solve | simp_all)
  have hR := H.hasDerivAt_root_linear (a := a) (b := b) C hr.self_of_nhds hu.self_of_nhds
  obtain ⟨e1, e2⟩ := S.hasDerivAt_erfi_and_erf_of_linear_root C hE hEi hb hR (C.inv.root_sq _ hr.self_of_nhds)
  obtain ⟨e1, e2⟩ := hasDerivAt_add_and_sub_erf_terms e1 e2
  have h := H.hasDerivAt_antiderivative_inv_three_halves C (g := 2 * d⁻¹ * (b⁻¹ * b⁻¹)) (h := -(2 * d⁻¹ * b⁻¹)) hb0
      hr.self_of_nhds hu.self_of_nhds
    (hasDerivAt_const_mul_of_factorization (l := d⁻¹ * (b * I.root b 2)⁻¹) e2 (by
      have h5 := c2.2
      have h6 := C.inv.root_sq _ c2.1
      field_simp
      linear_combination -h6))
    (by field_simp) (by field_simp)
  rw [← hr3.self_of_nhds.2] at h
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [H.near, hv, hq] with v h3 h4 h5
  rw [(C.three_half _ c4).2]
  linear_combination -((I.root (a + b * θ v) 2)⁻¹ * (v⁻¹ * (d⁻¹ * b⁻¹))) * h5.2.2.2.2

/-- RUBI 7.2.6 #12 with the added condition, over ℝ. -/
theorem rubi07_02_06Rule012OneOverThreeHalvesPowerOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_06Rule012OneOverThreeHalvesPowerOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate.heads
    rubi07_02_06Rule012OneOverThreeHalvesPowerOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_06Rule012OneOverThreeHalvesPowerOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate.heads, rubi07_02_06Rule012OneOverThreeHalvesPowerOfLinearInArccoshOfQuadraticBinomialClosedForm.heads, Heads.erf, Heads.erfi],
    fun E hE => rubi07_02_06Rule012OneOverThreeHalvesPowerOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (HalfPowerDerivativeLaws.real E) (RadicandDerivativeLaws.real E)
      (ErfHeadHasItsMeaning.real (by simp [rubi07_02_06Rule012OneOverThreeHalvesPowerOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate.heads, rubi07_02_06Rule012OneOverThreeHalvesPowerOfLinearInArccoshOfQuadraticBinomialClosedForm.heads]) hE)
      (ErfiHeadHasItsMeaning.real (by simp [rubi07_02_06Rule012OneOverThreeHalvesPowerOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate.heads, rubi07_02_06Rule012OneOverThreeHalvesPowerOfLinearInArccoshOfQuadraticBinomialClosedForm.heads]) hE)⟩

/-- RUBI 7.2.6 #12 with the added condition, over ℂ. -/
theorem rubi07_02_06Rule012OneOverThreeHalvesPowerOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi07_02_06Rule012OneOverThreeHalvesPowerOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate.heads
    rubi07_02_06Rule012OneOverThreeHalvesPowerOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_06Rule012OneOverThreeHalvesPowerOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate.heads, rubi07_02_06Rule012OneOverThreeHalvesPowerOfLinearInArccoshOfQuadraticBinomialClosedForm.heads, Heads.erf, Heads.erfi],
    fun E hE => rubi07_02_06Rule012OneOverThreeHalvesPowerOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (HalfPowerDerivativeLaws.complex E) (RadicandDerivativeLaws.complex E)
      (ErfHeadHasItsMeaning.complex (by simp [rubi07_02_06Rule012OneOverThreeHalvesPowerOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate.heads, rubi07_02_06Rule012OneOverThreeHalvesPowerOfLinearInArccoshOfQuadraticBinomialClosedForm.heads]) hE)
      (ErfiHeadHasItsMeaning.complex (by simp [rubi07_02_06Rule012OneOverThreeHalvesPowerOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate.heads, rubi07_02_06Rule012OneOverThreeHalvesPowerOfLinearInArccoshOfQuadraticBinomialClosedForm.heads]) hE)⟩

/-- RUBI 7.2.6 #13 with the added condition, in any interpretation with these laws. -/
theorem rubi07_02_06Rule013OneOverThreeHalvesPowerOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate_holds_of_laws (K : PowerDerivativeLaws I P) (C : HalfPowerDerivativeLaws I P)
    (S : RadicandDerivativeLaws I P) (hE : ErfHeadHasItsMeaning I GE) (hEi :
    ErfiHeadHasItsMeaning I GEi) :
    AntiderivativeHoldsForAllExponents I P "x" rubi07_02_06Rule013OneOverThreeHalvesPowerOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate.conditions rubi07_02_06Rule013OneOverThreeHalvesPowerOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate.body
        rubi07_02_06Rule013OneOverThreeHalvesPowerOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate.result := by
  intro env hcs t hF
  have h02 := HalfAnglePairLaws.two_ne_zero_of_laws C
  simp [rubi07_02_06Rule013OneOverThreeHalvesPowerOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hE.head, hE.dom,
    hEi.head, hEi.dom, C.fn.sinh_def, C.fn.cosh_def, I.toInt?_eq, h02, K.pow_neg_one,
    K.pow_two] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d at *
  obtain ⟨hb0, hd, hb⟩ := hcs
  have hb : SquareRootDefinedAndNonzero I b := ⟨hb.1, hb0⟩
  obtain ⟨⟨ha, hp⟩, hi⟩ := hF
  have H := C.halfAnglePairLaws_arccosh_neg_one_add hd ha
  have hv := H.eventually_variable_ne_zero
  have hq : ∀ᶠ v in 𝓝 t, _ := ha.mono fun v h =>
    C.roots_eq_half_arccosh (r₁ := -2 + d * v ^ 2) (r₂ := d * v ^ 2) h (by ring) (by ring)
  obtain ⟨θ, hθ⟩ : ∃ θ : 𝕜 → 𝕜, ∀ v, θ v = I.fn .arccosh (-1 + d * v ^ 2) := ⟨_, fun _ => rfl⟩
  simp only [← hθ] at *
  have hu : ∀ᶠ v in 𝓝 t, a + b * θ v ≠ 0 := by
    filter_upwards [hp, hi] with v h1 h2 h0
    refine h2.elim (fun h => h ?_) fun h => K.ne_zero _ _ h ?_ <;>
      rw [(C.three_half _ (h1.resolve_left fun ⟨n, h, _⟩ => C.not_int n h)).2, h0, zero_mul]
  have hr3 := hp.mono fun v h => C.three_half _ (h.resolve_left fun ⟨n, h, _⟩ => C.not_int n h)
  have hr := hr3.mono fun _ h => h.1
  have hr1 : ∀ᶠ v in 𝓝 t, I.root (a + b * θ v) 2 ≠ 0 := by
    filter_upwards [hr, hu] with v h1 h2 using C.inv.root_ne_zero h1 h2
  have c1 := S.rootDefined_and_root_ne_zero (S.mul C.two_pos hb).1
  have c2 := S.rootDefined_and_root_ne_zero hb
  have c3 := C.root_pos _ (C.pos.mul _ _ C.pi_pos (C.pos.inv _ C.two_pos))
  have c4 := S.powDefined_of_squareRootDefinedAndNonzero hb (3 * 2⁻¹)
  have c6 : P.pow b (3 * 2⁻¹) ≠ 0 := by
    rw [(C.three_half _ c4).2]; exact mul_ne_zero hb0 c2.2
  refine ⟨?_, ?_⟩
  · repeat' apply And.intro
    all_goals first
      | assumption
      | solve | simp [hb0, hd, c1, c3, c4, c6]
      | (filter_upwards [hv, H.eventually_p_ne_zero, hr, hr1, hq] with v h1 h2 h3 h4 h9
         solve | simp_all)
  have hR := H.hasDerivAt_root_linear (a := a) (b := b) C hr.self_of_nhds hu.self_of_nhds
  obtain ⟨e1, e2⟩ := S.hasDerivAt_erfi_and_erf_of_linear_root C hE hEi hb hR (C.inv.root_sq _ hr.self_of_nhds)
  obtain ⟨e1, e2⟩ := hasDerivAt_add_and_sub_erf_terms e1 e2
  have h := H.hasDerivAt_antiderivative_inv_three_halves C (g := 2 * d⁻¹ * (b⁻¹ * b⁻¹)) (h := -(2 * d⁻¹ * b⁻¹)) hb0
      hr.self_of_nhds hu.self_of_nhds
    (hasDerivAt_const_mul_of_factorization (l := d⁻¹ * (b * I.root b 2)⁻¹) e1 (by
      have h5 := c2.2
      have h6 := C.inv.root_sq _ c2.1
      field_simp
      linear_combination -h6))
    (by field_simp) (by field_simp)
  rw [← hr3.self_of_nhds.2] at h
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [H.near, hv, hq] with v h3 h4 h5
  rw [(C.three_half _ c4).2]
  linear_combination -((I.root (a + b * θ v) 2)⁻¹ * (v⁻¹ * (d⁻¹ * b⁻¹))) * h5.2.2.2.2

/-- RUBI 7.2.6 #13 with the added condition, over ℝ. -/
theorem rubi07_02_06Rule013OneOverThreeHalvesPowerOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_06Rule013OneOverThreeHalvesPowerOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate.heads
    rubi07_02_06Rule013OneOverThreeHalvesPowerOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_06Rule013OneOverThreeHalvesPowerOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate.heads, rubi07_02_06Rule013OneOverThreeHalvesPowerOfLinearInArccoshOfQuadraticBinomialClosedForm.heads, Heads.erf, Heads.erfi],
    fun E hE => rubi07_02_06Rule013OneOverThreeHalvesPowerOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (HalfPowerDerivativeLaws.real E) (RadicandDerivativeLaws.real E)
      (ErfHeadHasItsMeaning.real (by simp [rubi07_02_06Rule013OneOverThreeHalvesPowerOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate.heads, rubi07_02_06Rule013OneOverThreeHalvesPowerOfLinearInArccoshOfQuadraticBinomialClosedForm.heads]) hE)
      (ErfiHeadHasItsMeaning.real (by simp [rubi07_02_06Rule013OneOverThreeHalvesPowerOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate.heads, rubi07_02_06Rule013OneOverThreeHalvesPowerOfLinearInArccoshOfQuadraticBinomialClosedForm.heads]) hE)⟩

/-- RUBI 7.2.6 #13 with the added condition, over ℂ. -/
theorem rubi07_02_06Rule013OneOverThreeHalvesPowerOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi07_02_06Rule013OneOverThreeHalvesPowerOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate.heads
    rubi07_02_06Rule013OneOverThreeHalvesPowerOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_06Rule013OneOverThreeHalvesPowerOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate.heads, rubi07_02_06Rule013OneOverThreeHalvesPowerOfLinearInArccoshOfQuadraticBinomialClosedForm.heads, Heads.erf, Heads.erfi],
    fun E hE => rubi07_02_06Rule013OneOverThreeHalvesPowerOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (HalfPowerDerivativeLaws.complex E) (RadicandDerivativeLaws.complex E)
      (ErfHeadHasItsMeaning.complex (by simp [rubi07_02_06Rule013OneOverThreeHalvesPowerOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate.heads, rubi07_02_06Rule013OneOverThreeHalvesPowerOfLinearInArccoshOfQuadraticBinomialClosedForm.heads]) hE)
      (ErfiHeadHasItsMeaning.complex (by simp [rubi07_02_06Rule013OneOverThreeHalvesPowerOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate.heads, rubi07_02_06Rule013OneOverThreeHalvesPowerOfLinearInArccoshOfQuadraticBinomialClosedForm.heads]) hE)⟩

end OSR.Rubi
