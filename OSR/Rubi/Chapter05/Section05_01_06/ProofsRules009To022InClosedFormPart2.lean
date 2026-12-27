module

public import OSR.FractionalPower.PrincipalValues.RulesWithCutConditions
public import OSR.Rubi.Chapter05.Section05_01_06.StatedRules009To022
public import OSR.Toolkit.SlitCoefficient
import OSR.FractionalPower.WithExt
import OSR.Rubi.Stated.Common
import OSR.Toolkit.ExcludedPoints
import OSR.Toolkit.HalfAngleIntegralFunctions
import OSR.Toolkit.HalfAnglePairExamples
import OSR.Toolkit.VariableExcludedPoints

@[expose] public section
noncomputable section

/-! # Rubi section 5.1.6: powers of `a + b θ` with `FresnelC` and `FresnelS`

`θ` is `arccos (±1 + d x²)` or `arcsin (c + d x²)` with `c² = 1`.  The integrals are those of
`OSR.Toolkit.HalfAngleIntegralFunctions`. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
  {GS GC : 𝕜 → 𝕜}

/-- RUBI 5.1.6 #10 with the added condition, in any interpretation with these laws. -/
theorem rubi05_01_06Rule010SqrtOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate_holds_of_laws (K : PowerDerivativeLaws I P) (C : HalfPowerDerivativeLaws I P)
    (S : RadicandDerivativeLaws I P) (hS : FresnelSHeadHasItsMeaning I
    GS) (hC : FresnelCHeadHasItsMeaning I GC) :
    rubi05_01_06Rule010SqrtOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate.HoldsAwayFromExcludedPointsWithPowers I P := by
  refine ⟨excludedPointsAreIsolated_var, antiderivativeHoldsForAllExponents_excludedExpressionsNonzero.2 fun env hcs t hF => ?_⟩
  have h02 := HalfAnglePairLaws.two_ne_zero_of_laws C
  simp [ExcludedExpressionsNonzeroNear, rubi05_01_06Rule010SqrtOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hS.head,
    hS.dom, hC.head, hC.dom, C.sign.pi_ne, h02, K.pow_neg_one, K.pow_two] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d at *
  obtain ⟨hb0, hd, hb⟩ := hcs
  have hb : SquareRootDefinedAndNonzero I b := ⟨hb.1, hb0⟩
  obtain ⟨⟨ha, hr⟩, hv⟩ := hF
  have H := C.halfAnglePairLaws_arccos_one_add hv.self_of_nhds hd ha
  obtain ⟨θ, hθ⟩ : ∃ θ : 𝕜 → 𝕜, ∀ v, θ v = I.fn .arccos (1 + d * v ^ 2) := ⟨_, fun _ => rfl⟩
  simp only [← hθ] at *
  have hu := H.linear_in_angle_ne_zero C hb0 (neg_ne_zero.2 one_ne_zero) hr
  have hbi := S.inv _ hb
  have c1 := S.rootDefined_and_root_ne_zero hbi
  have c2 := S.rootDefined_and_root_ne_zero (S.squareRootDefinedAndNonzero_mul_of_pos (C.pos.inv _ C.pi_pos) hbi)
  have c3 := S.rootDefined_and_root_ne_zero (S.mul C.pi_pos hbi).1
  have k1 : I.root I.pi 2 * I.root (b⁻¹ * I.pi⁻¹) 2 = I.root b⁻¹ 2 := by
    rw [← (S.mul C.pi_pos (S.squareRootDefinedAndNonzero_mul_of_pos (C.pos.inv _ C.pi_pos) hbi)).2]
    congr 1
    have := C.sign.pi_ne
    field_simp
  have k2 := C.inv.root_sq _ c1.1
  have k3 := C.inv.root_sq _ c2.1
  have hpi := C.sign.rootPi
  have hpi1 := C.sign.rootPi_ne
  refine ⟨?_, ?_⟩
  · repeat' apply And.intro
    all_goals first
      | assumption
      | solve | simp [hb0, hd, c1, c2]
      | (filter_upwards [hv, H.eventually_p_ne_zero, hr] with v h1 h2 h3
         solve | simp_all)
  have hR := H.hasDerivAt_root_linear (a := a) (b := b) C hr.self_of_nhds hu
  obtain ⟨e1, e2⟩ := C.hasDerivAt_fresnelC_fresnelS_root_linear (c := 1) hS hC hb0 (one_pow 2)
    (by rw [k3, one_mul]; have := C.sign.pi_ne; field_simp) hR (C.inv.root_sq _ hr.self_of_nhds)
  obtain ⟨e1, e2⟩ := C.hasDerivAt_shifted_trig_combinations e1 e2
  have h := H.hasDerivAt_antiderivative_root (g := 2 * d⁻¹) hR
    (hasDerivAt_const_mul_of_factorization (l := 2 * d⁻¹ * I.root I.pi 2 * (I.root b⁻¹ 2)⁻¹) e2 (by
      rw [show 2 * d⁻¹ * I.root I.pi 2 * (I.root b⁻¹ 2)⁻¹ * I.root (b⁻¹ * I.pi⁻¹) 2 =
        2 * d⁻¹ * (I.root b⁻¹ 2)⁻¹ * (I.root I.pi 2 * I.root (b⁻¹ * I.pi⁻¹) 2) by ring, k1]
      exact inv_mul_cancel_right₀ c1.2 _))
    (by field_simp)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [H.near, hv] with v h3 h4
  have h5 : I.sin (θ v * 2⁻¹) ^ 2 * (v⁻¹ * d⁻¹) = -2⁻¹ * v := by
    rw [h3]; field_simp
  linear_combination -(2 * I.root (a + b * θ v) 2) * h5 + v * I.root (a + b * θ v) 2 * C.fn.half

/-- RUBI 5.1.6 #10 with the added condition, over ℝ. -/
theorem rubi05_01_06Rule010SqrtOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_06Rule010SqrtOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate.heads
    rubi05_01_06Rule010SqrtOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_06Rule010SqrtOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate.heads, rubi05_01_06Rule010SqrtOfLinearInArccosOfQuadraticBinomialClosedForm.heads, Heads.fresnelS, Heads.fresnelC],
    fun E hE => rubi05_01_06Rule010SqrtOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (HalfPowerDerivativeLaws.real E) (RadicandDerivativeLaws.real E)
      (FresnelSHeadHasItsMeaning.real (by simp [rubi05_01_06Rule010SqrtOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate.heads, rubi05_01_06Rule010SqrtOfLinearInArccosOfQuadraticBinomialClosedForm.heads]) hE)
      (FresnelCHeadHasItsMeaning.real (by simp [rubi05_01_06Rule010SqrtOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate.heads, rubi05_01_06Rule010SqrtOfLinearInArccosOfQuadraticBinomialClosedForm.heads]) hE)⟩

/-- RUBI 5.1.6 #10 with the added condition, over ℂ. -/
theorem rubi05_01_06Rule010SqrtOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi05_01_06Rule010SqrtOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate.heads
    rubi05_01_06Rule010SqrtOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_06Rule010SqrtOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate.heads, rubi05_01_06Rule010SqrtOfLinearInArccosOfQuadraticBinomialClosedForm.heads, Heads.fresnelS, Heads.fresnelC],
    fun E hE => rubi05_01_06Rule010SqrtOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (HalfPowerDerivativeLaws.complex E) (RadicandDerivativeLaws.complex E)
      (FresnelSHeadHasItsMeaning.complex (by simp [rubi05_01_06Rule010SqrtOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate.heads, rubi05_01_06Rule010SqrtOfLinearInArccosOfQuadraticBinomialClosedForm.heads]) hE)
      (FresnelCHeadHasItsMeaning.complex (by simp [rubi05_01_06Rule010SqrtOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate.heads, rubi05_01_06Rule010SqrtOfLinearInArccosOfQuadraticBinomialClosedForm.heads]) hE)⟩

open OSR.Calculus in
/-- `rubi05_01_06Rule010SqrtOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi05_01_06Rule010SqrtOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerateWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi05_01_06Rule010SqrtOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate.withConstantsOffCut with id := "integration.rubi05_01_06Rule010SqrtOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerateWithConstantsOffCut" }

/-- The heads of `rubi05_01_06Rule010SqrtOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerateWithConstantsOffCut`. -/
noncomputable def rubi05_01_06Rule010SqrtOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerateWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi05_01_06Rule010SqrtOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate.heads

theorem rubi05_01_06Rule010SqrtOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerateWithConstantsOffCut_holds_complex : OSR.Rubi.rubi05_01_06Rule010SqrtOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerateWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi05_01_06Rule010SqrtOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerateWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi05_01_06Rule010SqrtOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate.heads, rubi05_01_06Rule010SqrtOfLinearInArccosOfQuadraticBinomialClosedForm.heads] <;> decide) rubi05_01_06Rule010SqrtOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate_holds_off_all_cuts

/-- RUBI 5.1.6 #11 with the added condition, in any interpretation with these laws. -/
theorem rubi05_01_06Rule011SqrtOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate_holds_of_laws (K : PowerDerivativeLaws I P) (C : HalfPowerDerivativeLaws I P)
    (S : RadicandDerivativeLaws I P) (hS : FresnelSHeadHasItsMeaning I
    GS) (hC : FresnelCHeadHasItsMeaning I GC) :
    rubi05_01_06Rule011SqrtOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate.HoldsAwayFromExcludedPointsWithPowers I P := by
  refine ⟨excludedPointsAreIsolated_var, antiderivativeHoldsForAllExponents_excludedExpressionsNonzero.2 fun env hcs t hF => ?_⟩
  have h02 := HalfAnglePairLaws.two_ne_zero_of_laws C
  simp [ExcludedExpressionsNonzeroNear, rubi05_01_06Rule011SqrtOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hS.head,
    hS.dom, hC.head, hC.dom, C.sign.pi_ne, h02, K.pow_neg_one, K.pow_two] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d at *
  simp only [mul_comm (2 : 𝕜)⁻¹ (I.fn _ _)]
  obtain ⟨hb0, hd, hb⟩ := hcs
  have hb : SquareRootDefinedAndNonzero I b := ⟨hb.1, hb0⟩
  obtain ⟨⟨ha, hr⟩, hv⟩ := hF
  have H := C.halfAnglePairLaws_arccos_neg_one_add hv.self_of_nhds hd ha
  obtain ⟨θ, hθ⟩ : ∃ θ : 𝕜 → 𝕜, ∀ v, θ v = I.fn .arccos (-1 + d * v ^ 2) := ⟨_, fun _ => rfl⟩
  simp only [← hθ] at *
  have hu := H.linear_in_angle_ne_zero C hb0 (neg_ne_zero.2 one_ne_zero) hr
  have hbi := S.inv _ hb
  have c1 := S.rootDefined_and_root_ne_zero hbi
  have c2 := S.rootDefined_and_root_ne_zero (S.squareRootDefinedAndNonzero_mul_of_pos (C.pos.inv _ C.pi_pos) hbi)
  have c3 := S.rootDefined_and_root_ne_zero (S.mul C.pi_pos hbi).1
  have k1 : I.root I.pi 2 * I.root (b⁻¹ * I.pi⁻¹) 2 = I.root b⁻¹ 2 := by
    rw [← (S.mul C.pi_pos (S.squareRootDefinedAndNonzero_mul_of_pos (C.pos.inv _ C.pi_pos) hbi)).2]
    congr 1
    have := C.sign.pi_ne
    field_simp
  have k2 := C.inv.root_sq _ c1.1
  have k3 := C.inv.root_sq _ c2.1
  have hpi := C.sign.rootPi
  have hpi1 := C.sign.rootPi_ne
  refine ⟨?_, ?_⟩
  · repeat' apply And.intro
    all_goals first
      | assumption
      | solve | simp [hb0, hd, c1, c2]
      | (filter_upwards [hv, H.eventually_p_ne_zero, hr] with v h1 h2 h3
         solve | simp_all)
  have hR := H.hasDerivAt_root_linear (a := a) (b := b) C hr.self_of_nhds hu
  obtain ⟨e1, e2⟩ := C.hasDerivAt_fresnelC_fresnelS_root_linear (c := 1) hS hC hb0 (one_pow 2)
    (by rw [k3, one_mul]; have := C.sign.pi_ne; field_simp) hR (C.inv.root_sq _ hr.self_of_nhds)
  obtain ⟨e1, e2⟩ := C.hasDerivAt_shifted_trig_combinations e1 e2
  have h := H.hasDerivAt_antiderivative_root (g := -2 * d⁻¹) hR
    (hasDerivAt_const_mul_of_factorization (l := -2 * d⁻¹ * I.root I.pi 2 * (I.root b⁻¹ 2)⁻¹) e1 (by
      rw [show -2 * d⁻¹ * I.root I.pi 2 * (I.root b⁻¹ 2)⁻¹ * I.root (b⁻¹ * I.pi⁻¹) 2 =
        -2 * d⁻¹ * (I.root b⁻¹ 2)⁻¹ * (I.root I.pi 2 * I.root (b⁻¹ * I.pi⁻¹) 2) by ring, k1]
      exact inv_mul_cancel_right₀ c1.2 _))
    (by field_simp)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [H.near, hv] with v h3 h4
  have h5 : I.cos (θ v * 2⁻¹) ^ 2 * (v⁻¹ * d⁻¹) = 2⁻¹ * v := by
    rw [h3]; field_simp
  linear_combination (2 * I.root (a + b * θ v) 2) * h5 + v * I.root (a + b * θ v) 2 * C.fn.half

/-- RUBI 5.1.6 #11 with the added condition, over ℝ. -/
theorem rubi05_01_06Rule011SqrtOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_06Rule011SqrtOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate.heads
    rubi05_01_06Rule011SqrtOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_06Rule011SqrtOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate.heads, rubi05_01_06Rule011SqrtOfLinearInArccosOfQuadraticBinomialClosedForm.heads, Heads.fresnelS, Heads.fresnelC],
    fun E hE => rubi05_01_06Rule011SqrtOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (HalfPowerDerivativeLaws.real E) (RadicandDerivativeLaws.real E)
      (FresnelSHeadHasItsMeaning.real (by simp [rubi05_01_06Rule011SqrtOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate.heads, rubi05_01_06Rule011SqrtOfLinearInArccosOfQuadraticBinomialClosedForm.heads]) hE)
      (FresnelCHeadHasItsMeaning.real (by simp [rubi05_01_06Rule011SqrtOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate.heads, rubi05_01_06Rule011SqrtOfLinearInArccosOfQuadraticBinomialClosedForm.heads]) hE)⟩

/-- RUBI 5.1.6 #11 with the added condition, over ℂ. -/
theorem rubi05_01_06Rule011SqrtOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi05_01_06Rule011SqrtOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate.heads
    rubi05_01_06Rule011SqrtOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_06Rule011SqrtOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate.heads, rubi05_01_06Rule011SqrtOfLinearInArccosOfQuadraticBinomialClosedForm.heads, Heads.fresnelS, Heads.fresnelC],
    fun E hE => rubi05_01_06Rule011SqrtOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (HalfPowerDerivativeLaws.complex E) (RadicandDerivativeLaws.complex E)
      (FresnelSHeadHasItsMeaning.complex (by simp [rubi05_01_06Rule011SqrtOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate.heads, rubi05_01_06Rule011SqrtOfLinearInArccosOfQuadraticBinomialClosedForm.heads]) hE)
      (FresnelCHeadHasItsMeaning.complex (by simp [rubi05_01_06Rule011SqrtOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate.heads, rubi05_01_06Rule011SqrtOfLinearInArccosOfQuadraticBinomialClosedForm.heads]) hE)⟩

open OSR.Calculus in
/-- `rubi05_01_06Rule011SqrtOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi05_01_06Rule011SqrtOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerateWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi05_01_06Rule011SqrtOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate.withConstantsOffCut with id := "integration.rubi05_01_06Rule011SqrtOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerateWithConstantsOffCut" }

/-- The heads of `rubi05_01_06Rule011SqrtOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerateWithConstantsOffCut`. -/
noncomputable def rubi05_01_06Rule011SqrtOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerateWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi05_01_06Rule011SqrtOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate.heads

theorem rubi05_01_06Rule011SqrtOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerateWithConstantsOffCut_holds_complex : OSR.Rubi.rubi05_01_06Rule011SqrtOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerateWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi05_01_06Rule011SqrtOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerateWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi05_01_06Rule011SqrtOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate.heads, rubi05_01_06Rule011SqrtOfLinearInArccosOfQuadraticBinomialClosedForm.heads] <;> decide) rubi05_01_06Rule011SqrtOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate_holds_off_all_cuts

/-- RUBI 5.1.6 #18 with the added condition, in any interpretation with these laws. -/
theorem rubi05_01_06Rule018OneOverSqrtOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate_holds_of_laws (K : PowerDerivativeLaws I P) (C : HalfPowerDerivativeLaws I P)
    (S : RadicandDerivativeLaws I P) (hS : FresnelSHeadHasItsMeaning I
    GS) (hC : FresnelCHeadHasItsMeaning I GC) :
    rubi05_01_06Rule018OneOverSqrtOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate.HoldsAwayFromExcludedPointsWithPowers I P := by
  refine ⟨excludedPointsAreIsolated_var, antiderivativeHoldsForAllExponents_excludedExpressionsNonzero.2 fun env hcs t hF => ?_⟩
  have h02 := HalfAnglePairLaws.two_ne_zero_of_laws C
  simp [ExcludedExpressionsNonzeroNear, rubi05_01_06Rule018OneOverSqrtOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hS.head,
    hS.dom, hC.head, hC.dom, C.sign.pi_ne, h02, K.pow_neg_one, K.pow_two] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d at *
  obtain ⟨hb0, hd, hb⟩ := hcs
  have hb : SquareRootDefinedAndNonzero I b := ⟨hb.1, hb0⟩
  obtain ⟨⟨⟨ha, hr⟩, hi⟩, hv⟩ := hF
  have H := C.halfAnglePairLaws_arccos_one_add hv.self_of_nhds hd ha
  obtain ⟨θ, hθ⟩ : ∃ θ : 𝕜 → 𝕜, ∀ v, θ v = I.fn .arccos (1 + d * v ^ 2) := ⟨_, fun _ => rfl⟩
  simp only [← hθ] at *
  have hr1 := hi.mono fun _ h => h.elim id (K.ne_zero _ _)
  have hu : ∀ᶠ v in 𝓝 t, a + b * θ v ≠ 0 := by
    filter_upwards [hr, hr1] with v h1 h2 h0
    have := C.inv.root_sq _ h1
    rw [h0] at this
    exact h2 (h0 ▸ (pow_eq_zero_iff two_ne_zero).1 this)
  have hbi := S.inv _ hb
  have c1 := S.rootDefined_and_root_ne_zero hbi
  have c2 := S.rootDefined_and_root_ne_zero (S.squareRootDefinedAndNonzero_mul_of_pos (C.pos.inv _ C.pi_pos) hbi)
  have c3 := S.rootDefined_and_root_ne_zero (S.mul C.pi_pos hbi).1
  have k1 : I.root I.pi 2 * I.root (b⁻¹ * I.pi⁻¹) 2 = I.root b⁻¹ 2 := by
    rw [← (S.mul C.pi_pos (S.squareRootDefinedAndNonzero_mul_of_pos (C.pos.inv _ C.pi_pos) hbi)).2]
    congr 1
    have := C.sign.pi_ne
    field_simp
  have k2 := C.inv.root_sq _ c1.1
  have k3 := C.inv.root_sq _ c2.1
  have k4 := (S.mul C.pi_pos hbi).2
  have hpi := C.sign.rootPi
  have hpi1 := C.sign.rootPi_ne
  refine ⟨?_, ?_⟩
  · repeat' apply And.intro
    all_goals first
      | assumption
      | solve | simp [hb0, hd, c2, c3]
      | (filter_upwards [hv, H.eventually_p_ne_zero, hr, hr1] with v h1 h2 h3 h4
         solve | simp_all)
  have hR := H.hasDerivAt_root_linear (a := a) (b := b) C hr.self_of_nhds hu.self_of_nhds
  obtain ⟨e1, e2⟩ := C.hasDerivAt_fresnelC_fresnelS_root_linear (c := 1) hS hC hb0 (one_pow 2)
    (by rw [k3, one_mul]; have := C.sign.pi_ne; field_simp) hR (C.inv.root_sq _ hr.self_of_nhds)
  obtain ⟨e1, e2⟩ := C.hasDerivAt_shifted_trig_combinations e1 e2
  have h := H.hasDerivAt_antiderivative_inv_root C (g := -(2 * d⁻¹ * b⁻¹)) hr1.self_of_nhds
    (hasDerivAt_const_mul_of_factorization (l := -2 * d⁻¹ * I.root (I.pi * b⁻¹) 2) e1 (by
      rw [k4]
      linear_combination -2 * d⁻¹ * I.root b⁻¹ 2 * k1 - 2 * d⁻¹ * k2))
    (by field_simp)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [H.near, hv] with v h3 h4
  ring

/-- RUBI 5.1.6 #18 with the added condition, over ℝ. -/
theorem rubi05_01_06Rule018OneOverSqrtOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_06Rule018OneOverSqrtOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate.heads
    rubi05_01_06Rule018OneOverSqrtOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_06Rule018OneOverSqrtOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate.heads, rubi05_01_06Rule018OneOverSqrtOfLinearInArccosOfQuadraticBinomialClosedForm.heads, Heads.fresnelS, Heads.fresnelC],
    fun E hE => rubi05_01_06Rule018OneOverSqrtOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (HalfPowerDerivativeLaws.real E) (RadicandDerivativeLaws.real E)
      (FresnelSHeadHasItsMeaning.real (by simp [rubi05_01_06Rule018OneOverSqrtOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate.heads, rubi05_01_06Rule018OneOverSqrtOfLinearInArccosOfQuadraticBinomialClosedForm.heads]) hE)
      (FresnelCHeadHasItsMeaning.real (by simp [rubi05_01_06Rule018OneOverSqrtOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate.heads, rubi05_01_06Rule018OneOverSqrtOfLinearInArccosOfQuadraticBinomialClosedForm.heads]) hE)⟩

/-- RUBI 5.1.6 #18 with the added condition, over ℂ. -/
theorem rubi05_01_06Rule018OneOverSqrtOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi05_01_06Rule018OneOverSqrtOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate.heads
    rubi05_01_06Rule018OneOverSqrtOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_06Rule018OneOverSqrtOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate.heads, rubi05_01_06Rule018OneOverSqrtOfLinearInArccosOfQuadraticBinomialClosedForm.heads, Heads.fresnelS, Heads.fresnelC],
    fun E hE => rubi05_01_06Rule018OneOverSqrtOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (HalfPowerDerivativeLaws.complex E) (RadicandDerivativeLaws.complex E)
      (FresnelSHeadHasItsMeaning.complex (by simp [rubi05_01_06Rule018OneOverSqrtOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate.heads, rubi05_01_06Rule018OneOverSqrtOfLinearInArccosOfQuadraticBinomialClosedForm.heads]) hE)
      (FresnelCHeadHasItsMeaning.complex (by simp [rubi05_01_06Rule018OneOverSqrtOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate.heads, rubi05_01_06Rule018OneOverSqrtOfLinearInArccosOfQuadraticBinomialClosedForm.heads]) hE)⟩

open OSR.Calculus in
/-- `rubi05_01_06Rule018OneOverSqrtOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi05_01_06Rule018OneOverSqrtOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerateWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi05_01_06Rule018OneOverSqrtOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate.withConstantsOffCut with id := "integration.rubi05_01_06Rule018OneOverSqrtOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerateWithConstantsOffCut" }

/-- The heads of `rubi05_01_06Rule018OneOverSqrtOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerateWithConstantsOffCut`. -/
noncomputable def rubi05_01_06Rule018OneOverSqrtOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerateWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi05_01_06Rule018OneOverSqrtOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate.heads

theorem rubi05_01_06Rule018OneOverSqrtOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerateWithConstantsOffCut_holds_complex : OSR.Rubi.rubi05_01_06Rule018OneOverSqrtOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerateWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi05_01_06Rule018OneOverSqrtOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerateWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi05_01_06Rule018OneOverSqrtOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate.heads, rubi05_01_06Rule018OneOverSqrtOfLinearInArccosOfQuadraticBinomialClosedForm.heads] <;> decide) rubi05_01_06Rule018OneOverSqrtOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate_holds_off_all_cuts

/-- RUBI 5.1.6 #19 with the added condition, in any interpretation with these laws. -/
theorem rubi05_01_06Rule019OneOverSqrtOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate_holds_of_laws (K : PowerDerivativeLaws I P) (C : HalfPowerDerivativeLaws I P)
    (S : RadicandDerivativeLaws I P) (hS : FresnelSHeadHasItsMeaning I
    GS) (hC : FresnelCHeadHasItsMeaning I GC) :
    rubi05_01_06Rule019OneOverSqrtOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate.HoldsAwayFromExcludedPointsWithPowers I P := by
  refine ⟨excludedPointsAreIsolated_var, antiderivativeHoldsForAllExponents_excludedExpressionsNonzero.2 fun env hcs t hF => ?_⟩
  have h02 := HalfAnglePairLaws.two_ne_zero_of_laws C
  simp [ExcludedExpressionsNonzeroNear, rubi05_01_06Rule019OneOverSqrtOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hS.head,
    hS.dom, hC.head, hC.dom, C.sign.pi_ne, h02, K.pow_neg_one, K.pow_two] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d at *
  obtain ⟨hb0, hd, hb⟩ := hcs
  have hb : SquareRootDefinedAndNonzero I b := ⟨hb.1, hb0⟩
  obtain ⟨⟨⟨ha, hr⟩, hi⟩, hv⟩ := hF
  have H := C.halfAnglePairLaws_arccos_neg_one_add hv.self_of_nhds hd ha
  obtain ⟨θ, hθ⟩ : ∃ θ : 𝕜 → 𝕜, ∀ v, θ v = I.fn .arccos (-1 + d * v ^ 2) := ⟨_, fun _ => rfl⟩
  simp only [← hθ] at *
  have hr1 := hi.mono fun _ h => h.elim id (K.ne_zero _ _)
  have hu : ∀ᶠ v in 𝓝 t, a + b * θ v ≠ 0 := by
    filter_upwards [hr, hr1] with v h1 h2 h0
    have := C.inv.root_sq _ h1
    rw [h0] at this
    exact h2 (h0 ▸ (pow_eq_zero_iff two_ne_zero).1 this)
  have hbi := S.inv _ hb
  have c1 := S.rootDefined_and_root_ne_zero hbi
  have c2 := S.rootDefined_and_root_ne_zero (S.squareRootDefinedAndNonzero_mul_of_pos (C.pos.inv _ C.pi_pos) hbi)
  have c3 := S.rootDefined_and_root_ne_zero (S.mul C.pi_pos hbi).1
  have k1 : I.root I.pi 2 * I.root (b⁻¹ * I.pi⁻¹) 2 = I.root b⁻¹ 2 := by
    rw [← (S.mul C.pi_pos (S.squareRootDefinedAndNonzero_mul_of_pos (C.pos.inv _ C.pi_pos) hbi)).2]
    congr 1
    have := C.sign.pi_ne
    field_simp
  have k2 := C.inv.root_sq _ c1.1
  have k3 := C.inv.root_sq _ c2.1
  have k4 := (S.mul C.pi_pos hbi).2
  have hpi := C.sign.rootPi
  have hpi1 := C.sign.rootPi_ne
  refine ⟨?_, ?_⟩
  · repeat' apply And.intro
    all_goals first
      | assumption
      | solve | simp [hb0, hd, c2, c3]
      | (filter_upwards [hv, H.eventually_p_ne_zero, hr, hr1] with v h1 h2 h3 h4
         solve | simp_all)
  have hR := H.hasDerivAt_root_linear (a := a) (b := b) C hr.self_of_nhds hu.self_of_nhds
  obtain ⟨e1, e2⟩ := C.hasDerivAt_fresnelC_fresnelS_root_linear (c := 1) hS hC hb0 (one_pow 2)
    (by rw [k3, one_mul]; have := C.sign.pi_ne; field_simp) hR (C.inv.root_sq _ hr.self_of_nhds)
  obtain ⟨e1, e2⟩ := C.hasDerivAt_shifted_trig_combinations e1 e2
  have h := H.hasDerivAt_antiderivative_inv_root C (g := -(2 * d⁻¹ * b⁻¹)) hr1.self_of_nhds
    (hasDerivAt_const_mul_of_factorization (l := -2 * d⁻¹ * I.root (I.pi * b⁻¹) 2) e2 (by
      rw [k4]
      linear_combination -2 * d⁻¹ * I.root b⁻¹ 2 * k1 - 2 * d⁻¹ * k2))
    (by field_simp)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [H.near, hv] with v h3 h4
  ring

/-- RUBI 5.1.6 #19 with the added condition, over ℝ. -/
theorem rubi05_01_06Rule019OneOverSqrtOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_06Rule019OneOverSqrtOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate.heads
    rubi05_01_06Rule019OneOverSqrtOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_06Rule019OneOverSqrtOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate.heads, rubi05_01_06Rule019OneOverSqrtOfLinearInArccosOfQuadraticBinomialClosedForm.heads, Heads.fresnelS, Heads.fresnelC],
    fun E hE => rubi05_01_06Rule019OneOverSqrtOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (HalfPowerDerivativeLaws.real E) (RadicandDerivativeLaws.real E)
      (FresnelSHeadHasItsMeaning.real (by simp [rubi05_01_06Rule019OneOverSqrtOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate.heads, rubi05_01_06Rule019OneOverSqrtOfLinearInArccosOfQuadraticBinomialClosedForm.heads]) hE)
      (FresnelCHeadHasItsMeaning.real (by simp [rubi05_01_06Rule019OneOverSqrtOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate.heads, rubi05_01_06Rule019OneOverSqrtOfLinearInArccosOfQuadraticBinomialClosedForm.heads]) hE)⟩

/-- RUBI 5.1.6 #19 with the added condition, over ℂ. -/
theorem rubi05_01_06Rule019OneOverSqrtOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi05_01_06Rule019OneOverSqrtOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate.heads
    rubi05_01_06Rule019OneOverSqrtOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_06Rule019OneOverSqrtOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate.heads, rubi05_01_06Rule019OneOverSqrtOfLinearInArccosOfQuadraticBinomialClosedForm.heads, Heads.fresnelS, Heads.fresnelC],
    fun E hE => rubi05_01_06Rule019OneOverSqrtOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (HalfPowerDerivativeLaws.complex E) (RadicandDerivativeLaws.complex E)
      (FresnelSHeadHasItsMeaning.complex (by simp [rubi05_01_06Rule019OneOverSqrtOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate.heads, rubi05_01_06Rule019OneOverSqrtOfLinearInArccosOfQuadraticBinomialClosedForm.heads]) hE)
      (FresnelCHeadHasItsMeaning.complex (by simp [rubi05_01_06Rule019OneOverSqrtOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate.heads, rubi05_01_06Rule019OneOverSqrtOfLinearInArccosOfQuadraticBinomialClosedForm.heads]) hE)⟩

open OSR.Calculus in
/-- `rubi05_01_06Rule019OneOverSqrtOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi05_01_06Rule019OneOverSqrtOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerateWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi05_01_06Rule019OneOverSqrtOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate.withConstantsOffCut with id := "integration.rubi05_01_06Rule019OneOverSqrtOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerateWithConstantsOffCut" }

/-- The heads of `rubi05_01_06Rule019OneOverSqrtOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerateWithConstantsOffCut`. -/
noncomputable def rubi05_01_06Rule019OneOverSqrtOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerateWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi05_01_06Rule019OneOverSqrtOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate.heads

theorem rubi05_01_06Rule019OneOverSqrtOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerateWithConstantsOffCut_holds_complex : OSR.Rubi.rubi05_01_06Rule019OneOverSqrtOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerateWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi05_01_06Rule019OneOverSqrtOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerateWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi05_01_06Rule019OneOverSqrtOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate.heads, rubi05_01_06Rule019OneOverSqrtOfLinearInArccosOfQuadraticBinomialClosedForm.heads] <;> decide) rubi05_01_06Rule019OneOverSqrtOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate_holds_off_all_cuts

/-- RUBI 5.1.6 #21 with the added condition, in any interpretation with these laws. -/
theorem rubi05_01_06Rule021OneOverThreeHalvesPowerOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate_holds_of_laws (K : PowerDerivativeLaws I P) (C : HalfPowerDerivativeLaws I P)
    (S : RadicandDerivativeLaws I P) (hS : FresnelSHeadHasItsMeaning I
    GS) (hC : FresnelCHeadHasItsMeaning I GC) :
    rubi05_01_06Rule021OneOverThreeHalvesPowerOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate.HoldsAwayFromExcludedPointsWithPowers I P := by
  refine ⟨excludedPointsAreIsolated_var, antiderivativeHoldsForAllExponents_excludedExpressionsNonzero.2 fun env hcs t hF => ?_⟩
  have h02 := HalfAnglePairLaws.two_ne_zero_of_laws C
  simp [ExcludedExpressionsNonzeroNear, rubi05_01_06Rule021OneOverThreeHalvesPowerOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hS.head,
    hS.dom, hC.head, hC.dom, C.sign.pi_ne, I.toInt?_eq, h02, K.pow_neg_one, K.pow_two,
    pow_four_eq K] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d at *
  obtain ⟨hb0, hd, hb⟩ := hcs
  have hb : SquareRootDefinedAndNonzero I b := ⟨hb.1, hb0⟩
  obtain ⟨⟨⟨ha, hp⟩, hi⟩, hv⟩ := hF
  have H := C.halfAnglePairLaws_arccos_one_add hv.self_of_nhds hd ha
  have hq : ∀ᶠ v in 𝓝 t, _ := ha.mono fun v h =>
    C.roots_eq_half_arccos (r₁ := -(d * v ^ 2)) (r₂ := 2 + d * v ^ 2)
      (r₃ := -(2 * d * v ^ 2) + -(d ^ 2 * v ^ 4)) h (by ring) (by ring) (by ring)
  obtain ⟨θ, hθ⟩ : ∃ θ : 𝕜 → 𝕜, ∀ v, θ v = I.fn .arccos (1 + d * v ^ 2) := ⟨_, fun _ => rfl⟩
  simp only [← hθ] at *
  have hu : ∀ᶠ v in 𝓝 t, a + b * θ v ≠ 0 := by
    filter_upwards [hp, hi] with v h1 h2 h0
    refine h2.elim (fun h => h ?_) fun h => K.ne_zero _ _ h ?_ <;>
      rw [(C.three_half _ (h1.resolve_left fun ⟨n, h, _⟩ => C.not_int n h)).2, h0, zero_mul]
  have hr3 := hp.mono fun v h => C.three_half _ (h.resolve_left fun ⟨n, h, _⟩ => C.not_int n h)
  have hr := hr3.mono fun _ h => h.1
  have hr1 : ∀ᶠ v in 𝓝 t, I.root (a + b * θ v) 2 ≠ 0 := by
    filter_upwards [hr, hu] with v h1 h2 using C.inv.root_ne_zero h1 h2
  have c4 := S.powDefined_of_squareRootDefinedAndNonzero (S.inv _ hb) (3 * 2⁻¹)
  have hbi := S.inv _ hb
  have c1 := S.rootDefined_and_root_ne_zero hbi
  have c2 := S.rootDefined_and_root_ne_zero (S.squareRootDefinedAndNonzero_mul_of_pos (C.pos.inv _ C.pi_pos) hbi)
  have c3 := S.rootDefined_and_root_ne_zero (S.mul C.pi_pos hbi).1
  have k1 : I.root I.pi 2 * I.root (b⁻¹ * I.pi⁻¹) 2 = I.root b⁻¹ 2 := by
    rw [← (S.mul C.pi_pos (S.squareRootDefinedAndNonzero_mul_of_pos (C.pos.inv _ C.pi_pos) hbi)).2]
    congr 1
    have := C.sign.pi_ne
    field_simp
  have k2 := C.inv.root_sq _ c1.1
  have k3 := C.inv.root_sq _ c2.1
  have hpi := C.sign.rootPi
  have hpi1 := C.sign.rootPi_ne
  refine ⟨?_, ?_⟩
  · repeat' apply And.intro
    all_goals first
      | assumption
      | solve | simp [hb0, hd, c2, c4]
      | (filter_upwards [hv, H.eventually_p_ne_zero, hr, hr1, hq] with v h1 h2 h3 h4 h9
         solve | simp_all)
  have hR := H.hasDerivAt_root_linear (a := a) (b := b) C hr.self_of_nhds hu.self_of_nhds
  obtain ⟨e1, e2⟩ := C.hasDerivAt_fresnelC_fresnelS_root_linear (c := 1) hS hC hb0 (one_pow 2)
    (by rw [k3, one_mul]; have := C.sign.pi_ne; field_simp) hR (C.inv.root_sq _ hr.self_of_nhds)
  obtain ⟨e1, e2⟩ := C.hasDerivAt_shifted_trig_combinations e1 e2
  have h := H.hasDerivAt_antiderivative_inv_three_halves C (g := 2 * d⁻¹ * (b⁻¹ * b⁻¹)) (h := 2 * d⁻¹ * b⁻¹) hb0 hr.self_of_nhds
      hu.self_of_nhds
    (hasDerivAt_const_mul_of_factorization (l := 2 * d⁻¹ * (b⁻¹ * I.root b⁻¹ 2) * I.root I.pi 2) e2 (by
      linear_combination 2 * d⁻¹ * b⁻¹ * I.root b⁻¹ 2 * k1 + 2 * d⁻¹ * b⁻¹ * k2))
    (by field_simp) (by field_simp)
  rw [← hr3.self_of_nhds.2] at h
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [H.near, hv, hq] with v h3 h4 h5
  rw [(C.three_half _ c4).2]
  linear_combination ((I.root (a + b * θ v) 2)⁻¹ * (v⁻¹ * (d⁻¹ * b⁻¹))) * h5.2.2.2

/-- RUBI 5.1.6 #21 with the added condition, over ℝ. -/
theorem rubi05_01_06Rule021OneOverThreeHalvesPowerOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_06Rule021OneOverThreeHalvesPowerOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate.heads
    rubi05_01_06Rule021OneOverThreeHalvesPowerOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_06Rule021OneOverThreeHalvesPowerOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate.heads, rubi05_01_06Rule021OneOverThreeHalvesPowerOfLinearInArccosOfQuadraticBinomialClosedForm.heads, Heads.fresnelS, Heads.fresnelC],
    fun E hE => rubi05_01_06Rule021OneOverThreeHalvesPowerOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (HalfPowerDerivativeLaws.real E) (RadicandDerivativeLaws.real E)
      (FresnelSHeadHasItsMeaning.real (by simp [rubi05_01_06Rule021OneOverThreeHalvesPowerOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate.heads, rubi05_01_06Rule021OneOverThreeHalvesPowerOfLinearInArccosOfQuadraticBinomialClosedForm.heads]) hE)
      (FresnelCHeadHasItsMeaning.real (by simp [rubi05_01_06Rule021OneOverThreeHalvesPowerOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate.heads, rubi05_01_06Rule021OneOverThreeHalvesPowerOfLinearInArccosOfQuadraticBinomialClosedForm.heads]) hE)⟩

/-- RUBI 5.1.6 #21 with the added condition, over ℂ. -/
theorem rubi05_01_06Rule021OneOverThreeHalvesPowerOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi05_01_06Rule021OneOverThreeHalvesPowerOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate.heads
    rubi05_01_06Rule021OneOverThreeHalvesPowerOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_06Rule021OneOverThreeHalvesPowerOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate.heads, rubi05_01_06Rule021OneOverThreeHalvesPowerOfLinearInArccosOfQuadraticBinomialClosedForm.heads, Heads.fresnelS, Heads.fresnelC],
    fun E hE => rubi05_01_06Rule021OneOverThreeHalvesPowerOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (HalfPowerDerivativeLaws.complex E) (RadicandDerivativeLaws.complex E)
      (FresnelSHeadHasItsMeaning.complex (by simp [rubi05_01_06Rule021OneOverThreeHalvesPowerOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate.heads, rubi05_01_06Rule021OneOverThreeHalvesPowerOfLinearInArccosOfQuadraticBinomialClosedForm.heads]) hE)
      (FresnelCHeadHasItsMeaning.complex (by simp [rubi05_01_06Rule021OneOverThreeHalvesPowerOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate.heads, rubi05_01_06Rule021OneOverThreeHalvesPowerOfLinearInArccosOfQuadraticBinomialClosedForm.heads]) hE)⟩

open OSR.Calculus in
/-- `rubi05_01_06Rule021OneOverThreeHalvesPowerOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi05_01_06Rule021OneOverThreeHalvesPowerOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerateWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi05_01_06Rule021OneOverThreeHalvesPowerOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate.withConstantsOffCut with id := "integration.rubi05_01_06Rule021OneOverThreeHalvesPowerOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerateWithConstantsOffCut" }

/-- The heads of `rubi05_01_06Rule021OneOverThreeHalvesPowerOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerateWithConstantsOffCut`. -/
noncomputable def rubi05_01_06Rule021OneOverThreeHalvesPowerOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerateWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi05_01_06Rule021OneOverThreeHalvesPowerOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate.heads

theorem rubi05_01_06Rule021OneOverThreeHalvesPowerOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerateWithConstantsOffCut_holds_complex : OSR.Rubi.rubi05_01_06Rule021OneOverThreeHalvesPowerOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerateWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi05_01_06Rule021OneOverThreeHalvesPowerOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerateWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi05_01_06Rule021OneOverThreeHalvesPowerOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate.heads, rubi05_01_06Rule021OneOverThreeHalvesPowerOfLinearInArccosOfQuadraticBinomialClosedForm.heads] <;> decide) rubi05_01_06Rule021OneOverThreeHalvesPowerOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate_holds_off_all_cuts

/-- RUBI 5.1.6 #22 with the added condition, in any interpretation with these laws. -/
theorem rubi05_01_06Rule022OneOverThreeHalvesPowerOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate_holds_of_laws (K : PowerDerivativeLaws I P) (C : HalfPowerDerivativeLaws I P)
    (S : RadicandDerivativeLaws I P) (hS : FresnelSHeadHasItsMeaning I
    GS) (hC : FresnelCHeadHasItsMeaning I GC) :
    rubi05_01_06Rule022OneOverThreeHalvesPowerOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate.HoldsAwayFromExcludedPointsWithPowers I P := by
  refine ⟨excludedPointsAreIsolated_var, antiderivativeHoldsForAllExponents_excludedExpressionsNonzero.2 fun env hcs t hF => ?_⟩
  have h02 := HalfAnglePairLaws.two_ne_zero_of_laws C
  simp [ExcludedExpressionsNonzeroNear, rubi05_01_06Rule022OneOverThreeHalvesPowerOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hS.head,
    hS.dom, hC.head, hC.dom, C.sign.pi_ne, I.toInt?_eq, h02, K.pow_neg_one, K.pow_two,
    pow_four_eq K] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d at *
  obtain ⟨hb0, hd, hb⟩ := hcs
  have hb : SquareRootDefinedAndNonzero I b := ⟨hb.1, hb0⟩
  obtain ⟨⟨⟨ha, hp⟩, hi⟩, hv⟩ := hF
  have H := C.halfAnglePairLaws_arccos_neg_one_add hv.self_of_nhds hd ha
  have hq : ∀ᶠ v in 𝓝 t, _ := ha.mono fun v h =>
    C.roots_eq_half_arccos (r₁ := 2 - d * v ^ 2) (r₂ := d * v ^ 2)
      (r₃ := 2 * d * v ^ 2 + -(d ^ 2 * v ^ 4)) h (by ring) (by ring) (by ring)
  obtain ⟨θ, hθ⟩ : ∃ θ : 𝕜 → 𝕜, ∀ v, θ v = I.fn .arccos (-1 + d * v ^ 2) := ⟨_, fun _ => rfl⟩
  simp only [← hθ] at *
  have hu : ∀ᶠ v in 𝓝 t, a + b * θ v ≠ 0 := by
    filter_upwards [hp, hi] with v h1 h2 h0
    refine h2.elim (fun h => h ?_) fun h => K.ne_zero _ _ h ?_ <;>
      rw [(C.three_half _ (h1.resolve_left fun ⟨n, h, _⟩ => C.not_int n h)).2, h0, zero_mul]
  have hr3 := hp.mono fun v h => C.three_half _ (h.resolve_left fun ⟨n, h, _⟩ => C.not_int n h)
  have hr := hr3.mono fun _ h => h.1
  have hr1 : ∀ᶠ v in 𝓝 t, I.root (a + b * θ v) 2 ≠ 0 := by
    filter_upwards [hr, hu] with v h1 h2 using C.inv.root_ne_zero h1 h2
  have c4 := S.powDefined_of_squareRootDefinedAndNonzero (S.inv _ hb) (3 * 2⁻¹)
  have hbi := S.inv _ hb
  have c1 := S.rootDefined_and_root_ne_zero hbi
  have c2 := S.rootDefined_and_root_ne_zero (S.squareRootDefinedAndNonzero_mul_of_pos (C.pos.inv _ C.pi_pos) hbi)
  have c3 := S.rootDefined_and_root_ne_zero (S.mul C.pi_pos hbi).1
  have k1 : I.root I.pi 2 * I.root (b⁻¹ * I.pi⁻¹) 2 = I.root b⁻¹ 2 := by
    rw [← (S.mul C.pi_pos (S.squareRootDefinedAndNonzero_mul_of_pos (C.pos.inv _ C.pi_pos) hbi)).2]
    congr 1
    have := C.sign.pi_ne
    field_simp
  have k2 := C.inv.root_sq _ c1.1
  have k3 := C.inv.root_sq _ c2.1
  have hpi := C.sign.rootPi
  have hpi1 := C.sign.rootPi_ne
  refine ⟨?_, ?_⟩
  · repeat' apply And.intro
    all_goals first
      | assumption
      | solve | simp [hb0, hd, c2, c4]
      | (filter_upwards [hv, H.eventually_p_ne_zero, hr, hr1, hq] with v h1 h2 h3 h4 h9
         solve | simp_all)
  have hR := H.hasDerivAt_root_linear (a := a) (b := b) C hr.self_of_nhds hu.self_of_nhds
  obtain ⟨e1, e2⟩ := C.hasDerivAt_fresnelC_fresnelS_root_linear (c := 1) hS hC hb0 (one_pow 2)
    (by rw [k3, one_mul]; have := C.sign.pi_ne; field_simp) hR (C.inv.root_sq _ hr.self_of_nhds)
  obtain ⟨e1, e2⟩ := C.hasDerivAt_shifted_trig_combinations e1 e2
  have h := H.hasDerivAt_antiderivative_inv_three_halves C (g := -2 * d⁻¹ * (b⁻¹ * b⁻¹)) (h := 2 * d⁻¹ * b⁻¹) hb0
      hr.self_of_nhds hu.self_of_nhds
    (hasDerivAt_const_mul_of_factorization (l := -2 * d⁻¹ * (b⁻¹ * I.root b⁻¹ 2) * I.root I.pi 2) e1 (by
      linear_combination -2 * d⁻¹ * b⁻¹ * I.root b⁻¹ 2 * k1 - 2 * d⁻¹ * b⁻¹ * k2))
    (by field_simp) (by field_simp)
  rw [← hr3.self_of_nhds.2] at h
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [H.near, hv, hq] with v h3 h4 h5
  rw [(C.three_half _ c4).2]
  linear_combination ((I.root (a + b * θ v) 2)⁻¹ * (v⁻¹ * (d⁻¹ * b⁻¹))) * h5.2.2.2

/-- RUBI 5.1.6 #22 with the added condition, over ℝ. -/
theorem rubi05_01_06Rule022OneOverThreeHalvesPowerOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_06Rule022OneOverThreeHalvesPowerOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate.heads
    rubi05_01_06Rule022OneOverThreeHalvesPowerOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_06Rule022OneOverThreeHalvesPowerOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate.heads, rubi05_01_06Rule022OneOverThreeHalvesPowerOfLinearInArccosOfQuadraticBinomialClosedForm.heads, Heads.fresnelS, Heads.fresnelC],
    fun E hE => rubi05_01_06Rule022OneOverThreeHalvesPowerOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (HalfPowerDerivativeLaws.real E) (RadicandDerivativeLaws.real E)
      (FresnelSHeadHasItsMeaning.real (by simp [rubi05_01_06Rule022OneOverThreeHalvesPowerOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate.heads, rubi05_01_06Rule022OneOverThreeHalvesPowerOfLinearInArccosOfQuadraticBinomialClosedForm.heads]) hE)
      (FresnelCHeadHasItsMeaning.real (by simp [rubi05_01_06Rule022OneOverThreeHalvesPowerOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate.heads, rubi05_01_06Rule022OneOverThreeHalvesPowerOfLinearInArccosOfQuadraticBinomialClosedForm.heads]) hE)⟩

/-- RUBI 5.1.6 #22 with the added condition, over ℂ. -/
theorem rubi05_01_06Rule022OneOverThreeHalvesPowerOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi05_01_06Rule022OneOverThreeHalvesPowerOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate.heads
    rubi05_01_06Rule022OneOverThreeHalvesPowerOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_06Rule022OneOverThreeHalvesPowerOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate.heads, rubi05_01_06Rule022OneOverThreeHalvesPowerOfLinearInArccosOfQuadraticBinomialClosedForm.heads, Heads.fresnelS, Heads.fresnelC],
    fun E hE => rubi05_01_06Rule022OneOverThreeHalvesPowerOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (HalfPowerDerivativeLaws.complex E) (RadicandDerivativeLaws.complex E)
      (FresnelSHeadHasItsMeaning.complex (by simp [rubi05_01_06Rule022OneOverThreeHalvesPowerOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate.heads, rubi05_01_06Rule022OneOverThreeHalvesPowerOfLinearInArccosOfQuadraticBinomialClosedForm.heads]) hE)
      (FresnelCHeadHasItsMeaning.complex (by simp [rubi05_01_06Rule022OneOverThreeHalvesPowerOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate.heads, rubi05_01_06Rule022OneOverThreeHalvesPowerOfLinearInArccosOfQuadraticBinomialClosedForm.heads]) hE)⟩

open OSR.Calculus in
/-- `rubi05_01_06Rule022OneOverThreeHalvesPowerOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi05_01_06Rule022OneOverThreeHalvesPowerOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerateWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi05_01_06Rule022OneOverThreeHalvesPowerOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate.withConstantsOffCut with id := "integration.rubi05_01_06Rule022OneOverThreeHalvesPowerOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerateWithConstantsOffCut" }

/-- The heads of `rubi05_01_06Rule022OneOverThreeHalvesPowerOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerateWithConstantsOffCut`. -/
noncomputable def rubi05_01_06Rule022OneOverThreeHalvesPowerOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerateWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi05_01_06Rule022OneOverThreeHalvesPowerOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate.heads

theorem rubi05_01_06Rule022OneOverThreeHalvesPowerOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerateWithConstantsOffCut_holds_complex : OSR.Rubi.rubi05_01_06Rule022OneOverThreeHalvesPowerOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerateWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi05_01_06Rule022OneOverThreeHalvesPowerOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerateWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi05_01_06Rule022OneOverThreeHalvesPowerOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate.heads, rubi05_01_06Rule022OneOverThreeHalvesPowerOfLinearInArccosOfQuadraticBinomialClosedForm.heads] <;> decide) rubi05_01_06Rule022OneOverThreeHalvesPowerOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate_holds_off_all_cuts

/-- RUBI 5.1.6 #9 with the added condition, in any interpretation with these laws. -/
theorem rubi05_01_06Rule009SqrtOfLinearInArcsinOfQuadraticBinomialClosedFormNondegenerate_holds_of_laws (K : PowerDerivativeLaws I P) (C : HalfPowerDerivativeLaws I P) (hS : FresnelSHeadHasItsMeaning I
    GS) (hC : FresnelCHeadHasItsMeaning I GC) :
    rubi05_01_06Rule009SqrtOfLinearInArcsinOfQuadraticBinomialClosedFormNondegenerate.HoldsAwayFromExcludedPointsWithPowers I P := by
  refine ⟨excludedPointsAreIsolated_var, antiderivativeHoldsForAllExponents_excludedExpressionsNonzero.2 fun env hcs t hF => ?_⟩
  have h02 := HalfAnglePairLaws.two_ne_zero_of_laws C
  simp [ExcludedExpressionsNonzeroNear, rubi05_01_06Rule009SqrtOfLinearInArcsinOfQuadraticBinomialClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hS.head,
    hS.dom, hC.head, hC.dom, C.sign.pi_ne, h02, K.pow_neg_one, K.pow_two] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨hc, hb0, hc0, hd, hb⟩ := hcs
  replace hc : c ^ 2 = 1 := by rcases hc with rfl | rfl <;> norm_num
  obtain ⟨⟨ha, hr⟩, hv⟩ := hF
  have H := C.halfAnglePairLaws_arcsin_of_sq_eq_one hv.self_of_nhds hd hc ha
  obtain ⟨θ, hθ⟩ : ∃ θ : 𝕜 → 𝕜, ∀ v, θ v = I.fn .arcsin (c + d * v ^ 2) := ⟨_, fun _ => rfl⟩
  simp only [← hθ] at *
  have hu := H.linear_in_angle_ne_zero C hb0 (h02) hr
  have hbi : I.lt 0 (c * b⁻¹) := by
    have h := C.pos.mul _ _ hb (C.pos.inv _ (C.pos.mul _ _ hb hb))
    rwa [show c * b * (c * b * (c * b))⁻¹ = c * b⁻¹ by
      field_simp; linear_combination -hc] at h
  have hbp := C.pos.mul _ _ hbi (C.pos.inv _ C.pi_pos)
  rw [mul_assoc] at hbp
  have c1 := C.root_pos _ hbi
  have c2 := C.root_pos _ hbp
  have k1 : I.root I.pi 2 * I.root (c * (b⁻¹ * I.pi⁻¹)) 2 = I.root (c * b⁻¹) 2 := by
    rw [← C.root_mul _ _ C.pi_pos hbp]
    congr 1
    have := C.sign.pi_ne
    field_simp
  have k2 := C.inv.root_sq _ c1.1
  have k3 := C.inv.root_sq _ c2.1
  have hpi := C.sign.rootPi
  have hpi1 := C.sign.rootPi_ne
  refine ⟨?_, ?_⟩
  · repeat' apply And.intro
    all_goals first
      | assumption
      | solve | simp [hb0, c1, c2]
      | (filter_upwards [hv, H.eventually_p_ne_zero, hr] with v h1 h2 h3
         solve | simp_all)
  have hR := H.hasDerivAt_root_linear (a := a) (b := b) C hr.self_of_nhds hu
  obtain ⟨e1, e2⟩ := C.hasDerivAt_fresnelC_fresnelS_root_linear hS hC hb0 hc
    (by rw [k3]; have := C.sign.pi_ne; field_simp) hR (C.inv.root_sq _ hr.self_of_nhds)
  obtain ⟨e1, e2⟩ := C.hasDerivAt_shifted_trig_combinations_of_sign hc e1 e2
  have h := H.hasDerivAt_antiderivative_root (g := c * d⁻¹) hR
    (hasDerivAt_const_mul_of_factorization (l := c * d⁻¹ * I.root I.pi 2 * (I.root (c * b⁻¹) 2)⁻¹) e1 (by
      rw [show c * d⁻¹ * I.root I.pi 2 * (I.root (c * b⁻¹) 2)⁻¹ * I.root (c * (b⁻¹ * I.pi⁻¹)) 2 =
        c * d⁻¹ * (I.root (c * b⁻¹) 2)⁻¹ * (I.root I.pi 2 * I.root (c * (b⁻¹ * I.pi⁻¹)) 2) by ring,
            k1]
      exact inv_mul_cancel_right₀ c1.2 _))
    (by field_simp; linear_combination -hc)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [H.near, hv, H.eventually_div_p_eq_mul_p_div] with v h3 h4 h6
  have h7 : v * (I.cos (θ v * 2⁻¹) + -(c * I.sin (θ v * 2⁻¹)))⁻¹ = -(c * d⁻¹) * ((I.cos (θ v * 2⁻¹)
      + -(c * I.sin (θ v * 2⁻¹))) * v⁻¹) := by
    rw [h6, inv_neg_mul_of_sq_eq_one hc hd]
  linear_combination -(I.root I.pi 2 * (I.root (c * b⁻¹) 2)⁻¹ *
    ((I.cos (a * (b⁻¹ * 2⁻¹)) + c * I.sin (a * (b⁻¹ * 2⁻¹))) * GC (I.root (c * (b⁻¹ * I.pi⁻¹)) 2 *
        I.root (a + b * θ v) 2) - (I.cos (a * (b⁻¹ * 2⁻¹)) - c * I.sin (a * (b⁻¹ * 2⁻¹))) * GS
        (I.root (c * (b⁻¹ * I.pi⁻¹)) 2 * I.root (a + b * θ v) 2))) * h7

/-- RUBI 5.1.6 #9 with the added condition, over ℝ. -/
theorem rubi05_01_06Rule009SqrtOfLinearInArcsinOfQuadraticBinomialClosedFormNondegenerate_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_06Rule009SqrtOfLinearInArcsinOfQuadraticBinomialClosedFormNondegenerate.heads
    rubi05_01_06Rule009SqrtOfLinearInArcsinOfQuadraticBinomialClosedFormNondegenerate .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_06Rule009SqrtOfLinearInArcsinOfQuadraticBinomialClosedFormNondegenerate.heads, rubi05_01_06Rule009SqrtOfLinearInArcsinOfQuadraticBinomialClosedForm.heads, Heads.fresnelS, Heads.fresnelC],
    fun E hE => rubi05_01_06Rule009SqrtOfLinearInArcsinOfQuadraticBinomialClosedFormNondegenerate_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (HalfPowerDerivativeLaws.real E)
      (FresnelSHeadHasItsMeaning.real (by simp [rubi05_01_06Rule009SqrtOfLinearInArcsinOfQuadraticBinomialClosedFormNondegenerate.heads, rubi05_01_06Rule009SqrtOfLinearInArcsinOfQuadraticBinomialClosedForm.heads]) hE)
      (FresnelCHeadHasItsMeaning.real (by simp [rubi05_01_06Rule009SqrtOfLinearInArcsinOfQuadraticBinomialClosedFormNondegenerate.heads, rubi05_01_06Rule009SqrtOfLinearInArcsinOfQuadraticBinomialClosedForm.heads]) hE)⟩

/-- RUBI 5.1.6 #9 with the added condition, over ℂ. -/
theorem rubi05_01_06Rule009SqrtOfLinearInArcsinOfQuadraticBinomialClosedFormNondegenerate_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_06Rule009SqrtOfLinearInArcsinOfQuadraticBinomialClosedFormNondegenerate.heads
    rubi05_01_06Rule009SqrtOfLinearInArcsinOfQuadraticBinomialClosedFormNondegenerate .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_06Rule009SqrtOfLinearInArcsinOfQuadraticBinomialClosedFormNondegenerate.heads, rubi05_01_06Rule009SqrtOfLinearInArcsinOfQuadraticBinomialClosedForm.heads, Heads.fresnelS, Heads.fresnelC],
    fun E hE => rubi05_01_06Rule009SqrtOfLinearInArcsinOfQuadraticBinomialClosedFormNondegenerate_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (HalfPowerDerivativeLaws.complex E)
      (FresnelSHeadHasItsMeaning.complex (by simp [rubi05_01_06Rule009SqrtOfLinearInArcsinOfQuadraticBinomialClosedFormNondegenerate.heads, rubi05_01_06Rule009SqrtOfLinearInArcsinOfQuadraticBinomialClosedForm.heads]) hE)
      (FresnelCHeadHasItsMeaning.complex (by simp [rubi05_01_06Rule009SqrtOfLinearInArcsinOfQuadraticBinomialClosedFormNondegenerate.heads, rubi05_01_06Rule009SqrtOfLinearInArcsinOfQuadraticBinomialClosedForm.heads]) hE)⟩

/-- RUBI 5.1.6 #17 with the added condition, in any interpretation with these laws. -/
theorem rubi05_01_06Rule017OneOverSqrtOfLinearInArcsinOfQuadraticBinomialClosedFormNondegenerate_holds_of_laws (K : PowerDerivativeLaws I P) (C : HalfPowerDerivativeLaws I P) (hS : FresnelSHeadHasItsMeaning I
    GS) (hC : FresnelCHeadHasItsMeaning I GC) :
    rubi05_01_06Rule017OneOverSqrtOfLinearInArcsinOfQuadraticBinomialClosedFormNondegenerate.HoldsAwayFromExcludedPointsWithPowers I P := by
  refine ⟨excludedPointsAreIsolated_var, antiderivativeHoldsForAllExponents_excludedExpressionsNonzero.2 fun env hcs t hF => ?_⟩
  have h02 := HalfAnglePairLaws.two_ne_zero_of_laws C
  simp [ExcludedExpressionsNonzeroNear, rubi05_01_06Rule017OneOverSqrtOfLinearInArcsinOfQuadraticBinomialClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hS.head,
    hS.dom, hC.head, hC.dom, h02, K.pow_neg_one, K.pow_two] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨hc, hb0, hc0, hd, hb⟩ := hcs
  replace hc : c ^ 2 = 1 := by rcases hc with rfl | rfl <;> norm_num
  obtain ⟨⟨⟨ha, hr⟩, hi⟩, hv⟩ := hF
  have H := C.halfAnglePairLaws_arcsin_of_sq_eq_one hv.self_of_nhds hd hc ha
  obtain ⟨θ, hθ⟩ : ∃ θ : 𝕜 → 𝕜, ∀ v, θ v = I.fn .arcsin (c + d * v ^ 2) := ⟨_, fun _ => rfl⟩
  simp only [← hθ] at *
  have hr1 := hi.mono fun _ h => h.elim id (K.ne_zero _ _)
  have hu : ∀ᶠ v in 𝓝 t, a + b * θ v ≠ 0 := by
    filter_upwards [hr, hr1] with v h1 h2 h0
    have := C.inv.root_sq _ h1
    rw [h0] at this
    exact h2 (h0 ▸ (pow_eq_zero_iff two_ne_zero).1 this)
  have hbi : I.lt 0 (c * b⁻¹) := by
    have h := C.pos.mul _ _ hb (C.pos.inv _ (C.pos.mul _ _ hb hb))
    rwa [show c * b * (c * b * (c * b))⁻¹ = c * b⁻¹ by
      field_simp; linear_combination -hc] at h
  have hbc := hb
  rw [mul_comm] at hbc
  have c1 := C.root_pos _ hbc
  have k2 := C.inv.root_sq _ c1.1
  have hpi := C.sign.rootPi
  have hpi1 := C.sign.rootPi_ne
  have k3 := C.sign.rootPi_sq
  refine ⟨?_, ?_⟩
  · repeat' apply And.intro
    all_goals first
      | assumption
      | solve | simp [hb0, c1, hpi1]
      | (filter_upwards [hv, H.eventually_p_ne_zero, hr, hr1] with v h1 h2 h3 h4
         solve | simp_all)
  have hR := H.hasDerivAt_root_linear (a := a) (b := b) C hr.self_of_nhds hu.self_of_nhds
  obtain ⟨e1, e2⟩ := C.hasDerivAt_fresnelC_fresnelS_root_linear (m := (I.root I.pi 2)⁻¹ * (I.root (b * c) 2)⁻¹) hS hC hb0 hc
    (by
      rw [mul_pow, inv_pow, inv_pow, k3, k2]
      have := C.sign.pi_ne
      field_simp
      linear_combination -hc) hR (C.inv.root_sq _ hr.self_of_nhds)
  obtain ⟨e1, e2⟩ := C.hasDerivAt_shifted_trig_combinations_of_sign hc e1 e2
  have h := H.hasDerivAt_antiderivative_inv_root C (g := d⁻¹ * b⁻¹) hr1.self_of_nhds
    (hasDerivAt_const_mul_of_factorization (l := c * d⁻¹ * I.root I.pi 2 * (I.root (b * c) 2)⁻¹) e2 (by
      have h7 := c1.2
      generalize I.root (b * c) 2 = r at *
      field_simp
      linear_combination -k2))
    (by field_simp)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [H.near, hv, H.eventually_div_p_eq_mul_p_div] with v h3 h4 h6
  have h7 : v * (I.cos (θ v * 2⁻¹) + -(c * I.sin (θ v * 2⁻¹)))⁻¹ = -(c * d⁻¹) * ((I.cos (θ v * 2⁻¹)
      + -(c * I.sin (θ v * 2⁻¹))) * v⁻¹) := by
    rw [h6, inv_neg_mul_of_sq_eq_one hc hd]
  linear_combination -(I.root I.pi 2 * (I.root (b * c) 2)⁻¹ *
    ((I.cos (a * (b⁻¹ * 2⁻¹)) - c * I.sin (a * (b⁻¹ * 2⁻¹))) * GC ((I.root I.pi 2)⁻¹ * (I.root (b *
        c) 2)⁻¹ * I.root (a + b * θ v) 2) + (I.cos (a * (b⁻¹ * 2⁻¹)) + c * I.sin (a * (b⁻¹ * 2⁻¹)))
        * GS ((I.root I.pi 2)⁻¹ * (I.root (b * c) 2)⁻¹ * I.root (a + b * θ v) 2))) * h7

/-- RUBI 5.1.6 #17 with the added condition, over ℝ. -/
theorem rubi05_01_06Rule017OneOverSqrtOfLinearInArcsinOfQuadraticBinomialClosedFormNondegenerate_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_06Rule017OneOverSqrtOfLinearInArcsinOfQuadraticBinomialClosedFormNondegenerate.heads
    rubi05_01_06Rule017OneOverSqrtOfLinearInArcsinOfQuadraticBinomialClosedFormNondegenerate .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_06Rule017OneOverSqrtOfLinearInArcsinOfQuadraticBinomialClosedFormNondegenerate.heads, rubi05_01_06Rule017OneOverSqrtOfLinearInArcsinOfQuadraticBinomialClosedForm.heads, Heads.fresnelS, Heads.fresnelC],
    fun E hE => rubi05_01_06Rule017OneOverSqrtOfLinearInArcsinOfQuadraticBinomialClosedFormNondegenerate_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (HalfPowerDerivativeLaws.real E)
      (FresnelSHeadHasItsMeaning.real (by simp [rubi05_01_06Rule017OneOverSqrtOfLinearInArcsinOfQuadraticBinomialClosedFormNondegenerate.heads, rubi05_01_06Rule017OneOverSqrtOfLinearInArcsinOfQuadraticBinomialClosedForm.heads]) hE)
      (FresnelCHeadHasItsMeaning.real (by simp [rubi05_01_06Rule017OneOverSqrtOfLinearInArcsinOfQuadraticBinomialClosedFormNondegenerate.heads, rubi05_01_06Rule017OneOverSqrtOfLinearInArcsinOfQuadraticBinomialClosedForm.heads]) hE)⟩

/-- RUBI 5.1.6 #17 with the added condition, over ℂ. -/
theorem rubi05_01_06Rule017OneOverSqrtOfLinearInArcsinOfQuadraticBinomialClosedFormNondegenerate_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_06Rule017OneOverSqrtOfLinearInArcsinOfQuadraticBinomialClosedFormNondegenerate.heads
    rubi05_01_06Rule017OneOverSqrtOfLinearInArcsinOfQuadraticBinomialClosedFormNondegenerate .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_06Rule017OneOverSqrtOfLinearInArcsinOfQuadraticBinomialClosedFormNondegenerate.heads, rubi05_01_06Rule017OneOverSqrtOfLinearInArcsinOfQuadraticBinomialClosedForm.heads, Heads.fresnelS, Heads.fresnelC],
    fun E hE => rubi05_01_06Rule017OneOverSqrtOfLinearInArcsinOfQuadraticBinomialClosedFormNondegenerate_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (HalfPowerDerivativeLaws.complex E)
      (FresnelSHeadHasItsMeaning.complex (by simp [rubi05_01_06Rule017OneOverSqrtOfLinearInArcsinOfQuadraticBinomialClosedFormNondegenerate.heads, rubi05_01_06Rule017OneOverSqrtOfLinearInArcsinOfQuadraticBinomialClosedForm.heads]) hE)
      (FresnelCHeadHasItsMeaning.complex (by simp [rubi05_01_06Rule017OneOverSqrtOfLinearInArcsinOfQuadraticBinomialClosedFormNondegenerate.heads, rubi05_01_06Rule017OneOverSqrtOfLinearInArcsinOfQuadraticBinomialClosedForm.heads]) hE)⟩

/-- RUBI 5.1.6 #20 with the added condition, in any interpretation with these laws. -/
theorem rubi05_01_06Rule020OneOverThreeHalvesPowerOfLinearInArcsinOfQuadraticBinomialClosedFormNondegenerate_holds_of_laws (K : PowerDerivativeLaws I P) (C : HalfPowerDerivativeLaws I P) (hS : FresnelSHeadHasItsMeaning I
    GS) (hC : FresnelCHeadHasItsMeaning I GC) :
    rubi05_01_06Rule020OneOverThreeHalvesPowerOfLinearInArcsinOfQuadraticBinomialClosedFormNondegenerate.HoldsAwayFromExcludedPointsWithPowers I P := by
  refine ⟨excludedPointsAreIsolated_var, antiderivativeHoldsForAllExponents_excludedExpressionsNonzero.2 fun env hcs t hF => ?_⟩
  have h02 := HalfAnglePairLaws.two_ne_zero_of_laws C
  simp [ExcludedExpressionsNonzeroNear, rubi05_01_06Rule020OneOverThreeHalvesPowerOfLinearInArcsinOfQuadraticBinomialClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hS.head,
    hS.dom, hC.head, hC.dom, C.sign.pi_ne, I.toInt?_eq, h02, K.pow_neg_one, K.pow_two,
    pow_four_eq K] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  simp only [mul_comm (2 : 𝕜)⁻¹ (I.fn _ _)]
  obtain ⟨hc, hb0, hc0, hd, hb⟩ := hcs
  replace hc : c ^ 2 = 1 := by rcases hc with rfl | rfl <;> norm_num
  obtain ⟨⟨⟨ha, hp⟩, hi⟩, hv⟩ := hF
  have H := C.halfAnglePairLaws_arcsin_of_sq_eq_one hv.self_of_nhds hd hc ha
  have hq : ∀ᶠ v in 𝓝 t, _ := ha.mono fun v h =>
    C.root_eq_half_arcsin (r := -(2 * c * d * v ^ 2) + -(d ^ 2 * v ^ 4)) hc h (by linear_combination hc)
  obtain ⟨θ, hθ⟩ : ∃ θ : 𝕜 → 𝕜, ∀ v, θ v = I.fn .arcsin (c + d * v ^ 2) := ⟨_, fun _ => rfl⟩
  simp only [← hθ] at *
  have hu : ∀ᶠ v in 𝓝 t, a + b * θ v ≠ 0 := by
    filter_upwards [hp, hi] with v h1 h2 h0
    refine h2.elim (fun h => h ?_) fun h => K.ne_zero _ _ h ?_ <;>
      rw [(C.three_half _ (h1.resolve_left fun ⟨n, h, _⟩ => C.not_int n h)).2, h0, zero_mul]
  have hr3 := hp.mono fun v h => C.three_half _ (h.resolve_left fun ⟨n, h, _⟩ => C.not_int n h)
  have hr := hr3.mono fun _ h => h.1
  have hr1 : ∀ᶠ v in 𝓝 t, I.root (a + b * θ v) 2 ≠ 0 := by
    filter_upwards [hr, hu] with v h1 h2 using C.inv.root_ne_zero h1 h2
  have hbi : I.lt 0 (c * b⁻¹) := by
    have h := C.pos.mul _ _ hb (C.pos.inv _ (C.pos.mul _ _ hb hb))
    rwa [show c * b * (c * b * (c * b))⁻¹ = c * b⁻¹ by
      field_simp; linear_combination -hc] at h
  have hbp := C.pos.mul _ _ hbi (C.pos.inv _ C.pi_pos)
  rw [mul_assoc] at hbp
  have c1 := C.root_pos _ hbi
  have c2 := C.root_pos _ hbp
  have k1 : I.root I.pi 2 * I.root (c * (b⁻¹ * I.pi⁻¹)) 2 = I.root (c * b⁻¹) 2 := by
    rw [← C.root_mul _ _ C.pi_pos hbp]
    congr 1
    have := C.sign.pi_ne
    field_simp
  have k2 := C.inv.root_sq _ c1.1
  have k3 := C.inv.root_sq _ c2.1
  have c4 := C.three_half_pos _ hbi
  have hpi := C.sign.rootPi
  have hpi1 := C.sign.rootPi_ne
  refine ⟨?_, ?_⟩
  · repeat' apply And.intro
    all_goals first
      | assumption
      | solve | simp [hb0, hd, hc0, c2, c4]
      | (filter_upwards [hv, H.eventually_p_ne_zero, hr, hr1, hq] with v h1 h2 h3 h4 h9
         solve | simp_all)
  have hR := H.hasDerivAt_root_linear (a := a) (b := b) C hr.self_of_nhds hu.self_of_nhds
  obtain ⟨e1, e2⟩ := C.hasDerivAt_fresnelC_fresnelS_root_linear hS hC hb0 hc
    (by rw [k3]; have := C.sign.pi_ne; field_simp) hR (C.inv.root_sq _ hr.self_of_nhds)
  obtain ⟨e1, e2⟩ := C.hasDerivAt_shifted_trig_combinations_of_sign hc e1 e2
  have h := H.hasDerivAt_antiderivative_inv_three_halves C (g := c * d⁻¹ * (b⁻¹ * b⁻¹)) (h := -(d⁻¹ * b⁻¹)) hb0 hr.self_of_nhds
      hu.self_of_nhds
    (hasDerivAt_const_mul_of_factorization (l := c * d⁻¹ * (c * b⁻¹ * I.root (c * b⁻¹) 2) * I.root I.pi 2) e1 (by
      linear_combination c ^ 2 * d⁻¹ * b⁻¹ * I.root (c * b⁻¹) 2 * k1 + c ^ 2 * d⁻¹ * b⁻¹ * k2 +
        c * d⁻¹ * b⁻¹ * b⁻¹ * hc))
    (by field_simp) (by field_simp)
  rw [← hr3.self_of_nhds.2] at h
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [H.near, hv, hq, H.eventually_div_p_eq_mul_p_div] with v h3 h4 h5 h6
  have h7 : v * (I.cos (θ v * 2⁻¹) + -(c * I.sin (θ v * 2⁻¹)))⁻¹ = -(c * d⁻¹) * ((I.cos (θ v * 2⁻¹)
      + -(c * I.sin (θ v * 2⁻¹))) * v⁻¹) := by
    rw [h6, inv_neg_mul_of_sq_eq_one hc hd]
  rw [(C.three_half _ c4).2]
  linear_combination -((I.root (a + b * θ v) 2)⁻¹ * (v⁻¹ * (d⁻¹ * b⁻¹))) * h5.2 - (c * b⁻¹ * I.root
      (c * b⁻¹) 2 * I.root I.pi 2 *
    ((I.cos (a * (b⁻¹ * 2⁻¹)) + c * I.sin (a * (b⁻¹ * 2⁻¹))) * GC (I.root (c * (b⁻¹ * I.pi⁻¹)) 2 *
        I.root (a + b * θ v) 2) - (I.cos (a * (b⁻¹ * 2⁻¹)) - c * I.sin (a * (b⁻¹ * 2⁻¹))) * GS
        (I.root (c * (b⁻¹ * I.pi⁻¹)) 2 * I.root (a + b * θ v) 2))) * h7

/-- RUBI 5.1.6 #20 with the added condition, over ℝ. -/
theorem rubi05_01_06Rule020OneOverThreeHalvesPowerOfLinearInArcsinOfQuadraticBinomialClosedFormNondegenerate_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_06Rule020OneOverThreeHalvesPowerOfLinearInArcsinOfQuadraticBinomialClosedFormNondegenerate.heads
    rubi05_01_06Rule020OneOverThreeHalvesPowerOfLinearInArcsinOfQuadraticBinomialClosedFormNondegenerate .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_06Rule020OneOverThreeHalvesPowerOfLinearInArcsinOfQuadraticBinomialClosedFormNondegenerate.heads, rubi05_01_06Rule020OneOverThreeHalvesPowerOfLinearInArcsinOfQuadraticBinomialClosedForm.heads, Heads.fresnelS, Heads.fresnelC],
    fun E hE => rubi05_01_06Rule020OneOverThreeHalvesPowerOfLinearInArcsinOfQuadraticBinomialClosedFormNondegenerate_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (HalfPowerDerivativeLaws.real E)
      (FresnelSHeadHasItsMeaning.real (by simp [rubi05_01_06Rule020OneOverThreeHalvesPowerOfLinearInArcsinOfQuadraticBinomialClosedFormNondegenerate.heads, rubi05_01_06Rule020OneOverThreeHalvesPowerOfLinearInArcsinOfQuadraticBinomialClosedForm.heads]) hE)
      (FresnelCHeadHasItsMeaning.real (by simp [rubi05_01_06Rule020OneOverThreeHalvesPowerOfLinearInArcsinOfQuadraticBinomialClosedFormNondegenerate.heads, rubi05_01_06Rule020OneOverThreeHalvesPowerOfLinearInArcsinOfQuadraticBinomialClosedForm.heads]) hE)⟩

/-- RUBI 5.1.6 #20 with the added condition, over ℂ. -/
theorem rubi05_01_06Rule020OneOverThreeHalvesPowerOfLinearInArcsinOfQuadraticBinomialClosedFormNondegenerate_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_06Rule020OneOverThreeHalvesPowerOfLinearInArcsinOfQuadraticBinomialClosedFormNondegenerate.heads
    rubi05_01_06Rule020OneOverThreeHalvesPowerOfLinearInArcsinOfQuadraticBinomialClosedFormNondegenerate .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_06Rule020OneOverThreeHalvesPowerOfLinearInArcsinOfQuadraticBinomialClosedFormNondegenerate.heads, rubi05_01_06Rule020OneOverThreeHalvesPowerOfLinearInArcsinOfQuadraticBinomialClosedForm.heads, Heads.fresnelS, Heads.fresnelC],
    fun E hE => rubi05_01_06Rule020OneOverThreeHalvesPowerOfLinearInArcsinOfQuadraticBinomialClosedFormNondegenerate_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (HalfPowerDerivativeLaws.complex E)
      (FresnelSHeadHasItsMeaning.complex (by simp [rubi05_01_06Rule020OneOverThreeHalvesPowerOfLinearInArcsinOfQuadraticBinomialClosedFormNondegenerate.heads, rubi05_01_06Rule020OneOverThreeHalvesPowerOfLinearInArcsinOfQuadraticBinomialClosedForm.heads]) hE)
      (FresnelCHeadHasItsMeaning.complex (by simp [rubi05_01_06Rule020OneOverThreeHalvesPowerOfLinearInArcsinOfQuadraticBinomialClosedFormNondegenerate.heads, rubi05_01_06Rule020OneOverThreeHalvesPowerOfLinearInArcsinOfQuadraticBinomialClosedForm.heads]) hE)⟩

end OSR.Rubi
