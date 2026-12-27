module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_01_06.StatedRules014To025
public import OSR.Toolkit.HalfPowerLaws
public import OSR.Toolkit.IntegralFunctions
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Rubi.Chapter08.Section08_04.Lemmas
import OSR.Rubi.Stated.Common
import OSR.Toolkit.ExcludedPoints
import OSR.Toolkit.HalfAngleDomains
import OSR.Toolkit.HalfAngleIntegralFunctions
import OSR.Toolkit.HalfAnglePairExamples
import OSR.Toolkit.PowerSubstitution
import OSR.Toolkit.VariableExcludedPoints

@[expose] public section
noncomputable section

/-! # Rubi section 5.1.6: powers of `a + b θ` with `CosIntegral` and `SinIntegral`

`θ` is `arccos (±1 + d x²)` or `arcsin (c + d x²)` with `c² = 1`.  The integrals are those of
`OSR.Toolkit.HalfAngleIntegralFunctions`. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
  {Ci Si : 𝕜 → 𝕜} {DC DS : Set 𝕜}

/-- RUBI 5.1.6 #15 with the added condition, in any interpretation with these laws. -/
theorem rubi05_01_06Rule015OneOverLinearInArccosOfQuadraticBinomialClosedFormNondegenerate_holds_of_laws (K : PowerDerivativeLaws I P) (C : HalfPowerDerivativeLaws I P)
    (si : IntegralFunctionDerivativeLaws I ⟨"rubi1", "SinIntegral"⟩ Si I.sin DS)
    (ci : IntegralFunctionDerivativeLaws I ⟨"rubi1", "CosIntegral"⟩ Ci I.cos DC) (hDS : ∀ z, z ∈ DS)
    (hDC : ∀ A y, (I.lt 0 A ∨ A = 0) → I.fnDefined .arccos y → 1 - y ^ 2 ≠ 0 →
      A * 2⁻¹ + I.fn .arccos y * 2⁻¹ ∈ DC) :
    rubi05_01_06Rule015OneOverLinearInArccosOfQuadraticBinomialClosedFormNondegenerate.HoldsAwayFromExcludedPointsWithPowers I P := by
  refine ⟨excludedPointsAreIsolated_var, antiderivativeHoldsForAllExponents_excludedExpressionsNonzero.2 fun env hcs t hF => ?_⟩
  have h02 := HalfAnglePairLaws.two_ne_zero_of_laws C
  simp [ExcludedExpressionsNonzeroNear, rubi05_01_06Rule015OneOverLinearInArccosOfQuadraticBinomialClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, si.head,
    si.dom, ci.head, ci.dom, hDS, h02, K.pow_neg_one, K.pow_two] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d at *
  obtain ⟨hb0, hd, hb⟩ := hcs
  obtain ⟨⟨ha, hi⟩, hv⟩ := hF
  have H := C.halfAnglePairLaws_arccos_one_add hv.self_of_nhds hd ha
  replace hb : I.lt 0 (a * b⁻¹) ∨ a * b⁻¹ = 0 :=
    hb.2.imp_right fun h => by rcases h with h | h <;> simp [h]
  have hq : ∀ᶠ v in 𝓝 t, _ := ha.mono fun v h =>
    C.roots_eq_half_arccos (r₁ := -(d * v ^ 2)) (r₂ := 2 + d * v ^ 2)
      (r₃ := -(2 * d * v ^ 2) + -(d ^ 2 * v ^ 4)) h (by ring) (by ring) (by ring)
  have hu : ∀ᶠ v in 𝓝 t, (a + b * I.fn .arccos (1 + d * v ^ 2)) ≠ 0 := hi.mono fun _ h => h.elim id
      (K.ne_zero _ _)
  have hD : ∀ᶠ v in 𝓝 t, (a + b * I.fn .arccos (1 + d * v ^ 2)) * (b⁻¹ * 2⁻¹) ∈ DC := by
    filter_upwards [ha.eventually_nhds, hv] with v hh h0
    have h1 := C.inv.arcsin_ne _ _ v (hh.mono fun _ h => (C.inv.arccos_iff _).1 h)
      (hasDerivAt_const_add_const_mul_sq _ d v) (by simp [h02, hd, h0])
    convert hDC _ _ hb hh.self_of_nhds h1 using 1
    field_simp
  obtain ⟨θ, hθ⟩ : ∃ θ : 𝕜 → 𝕜, ∀ v, θ v = I.fn .arccos (1 + d * v ^ 2) := ⟨_, fun _ => rfl⟩
  simp only [← hθ] at *
  have c5 := C.root_pos _ C.two_pos
  refine ⟨?_, ?_⟩
  · repeat' apply And.intro
    all_goals first
      | assumption
      | solve | simp [hb0, c5]
      | (filter_upwards [hv, H.eventually_p_ne_zero, hu, hD, hq] with v h1 h2 h3 h4 h9
         solve | simp_all)
  obtain ⟨e1, e2⟩ := C.hasDerivAt_cosIntegral_sinIntegral_linear (c := 1) si ci hDS hb0 (one_pow 2) (H.hasDerivAt_linear_in_angle (a := a) (b := b)) rfl
    hu.self_of_nhds (by simpa using hD.self_of_nhds)
  simp only [one_mul (b⁻¹ * 2⁻¹)] at e1 e2
  obtain ⟨e1, e2⟩ := C.hasDerivAt_shifted_trig_combinations e1 e2
  have h := H.hasDerivAt_antiderivative_inv (g := -(d⁻¹ * b⁻¹)) hu.self_of_nhds
    (hasDerivAt_const_mul_of_eq (l := -(d⁻¹ * b⁻¹)) e1 (by
      rfl))
    (by field_simp)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [H.near, hv, hq, H.eventually_div_p_eq_mul_p_div] with v h3 h4 h5 h6
  have h7 : v * ((I.root (-(d * v ^ 2)) 2)⁻¹ * (I.root 2 2)⁻¹) = -d⁻¹ * (I.sin (θ v * 2⁻¹) * v⁻¹) :=
      by
    rw [HalfAnglePairLaws.div_root_mul_root_two_eq C h5.2.1 h6]; field_simp
  linear_combination (b⁻¹ * (I.cos (a * (b⁻¹ * 2⁻¹)) * Ci ((a + b * θ v) * (b⁻¹ * 2⁻¹)) + I.sin (a *
      (b⁻¹ * 2⁻¹)) * Si ((a + b * θ v) * (b⁻¹ * 2⁻¹)))) * h7

/-- RUBI 5.1.6 #15 with the added condition, over ℝ. -/
theorem rubi05_01_06Rule015OneOverLinearInArccosOfQuadraticBinomialClosedFormNondegenerate_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_06Rule015OneOverLinearInArccosOfQuadraticBinomialClosedFormNondegenerate.heads
    rubi05_01_06Rule015OneOverLinearInArccosOfQuadraticBinomialClosedFormNondegenerate .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_06Rule015OneOverLinearInArccosOfQuadraticBinomialClosedFormNondegenerate.heads, rubi05_01_06Rule015OneOverLinearInArccosOfQuadraticBinomialClosedForm.heads, Heads.sinIntegral,
      Heads.cosIntegral],
    fun E hE => rubi05_01_06Rule015OneOverLinearInArccosOfQuadraticBinomialClosedFormNondegenerate_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (HalfPowerDerivativeLaws.real E)
      (Section08_04.sinIntegral_derivativeLaws_real (hE.of_single_head (by simp [rubi05_01_06Rule015OneOverLinearInArccosOfQuadraticBinomialClosedFormNondegenerate.heads, rubi05_01_06Rule015OneOverLinearInArccosOfQuadraticBinomialClosedForm.heads])))
      (Section08_04.cosIntegral_derivativeLaws_real (hE.of_single_head (by simp [rubi05_01_06Rule015OneOverLinearInArccosOfQuadraticBinomialClosedFormNondegenerate.heads, rubi05_01_06Rule015OneOverLinearInArccosOfQuadraticBinomialClosedForm.heads])))
      (fun _ => trivial)
      (half_add_half_arccos_mem_Ioi E)⟩

/-- RUBI 5.1.6 #15 with the added condition, over ℂ. -/
theorem rubi05_01_06Rule015OneOverLinearInArccosOfQuadraticBinomialClosedFormNondegenerate_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_06Rule015OneOverLinearInArccosOfQuadraticBinomialClosedFormNondegenerate.heads
    rubi05_01_06Rule015OneOverLinearInArccosOfQuadraticBinomialClosedFormNondegenerate .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_06Rule015OneOverLinearInArccosOfQuadraticBinomialClosedFormNondegenerate.heads, rubi05_01_06Rule015OneOverLinearInArccosOfQuadraticBinomialClosedForm.heads, Heads.sinIntegral,
      Heads.cosIntegral],
    fun E hE => rubi05_01_06Rule015OneOverLinearInArccosOfQuadraticBinomialClosedFormNondegenerate_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (HalfPowerDerivativeLaws.complex E)
      (Section08_04.sinIntegral_derivativeLaws_complex (hE.of_single_head (by simp [rubi05_01_06Rule015OneOverLinearInArccosOfQuadraticBinomialClosedFormNondegenerate.heads,
          rubi05_01_06Rule015OneOverLinearInArccosOfQuadraticBinomialClosedForm.heads])))
      (Section08_04.cosIntegral_derivativeLaws_complex (hE.of_single_head (by simp [rubi05_01_06Rule015OneOverLinearInArccosOfQuadraticBinomialClosedFormNondegenerate.heads,
          rubi05_01_06Rule015OneOverLinearInArccosOfQuadraticBinomialClosedForm.heads])))
      (fun _ => trivial)
      (half_add_half_arccos_mem_slitPlane E)⟩

/-- RUBI 5.1.6 #16 with the added condition, in any interpretation with these laws. -/
theorem rubi05_01_06Rule016OneOverLinearInArccosOfQuadraticBinomialClosedFormNondegenerate_holds_of_laws (K : PowerDerivativeLaws I P) (C : HalfPowerDerivativeLaws I P)
    (si : IntegralFunctionDerivativeLaws I ⟨"rubi1", "SinIntegral"⟩ Si I.sin DS)
    (ci : IntegralFunctionDerivativeLaws I ⟨"rubi1", "CosIntegral"⟩ Ci I.cos DC) (hDS : ∀ z, z ∈ DS)
    (hDC : ∀ A y, (I.lt 0 A ∨ A = 0) → I.fnDefined .arccos y → 1 - y ^ 2 ≠ 0 →
      A * 2⁻¹ + I.fn .arccos y * 2⁻¹ ∈ DC) :
    rubi05_01_06Rule016OneOverLinearInArccosOfQuadraticBinomialClosedFormNondegenerate.HoldsAwayFromExcludedPointsWithPowers I P := by
  refine ⟨excludedPointsAreIsolated_var, antiderivativeHoldsForAllExponents_excludedExpressionsNonzero.2 fun env hcs t hF => ?_⟩
  have h02 := HalfAnglePairLaws.two_ne_zero_of_laws C
  simp [ExcludedExpressionsNonzeroNear, rubi05_01_06Rule016OneOverLinearInArccosOfQuadraticBinomialClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, si.head,
    si.dom, ci.head, ci.dom, hDS, h02, K.pow_neg_one, K.pow_two] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d at *
  obtain ⟨hb0, hd, hb⟩ := hcs
  obtain ⟨⟨ha, hi⟩, hv⟩ := hF
  have H := C.halfAnglePairLaws_arccos_neg_one_add hv.self_of_nhds hd ha
  replace hb : I.lt 0 (a * b⁻¹) ∨ a * b⁻¹ = 0 :=
    hb.2.imp_right fun h => by rcases h with h | h <;> simp [h]
  have hq : ∀ᶠ v in 𝓝 t, _ := ha.mono fun v h =>
    C.roots_eq_half_arccos (r₁ := 2 - d * v ^ 2) (r₂ := d * v ^ 2)
      (r₃ := 2 * d * v ^ 2 + -(d ^ 2 * v ^ 4)) h (by ring) (by ring) (by ring)
  have hu : ∀ᶠ v in 𝓝 t, (a + b * I.fn .arccos (-1 + d * v ^ 2)) ≠ 0 := hi.mono fun _ h => h.elim id
      (K.ne_zero _ _)
  have hD : ∀ᶠ v in 𝓝 t, (a + b * I.fn .arccos (-1 + d * v ^ 2)) * (b⁻¹ * 2⁻¹) ∈ DC := by
    filter_upwards [ha.eventually_nhds, hv] with v hh h0
    have h1 := C.inv.arcsin_ne _ _ v (hh.mono fun _ h => (C.inv.arccos_iff _).1 h)
      (hasDerivAt_const_add_const_mul_sq _ d v) (by simp [h02, hd, h0])
    convert hDC _ _ hb hh.self_of_nhds h1 using 1
    field_simp
  obtain ⟨θ, hθ⟩ : ∃ θ : 𝕜 → 𝕜, ∀ v, θ v = I.fn .arccos (-1 + d * v ^ 2) := ⟨_, fun _ => rfl⟩
  simp only [← hθ] at *
  have c5 := C.root_pos _ C.two_pos
  refine ⟨?_, ?_⟩
  · repeat' apply And.intro
    all_goals first
      | assumption
      | solve | simp [hb0, c5]
      | (filter_upwards [hv, H.eventually_p_ne_zero, hu, hD, hq] with v h1 h2 h3 h4 h9
         solve | simp_all)
  obtain ⟨e1, e2⟩ := C.hasDerivAt_cosIntegral_sinIntegral_linear (c := 1) si ci hDS hb0 (one_pow 2) (H.hasDerivAt_linear_in_angle (a := a) (b := b)) rfl
    hu.self_of_nhds (by simpa using hD.self_of_nhds)
  simp only [one_mul (b⁻¹ * 2⁻¹)] at e1 e2
  obtain ⟨e1, e2⟩ := C.hasDerivAt_shifted_trig_combinations e1 e2
  have h := H.hasDerivAt_antiderivative_inv (g := -(d⁻¹ * b⁻¹)) hu.self_of_nhds
    (hasDerivAt_const_mul_of_eq (l := -(d⁻¹ * b⁻¹)) e2 (by
      rfl))
    (by field_simp)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [H.near, hv, hq, H.eventually_div_p_eq_mul_p_div] with v h3 h4 h5 h6
  have h7 : v * ((I.root (d * v ^ 2) 2)⁻¹ * (I.root 2 2)⁻¹) = d⁻¹ * (I.cos (θ v * 2⁻¹) * v⁻¹) := by
    rw [HalfAnglePairLaws.div_root_mul_root_two_eq C h5.2.2.1 h6]; field_simp
  linear_combination -(b⁻¹ * (I.cos (a * (b⁻¹ * 2⁻¹)) * Si ((a + b * θ v) * (b⁻¹ * 2⁻¹)) - I.sin (a
      * (b⁻¹ * 2⁻¹)) * Ci ((a + b * θ v) * (b⁻¹ * 2⁻¹)))) * h7

/-- RUBI 5.1.6 #16 with the added condition, over ℝ. -/
theorem rubi05_01_06Rule016OneOverLinearInArccosOfQuadraticBinomialClosedFormNondegenerate_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_06Rule016OneOverLinearInArccosOfQuadraticBinomialClosedFormNondegenerate.heads
    rubi05_01_06Rule016OneOverLinearInArccosOfQuadraticBinomialClosedFormNondegenerate .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_06Rule016OneOverLinearInArccosOfQuadraticBinomialClosedFormNondegenerate.heads, rubi05_01_06Rule016OneOverLinearInArccosOfQuadraticBinomialClosedForm.heads, Heads.sinIntegral,
      Heads.cosIntegral],
    fun E hE => rubi05_01_06Rule016OneOverLinearInArccosOfQuadraticBinomialClosedFormNondegenerate_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (HalfPowerDerivativeLaws.real E)
      (Section08_04.sinIntegral_derivativeLaws_real (hE.of_single_head (by simp [rubi05_01_06Rule016OneOverLinearInArccosOfQuadraticBinomialClosedFormNondegenerate.heads, rubi05_01_06Rule016OneOverLinearInArccosOfQuadraticBinomialClosedForm.heads])))
      (Section08_04.cosIntegral_derivativeLaws_real (hE.of_single_head (by simp [rubi05_01_06Rule016OneOverLinearInArccosOfQuadraticBinomialClosedFormNondegenerate.heads, rubi05_01_06Rule016OneOverLinearInArccosOfQuadraticBinomialClosedForm.heads])))
      (fun _ => trivial)
      (half_add_half_arccos_mem_Ioi E)⟩

/-- RUBI 5.1.6 #16 with the added condition, over ℂ. -/
theorem rubi05_01_06Rule016OneOverLinearInArccosOfQuadraticBinomialClosedFormNondegenerate_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_06Rule016OneOverLinearInArccosOfQuadraticBinomialClosedFormNondegenerate.heads
    rubi05_01_06Rule016OneOverLinearInArccosOfQuadraticBinomialClosedFormNondegenerate .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_06Rule016OneOverLinearInArccosOfQuadraticBinomialClosedFormNondegenerate.heads, rubi05_01_06Rule016OneOverLinearInArccosOfQuadraticBinomialClosedForm.heads, Heads.sinIntegral,
      Heads.cosIntegral],
    fun E hE => rubi05_01_06Rule016OneOverLinearInArccosOfQuadraticBinomialClosedFormNondegenerate_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (HalfPowerDerivativeLaws.complex E)
      (Section08_04.sinIntegral_derivativeLaws_complex (hE.of_single_head (by simp [rubi05_01_06Rule016OneOverLinearInArccosOfQuadraticBinomialClosedFormNondegenerate.heads,
          rubi05_01_06Rule016OneOverLinearInArccosOfQuadraticBinomialClosedForm.heads])))
      (Section08_04.cosIntegral_derivativeLaws_complex (hE.of_single_head (by simp [rubi05_01_06Rule016OneOverLinearInArccosOfQuadraticBinomialClosedFormNondegenerate.heads,
          rubi05_01_06Rule016OneOverLinearInArccosOfQuadraticBinomialClosedForm.heads])))
      (fun _ => trivial)
      (half_add_half_arccos_mem_slitPlane E)⟩

/-- RUBI 5.1.6 #24 with the added condition, in any interpretation with these laws. -/
theorem rubi05_01_06Rule024OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate_holds_of_laws (K : PowerDerivativeLaws I P) (C : HalfPowerDerivativeLaws I P)
    (si : IntegralFunctionDerivativeLaws I ⟨"rubi1", "SinIntegral"⟩ Si I.sin DS)
    (ci : IntegralFunctionDerivativeLaws I ⟨"rubi1", "CosIntegral"⟩ Ci I.cos DC) (hDS : ∀ z, z ∈ DS)
    (hDC : ∀ A y, (I.lt 0 A ∨ A = 0) → I.fnDefined .arccos y → 1 - y ^ 2 ≠ 0 →
      A * 2⁻¹ + I.fn .arccos y * 2⁻¹ ∈ DC) :
    rubi05_01_06Rule024OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate.HoldsAwayFromExcludedPointsWithPowers I P := by
  refine ⟨excludedPointsAreIsolated_var, antiderivativeHoldsForAllExponents_excludedExpressionsNonzero.2 fun env hcs t hF => ?_⟩
  have h02 := HalfAnglePairLaws.two_ne_zero_of_laws C
  simp [ExcludedExpressionsNonzeroNear, rubi05_01_06Rule024OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, si.head,
    si.dom, ci.head, ci.dom, hDS, h02, K.pow_neg_one, K.pow_two,
    pow_four_eq K] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d at *
  obtain ⟨hb0, hd, hb⟩ := hcs
  obtain ⟨⟨ha, hi⟩, hv⟩ := hF
  have H := C.halfAnglePairLaws_arccos_one_add hv.self_of_nhds hd ha
  replace hb : I.lt 0 (a * b⁻¹) ∨ a * b⁻¹ = 0 :=
    hb.2.imp_right fun h => by rcases h with h | h <;> simp [h]
  have hq : ∀ᶠ v in 𝓝 t, _ := ha.mono fun v h =>
    C.roots_eq_half_arccos (r₁ := -(d * v ^ 2)) (r₂ := 2 + d * v ^ 2)
      (r₃ := -(2 * d * v ^ 2) + -(d ^ 2 * v ^ 4)) h (by ring) (by ring) (by ring)
  have hu : ∀ᶠ v in 𝓝 t, (a + b * I.fn .arccos (1 + d * v ^ 2)) ≠ 0 := hi.mono fun _ h =>
    h.elim id fun h => (pow_ne_zero_iff two_ne_zero).1 (K.ne_zero _ _ h)
  have hD : ∀ᶠ v in 𝓝 t, (a + b * I.fn .arccos (1 + d * v ^ 2)) * (b⁻¹ * 2⁻¹) ∈ DC := by
    filter_upwards [ha.eventually_nhds, hv] with v hh h0
    have h1 := C.inv.arcsin_ne _ _ v (hh.mono fun _ h => (C.inv.arccos_iff _).1 h)
      (hasDerivAt_const_add_const_mul_sq _ d v) (by simp [h02, hd, h0])
    convert hDC _ _ hb hh.self_of_nhds h1 using 1
    field_simp
  obtain ⟨θ, hθ⟩ : ∃ θ : 𝕜 → 𝕜, ∀ v, θ v = I.fn .arccos (1 + d * v ^ 2) := ⟨_, fun _ => rfl⟩
  simp only [← hθ] at *
  have c5 := C.root_pos _ C.two_pos
  refine ⟨?_, ?_⟩
  · repeat' apply And.intro
    all_goals first
      | assumption
      | solve | simp [hb0, hd, c5]
      | (filter_upwards [hv, H.eventually_p_ne_zero, hu, hD, hq] with v h1 h2 h3 h4 h9
         solve | simp_all)
  obtain ⟨e1, e2⟩ := C.hasDerivAt_cosIntegral_sinIntegral_linear (c := 1) si ci hDS hb0 (one_pow 2) (H.hasDerivAt_linear_in_angle (a := a) (b := b)) rfl
    hu.self_of_nhds (by simpa using hD.self_of_nhds)
  simp only [one_mul (b⁻¹ * 2⁻¹)] at e1 e2
  obtain ⟨e1, e2⟩ := C.hasDerivAt_shifted_trig_combinations e1 e2
  have h := H.hasDerivAt_antiderivative_inv_sq (g := 2⁻¹ * d⁻¹ * (b ^ 2)⁻¹) (h := d⁻¹ * b⁻¹) hu.self_of_nhds
    (hasDerivAt_const_mul_of_eq (l := 2⁻¹ * d⁻¹ * (b ^ 2)⁻¹) e2 (by
      rfl))
    (by field_simp) (by field_simp)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [H.near, hv, hq, H.eventually_div_p_eq_mul_p_div] with v h3 h4 h5 h6
  have h7 : v * ((I.root (-(d * v ^ 2)) 2)⁻¹ * (I.root 2 2)⁻¹) = -d⁻¹ * (I.sin (θ v * 2⁻¹) * v⁻¹) :=
      by
    rw [HalfAnglePairLaws.div_root_mul_root_two_eq C h5.2.1 h6]; field_simp
  linear_combination ((a + b * θ v)⁻¹ * (v⁻¹ * (d⁻¹ * (b⁻¹ * 2⁻¹)))) * h5.2.2.2 +
    -(((b ^ 2)⁻¹ * 2⁻¹) * (I.cos (a * (b⁻¹ * 2⁻¹)) * Si ((a + b * θ v) * (b⁻¹ * 2⁻¹)) - I.sin (a *
        (b⁻¹ * 2⁻¹)) * Ci ((a + b * θ v) * (b⁻¹ * 2⁻¹)))) * h7 +
    (I.sin (θ v * 2⁻¹) * I.cos (θ v * 2⁻¹) * (a + b * θ v)⁻¹ * v⁻¹ * d⁻¹ * b⁻¹) * C.fn.half

/-- RUBI 5.1.6 #24 with the added condition, over ℝ. -/
theorem rubi05_01_06Rule024OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_06Rule024OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate.heads
    rubi05_01_06Rule024OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_06Rule024OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate.heads, rubi05_01_06Rule024OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedForm.heads, Heads.sinIntegral,
      Heads.cosIntegral],
    fun E hE => rubi05_01_06Rule024OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (HalfPowerDerivativeLaws.real E)
      (Section08_04.sinIntegral_derivativeLaws_real (hE.of_single_head (by simp [rubi05_01_06Rule024OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate.heads, rubi05_01_06Rule024OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedForm.heads])))
      (Section08_04.cosIntegral_derivativeLaws_real (hE.of_single_head (by simp [rubi05_01_06Rule024OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate.heads, rubi05_01_06Rule024OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedForm.heads])))
      (fun _ => trivial)
      (half_add_half_arccos_mem_Ioi E)⟩

/-- RUBI 5.1.6 #24 with the added condition, over ℂ. -/
theorem rubi05_01_06Rule024OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_06Rule024OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate.heads
    rubi05_01_06Rule024OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_06Rule024OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate.heads, rubi05_01_06Rule024OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedForm.heads, Heads.sinIntegral,
      Heads.cosIntegral],
    fun E hE => rubi05_01_06Rule024OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (HalfPowerDerivativeLaws.complex E)
      (Section08_04.sinIntegral_derivativeLaws_complex (hE.of_single_head (by simp [rubi05_01_06Rule024OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate.heads,
          rubi05_01_06Rule024OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedForm.heads])))
      (Section08_04.cosIntegral_derivativeLaws_complex (hE.of_single_head (by simp [rubi05_01_06Rule024OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate.heads,
          rubi05_01_06Rule024OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedForm.heads])))
      (fun _ => trivial)
      (half_add_half_arccos_mem_slitPlane E)⟩

/-- RUBI 5.1.6 #25 with the added condition, in any interpretation with these laws. -/
theorem rubi05_01_06Rule025OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate_holds_of_laws (K : PowerDerivativeLaws I P) (C : HalfPowerDerivativeLaws I P)
    (si : IntegralFunctionDerivativeLaws I ⟨"rubi1", "SinIntegral"⟩ Si I.sin DS)
    (ci : IntegralFunctionDerivativeLaws I ⟨"rubi1", "CosIntegral"⟩ Ci I.cos DC) (hDS : ∀ z, z ∈ DS)
    (hDC : ∀ A y, (I.lt 0 A ∨ A = 0) → I.fnDefined .arccos y → 1 - y ^ 2 ≠ 0 →
      A * 2⁻¹ + I.fn .arccos y * 2⁻¹ ∈ DC) :
    rubi05_01_06Rule025OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate.HoldsAwayFromExcludedPointsWithPowers I P := by
  refine ⟨excludedPointsAreIsolated_var, antiderivativeHoldsForAllExponents_excludedExpressionsNonzero.2 fun env hcs t hF => ?_⟩
  have h02 := HalfAnglePairLaws.two_ne_zero_of_laws C
  simp [ExcludedExpressionsNonzeroNear, rubi05_01_06Rule025OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, si.head,
    si.dom, ci.head, ci.dom, hDS, h02, K.pow_neg_one, K.pow_two,
    pow_four_eq K] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d at *
  obtain ⟨hb0, hd, hb⟩ := hcs
  obtain ⟨⟨ha, hi⟩, hv⟩ := hF
  have H := C.halfAnglePairLaws_arccos_neg_one_add hv.self_of_nhds hd ha
  replace hb : I.lt 0 (a * b⁻¹) ∨ a * b⁻¹ = 0 :=
    hb.2.imp_right fun h => by rcases h with h | h <;> simp [h]
  have hq : ∀ᶠ v in 𝓝 t, _ := ha.mono fun v h =>
    C.roots_eq_half_arccos (r₁ := 2 - d * v ^ 2) (r₂ := d * v ^ 2)
      (r₃ := 2 * d * v ^ 2 + -(d ^ 2 * v ^ 4)) h (by ring) (by ring) (by ring)
  have hu : ∀ᶠ v in 𝓝 t, (a + b * I.fn .arccos (-1 + d * v ^ 2)) ≠ 0 := hi.mono fun _ h =>
    h.elim id fun h => (pow_ne_zero_iff two_ne_zero).1 (K.ne_zero _ _ h)
  have hD : ∀ᶠ v in 𝓝 t, (a + b * I.fn .arccos (-1 + d * v ^ 2)) * (b⁻¹ * 2⁻¹) ∈ DC := by
    filter_upwards [ha.eventually_nhds, hv] with v hh h0
    have h1 := C.inv.arcsin_ne _ _ v (hh.mono fun _ h => (C.inv.arccos_iff _).1 h)
      (hasDerivAt_const_add_const_mul_sq _ d v) (by simp [h02, hd, h0])
    convert hDC _ _ hb hh.self_of_nhds h1 using 1
    field_simp
  obtain ⟨θ, hθ⟩ : ∃ θ : 𝕜 → 𝕜, ∀ v, θ v = I.fn .arccos (-1 + d * v ^ 2) := ⟨_, fun _ => rfl⟩
  simp only [← hθ] at *
  have c5 := C.root_pos _ C.two_pos
  refine ⟨?_, ?_⟩
  · repeat' apply And.intro
    all_goals first
      | assumption
      | solve | simp [hb0, hd, c5]
      | (filter_upwards [hv, H.eventually_p_ne_zero, hu, hD, hq] with v h1 h2 h3 h4 h9
         solve | simp_all)
  obtain ⟨e1, e2⟩ := C.hasDerivAt_cosIntegral_sinIntegral_linear (c := 1) si ci hDS hb0 (one_pow 2) (H.hasDerivAt_linear_in_angle (a := a) (b := b)) rfl
    hu.self_of_nhds (by simpa using hD.self_of_nhds)
  simp only [one_mul (b⁻¹ * 2⁻¹)] at e1 e2
  obtain ⟨e1, e2⟩ := C.hasDerivAt_shifted_trig_combinations e1 e2
  have h := H.hasDerivAt_antiderivative_inv_sq (g := -(2⁻¹ * d⁻¹ * (b ^ 2)⁻¹)) (h := d⁻¹ * b⁻¹) hu.self_of_nhds
    (hasDerivAt_const_mul_of_eq (l := -(2⁻¹ * d⁻¹ * (b ^ 2)⁻¹)) e1 (by
      rfl))
    (by field_simp) (by field_simp)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [H.near, hv, hq, H.eventually_div_p_eq_mul_p_div] with v h3 h4 h5 h6
  have h7 : v * ((I.root (d * v ^ 2) 2)⁻¹ * (I.root 2 2)⁻¹) = d⁻¹ * (I.cos (θ v * 2⁻¹) * v⁻¹) := by
    rw [HalfAnglePairLaws.div_root_mul_root_two_eq C h5.2.2.1 h6]; field_simp
  linear_combination ((a + b * θ v)⁻¹ * (v⁻¹ * (d⁻¹ * (b⁻¹ * 2⁻¹)))) * h5.2.2.2 +
    -(((b ^ 2)⁻¹ * 2⁻¹) * (I.cos (a * (b⁻¹ * 2⁻¹)) * Ci ((a + b * θ v) * (b⁻¹ * 2⁻¹)) + I.sin (a *
        (b⁻¹ * 2⁻¹)) * Si ((a + b * θ v) * (b⁻¹ * 2⁻¹)))) * h7 +
    (I.sin (θ v * 2⁻¹) * I.cos (θ v * 2⁻¹) * (a + b * θ v)⁻¹ * v⁻¹ * d⁻¹ * b⁻¹) * C.fn.half

/-- RUBI 5.1.6 #25 with the added condition, over ℝ. -/
theorem rubi05_01_06Rule025OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_06Rule025OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate.heads
    rubi05_01_06Rule025OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_06Rule025OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate.heads, rubi05_01_06Rule025OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedForm.heads, Heads.sinIntegral,
      Heads.cosIntegral],
    fun E hE => rubi05_01_06Rule025OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (HalfPowerDerivativeLaws.real E)
      (Section08_04.sinIntegral_derivativeLaws_real (hE.of_single_head (by simp [rubi05_01_06Rule025OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate.heads, rubi05_01_06Rule025OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedForm.heads])))
      (Section08_04.cosIntegral_derivativeLaws_real (hE.of_single_head (by simp [rubi05_01_06Rule025OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate.heads, rubi05_01_06Rule025OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedForm.heads])))
      (fun _ => trivial)
      (half_add_half_arccos_mem_Ioi E)⟩

/-- RUBI 5.1.6 #25 with the added condition, over ℂ. -/
theorem rubi05_01_06Rule025OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_06Rule025OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate.heads
    rubi05_01_06Rule025OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_06Rule025OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate.heads, rubi05_01_06Rule025OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedForm.heads, Heads.sinIntegral,
      Heads.cosIntegral],
    fun E hE => rubi05_01_06Rule025OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (HalfPowerDerivativeLaws.complex E)
      (Section08_04.sinIntegral_derivativeLaws_complex (hE.of_single_head (by simp [rubi05_01_06Rule025OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate.heads,
          rubi05_01_06Rule025OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedForm.heads])))
      (Section08_04.cosIntegral_derivativeLaws_complex (hE.of_single_head (by simp [rubi05_01_06Rule025OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate.heads,
          rubi05_01_06Rule025OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedForm.heads])))
      (fun _ => trivial)
      (half_add_half_arccos_mem_slitPlane E)⟩

/-- RUBI 5.1.6 #14 with the added condition, in any interpretation with these laws. -/
theorem rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedFormNondegenerate_holds_of_laws (K : PowerDerivativeLaws I P) (C : HalfPowerDerivativeLaws I P)
    (si : IntegralFunctionDerivativeLaws I ⟨"rubi1", "SinIntegral"⟩ Si I.sin DS)
    (ci : IntegralFunctionDerivativeLaws I ⟨"rubi1", "CosIntegral"⟩ Ci I.cos DC) (hDS : ∀ z, z ∈ DS)
    (hDC : ∀ c A y, c ^ 2 = 1 → (I.lt (I.pi * 2⁻¹) A ∨ A = I.pi * 2⁻¹) → I.fnDefined .arcsin y →
      1 - y ^ 2 ≠ 0 → A * 2⁻¹ + c * (I.fn .arcsin y * 2⁻¹) ∈ DC) :
    rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedFormNondegenerate.HoldsAwayFromExcludedPointsWithPowers I P := by
  refine ⟨excludedPointsAreIsolated_var, antiderivativeHoldsForAllExponents_excludedExpressionsNonzero.2 fun env hcs t hF => ?_⟩
  have h02 := HalfAnglePairLaws.two_ne_zero_of_laws C
  simp [ExcludedExpressionsNonzeroNear, rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, si.head,
    si.dom, ci.head, ci.dom, hDS, h02, K.pow_neg_one, K.pow_two] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  simp only [mul_comm (c * (b⁻¹ * 2⁻¹))]
  obtain ⟨hc, hb0, hc0, hd, hb⟩ := hcs
  replace hc : c ^ 2 = 1 := by rcases hc with rfl | rfl <;> norm_num
  replace hb := hb.2
  obtain ⟨⟨ha, hi⟩, hv⟩ := hF
  have H := C.halfAnglePairLaws_arcsin_of_sq_eq_one hv.self_of_nhds hd hc ha
  have hu : ∀ᶠ v in 𝓝 t, (a + b * I.fn .arcsin (c + d * v ^ 2)) ≠ 0 := hi.mono fun _ h => h.elim id
      (K.ne_zero _ _)
  have hD : ∀ᶠ v in 𝓝 t, (a + b * I.fn .arcsin (c + d * v ^ 2)) * (c * (b⁻¹ * 2⁻¹)) ∈ DC := by
    filter_upwards [ha.eventually_nhds, hv] with v hh h0
    have h1 := C.inv.arcsin_ne _ _ v hh (hasDerivAt_const_add_const_mul_sq _ d v) (by simp [h02, hd, h0])
    convert hDC _ _ _ hc hb hh.self_of_nhds h1 using 1
    field_simp
  obtain ⟨θ, hθ⟩ : ∃ θ : 𝕜 → 𝕜, ∀ v, θ v = I.fn .arcsin (c + d * v ^ 2) := ⟨_, fun _ => rfl⟩
  simp only [← hθ] at *
  refine ⟨?_, ?_⟩
  · repeat' apply And.intro
    all_goals first
      | assumption
      | solve | simp [hb0]
      | (filter_upwards [hv, H.eventually_p_ne_zero, hu, hD] with v h1 h2 h3 h4
         solve | simp_all)
  obtain ⟨e1, e2⟩ := C.hasDerivAt_cosIntegral_sinIntegral_linear (c := c) si ci hDS hb0 hc (H.hasDerivAt_linear_in_angle (a := a) (b := b)) rfl
    hu.self_of_nhds hD.self_of_nhds
  obtain ⟨e1, e2⟩ := C.hasDerivAt_shifted_trig_combinations_of_sign hc e1 e2
  have h := H.hasDerivAt_antiderivative_inv (g := d⁻¹ * (b⁻¹ * 2⁻¹)) hu.self_of_nhds
    (hasDerivAt_const_mul_of_eq (l := d⁻¹ * (b⁻¹ * 2⁻¹)) e2 (by
      rfl))
    (by field_simp)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [H.near, hv, H.eventually_div_p_eq_mul_p_div] with v h3 h4 h6
  have h7 : v * (I.cos (θ v * 2⁻¹) + -(c * I.sin (θ v * 2⁻¹)))⁻¹ = -(c * d⁻¹) * ((I.cos (θ v * 2⁻¹)
      + -(c * I.sin (θ v * 2⁻¹))) * v⁻¹) := by
    rw [h6, inv_neg_mul_of_sq_eq_one hc hd]
  linear_combination -(b⁻¹ * 2⁻¹ * ((c * I.cos (a * (b⁻¹ * 2⁻¹)) - I.sin (a * (b⁻¹ * 2⁻¹))) * Ci ((a
      + b * θ v) * (c * (b⁻¹ * 2⁻¹))) +
    (c * I.cos (a * (b⁻¹ * 2⁻¹)) + I.sin (a * (b⁻¹ * 2⁻¹))) * Si ((a + b * θ v) * (c * (b⁻¹ *
        2⁻¹))))) * h7 +
    ((I.cos (θ v * 2⁻¹) + -(c * I.sin (θ v * 2⁻¹))) * v⁻¹ * d⁻¹ * b⁻¹ * 2⁻¹ * I.cos (a * (b⁻¹ *
        2⁻¹)) *
      (Ci ((a + b * θ v) * (c * (b⁻¹ * 2⁻¹))) + Si ((a + b * θ v) * (c * (b⁻¹ * 2⁻¹))))) * hc

/-- RUBI 5.1.6 #14 with the added condition, over ℝ. -/
theorem rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedFormNondegenerate_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedFormNondegenerate.heads
    rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedFormNondegenerate .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedFormNondegenerate.heads, rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedForm.heads, Heads.sinIntegral,
      Heads.cosIntegral],
    fun E hE => rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedFormNondegenerate_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (HalfPowerDerivativeLaws.real E)
      (Section08_04.sinIntegral_derivativeLaws_real (hE.of_single_head (by simp [rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedFormNondegenerate.heads, rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedForm.heads])))
      (Section08_04.cosIntegral_derivativeLaws_real (hE.of_single_head (by simp [rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedFormNondegenerate.heads, rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedForm.heads])))
      (fun _ => trivial)
      (half_add_sign_mul_half_arcsin_mem_Ioi E)⟩

/-- RUBI 5.1.6 #14 with the added condition, over ℂ. -/
theorem rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedFormNondegenerate_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedFormNondegenerate.heads
    rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedFormNondegenerate .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedFormNondegenerate.heads, rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedForm.heads, Heads.sinIntegral,
      Heads.cosIntegral],
    fun E hE => rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedFormNondegenerate_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (HalfPowerDerivativeLaws.complex E)
      (Section08_04.sinIntegral_derivativeLaws_complex (hE.of_single_head (by simp [rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedFormNondegenerate.heads,
          rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedForm.heads])))
      (Section08_04.cosIntegral_derivativeLaws_complex (hE.of_single_head (by simp [rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedFormNondegenerate.heads,
          rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedForm.heads])))
      (fun _ => trivial)
      (half_add_sign_mul_half_arcsin_mem_slitPlane E)⟩

/-- RUBI 5.1.6 #23 with the added condition, in any interpretation with these laws. -/
theorem rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedFormNondegenerate_holds_of_laws (K : PowerDerivativeLaws I P) (C : HalfPowerDerivativeLaws I P)
    (si : IntegralFunctionDerivativeLaws I ⟨"rubi1", "SinIntegral"⟩ Si I.sin DS)
    (ci : IntegralFunctionDerivativeLaws I ⟨"rubi1", "CosIntegral"⟩ Ci I.cos DC) (hDS : ∀ z, z ∈ DS)
    (hDC : ∀ c A y, c ^ 2 = 1 → (I.lt (I.pi * 2⁻¹) A ∨ A = I.pi * 2⁻¹) → I.fnDefined .arcsin y →
      1 - y ^ 2 ≠ 0 → A * 2⁻¹ + c * (I.fn .arcsin y * 2⁻¹) ∈ DC) :
    rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedFormNondegenerate.HoldsAwayFromExcludedPointsWithPowers I P := by
  refine ⟨excludedPointsAreIsolated_var, antiderivativeHoldsForAllExponents_excludedExpressionsNonzero.2 fun env hcs t hF => ?_⟩
  have h02 := HalfAnglePairLaws.two_ne_zero_of_laws C
  simp [ExcludedExpressionsNonzeroNear, rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, si.head,
    si.dom, ci.head, ci.dom, hDS, h02, K.pow_neg_one, K.pow_two,
    pow_four_eq K] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  simp only [mul_comm (c * (b⁻¹ * 2⁻¹))]
  have h04 : (4 : 𝕜) ≠ 0 := by
    rw [show (4 : 𝕜) = 2 * 2 by norm_num]; exact mul_ne_zero h02 h02
  obtain ⟨hc, hb0, hc0, hd, hb⟩ := hcs
  replace hc : c ^ 2 = 1 := by rcases hc with rfl | rfl <;> norm_num
  replace hb := hb.2
  obtain ⟨⟨ha, hi⟩, hv⟩ := hF
  have H := C.halfAnglePairLaws_arcsin_of_sq_eq_one hv.self_of_nhds hd hc ha
  have hq : ∀ᶠ v in 𝓝 t, _ := ha.mono fun v h =>
    C.root_eq_half_arcsin (r := -(2 * c * d * v ^ 2) + -(d ^ 2 * v ^ 4)) hc h (by linear_combination hc)
  have hu : ∀ᶠ v in 𝓝 t, (a + b * I.fn .arcsin (c + d * v ^ 2)) ≠ 0 := hi.mono fun _ h =>
    h.elim id fun h => (pow_ne_zero_iff two_ne_zero).1 (K.ne_zero _ _ h)
  have hD : ∀ᶠ v in 𝓝 t, (a + b * I.fn .arcsin (c + d * v ^ 2)) * (c * (b⁻¹ * 2⁻¹)) ∈ DC := by
    filter_upwards [ha.eventually_nhds, hv] with v hh h0
    have h1 := C.inv.arcsin_ne _ _ v hh (hasDerivAt_const_add_const_mul_sq _ d v) (by simp [h02, hd, h0])
    convert hDC _ _ _ hc hb hh.self_of_nhds h1 using 1
    field_simp
  obtain ⟨θ, hθ⟩ : ∃ θ : 𝕜 → 𝕜, ∀ v, θ v = I.fn .arcsin (c + d * v ^ 2) := ⟨_, fun _ => rfl⟩
  simp only [← hθ] at *
  refine ⟨?_, ?_⟩
  · repeat' apply And.intro
    all_goals first
      | assumption
      | solve | simp [hb0, hd, h04]
      | (filter_upwards [hv, H.eventually_p_ne_zero, hu, hD, hq] with v h1 h2 h3 h4 h9
         solve | simp_all)
  obtain ⟨e1, e2⟩ := C.hasDerivAt_cosIntegral_sinIntegral_linear (c := c) si ci hDS hb0 hc (H.hasDerivAt_linear_in_angle (a := a) (b := b)) rfl
    hu.self_of_nhds hD.self_of_nhds
  obtain ⟨e1, e2⟩ := C.hasDerivAt_shifted_trig_combinations_of_sign hc e1 e2
  have h := H.hasDerivAt_antiderivative_inv_sq (g := c * d⁻¹ * ((b ^ 2)⁻¹ * 4⁻¹)) (h := -(d⁻¹ * (b⁻¹ * 2⁻¹)))
      hu.self_of_nhds
    (hasDerivAt_const_mul_of_eq (l := c * d⁻¹ * ((b ^ 2)⁻¹ * 4⁻¹)) e1 (by
      rfl))
    (by rw [show (4 : 𝕜) = 2 * 2 by norm_num]; field_simp) (by field_simp)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [H.near, hv, hq, H.eventually_div_p_eq_mul_p_div] with v h3 h4 h5 h6
  have h7 : v * (I.cos (θ v * 2⁻¹) + -(c * I.sin (θ v * 2⁻¹)))⁻¹ = -(c * d⁻¹) * ((I.cos (θ v * 2⁻¹)
      + -(c * I.sin (θ v * 2⁻¹))) * v⁻¹) := by
    rw [h6, inv_neg_mul_of_sq_eq_one hc hd]
  linear_combination -((a + b * θ v)⁻¹ * (v⁻¹ * (d⁻¹ * (b⁻¹ * 2⁻¹)))) * h5.2 - ((b ^ 2)⁻¹ * 4⁻¹ *
    ((I.cos (a * (b⁻¹ * 2⁻¹)) + c * I.sin (a * (b⁻¹ * 2⁻¹))) * Ci ((a + b * θ v) * (c * (b⁻¹ *
        2⁻¹))) - (I.cos (a * (b⁻¹ * 2⁻¹)) - c * I.sin (a * (b⁻¹ * 2⁻¹))) * Si ((a + b * θ v) * (c *
        (b⁻¹ * 2⁻¹))))) * h7

/-- RUBI 5.1.6 #23 with the added condition, over ℝ. -/
theorem rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedFormNondegenerate_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedFormNondegenerate.heads
    rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedFormNondegenerate .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedFormNondegenerate.heads, rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedForm.heads, Heads.sinIntegral,
      Heads.cosIntegral],
    fun E hE => rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedFormNondegenerate_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (HalfPowerDerivativeLaws.real E)
      (Section08_04.sinIntegral_derivativeLaws_real (hE.of_single_head (by simp [rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedFormNondegenerate.heads, rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedForm.heads])))
      (Section08_04.cosIntegral_derivativeLaws_real (hE.of_single_head (by simp [rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedFormNondegenerate.heads, rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedForm.heads])))
      (fun _ => trivial)
      (half_add_sign_mul_half_arcsin_mem_Ioi E)⟩

/-- RUBI 5.1.6 #23 with the added condition, over ℂ. -/
theorem rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedFormNondegenerate_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedFormNondegenerate.heads
    rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedFormNondegenerate .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedFormNondegenerate.heads, rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedForm.heads, Heads.sinIntegral,
      Heads.cosIntegral],
    fun E hE => rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedFormNondegenerate_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (HalfPowerDerivativeLaws.complex E)
      (Section08_04.sinIntegral_derivativeLaws_complex (hE.of_single_head (by simp [rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedFormNondegenerate.heads,
          rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedForm.heads])))
      (Section08_04.cosIntegral_derivativeLaws_complex (hE.of_single_head (by simp [rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedFormNondegenerate.heads,
          rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedForm.heads])))
      (fun _ => trivial)
      (half_add_sign_mul_half_arcsin_mem_slitPlane E)⟩

end OSR.Rubi
