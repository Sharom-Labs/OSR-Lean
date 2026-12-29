module

public import OSR.Rubi.Chapter01.Section01_02_01_02.ProofsLocallyConstantFactorVersion4_16Rule051LinearPowerTimesQuadraticBinomialPowerRewriting
import OSR.Toolkit.BranchCuts
import OSR.Toolkit.EllipticRoot
import OSR.FractionalPower.WithExt
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantRatios

@[expose] public noncomputable section

/-! # Quadratic binomial split on the positive real component of the printed factors -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Nonintegral quadratic order needs only the positive component of both printed factors. -/
def rubi01_02_01_02Version4_16Rule051LinearPowerTimesQuadraticBinomialPowerRewritingOnWrittenPositiveFactors : CalculusRule := { rubi01_02_01_02Version4_16Rule051LinearPowerTimesQuadraticBinomialPowerRewriting with
  id := "integration.rubi01_02_01_02Version4_16Rule051LinearPowerTimesQuadraticBinomialPowerRewritingOnWrittenPositiveFactors"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:51"
  offCutReal := rubi01_02_01_02Version4_16Rule051LinearPowerTimesQuadraticBinomialPowerRewriting.offCutComplex
  conditions := rule051FactorConditions ++ [.gt (.var "d") (.int 0), .ne (.var "a") (.int 0), .nint (.var "p")] }

abbrev rubi01_02_01_02Version4_16Rule051LinearPowerTimesQuadraticBinomialPowerRewritingOnWrittenPositiveFactors.heads : List HeadSemantics := rubi01_02_01_02Version4_16Rule051LinearPowerTimesQuadraticBinomialPowerRewriting.heads
private abbrev chart := rubi01_02_01_02Version4_16Rule051LinearPowerTimesQuadraticBinomialPowerRewritingOnWrittenPositiveFactors
private abbrev original := rubi01_02_01_02Version4_16Rule051LinearPowerTimesQuadraticBinomialPowerRewriting

private theorem real_binomial_positive_factors_nonempty {a c d e : ℝ} (hd : 0 < d) (he : e ≠ 0)
    (ha : a ≠ 0) (hbal : c * d ^ 2 + a * e ^ 2 = 0) :
    ∃ t : ℝ, ∀ᶠ v in 𝓝 t, 0 < d + e * v ∧ 0 < a + c * v ^ 2 ∧
      0 < 1 + e * v * d⁻¹ ∧ 0 < a * d⁻¹ + c * v * e⁻¹ := by
  have hD : d ≠ 0 := hd.ne'
  have hc : c = -(a * e ^ 2 / d ^ 2) := by field_simp; linarith
  have huv (t : ℝ) (hU : 0 < 1 + e * t * d⁻¹) (hV : 0 < a * d⁻¹ + c * t * e⁻¹) :
      ∀ᶠ v in 𝓝 t, 0 < d + e * v ∧ 0 < a + c * v ^ 2 ∧
        0 < 1 + e * v * d⁻¹ ∧ 0 < a * d⁻¹ + c * v * e⁻¹ := by
    have h1 : Continuous fun v : ℝ => 1 + e * v * d⁻¹ := by fun_prop
    have h2 : Continuous fun v : ℝ => a * d⁻¹ + c * v * e⁻¹ := by fun_prop
    filter_upwards [h1.continuousAt.eventually_const_lt hU, h2.continuousAt.eventually_const_lt hV] with v hU hV
    have hf : d + e * v = d * (1 + e * v * d⁻¹) := by field_simp
    have hq : a + c * v ^ 2 = d * (1 + e * v * d⁻¹) * (a * d⁻¹ + c * v * e⁻¹) := by
      rw [hc]; field_simp; ring
    exact ⟨hf ▸ mul_pos hd hU, hq ▸ mul_pos (mul_pos hd hU) hV, hU, hV⟩
  rcases lt_or_gt_of_ne ha with ha | ha
  · refine ⟨2 * d / e, huv _ ?_ ?_⟩
    · have hU : 1 + e * (2 * d / e) * d⁻¹ = 3 := by field_simp; norm_num
      rw [hU]; norm_num
    · have hV : a * d⁻¹ + c * (2 * d / e) * e⁻¹ = -a / d := by rw [hc]; field_simp; ring
      rw [hV]; exact div_pos (neg_pos.2 ha) hd
  · exact ⟨0, huv _ (by simp) (by simpa using mul_pos ha (inv_pos.2 hd))⟩

private theorem real_positive_factors_leave_point (E : HeadInterpretation ℝ) :
    BranchCutsLeaveAPoint (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E)
      chart.x chart.conditions chart.body chart.offCutReal := by
  intro env hc _
  have K := PowerDerivativeLaws.realWithHeads E
  simp only [definedWithPowers_undefinedOnBranchCutsOf_real, chart, rubi01_02_01_02Version4_16Rule051LinearPowerTimesQuadraticBinomialPowerRewritingOnWrittenPositiveFactors, original,
    rubi01_02_01_02Version4_16Rule051LinearPowerTimesQuadraticBinomialPowerRewriting, rule051FactorConditions, List.cons_append, List.nil_append,
    List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hc ⊢
  simp [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.withHeadInterpretation, FieldInterpretation.real,
    K.pow_two, K.pow_neg_one, intValue?_two_real, intValue?_neg_one_real] at hc ⊢
  obtain ⟨hbal, -, hd0, he, hd, ha, -⟩ := hc
  obtain ⟨t, ht⟩ := real_binomial_positive_factors_nonempty hd he ha hbal
  exact ⟨t, ⟨ht.mono fun _ h => .inl h.1, ht.mono fun _ h => .inl h.2.1⟩,
    ⟨.inl hd0, ht.mono fun _ h => h.2.2.1⟩, ⟨.inl hd0, .inl he⟩, ht.mono fun _ h => h.2.2.2⟩

theorem rubi01_02_01_02Version4_16Rule051LinearPowerTimesQuadraticBinomialPowerRewritingOnWrittenPositiveFactors_holds_real :
    rubi01_02_01_02Version4_16Rule051LinearPowerTimesQuadraticBinomialPowerRewritingOnWrittenPositiveFactors.HoldsOffAllCutsWithHeads rubi01_02_01_02Version4_16Rule051LinearPowerTimesQuadraticBinomialPowerRewritingOnWrittenPositiveFactors.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_02Version4_16Rule051LinearPowerTimesQuadraticBinomialPowerRewritingOnWrittenPositiveFactors.heads, rubi01_02_01_02Version4_16Rule051LinearPowerTimesQuadraticBinomialPowerRewriting.heads],
    fun E _ => ⟨real_positive_factors_leave_point E, ?_⟩⟩
  simp only [CalculusRule.HoldsAwayFromExcludedPointsWithPowers, CalculusRule.HoldsForIntegrandWithPowers,
    CalculusRule.awayFromBranchCuts, rubi01_02_01_02Version4_16Rule051LinearPowerTimesQuadraticBinomialPowerRewritingOnWrittenPositiveFactors, rubi01_02_01_02Version4_16Rule051LinearPowerTimesQuadraticBinomialPowerRewriting]
  let L := InterpretationLaws.realWithHeads E
  apply rubi01_02_01_02Version4_16Rule051LinearPowerTimesQuadraticBinomialPowerRewriting_holds_of_restricted_factors L
  · intro env hc
    simp only [AllConditionsHold, rule051FactorConditions, List.cons_append, List.nil_append,
      List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hc ⊢
    exact ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1⟩
  · intro env _ t ht
    have hD := L.evalWithPowers_eq_exprValue_and_defined_iff
    have hF := ht.mono fun v hv => (definedWithPowers_undefinedOnBranchCutsOf_real _ _).1 ((hD _ _).2.2 hv)
    refine ⟨hF.mono fun v hv => (hD _ _).2.1 hv.1, ?_, ?_⟩
    · rw [← (hD _ _).1, evalWithPowers_undefinedOnBranchCutsOf, (hD _ _).1]
      rfl
    · simp only [rubi01_02_01_02Version4_16Rule051LinearPowerTimesQuadraticBinomialPowerRewriting, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
        implies_true, and_true] at *
      have hx := hF.self_of_nhds.2
      simp only [← (hD _ _).1]
      exact ⟨.inl hx.1.2, .inl hx.1.2, .inl hx.2.2⟩

/-- The reported negative intercept is allowed on the positive component at `x = 2`. -/
theorem rubi01_02_01_02Version4_16Rule051LinearPowerTimesQuadraticBinomialPowerRewritingOnWrittenPositiveFactors_instance (E : HeadInterpretation ℝ) :
    let env : String → ℝ := fun k => if k = "a" then -1 else if k = "p" then 1 / 2 else if k = "x" then 2 else 1
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let r := rubi01_02_01_02Version4_16Rule051LinearPowerTimesQuadraticBinomialPowerRewritingOnWrittenPositiveFactors
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P env (undefinedOnBranchCutsOf r.body r.offCutReal) := by
  have K := PowerDerivativeLaws.realWithHeads E
  simp only [rubi01_02_01_02Version4_16Rule051LinearPowerTimesQuadraticBinomialPowerRewritingOnWrittenPositiveFactors, rubi01_02_01_02Version4_16Rule051LinearPowerTimesQuadraticBinomialPowerRewriting, rule051FactorConditions, definedWithPowers_undefinedOnBranchCutsOf_real]
  norm_num [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_two, K.pow_neg_one,
    FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, intValue?_two_real, intValue?_neg_one_real]
  refine ⟨?_, .inl (by norm_num), .inl (by norm_num)⟩
  intro j hj
  have hj := (intValue?_eq_some_iff _ _).1 hj
  have h : ((2 * j : ℤ) : ℝ) = 1 := by push_cast; linarith
  exact (show 2 * j ≠ 1 by omega) (by exact_mod_cast h)

end OSR.Rubi
