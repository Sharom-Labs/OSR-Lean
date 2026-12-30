module

public import OSR.Rubi.Chapter08.Section08_07.ProofsRules001To005OfZetaAndLinearPower
public import OSR.Toolkit.VariantCoverage
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Rubi.Stated.Common

@[expose] public section
noncomputable section

/-! # Rubi section 8.7: proofs (core v2 layout, docs/core-v2.md)

Each `…_holdsF` proves a rule in any interpretation with the power laws (`PowerDerivativeLaws`) and the
Hurwitz zeta function (`ZetaDerivativeLaws`); the statements over ℝ and over ℂ are its instances. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
  {Z : 𝕜 → 𝕜 → 𝕜} {D : Set 𝕜}

/-- At order zero replace the pole in the written residual by the slope of ζ(0,z). -/
def rubi08_07Rule005LinearPowerTimesZetaReductionAtZeroOrder : CalculusRule := { rubi08_07Rule005LinearPowerTimesZetaReduction with
  id := "integration.rubi08_07Rule005LinearPowerTimesZetaReductionAtZeroOrder"
  result := .app2 .add
    (.app2 .mul (.app2 .mul
      (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.int 1)))
      (.head ⟨"rubi1", "Zeta"⟩ (.args [(.var "s"), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])))
      (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1))))
    (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", .pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.int 1)))]
  conditions := [.eq (.var "s") (.int 0), .ne (.var "d") (.int 0), .ne (.app2 .add (.var "m") (.int 1)) (.int 0)] }

noncomputable def rubi08_07Rule005LinearPowerTimesZetaReductionAtZeroOrder.heads : List HeadSemantics := rubi08_07Rule005LinearPowerTimesZetaReduction.heads

private theorem hurwitzZeta_zero (z : ℂ) : hurwitzZetaContinuation 0 z = 1 / 2 - z := by
  rw [hurwitzZetaContinuation]
  rcases h : hurwitzZetaRecursionDepth 0 with _ | k
  · have := one_lt_re_of_hurwitzZetaRecursionDepth_eq_zero h
    norm_num at this
  · simp [hurwitzZetaRecursion]

theorem rubi08_07Rule005LinearPowerTimesZetaReductionAtZeroOrder_holds_of_laws (K : PowerDerivativeLaws I P) (zc : Section08_07.ZetaDerivativeLaws I Z D)
    (Z0 : ∀ z, Z 0 z = 1 / 2 - z) :
    ReductionHoldsForAllExponents I P "x" rubi08_07Rule005LinearPowerTimesZetaReductionAtZeroOrder.conditions rubi08_07Rule005LinearPowerTimesZetaReductionAtZeroOrder.body
      rubi08_07Rule005LinearPowerTimesZetaReductionAtZeroOrder.result rubi08_07Rule005LinearPowerTimesZetaReductionAtZeroOrder.integrals := by
  intro env hcs t hF
  simp [rubi08_07Rule005LinearPowerTimesZetaReductionAtZeroOrder, rubi08_07Rule005LinearPowerTimesZetaReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, zc.head,
    zc.dom, K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "s" = s at *
  obtain ⟨rfl, hd, hm⟩ := hcs
  have hp : ∀ᶠ v in 𝓝 t, P.powDefined (c + d * v) (m + 1) := hF.1.mono fun v hv => by
    simpa using K.shift_defined _ m 1 hv
  have hZ : HasDerivAt (fun v => Z 0 (a + b * v)) (-b) t := by
    simp only [Z0]
    simpa using (((hasDerivAt_id' t).const_mul b).const_add a).const_sub (2⁻¹)
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have H := (((Section08_07.hasDerivAt_pow_linear K hp.self_of_nhds).fun_mul hZ).mul_const (d * (m + 1))⁻¹).fun_add
      (hΦ.const_mul (b * (d * (m + 1))⁻¹))
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by beta_reduce; field_simp)
  rw [add_sub_cancel_right]
  field_simp
  ring

theorem rubi08_07Rule005LinearPowerTimesZetaReductionAtZeroOrder_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi08_07Rule005LinearPowerTimesZetaReductionAtZeroOrder.heads rubi08_07Rule005LinearPowerTimesZetaReductionAtZeroOrder .real :=
  ⟨Section08_07.allHeadsHaveMeaning_real, fun E hE => rubi08_07Rule005LinearPowerTimesZetaReductionAtZeroOrder_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (Section08_07.ZetaDerivativeLaws.real hE (.head _)) (fun z => by simp [realHurwitzZeta, hurwitzZeta_zero])⟩

theorem rubi08_07Rule005LinearPowerTimesZetaReductionAtZeroOrder_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi08_07Rule005LinearPowerTimesZetaReductionAtZeroOrder.heads rubi08_07Rule005LinearPowerTimesZetaReductionAtZeroOrder .complex := .of_off_all_cuts (by decide) <|
  ⟨Section08_07.allHeadsHaveMeaning_complex, fun E hE => rubi08_07Rule005LinearPowerTimesZetaReductionAtZeroOrder_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (Section08_07.ZetaDerivativeLaws.complex hE (.head _)) hurwitzZeta_zero⟩

/-- Keep the literal tests; nonzero slopes from the translated pattern are not printed tests. -/
def rubi08_07Rule005LinearPowerTimesZetaReductionAsPrinted : CalculusRule := { rubi08_07Rule005LinearPowerTimesZetaReduction with
  id := "integration.rubi08_07Rule005LinearPowerTimesZetaReductionAsPrinted"
  conditions := rubi08_07Rule005LinearPowerTimesZetaReduction.conditions.take 3 }

noncomputable def rubi08_07Rule005LinearPowerTimesZetaReductionAsPrinted.heads : List HeadSemantics := rubi08_07Rule005LinearPowerTimesZetaReduction.heads

/-- Only the affine weight slope and order-zero pole are excluded from the printed reduction. -/
def rubi08_07Rule005LinearPowerTimesZetaReductionOffZeroOrder : CalculusRule := { rubi08_07Rule005LinearPowerTimesZetaReduction with
  id := "integration.rubi08_07Rule005LinearPowerTimesZetaReductionOffZeroOrder"
  conditions := rubi08_07Rule005LinearPowerTimesZetaReductionAsPrinted.conditions ++ [.ne (.var "d") (.int 0), .ne (.var "s") (.int 0)] }

noncomputable def rubi08_07Rule005LinearPowerTimesZetaReductionOffZeroOrder.heads : List HeadSemantics := rubi08_07Rule005LinearPowerTimesZetaReduction.heads

theorem rubi08_07Rule005LinearPowerTimesZetaReductionOffZeroOrder_holds_of_laws (K : PowerDerivativeLaws I P) (zc : Section08_07.ZetaDerivativeLaws I Z D)
    (L : ∀ m : 𝕜, I.lt m (-1) → m + 1 ≠ 0) :
    ReductionHoldsForAllExponents I P "x" rubi08_07Rule005LinearPowerTimesZetaReductionOffZeroOrder.conditions rubi08_07Rule005LinearPowerTimesZetaReductionOffZeroOrder.body
      rubi08_07Rule005LinearPowerTimesZetaReductionOffZeroOrder.result rubi08_07Rule005LinearPowerTimesZetaReductionOffZeroOrder.integrals := by
  intro env hcs t hF
  simp [rubi08_07Rule005LinearPowerTimesZetaReductionOffZeroOrder, rubi08_07Rule005LinearPowerTimesZetaReductionAsPrinted, rubi08_07Rule005LinearPowerTimesZetaReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, zc.head,
    zc.dom, K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "s" = s at *
  have hm : m + 1 ≠ 0 := L m (by tauto)
  have hd : d ≠ 0 := by tauto
  have hs : s ≠ 0 := by tauto
  have hp : ∀ᶠ v in 𝓝 t, P.powDefined (c + d * v) (m + 1) := hF.1.mono fun v hv => by
    simpa using K.shift_defined _ m 1 hv
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have H := (((Section08_07.hasDerivAt_pow_linear K hp.self_of_nhds).fun_mul
    (zc.comp hs hcs.1 hF.2.2.self_of_nhds)).mul_const (d * (m + 1))⁻¹).fun_add
      (hΦ.const_mul (b * s * (d * (m + 1))⁻¹))
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by beta_reduce; field_simp)
  rw [add_sub_cancel_right]
  field_simp
  ring

theorem rubi08_07Rule005LinearPowerTimesZetaReductionOffZeroOrder_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi08_07Rule005LinearPowerTimesZetaReductionOffZeroOrder.heads rubi08_07Rule005LinearPowerTimesZetaReductionOffZeroOrder .real :=
  ⟨Section08_07.allHeadsHaveMeaning_real, fun E hE => rubi08_07Rule005LinearPowerTimesZetaReductionOffZeroOrder_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (Section08_07.ZetaDerivativeLaws.real hE (.head _)) fun m (h : m < -1) h' => by linarith⟩

theorem rubi08_07Rule005LinearPowerTimesZetaReductionOffZeroOrder_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi08_07Rule005LinearPowerTimesZetaReductionOffZeroOrder.heads rubi08_07Rule005LinearPowerTimesZetaReductionOffZeroOrder .complex := .of_off_all_cuts (by decide) <|
  ⟨Section08_07.allHeadsHaveMeaning_complex, fun E hE => rubi08_07Rule005LinearPowerTimesZetaReductionOffZeroOrder_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (Section08_07.ZetaDerivativeLaws.complex hE (.head _)) fun m h h' => by
      have h2 : m.re < (-1 : ℂ).re := h.2.2
      have h3 := congrArg Complex.re h'
      simp at h2 h3
      linarith⟩

/-- With a stationary weight, keep the unchanged Zeta evaluation in the residual. -/
def rubi08_07Rule005LinearPowerTimesZetaReductionAtZeroSlope : CalculusRule := { rubi08_07Rule005LinearPowerTimesZetaReduction with
  id := "integration.rubi08_07Rule005LinearPowerTimesZetaReductionAtZeroSlope"
  result := .app2 .mul (.pow (.var "c") (.var "m")) (.var "I1")
  integrals := [("I1", .head ⟨"rubi1", "Zeta"⟩ (.args [(.var "s"), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))]
  conditions := [.eq (.var "d") (.int 0)] }

noncomputable def rubi08_07Rule005LinearPowerTimesZetaReductionAtZeroSlope.heads : List HeadSemantics := rubi08_07Rule005LinearPowerTimesZetaReduction.heads

private theorem zeta_zero_slope_of_laws (zc : Section08_07.ZetaDerivativeLaws I Z D) :
    ReductionHoldsForAllExponents I P "x" rubi08_07Rule005LinearPowerTimesZetaReductionAtZeroSlope.conditions
      rubi08_07Rule005LinearPowerTimesZetaReductionAtZeroSlope.body rubi08_07Rule005LinearPowerTimesZetaReductionAtZeroSlope.result rubi08_07Rule005LinearPowerTimesZetaReductionAtZeroSlope.integrals := by
  intro env hc t hF
  simp [rubi08_07Rule005LinearPowerTimesZetaReductionAtZeroSlope, rubi08_07Rule005LinearPowerTimesZetaReduction, ConditionHoldsWithPowers, DefinedWithPowers,
    DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, zc.head, zc.dom] at hc hF ⊢
  simp only [hc, zero_mul, add_zero] at hF ⊢
  exact ⟨hF.2, fun Φ hΦ => ⟨hF.1.self_of_nhds, hΦ.const_mul _⟩⟩

theorem rubi08_07Rule005LinearPowerTimesZetaReductionAtZeroSlope_holds_real :
    rubi08_07Rule005LinearPowerTimesZetaReductionAtZeroSlope.HoldsForAllExponentsWithHeads rubi08_07Rule005LinearPowerTimesZetaReductionAtZeroSlope.heads .real :=
  ⟨Section08_07.allHeadsHaveMeaning_real, fun _ hE => zeta_zero_slope_of_laws (Section08_07.ZetaDerivativeLaws.real hE (.head _))⟩

theorem rubi08_07Rule005LinearPowerTimesZetaReductionAtZeroSlope_holds_complex :
    rubi08_07Rule005LinearPowerTimesZetaReductionAtZeroSlope.HoldsForAllExponentsWithHeads rubi08_07Rule005LinearPowerTimesZetaReductionAtZeroSlope.heads .complex := .of_off_all_cuts (by decide) <|
  ⟨Section08_07.allHeadsHaveMeaning_complex, fun _ hE => zeta_zero_slope_of_laws (Section08_07.ZetaDerivativeLaws.complex hE (.head _))⟩

end

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi08_07Rule005LinearPowerTimesZetaReductionAsPrinted_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi08_07Rule005LinearPowerTimesZetaReductionAsPrinted rubi08_07Rule005LinearPowerTimesZetaReductionAsPrinted.heads [rubi08_07Rule005LinearPowerTimesZetaReductionAtZeroSlope, rubi08_07Rule005LinearPowerTimesZetaReductionAtZeroOrder, rubi08_07Rule005LinearPowerTimesZetaReductionOffZeroOrder] .real := by
  refine ⟨by simp, ?_, ?_, ?_⟩
  · intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ Section08_07.allHeadsHaveMeaning_real
    have zc := Section08_07.ZetaDerivativeLaws.real hE (.head _)
    have K := PowerDerivativeLaws.realWithHeads E
    refine ⟨E, rubi08_07Rule005LinearPowerTimesZetaReduction.sampleAssignment, 0, hE, ?_, ?_⟩
    · intro c hc
      simp only [rubi08_07Rule005LinearPowerTimesZetaReductionAsPrinted, rubi08_07Rule005LinearPowerTimesZetaReduction, List.take_succ_cons, List.take_zero, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl <;>
        norm_num [CoverageReading.real, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, rubi08_07Rule005LinearPowerTimesZetaReduction.sampleAssignment,
          FieldInterpretation.withHeadInterpretation, FieldInterpretation.real]
    · have hu : ContinuousAt (fun y : ℝ => 1+y) 0 := by fun_prop
      have hz : ∀ᶠ v in 𝓝 (0 : ℝ), 0 < 1+v := hu.eventually (Ioi_mem_nhds (by norm_num))
      filter_upwards [hz] with v hv
      have hp := K.int_defined (1+v) (-2) (ne_of_gt hv)
      push_cast at hp
      simp [rubi08_07Rule005LinearPowerTimesZetaReductionAsPrinted, rubi08_07Rule005LinearPowerTimesZetaReduction, CoverageReading.real, rubi08_07Rule005LinearPowerTimesZetaReduction.sampleAssignment, DefinedWithPowers,
        DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, Function.update, zc.dom, hp, hv]
  · intro E _ env t ⟨hc, ht⟩
    by_cases hd : env "d" = 0
    · refine ⟨rubi08_07Rule005LinearPowerTimesZetaReductionAtZeroSlope, by simp, ?_, ?_⟩
      · simp [rubi08_07Rule005LinearPowerTimesZetaReductionAtZeroSlope, CoverageReading.real, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, hd]
      · simpa [CoverageReading.real, rubi08_07Rule005LinearPowerTimesZetaReductionAtZeroSlope, rubi08_07Rule005LinearPowerTimesZetaReductionAsPrinted, rubi08_07Rule005LinearPowerTimesZetaReduction, undefinedAtZerosOf, undefinedOnBranchCutsOf,
          CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles] using ht
    by_cases hs : env "s" = 0
    · have hlt := hc (.gt (.int (-1)) (.var "m")) (by simp [rubi08_07Rule005LinearPowerTimesZetaReductionAsPrinted, rubi08_07Rule005LinearPowerTimesZetaReduction])
      have hm : env "m" + 1 ≠ 0 := by
        intro he
        have he' : env "m" = -1 := eq_neg_of_add_eq_zero_left he
        simp [CoverageReading.real, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
          FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, he'] at hlt
      refine ⟨rubi08_07Rule005LinearPowerTimesZetaReductionAtZeroOrder, by simp, ?_, ?_⟩
      · simp [rubi08_07Rule005LinearPowerTimesZetaReductionAtZeroOrder, CoverageReading.real, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, hd, hs, hm]
      · simpa [CoverageReading.real, rubi08_07Rule005LinearPowerTimesZetaReductionAtZeroOrder, rubi08_07Rule005LinearPowerTimesZetaReductionAsPrinted, rubi08_07Rule005LinearPowerTimesZetaReduction, undefinedAtZerosOf, undefinedOnBranchCutsOf,
          CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles] using ht
    · refine ⟨rubi08_07Rule005LinearPowerTimesZetaReductionOffZeroOrder, by simp, ?_, ?_⟩
      · intro c hm
        change c ∈ rubi08_07Rule005LinearPowerTimesZetaReductionAsPrinted.conditions ++ _ at hm
        rcases List.mem_append.mp hm with h | h
        · exact hc _ h
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with rfl | rfl <;>
            simp [CoverageReading.real, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, hd, hs]
      · simpa [CoverageReading.real, rubi08_07Rule005LinearPowerTimesZetaReductionOffZeroOrder, rubi08_07Rule005LinearPowerTimesZetaReductionAsPrinted, rubi08_07Rule005LinearPowerTimesZetaReduction, undefinedAtZerosOf, undefinedOnBranchCutsOf,
          CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles] using ht

theorem rubi08_07Rule005LinearPowerTimesZetaReductionAsPrinted_covered_by_variants_complex :
    CalculusRule.CoveredByVariants rubi08_07Rule005LinearPowerTimesZetaReductionAsPrinted rubi08_07Rule005LinearPowerTimesZetaReductionAsPrinted.heads [rubi08_07Rule005LinearPowerTimesZetaReductionAtZeroSlope, rubi08_07Rule005LinearPowerTimesZetaReductionAtZeroOrder, rubi08_07Rule005LinearPowerTimesZetaReductionOffZeroOrder] .complex := by
  refine ⟨by simp, ?_, ?_, ?_⟩
  · intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ Section08_07.allHeadsHaveMeaning_complex
    have zc := Section08_07.ZetaDerivativeLaws.complex hE (.head _)
    have K := PowerDerivativeLaws.complexWithHeads E
    refine ⟨E, rubi08_07Rule005LinearPowerTimesZetaReduction.sampleAssignment, 0, hE, ?_, ?_⟩
    · intro c hc
      simp only [rubi08_07Rule005LinearPowerTimesZetaReductionAsPrinted, rubi08_07Rule005LinearPowerTimesZetaReduction, List.take_succ_cons, List.take_zero, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl <;>
        norm_num [CoverageReading.complex, ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers, rubi08_07Rule005LinearPowerTimesZetaReduction.sampleAssignment,
          FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex]
    · have hu : ContinuousAt (fun y : ℂ => 1+y) 0 := by fun_prop
      have hz : ∀ᶠ v in 𝓝 (0 : ℂ), (1+v).re ∈ Set.Ioi 0 := (Complex.continuous_re.continuousAt.comp hu).eventually (Ioi_mem_nhds (by norm_num))
      filter_upwards [hz] with v hv
      have hp := K.int_defined (1+v) (-2) (fun h => by simp [h] at hv)
      push_cast at hp
      simp [rubi08_07Rule005LinearPowerTimesZetaReductionAsPrinted, rubi08_07Rule005LinearPowerTimesZetaReduction, CoverageReading.complex, rubi08_07Rule005LinearPowerTimesZetaReduction.sampleAssignment,
        evalWithPowers, evalArgumentsWithPowers, Function.update, zc.dom, hp,
        HasValueOffCuts, ArgumentsHaveValuesOffCuts, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles,
        Expr.variesWith, Expr.varList]
      simpa using hv
  · intro E _ env t ⟨hc, ht⟩
    by_cases hd : env "d" = 0
    · refine ⟨rubi08_07Rule005LinearPowerTimesZetaReductionAtZeroSlope, by simp, ?_, ?_⟩
      · simp [rubi08_07Rule005LinearPowerTimesZetaReductionAtZeroSlope, CoverageReading.complex, ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers, hd]
      · simpa [CoverageReading.complex, rubi08_07Rule005LinearPowerTimesZetaReductionAtZeroSlope, rubi08_07Rule005LinearPowerTimesZetaReductionAsPrinted, rubi08_07Rule005LinearPowerTimesZetaReduction, undefinedAtZerosOf, undefinedOnBranchCutsOf,
          CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles] using ht
    by_cases hs : env "s" = 0
    · have hlt := hc (.gt (.int (-1)) (.var "m")) (by simp [rubi08_07Rule005LinearPowerTimesZetaReductionAsPrinted, rubi08_07Rule005LinearPowerTimesZetaReduction])
      have hm : env "m" + 1 ≠ 0 := by
        intro he
        have he' : env "m" = -1 := eq_neg_of_add_eq_zero_left he
        simp [CoverageReading.complex, ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers,
          FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, he'] at hlt
      refine ⟨rubi08_07Rule005LinearPowerTimesZetaReductionAtZeroOrder, by simp, ?_, ?_⟩
      · simp [rubi08_07Rule005LinearPowerTimesZetaReductionAtZeroOrder, CoverageReading.complex, ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers, hd, hs, hm]
      · simpa [CoverageReading.complex, rubi08_07Rule005LinearPowerTimesZetaReductionAtZeroOrder, rubi08_07Rule005LinearPowerTimesZetaReductionAsPrinted, rubi08_07Rule005LinearPowerTimesZetaReduction, undefinedAtZerosOf, undefinedOnBranchCutsOf,
          CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles] using ht
    · refine ⟨rubi08_07Rule005LinearPowerTimesZetaReductionOffZeroOrder, by simp, ?_, ?_⟩
      · intro c hm
        change c ∈ rubi08_07Rule005LinearPowerTimesZetaReductionAsPrinted.conditions ++ _ at hm
        rcases List.mem_append.mp hm with h | h
        · exact hc _ h
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with rfl | rfl <;>
            simp [CoverageReading.complex, ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers, hd, hs]
      · simpa [CoverageReading.complex, rubi08_07Rule005LinearPowerTimesZetaReductionOffZeroOrder, rubi08_07Rule005LinearPowerTimesZetaReductionAsPrinted, rubi08_07Rule005LinearPowerTimesZetaReduction, undefinedAtZerosOf, undefinedOnBranchCutsOf,
          CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles] using ht

end OSR.Rubi
