module

public import OSR.Rubi.Chapter02.Section02_03.StatedConstantFactor
public import OSR.Toolkit.VariantCoverage
import OSR.Toolkit.LocallyConstantSlope
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public noncomputable section

/-! # Proportional affine factors, with either sign of the ratio -/
namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

abbrev expProportionalRule := rubi02_03Rule023LinearPowerTimesExpOfBinomialInLinearRewriting
abbrev proportionalLinear (u v : String) : Expr :=
  .app2 .add (.var u) (.app2 .mul (.var v) (.var "x"))
abbrev proportionalBalance : Condition :=
  .eq (.app2 .add (.app2 .mul (.var "d") (.var "e"))
    (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int 0)
abbrev proportionalRatio : Expr := .app2 .mul (.var "f") (.pow (.var "d") (.int (-1)))
abbrev proportionalMagnitude : Expr := .app1 .abs proportionalRatio
abbrev proportionalBase : Expr :=
  .app2 .mul (.app2 .mul proportionalRatio (proportionalLinear "c" "d"))
    (.pow proportionalMagnitude (.int (-1)))
abbrev proportionalExp : Expr :=
  .pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (proportionalLinear "c" "d") (.var "n"))))

/-- Leave the sign of the ratio in the residual base. Only its positive
magnitude is raised to the order outside the residual integral. -/
def rubi02_03Rule023LinearPowerTimesExpOfBinomialInLinearRewritingWithPositiveScale : CalculusRule :=
  { expProportionalRule with
    id := expProportionalRule.id ++ "WithPositiveScale"
    legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:20"
    conditions := [proportionalBalance, .ne (.var "d") (.int 0), .ne (.var "f") (.int 0)]
    result := .app2 .mul (.pow proportionalMagnitude (.var "m")) (.var "I1")
    integrals := [("I1", .app2 .mul (.pow proportionalBase (.var "m")) proportionalExp)]
    offCutComplex := [] }

def rubi02_03Rule023LinearPowerTimesExpOfBinomialInLinearRewritingWithPositiveScale.heads : List HeadSemantics := []

private theorem real_pow_split_positive_scale {u w m A : ℝ} (hA : 0 < A) (he : u = A * w)
    (hu : PowerExtension.real.powDefined u m) :
    PowerExtension.real.powDefined w m ∧ u ^ m = A ^ m * w ^ m := by
  rcases hu with hp | ⟨hne, k, rfl⟩
  · have hw : 0 < w := pos_of_mul_pos_right (he ▸ hp) hA.le
    exact ⟨Or.inl hw, by rw [he, Real.mul_rpow hA.le hw.le]⟩
  · refine ⟨Or.inr ⟨fun hz => hne (by rw [he, hz, mul_zero]), k, rfl⟩, ?_⟩
    rw [he, Real.rpow_intCast, Real.rpow_intCast, Real.rpow_intCast, mul_zpow]

theorem rubi02_03Rule023LinearPowerTimesExpOfBinomialInLinearRewritingWithPositiveScale_holds_real :
    rubi02_03Rule023LinearPowerTimesExpOfBinomialInLinearRewritingWithPositiveScale.HoldsForAllExponentsWithHeads
      rubi02_03Rule023LinearPowerTimesExpOfBinomialInLinearRewritingWithPositiveScale.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi02_03Rule023LinearPowerTimesExpOfBinomialInLinearRewritingWithPositiveScale.heads], fun E _ => ?_⟩
  let L := InterpretationLaws.realWithHeads E
  refine L.reduction_holds_of_factor_derivative_zero (by decide) fun env hc t hN => ?_
  have hF := hN.self_of_nhds
  simp only [expProportionalRule, proportionalMagnitude, proportionalRatio, proportionalBase, proportionalExp,
    proportionalLinear, rubi02_03Rule023LinearPowerTimesExpOfBinomialInLinearRewritingWithPositiveScale,
    rubi02_03Rule023LinearPowerTimesExpOfBinomialInLinearRewriting] at hc hF ⊢
  simp only [AllIntegrandsDefined, and_true] at ⊢
  slope_values [rubi02_03Rule023LinearPowerTimesExpOfBinomialInLinearRewritingWithPositiveScale] at hc hF ⊢
  obtain ⟨hcross, hd, hf⟩ := hc
  let A := |env "f" * (env "d")⁻¹|
  have ha : 0 < A := abs_pos.mpr (mul_ne_zero hf (inv_ne_zero hd))
  have eq : env "e" + env "f" * t = A * (env "f" * (env "d")⁻¹ * (env "c" + env "d" * t) * A⁻¹) := by
    have he : env "e" = env "f" * (env "d")⁻¹ * env "c" := by
      field_simp [hd]
      linear_combination hcross
    calc
      _ = env "f" * (env "d")⁻¹ * (env "c" + env "d" * t) := by
        rw [he]
        field_simp [hd]
      _ = _ := by rw [mul_comm A, mul_assoc _ A⁻¹ A, inv_mul_cancel₀ ha.ne', mul_one]
  have ⟨hw, hp⟩ := real_pow_split_positive_scale ha eq hF.1
  have hne : A ≠ 0 := ha.ne'
  refine ⟨⟨⟨⟨hd, ⟨⟨hd, trivial⟩, hne⟩⟩, hw⟩, hF.2⟩, ⟨⟨hd, trivial⟩, Or.inl ha⟩, ?_, ?_⟩
  · exact hasDerivAt_const t (A ^ env "m")
  · change A ^ env "m" * (_ ^ env "m" * _) = (env "e" + env "f" * t) ^ env "m" * _
    simp only [hp, mul_assoc]
    rfl

abbrev proportionalSelectionRatio : Expr :=
  .app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))

/-- Keep all scalar tests of the released proportional-factor rule. -/
def rubi02_03Rule023LinearPowerTimesExpOfBinomialInLinearRewritingAsPrinted : CalculusRule :=
  { expProportionalRule with
    id := expProportionalRule.id ++ "AsPrinted"
    legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:20"
    conditions := [proportionalBalance, .int (.app2 .mul (.int 2) proportionalSelectionRatio),
      .nint (.var "m"), .ne (.var "f") (.var "d"), .ne (.app2 .mul (.var "c") (.var "e")) (.int 0)]
    offCutComplex := [] }

def rubi02_03Rule023LinearPowerTimesExpOfBinomialInLinearRewritingAsPrinted.heads : List HeadSemantics := []

private def oppositeSlopeSample (k : String) : ℝ :=
  if k ∈ ["e", "f"] then -1 else if k = "m" then 1 / 2 else if k = "F" then 2 else 1

private theorem opposite_slope_half_not_int_cast (k : ℤ) : (1 / 2 : ℝ) ≠ k := by
  intro hk
  have h : (2 : ℝ) * (k : ℝ) = 1 := by rw [← hk]; norm_num
  have h' : (2 : ℤ) * k = 1 := by exact_mod_cast h
  omega

local macro "read_opposite_slope" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| norm_num [$ts,*, expProportionalRule, proportionalSelectionRatio, oppositeSlopeSample,
    rubi02_03Rule023LinearPowerTimesExpOfBinomialInLinearRewriting,
    rubi02_03Rule023LinearPowerTimesExpOfBinomialInLinearRewritingAsPrinted,
    ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers,
    evalArgumentsWithPowers, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
    PowerExtension.real, PowerExtension.realWithHeads, Function.update, intValue?_eq_some_iff,
    Real.rpow_neg_one, Real.rpow_one, opposite_slope_half_not_int_cast])

private theorem opposite_slope_source (E : HeadInterpretation ℝ) :
    (CoverageReading.real E).SourceAt
      rubi02_03Rule023LinearPowerTimesExpOfBinomialInLinearRewritingAsPrinted oppositeSlopeSample (-2) := by
  let r := rubi02_03Rule023LinearPowerTimesExpOfBinomialInLinearRewritingAsPrinted
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [r, expProportionalRule, rubi02_03Rule023LinearPowerTimesExpOfBinomialInLinearRewriting,
      rubi02_03Rule023LinearPowerTimesExpOfBinomialInLinearRewritingAsPrinted, List.mem_cons, List.not_mem_nil, or_false] at hc
    have hi : ∃ k : ℤ, (3 : ℝ) = (k : ℝ) := ⟨3, by norm_num⟩
    rcases hc with rfl | rfl | rfl | rfl | rfl <;>
      read_opposite_slope [CoverageReading.real, proportionalBalance, hi]
  · filter_upwards [Iio_mem_nhds (show (-2 : ℝ) < -1 by norm_num)] with z hz
    change z < -1 at hz
    have hp : 0 < -1 + -z := by linarith
    have hn : (1 + z : ℝ) ≠ 0 := by linarith
    read_opposite_slope [CoverageReading.real, hp, hn]
    exact Or.inr ⟨1, by norm_num⟩

/-- For `e=f=-1`, `m=1/2`, `F=2`, all remaining coefficients one and `x=-2`,
the weighted source is real on a neighborhood, but the residual square root is not. -/
theorem rubi02_03Rule023LinearPowerTimesExpOfBinomialInLinearRewritingAsPrinted_not_holds_real :
    ¬ rubi02_03Rule023LinearPowerTimesExpOfBinomialInLinearRewritingAsPrinted.HoldsForAllExponentsWithHeads
      rubi02_03Rule023LinearPowerTimesExpOfBinomialInLinearRewritingAsPrinted.heads .real := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let r := rubi02_03Rule023LinearPowerTimesExpOfBinomialInLinearRewritingAsPrinted
  have H := h.2 E hE
  change r.HoldsOnDomain _ _ _ _ r.body at H
  have hs := opposite_slope_source E
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := r) rfl oppositeSlopeSample (-2 : ℝ)
    hs.1 hs.2 r.integrals[0] (by simp [r, expProportionalRule, rubi02_03Rule023LinearPowerTimesExpOfBinomialInLinearRewriting,
      rubi02_03Rule023LinearPowerTimesExpOfBinomialInLinearRewritingAsPrinted]) ?_ H
  · read_opposite_slope [r, CoverageReading.real]

/-- The balance, nonzero intercepts, and distinct slopes in the release
selector already force both slopes to be nonzero. -/
theorem rubi02_03Rule023LinearPowerTimesExpOfBinomialInLinearRewritingAsPrinted_covered_by_variants_real :
    rubi02_03Rule023LinearPowerTimesExpOfBinomialInLinearRewritingAsPrinted.CoveredByVariants []
      [rubi02_03Rule023LinearPowerTimesExpOfBinomialInLinearRewritingWithPositiveScale] .real := by
  let r := rubi02_03Rule023LinearPowerTimesExpOfBinomialInLinearRewritingAsPrinted
  let v := rubi02_03Rule023LinearPowerTimesExpOfBinomialInLinearRewritingWithPositiveScale
  refine ⟨by simp, by decide, ?_, ?_⟩
  · exact ⟨.none, oppositeSlopeSample, -2, by simp [HeadInterpretation.Admits], opposite_slope_source _⟩
  · intro E _ env x hx
    have hb := hx.1 proportionalBalance (by simp [r, rubi02_03Rule023LinearPowerTimesExpOfBinomialInLinearRewritingAsPrinted])
    have hfd := hx.1 (.ne (.var "f") (.var "d")) (by simp [r, rubi02_03Rule023LinearPowerTimesExpOfBinomialInLinearRewritingAsPrinted])
    have hce := hx.1 (.ne (.app2 .mul (.var "c") (.var "e")) (.int 0)) (by simp [r, rubi02_03Rule023LinearPowerTimesExpOfBinomialInLinearRewritingAsPrinted])
    have hb' : env "d" * env "e" - env "c" * env "f" = 0 := by
      simpa [CoverageReading.real, proportionalBalance, ConditionHoldsWithPowers, DefinedWithPowers,
        evalWithPowers, sub_eq_add_neg] using hb
    have hfd' : env "f" ≠ env "d" := hfd.2.2
    have hce' : env "c" * env "e" ≠ 0 := by
      simpa [CoverageReading.real, evalWithPowers] using hce.2.2
    have hcf : env "c" ≠ 0 := fun h => hce' (by rw [h, zero_mul])
    have hef : env "e" ≠ 0 := fun h => hce' (by rw [h, mul_zero])
    have hd : env "d" ≠ 0 := by
      intro h
      have hz : env "c" * env "f" = 0 := by rw [h, zero_mul, zero_sub, neg_eq_zero] at hb'; exact hb'
      exact hfd' ((mul_eq_zero.mp hz).resolve_left hcf |>.trans h.symm)
    have hf : env "f" ≠ 0 := by
      intro h
      rw [h, mul_zero, sub_zero] at hb'
      exact (mul_ne_zero hd hef) hb'
    refine ⟨v, List.mem_singleton_self _, ?_, hx.2⟩
    intro c h
    change c ∈ [proportionalBalance, .ne (.var "d") (.int 0), .ne (.var "f") (.int 0)] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact hb
    · simpa [CoverageReading.real, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using hd
    · simpa [CoverageReading.real, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using hf

end OSR.Rubi
