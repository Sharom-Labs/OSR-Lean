module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_07.StatedLocallyConstantFactor
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.BranchCuts
import OSR.Toolkit.RealPowers
import OSR.Toolkit.WeightedIntegral

@[expose] public section
noncomputable section

/-! # The real sine square-root ratio wherever its denominator has a value

A zero of the normalized radicand invalidates the written inverse, even
if the source square root is defined there. Away from the zero, the
ratio is exactly `√a`, so it is locally constant without any condition
on `a + b`. A nonconstant phase reaches the chart at amplitude zero;
for a constant phase, the chart is nonempty exactly when its base is positive.
-/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

private def normalizedSineSquare : Expr := .app2 .add (.int 1)
  (.app2 .mul (.app2 .mul (.var "b") (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))
    (.pow (.var "a") (.int (-1))))

/-- The square-root ratio on its exact positive normalized radicand chart. -/
def rubi04_01_07Rule010SqrtOfQuadraticBinomialInSinRewritingOnNonzeroChart : CalculusRule :=
  { rubi04_01_07Rule010SqrtOfQuadraticBinomialInSinRewriting with
    id := "integration.rubi04_01_07Rule010SqrtOfQuadraticBinomialInSinRewritingOnNonzeroChart"
    legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:9"
    offCutReal := [(.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b")
      (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2))) (.pow (.var "a") (.int (-1)))))]
    offCutComplex := []
    conditions := [.gt (.var "a") (.int 0), .or (.ne (.var "f") (.int 0))
      (.gt (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .sin (.var "e")) (.int 2)))) (.int 0))] }


def rubi04_01_07Rule010SqrtOfQuadraticBinomialInSinRewritingOnNonzeroChart.heads : List HeadSemantics := []

private theorem sine_square_ratio {a z : ℝ} (ha : 0 < a) (hz : 0 < z) :
    √(a * z) * (√z)⁻¹ = √a := by
  rw [Real.sqrt_mul ha.le, mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.2 hz).ne', mul_one]

set_option linter.unusedSimpArgs false in
theorem rubi04_01_07Rule010SqrtOfQuadraticBinomialInSinRewritingOnNonzeroChart_holds_real :
    (rubi04_01_07Rule010SqrtOfQuadraticBinomialInSinRewritingOnNonzeroChart).HoldsForAllExponentsWithHeads rubi04_01_07Rule010SqrtOfQuadraticBinomialInSinRewritingOnNonzeroChart.heads .real := by
  apply CalculusRule.HoldsForAllExponentsWithHeads.of_off_all_cuts_real
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_01_07Rule010SqrtOfQuadraticBinomialInSinRewritingOnNonzeroChart.heads], fun E _ => ?_⟩
  change BranchCutsLeaveAPoint _ _ "x" (rubi04_01_07Rule010SqrtOfQuadraticBinomialInSinRewritingOnNonzeroChart).conditions (rubi04_01_07Rule010SqrtOfQuadraticBinomialInSinRewritingOnNonzeroChart).body [normalizedSineSquare] ∧ _
  have hB (env : String → ℝ) (hc : ∀ c ∈ (rubi04_01_07Rule010SqrtOfQuadraticBinomialInSinRewritingOnNonzeroChart).conditions,
      ConditionHoldsWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) env c) :
      0 < env "a" ∧ (env "f" ≠ 0 ∨ 0 < env "a" + env "b" * Real.sin (env "e") ^ 2) := by
    norm_num [intValue?_eq_some_iff, rubi04_01_07Rule010SqrtOfQuadraticBinomialInSinRewritingOnNonzeroChart, ConditionHoldsWithPowers,
      DefinedWithPowers, evalWithPowers, realWithHeads_pow, Real.rpow_two, FieldInterpretation.real,
      FieldInterpretation.withHeadInterpretation] at hc
    exact hc
  refine ⟨fun env hc _ => ?_, ?_⟩
  · obtain ⟨ha, hf⟩ := hB env hc
    let z := fun v : ℝ => 1 + (env "b" * Real.sin (env "e" + env "f" * v) ^ 2) * (env "a")⁻¹
    have he (v : ℝ) : env "a" * z v = env "a" + env "b" * Real.sin (env "e" + env "f" * v) ^ 2 := by
      dsimp [z]; field_simp [ha.ne']
    have hpos : ∃ s : ℝ, 0 < z s := by
      rcases hf with hf | hf
      · refine ⟨-env "e" / env "f", ?_⟩
        have h : env "e" + env "f" * (-env "e" / env "f") = 0 := by field_simp; ring
        simp [z, h]
      · refine ⟨0, (mul_pos_iff_of_pos_left ha).1 ?_⟩
        simpa [he] using hf
    obtain ⟨s, hs⟩ := hpos
    have hz : ContinuousAt z s := by dsimp [z]; fun_prop
    refine ⟨s, (hz.eventually (lt_mem_nhds hs)).mono fun v hv =>
      (definedWithPowers_undefinedOnBranchCutsOf_real _ _).2 ⟨?_, ?_⟩⟩
    · have hp := (he v) ▸ mul_pos ha hv
      norm_num [rubi04_01_07Rule010SqrtOfQuadraticBinomialInSinRewritingOnNonzeroChart, rubi04_01_07Rule010SqrtOfQuadraticBinomialInSinRewriting, DefinedWithPowers, evalWithPowers, FieldInterpretation.withHeadInterpretation,
        FieldInterpretation.real, intValue?_eq_some_iff, realWithHeads_pow, Real.rpow_two, hp.le]
    · norm_num [intValue?_eq_some_iff, normalizedSineSquare, DefinedWithPowers, evalWithPowers, FieldInterpretation.withHeadInterpretation,
        FieldInterpretation.real, realWithHeads_pow, Real.rpow_two, Real.rpow_neg_one, ha.ne', z]
      exact hv
  · simp only [CalculusRule.HoldsAwayFromExcludedPointsWithPowers, CalculusRule.HoldsForIntegrandWithPowers,
      CalculusRule.awayFromBranchCuts, rubi04_01_07Rule010SqrtOfQuadraticBinomialInSinRewritingOnNonzeroChart, rubi04_01_07Rule010SqrtOfQuadraticBinomialInSinRewriting]
    refine reductionHoldsForAllExponents_of_locally_constant_weight (by decide) (by decide) fun env hc x hx => ?_
    have ⟨ha, _⟩ := hB env hc
    have hx := ((definedWithPowers_undefinedOnBranchCutsOf_real _ _).1 hx).2 _ List.mem_cons_self
    simp only [evalWithPowers_undefinedOnBranchCutsOf]
    let z := fun v : ℝ => 1 + (env "b" * Real.sin (env "e" + env "f" * v) ^ 2) * (env "a")⁻¹
    have hp : 0 < z x := by simpa [normalizedSineSquare, z, evalWithPowers, FieldInterpretation.withHeadInterpretation,
      FieldInterpretation.real, realWithHeads_pow, Real.rpow_two, Real.rpow_neg_one] using hx.2
    have he (v : ℝ) : env "a" * z v = env "a" + env "b" * Real.sin (env "e" + env "f" * v) ^ 2 := by
      dsimp [z]; field_simp [ha.ne']
    norm_num [DefinedWithPowers, evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real,
      intValue?_eq_some_iff, realWithHeads_pow, Real.rpow_two, Real.rpow_neg_one, ha.ne']
    have hroot : 0 ≤ env "a" + env "b" * Real.sin (env "e" + env "f" * x) ^ 2 := (he x) ▸ (mul_pos ha hp).le
    refine ⟨⟨hroot, hp.le, .inl (Real.sqrt_pos.2 hp).ne'⟩, hp.le, ?_, ?_⟩
    · change _ = _ * (√(z x))⁻¹ * √(z x)
      rw [mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.2 hp).ne', mul_one]
    · have hz : ContinuousAt z x := by dsimp [z]; fun_prop
      refine (hasDerivAt_const x √(env "a")).congr_of_eventuallyEq ?_
      filter_upwards [hz.eventually (lt_mem_nhds hp)] with v hv
      change √(env "a" + env "b" * Real.sin (env "e" + env "f" * v) ^ 2) * (√(z v))⁻¹ = √(env "a")
      rw [← he]
      exact sine_square_ratio ha hv

/-- On the real source the normalized square root has a defined inverse
exactly when the original scale and radicand are strictly positive. -/
theorem sine_square_nonzero_normalized_root_iff {a u : ℝ} (hu : 0 ≤ u) :
    0 < u * a⁻¹ ↔ 0 < a ∧ 0 < u := by
  rw [mul_pos_iff]
  have h : ¬ u < 0 := not_lt.mpr hu
  simp [inv_pos, h, and_comm]

set_option linter.unusedSimpArgs false in
/-- With `a = 1`, `b = -1`, the chart includes amplitude zero. -/
theorem rubi04_01_07Rule010SqrtOfQuadraticBinomialInSinRewritingOnNonzeroChart_instance_real :
    let env : String → ℝ := fun s => if s = "a" ∨ s = "f" then 1 else if s = "b" then -1 else 0
    let r := rubi04_01_07Rule010SqrtOfQuadraticBinomialInSinRewritingOnNonzeroChart
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real env c) ∧
      DefinedWithPowers FieldInterpretation.real PowerExtension.real env r.body ∧
      ∀ e ∈ r.offCutReal, DefinedWithPowers FieldInterpretation.real PowerExtension.real env e ∧
        0 < evalWithPowers FieldInterpretation.real PowerExtension.real env e := by
  norm_num [rubi04_01_07Rule010SqrtOfQuadraticBinomialInSinRewritingOnNonzeroChart,
    rubi04_01_07Rule010SqrtOfQuadraticBinomialInSinRewriting, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff, Real.rpow_two, Real.rpow_neg_one]

end OSR.Rubi
