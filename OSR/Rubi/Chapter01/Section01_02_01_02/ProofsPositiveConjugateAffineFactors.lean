module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedConjugateFactors
import OSR.Toolkit.BranchCuts
import OSR.Toolkit.Hypergeometric2F1Real
import OSR.Toolkit.LocallyConstantSlope
import OSR.Toolkit.LocallyConstantSquares

@[expose] public noncomputable section

/-! # A defined split order for real opposite affine factors

The quadratic is `d * U * V`, with `d > 0` and `V` an affine function of `U`
with negative slope. A nonnegative intercept rules out simultaneous negative
factors wherever the source quadratic is raised to a nonintegral power.
-/

namespace OSR.Rubi
open scoped Topology

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

abbrev positiveConjugateConditions : List Condition :=
  [.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2)))
    (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e")))
    (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
   .gt (.var "d") (.int 0), .ne (.var "e") (.int 0), .gt (.int 0) (.var "c"),
   .ge (.app2 .add (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))
     (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.var "d") (.int 2)))) (.int 0),
   .nint (.var "p"), .defined (.fn "k" (.args [.var "p"]))]

private theorem split_on_positive_conjugates {d U V p m j : ℝ} (hd : 0 < d) (hU : 0 < U) (hV : 0 < V) :
    d ^ (m + j) * (d * U * V) ^ (p + -1 * j) *
      (U ^ (p + -1 * j) * V ^ (p + -1 * j))⁻¹ *
        (U ^ (m + p) * V ^ p) = (d * U) ^ m * (d * U * V) ^ p := by
  have hsplit (w : ℝ) : (d * U * V) ^ w = d ^ w * (U ^ w * V ^ w) := by
    rw [Real.mul_rpow (mul_nonneg hd.le hU.le) hV.le, Real.mul_rpow hd.le hU.le]
    ring
  rw [hsplit, ← mul_assoc (d ^ (m + j)), mul_inv_cancel_right₀ (mul_ne_zero (Real.rpow_pos_of_pos hU _).ne'
      (Real.rpow_pos_of_pos hV _).ne'), ← Real.rpow_add hd,
    show m + j + (p + -1 * j) = m + p by ring, Real.rpow_add hd, Real.rpow_add hU,
    Real.mul_rpow hd.le hU.le, hsplit]
  ring

/-- On the opposite-factor chart the literal split order need only have a value. -/
def rubi01_02_01_02Rule042LinearPowerTimesQuadraticPowerRewritingNondegenerateCorrectedOnPositiveConjugates : CalculusRule :=
  { rubi01_02_01_02Rule042LinearPowerTimesQuadraticPowerRewritingNondegenerateCorrected with
    id := "integration.rubi01_02_01_02Rule042LinearPowerTimesQuadraticPowerRewritingNondegenerateCorrectedOnPositiveConjugates"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p.m:42"
    conditions := positiveConjugateConditions }

noncomputable def rubi01_02_01_02Rule042LinearPowerTimesQuadraticPowerRewritingNondegenerateCorrectedOnPositiveConjugates.heads : List HeadSemantics := []

theorem rubi01_02_01_02Rule042LinearPowerTimesQuadraticPowerRewritingNondegenerateCorrectedOnPositiveConjugates_holds_real :
    rubi01_02_01_02Rule042LinearPowerTimesQuadraticPowerRewritingNondegenerateCorrectedOnPositiveConjugates.HoldsForAllExponentsWithHeads rubi01_02_01_02Rule042LinearPowerTimesQuadraticPowerRewritingNondegenerateCorrectedOnPositiveConjugates.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_02Rule042LinearPowerTimesQuadraticPowerRewritingNondegenerateCorrectedOnPositiveConjugates.heads], fun I _ => ?_⟩
  let L := InterpretationLaws.realWithHeads I
  refine L.rewriting_holds_of_logarithmic_derivative _ (by rfl) (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds
  change AllConditionsHold _ _ env positiveConjugateConditions at hc
  simp only [rubi01_02_01_02Rule042LinearPowerTimesQuadraticPowerRewritingNondegenerateCorrectedOnPositiveConjugates, rubi01_02_01_02Rule042LinearPowerTimesQuadraticPowerRewritingNondegenerateCorrected] at hF ⊢
  slope_values [positiveConjugateConditions] at hc hF ⊢
  simp only [FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
    pow_realWithHeads] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
    env "m" = m, hpv : env "p" = p at *
  obtain ⟨hrel, hd, he, hc, hs, hp, hk⟩ := hc
  have hk' : I.fnDefined "k" [p] := by
    simpa [ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers,
      evalArgumentsWithPowers, evalWithPowers, FieldInterpretation.withHeadInterpretation, ← hpv] using hk
  have hd0 := ne_of_gt hd
  let U : ℝ := 1 + e * x * d⁻¹
  let V : ℝ := a * d⁻¹ + c * x * e⁻¹
  have hv : V = (a * e ^ 2 - c * d ^ 2) / (d * e ^ 2) + (c * d / e ^ 2) * U := by
    dsimp [U, V]
    field_simp
    ring
  have hL : d + e * x = d * U := by dsimp [U]; field_simp
  have hQ : a + b * x + c * x ^ 2 = d * U * V := by
    dsimp [U, V]
    field_simp
    linear_combination -x * hrel
  have hpos : 0 < d * U * V := by
    rw [← hQ]
    exact hF.2.resolve_right fun h => hp h.2
  have hU : 0 < U := by
    by_contra! hn
    have hn' : 0 ≤ V := by
      rw [hv]
      apply add_nonneg (div_nonneg ?_ (by positivity))
        (mul_nonneg_of_nonpos_of_nonpos (div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg hc.le hd.le) (sq_nonneg _)) hn)
      rcases hs with hs | hs <;> linarith
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hd.le hn) hn')) hpos
  have hV : 0 < V := pos_of_mul_pos_right hpos (mul_pos hd hU).le
  rw [show a * d⁻¹ + c * e⁻¹ * x = V by dsimp [V]; ring,
    show a * d⁻¹ + c * x * e⁻¹ = V by rfl, hQ, hL]
  have hUs : 1 + e * x * d⁻¹ = U := rfl
  rw [hUs]
  have defined (v r : ℝ) (hv : 0 < v) : (PowerExtension.realWithHeads I).powDefined v r := .inl hv
  refine ⟨?_, ?_, ?_, split_on_positive_conjugates hd hU hV⟩
  · exact ⟨⟨hd0, defined _ _ hU⟩, ⟨hd0, he⟩, defined _ _ hV⟩
  · exact ⟨⟨⟨hd0, hk', defined _ _ hd⟩, hpos.ne', hk', defined _ _ hpos⟩,
      ⟨⟨hd0, hU.ne'⟩, hk', defined _ _ hU⟩, ⟨⟨hd0, he⟩, hV.ne'⟩, hk', defined _ _ hV⟩
  · have hD : (b + c * (2 * x)) * d⁻¹ = (e * d⁻¹) * V + U * (c * e⁻¹) := by
      dsimp [U, V]
      field_simp
      linear_combination -hrel
    have hl := logarithmic_derivative_mul_sub_eq_zero (p + -1 * I.fn "k" [p]) hU.ne' hV.ne'
      (z := U * V) rfl hD
    have heq : (b + c * (2 * x)) * (d * U * V)⁻¹ =
        ((b + c * (2 * x)) * d⁻¹) * (U * V)⁻¹ := by simp only [mul_inv_rev]; ring
    rw [pow_one, heq]
    linear_combination -hl

/-- The v4.16 copy has the same integrands and conditions. -/
def rubi01_02_01_02Version4_16Rule050LinearPowerTimesQuadraticPowerRewritingNondegenerateCorrectedOnPositiveConjugates : CalculusRule :=
  { rubi01_02_01_02Version4_16Rule050LinearPowerTimesQuadraticPowerRewritingNondegenerateCorrected with
    id := "integration.rubi01_02_01_02Version4_16Rule050LinearPowerTimesQuadraticPowerRewritingNondegenerateCorrectedOnPositiveConjugates"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:50"
    conditions := positiveConjugateConditions }

noncomputable def rubi01_02_01_02Version4_16Rule050LinearPowerTimesQuadraticPowerRewritingNondegenerateCorrectedOnPositiveConjugates.heads : List HeadSemantics := []

theorem rubi01_02_01_02Version4_16Rule050LinearPowerTimesQuadraticPowerRewritingNondegenerateCorrectedOnPositiveConjugates_holds_real :
    rubi01_02_01_02Version4_16Rule050LinearPowerTimesQuadraticPowerRewritingNondegenerateCorrectedOnPositiveConjugates.HoldsForAllExponentsWithHeads rubi01_02_01_02Version4_16Rule050LinearPowerTimesQuadraticPowerRewritingNondegenerateCorrectedOnPositiveConjugates.heads .real :=
  rubi01_02_01_02Rule042LinearPowerTimesQuadraticPowerRewritingNondegenerateCorrectedOnPositiveConjugates_holds_real

/-- At `x = 1`, `(1+x)(2-x)` is positive and the split order is `1/3`. -/
theorem rubi01_02_01_02Rule042LinearPowerTimesQuadraticPowerRewritingNondegenerateCorrectedOnPositiveConjugates_instance_real :
    let E : HeadInterpretation ℝ := { HeadInterpretation.none with
      fn := fun _ _ => 1 / 3
      fnDefined := fun _ _ => True }
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env : String → ℝ := fun s => if s = "a" then 2 else if s = "c" then -1 else
      if s = "p" then 1 / 2 else 1
    (∀ c ∈ rubi01_02_01_02Rule042LinearPowerTimesQuadraticPowerRewritingNondegenerateCorrectedOnPositiveConjugates.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 1) rubi01_02_01_02Rule042LinearPowerTimesQuadraticPowerRewritingNondegenerateCorrectedOnPositiveConjugates.body := by
  norm_num [rubi01_02_01_02Rule042LinearPowerTimesQuadraticPowerRewritingNondegenerateCorrectedOnPositiveConjugates, rubi01_02_01_02Rule042LinearPowerTimesQuadraticPowerRewritingNondegenerateCorrected, positiveConjugateConditions,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, DefinedArgumentsWithPowers,
    FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
    PowerExtension.real, Function.update, intValue?_eq_some_iff]
  exact one_half_ne_int (𝕜 := ℝ)

/-- At `x = 1`, `(1+x)(2-x)` is positive and the split order is `1/3`. -/
theorem rubi01_02_01_02Version4_16Rule050LinearPowerTimesQuadraticPowerRewritingNondegenerateCorrectedOnPositiveConjugates_instance_real :
    let E : HeadInterpretation ℝ := { HeadInterpretation.none with
      fn := fun _ _ => 1 / 3
      fnDefined := fun _ _ => True }
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env : String → ℝ := fun s => if s = "a" then 2 else if s = "c" then -1 else
      if s = "p" then 1 / 2 else 1
    (∀ c ∈ rubi01_02_01_02Version4_16Rule050LinearPowerTimesQuadraticPowerRewritingNondegenerateCorrectedOnPositiveConjugates.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 1) rubi01_02_01_02Version4_16Rule050LinearPowerTimesQuadraticPowerRewritingNondegenerateCorrectedOnPositiveConjugates.body := by
  norm_num [rubi01_02_01_02Version4_16Rule050LinearPowerTimesQuadraticPowerRewritingNondegenerateCorrectedOnPositiveConjugates, rubi01_02_01_02Version4_16Rule050LinearPowerTimesQuadraticPowerRewritingNondegenerateCorrected, positiveConjugateConditions,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, DefinedArgumentsWithPowers,
    FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
    PowerExtension.real, Function.update, intValue?_eq_some_iff]
  exact one_half_ne_int (𝕜 := ℝ)

end OSR.Rubi
