module

public import OSR.Toolkit.HalfPowerExpansionOnSlit
import OSR.Toolkit.RealPowers
import OSR.Toolkit.IntegerLiterals
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Positive intervals for half-power expansions over ℝ

A power trinomial that is nonzero somewhere is nonzero on an interval of the
positive axis. For a nonzero exponent, `x ^ n` ranges over the positive reals
as `x` does; a quadratic cannot vanish at three distinct positive values
unless it is identically zero. For exponent zero, the denominator is constant.
-/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

private theorem trinomial_nonzero_somewhere_pos {a b c n : ℝ}
    (h : ∃ x : ℝ, a + b * x ^ n + c * x ^ (2 * n) ≠ 0) :
    ∃ x : ℝ, 0 < x ∧ a + b * x ^ n + c * x ^ (2 * n) ≠ 0 := by
  by_cases hn : n = 0
  · subst n
    exact ⟨1, zero_lt_one, by simpa using h⟩
  by_contra! hz
  have zeros (y : ℝ) (hy : 0 < y) : a + b * y + c * y ^ 2 = 0 := by
    have hd := hz (y ^ n⁻¹) (Real.rpow_pos_of_pos hy _)
    rwa [← Real.rpow_mul hy.le, ← Real.rpow_mul hy.le, inv_mul_cancel₀ hn,
      show n⁻¹ * (2 * n) = (2 : ℝ) by field_simp, Real.rpow_one, Real.rpow_two] at hd
  have e1 := zeros 1 zero_lt_one
  have e2 := zeros 2 (by norm_num)
  have e3 := zeros 3 (by norm_num)
  norm_num at e1 e2 e3
  have ca : a = 0 := by linarith
  have cb : b = 0 := by linarith
  have cc : c = 0 := by linarith
  simp [ca, cb, cc] at h

/-- The literal inverse of a real expression is defined exactly at its nonzero values. -/
theorem real_inverse_defined_iff (E : HeadInterpretation ℝ) (a : ℝ) :
    ((∃ k : ℤ, (FieldInterpretation.real.withHeadInterpretation E).toInt? (-1) = some k ∧
      (k < 0 → a ≠ 0)) ∨ (PowerExtension.realWithHeads E).powDefined a (-1)) ↔ a ≠ 0 := by
  change ((∃ k : ℤ, intValue? (-1 : ℝ) = some k ∧ (k < 0 → a ≠ 0)) ∨
    RealPowerIsDefined a (-1)) ↔ a ≠ 0
  simp only [intValue_real_neg_one, Option.some.injEq]
  constructor
  · rintro (⟨k, rfl, ha⟩ | ha)
    · exact ha (by decide)
    · exact ha.ne_zero
  · intro ha
    exact .inl ⟨-1, rfl, fun _ => ha⟩

/-- If a trinomial denominator permits any point at all, the positive half-line has an interval
of admissible points, provided the other factors have values there. -/
theorem branchCutsLeaveAPoint_x_of_trinomial (E : HeadInterpretation ℝ) (cs : List Condition) (F : Expr)
    (h : ∀ env : String → ℝ,
      (∀ c ∈ cs, ConditionHoldsWithPowers (FieldInterpretation.real.withHeadInterpretation E)
        (PowerExtension.realWithHeads E) env c) →
      (∃ t, ∀ᶠ v in 𝓝 t, DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E)
        (PowerExtension.realWithHeads E) (Function.update env "x" v) F) →
      ∃ a b c n : ℝ, (∃ x : ℝ, a + b * x ^ n + c * x ^ (2 * n) ≠ 0) ∧
        ∀ x : ℝ, 0 < x → a + b * x ^ n + c * x ^ (2 * n) ≠ 0 →
          DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E)
            (PowerExtension.realWithHeads E) (Function.update env "x" x) F) :
    BranchCutsLeaveAPoint (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) "x" cs F [.var "x"] := by
  intro env hc hF
  obtain ⟨a, b, c, n, hQ, hF⟩ := h env hc hF
  obtain ⟨t, ht, htQ⟩ := trinomial_nonzero_somewhere_pos hQ
  have hcont : ContinuousAt (fun x : ℝ => a + b * x ^ n + c * x ^ (2 * n)) t :=
    (continuousAt_const.add (continuousAt_const.mul (Real.continuousAt_rpow_const _ _ (.inl ht.ne')))).add
      (continuousAt_const.mul (Real.continuousAt_rpow_const _ _ (.inl ht.ne')))
  refine ⟨t, ?_⟩
  filter_upwards [lt_mem_nhds ht, hcont.eventually_ne htQ] with x hx hQ
  apply (definedWithPowers_undefinedOnBranchCutsOf_real F [.var "x"]).2
  refine ⟨hF x hx hQ, fun e he => ?_⟩
  have he' : e = .var "x" := List.mem_singleton.1 he
  subst e
  simpa only [DefinedWithPowers, evalWithPowers, Function.update_self, true_and] using hx

/-- Attach a positive-argument proof to a linear expansion. This keeps the half-line restriction
visible in the exported rule. -/
theorem holdsForAllExponentsWithHeads_reduction_on_pos_x {r : CalculusRule}
    (hr : r.shape = .antiderivRec ∧ r.x = "x" ∧ r.offCutReal = [.var "x"] ∧ r.excluded = [])
    (hrange : ∀ E : HeadInterpretation ℝ, BranchCutsLeaveAPoint (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) "x" r.conditions r.body [.var "x"])
    (h : ∀ E : HeadInterpretation ℝ, ReductionHoldsForAllExponents (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) "x" r.conditions (undefinedOnBranchCutsOf r.body [.var "x"])
        r.result r.integrals) :
    CalculusRule.HoldsForAllExponentsWithHeads [] r .real := by
  obtain ⟨hs, hx, hcut, he⟩ := hr
  refine ⟨by simp [AllHeadsHaveMeaning], fun E _ => ?_⟩
  rw [hcut]
  refine ⟨by rw [hx]; exact hrange E, ?_⟩
  simpa only [CalculusRule.HoldsAwayFromExcludedPointsWithPowers, CalculusRule.HoldsForIntegrandWithPowers,
    CalculusRule.awayFromBranchCuts, hs, hx, he] using h E

end OSR.Toolkit
