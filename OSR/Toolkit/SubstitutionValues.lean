module

public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.SubstitutionDomain
import OSR.Toolkit.ConstantFactor

@[expose] public section

/-!
# Substitutions with a factor whose value is constant near each point

`InterpretationLaws.substitution_holds_of_locally_constant_factor` is `InterpretationLaws.substitution_holds_of_logarithmic_derivative` for a factor that is known to be constant near each point,
such as one with absolute values, instead of one with a logarithmic derivative that is zero.
-/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- **A substitution with a factor that is constant near each point.** -/
theorem InterpretationLaws.substitution_holds_of_locally_constant_factor {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (hM : NonzeroDerivativeMapsAreOpen 𝕜) {cs : List Condition} {F F' C H g : Expr} {n : String} {zs : List (Expr × Expr)}
    (hB : RestrictedIntegrandHasValueAndPowers I P cs F F' zs) (g' : Expr) (hg : symbolicDerivative "x" [] g = some g')
    (hn : (decide (n ≠ "x") && containsNoIntegral [n] C) = true)
    (h : ∀ env : String → 𝕜, AllConditionsHold I P env cs → ∀ t : 𝕜,
      TermIsDefined I P (Function.update env "x" t) F →
      (∀ z ∈ zs, P.powDefined (exprValue I P (Function.update env "x" t) z.1)
        (exprValue I P (Function.update env "x" t) z.2)) →
      ∃ K : 𝕜, ∀ᶠ x in 𝓝 t, TermIsDefined I P (Function.update env "x" x) F →
        (∀ z ∈ zs, P.powDefined (exprValue I P (Function.update env "x" x) z.1)
          (exprValue I P (Function.update env "x" x) z.2)) →
        (TermIsDefined I P (Function.update env "x" x) g ∧ IsDifferentiableTerm I P "x" (Function.update env "x" x) g ∧
          IsDifferentiableExponentialTerm I P "x" (Function.update env "x" x) g) ∧
        TermIsDefined I P (Function.update env "x" (exprValue I P (Function.update env "x" x) g)) H ∧
        TermIsDefined I P (Function.update env "x" x) C ∧
        exprValue I P (Function.update env "x" x) C = K ∧
        exprValue I P (Function.update env "x" x) C *
          (exprValue I P (Function.update env "x" (exprValue I P (Function.update env "x" x) g)) H *
            exprValue I P (Function.update env "x" x) g') = exprValue I P (Function.update env "x" x) F ∧
        exprValue I P (Function.update env "x" x) g' ≠ 0) :
    SubstitutionHoldsForAllExponents I P "x" cs F' (.app2 .mul C (.var n)) [(n, H)] [(n, g)] := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hn
  refine L.substitution_holds_near_point fun env hc t hF => ?_
  have hb := hB env hc t hF
  obtain ⟨K, hK⟩ := h env hc t hb.1.self_of_nhds hb.2.2
  have h1 := (hF.eventually_nhds.and hK).mono fun v hv =>
    have hb := hB env hc v hv.1
    hv.2 hb.1.self_of_nhds hb.2.2
  have h0 := h1.self_of_nhds
  have hd : ∀ᶠ v in 𝓝 t, HasDerivAt (fun v => exprValue I P (Function.update env "x" v) g)
      (exprValue I P (Function.update env "x" v) g') v := h1.mono fun v hv => by
    have := (L.hasDerivAt_symbolicDerivative (holes := []) env (fun _ _ => 0) v (Function.update_self ..)
      (fun n hn _ => Function.update_of_ne hn _ _) (by simp) g g' hg hv.1.1 hv.1.2.1 hv.1.2.2).1
    simpa only [assignmentWithIntegralValues, List.not_mem_nil, ite_false] using this
  refine ⟨fun v => exprValue I P (Function.update env "x" v) g, exprValue I P (Function.update env "x" t) g',
    K, hd.self_of_nhds, h1.mono fun v hv => hv.1.1, fun _ => rfl, ?_, ?_, ?_⟩
  · exact hM _ _ t (hd.mono fun v hv => hv.differentiableAt) hd.self_of_nhds h0.2.2.2.2.2
      (mem_map.2 (h1.mono fun v hv => hv.2.1))
  · rw [hb.2.1, ← h0.2.2.2.1]
    exact h0.2.2.2.2.1.symm
  · filter_upwards [h1] with v hv Φ
    have e1 := L.evalWithPowers_mul_integral_variable hn env
      (fun k _ => Φ k (exprValue I P (Function.update env "x" v) g)) v
    refine ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 (e1.2 hv.2.2.1), ?_⟩
    rw [← hv.2.2.2.1, ← (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
    exact e1.1

/-- Two factors with the product `-(k w ^ 2)`: the product of their roots, with absolute values. -/
theorem sqrt_abs_mul_sqrt_abs {u v k w : ℝ} (h : u * v = -(k * w ^ 2)) :
    √|u| * √|v| = √|k| * |w| := by
  rw [← Real.sqrt_mul (abs_nonneg u), ← abs_mul, h, abs_neg, abs_mul, Real.sqrt_mul (abs_nonneg k),
    abs_pow, Real.sqrt_sq (abs_nonneg w)]

/-- A square to the power `q / 2` is the absolute value to the power `q`. -/
theorem sq_rpow_half (w q : ℝ) : (w ^ 2) ^ (q * 2⁻¹) = |w| ^ q := by
  rw [← sq_abs, ← Real.rpow_two, ← Real.rpow_mul (abs_nonneg w)]
  congr 1
  ring

/-- Two factors with a product `k w ^ 2`, to the power `q / 2`, with absolute values. -/
theorem abs_mul_abs_rpow_half {u v k w : ℝ} (q : ℝ) (h : u * v = k * w ^ 2) :
    |u| ^ (q * 2⁻¹) * |v| ^ (q * 2⁻¹) = |k| ^ (q * 2⁻¹) * |w| ^ q := by
  rw [← Real.mul_rpow (abs_nonneg u) (abs_nonneg v), ← abs_mul, h, abs_mul,
    Real.mul_rpow (abs_nonneg k) (abs_nonneg _), abs_of_nonneg (sq_nonneg w), sq_rpow_half]

/-- A real power has a value for the exponent `p + k` too, if `k` is an integer. -/
theorem real_power_condition_add_int {u p : ℝ} (k : ℤ) (h : 0 < u ∨ u ≠ 0 ∧ ∃ j : ℤ, p = j) :
    0 < u ∨ u ≠ 0 ∧ ∃ j : ℤ, p + k = j :=
  h.imp id fun ⟨h, j, e⟩ => ⟨h, j + k, by rw [e]; push_cast; rfl⟩

/-- `holdsForAllExponentsWithHeads_substitution_away_from_zeros` for one theorem over ℝ. -/
theorem holdsForAllExponentsWithHeads_real_of_one_excluded_expression {hs : List HeadSemantics} {r : CalculusRule} {p : Expr}
    (hr : r.shape = .antiderivSubst ∧ r.x = "x" ∧ r.excluded = [p] ∧ r.offCutReal = [])
    (hs' : AllHeadsHaveMeaning HeadSemantics.real hs)
    (h : ∀ E : HeadInterpretation ℝ, ExcludedPointsAreIsolatedForAllExponents (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) "x" r.conditions r.body [p] ∧
      SubstitutionHoldsForAllExponents (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) "x" r.conditions (undefinedAtZerosOf r.body [p]) r.result r.integrals r.substs) :
    CalculusRule.HoldsForAllExponentsWithHeads hs r .real := by
  obtain ⟨h1, h2, h3, h4⟩ := hr
  refine ⟨hs', fun E _ => ?_⟩
  rw [h4]
  simp only [CalculusRule.HoldsOffBranchCutsWithPowers, CalculusRule.HoldsAwayFromExcludedPointsWithPowers, CalculusRule.HoldsForIntegrandWithPowers, h1, h2, h3]
  exact h E

end OSR.Toolkit
