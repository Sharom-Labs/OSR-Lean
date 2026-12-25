module

public import OSR.Rubi.Chapter01.Section01_01_02_07.StatedRule035WithAssumedExpansion
public import OSRTest.Rewrites
import OSR.Rubi.Chapter01.Section01_01_02_07.ProofsRule035WithAssumedExpansion
import OSR.Toolkit.TwoLinearFactors

@[expose] public section

/-!
# Rules that assume a right expansion: an instance and must-fail tests

* `root_over_quadratic`: RUBI 1.1.2.7 #35 with `n = 1/2` says that `∫ √x/(x^2 - 1) dx` is `∫ g dx`
  for every `g` with `g(x) = √x (1/(2 (x - 1)) - 1/(2 (x + 1)))`, in plain Mathlib terms.  So its
  condition can be met by partial fractions, for an exponent that is not an integer.
* `is_expansion_self`: the integrand itself meets the condition.  So the rule doesn't say that RUBI
  expands anything, and it doesn't count as proved.
* `not_is_expansion_of_different_value`: must fail for a `g` with another value at one point.
* `not_integral_of_different_value`: the claim is false for such a `g`.
-/

namespace OSRTest.AssumedExpansions

open OSR OSR.Calculus OSR.FractionalPower OSR.Heads OSR.Toolkit OSR.Rubi
  OSRTest.Rewrites Filter Topology

/-- The parameters `a = -1`, `b = 1`, `variableC = 0`, `d = 1`, and `n = 1/2`. -/
noncomputable def parameters : String → ℝ
  | "a" => -1
  | "b" | "d" => 1
  | "n" => 1 / 2
  | _ => 0

/-- The functions of the statement, with `g` for `expansion`. -/
noncomputable abbrev functions (g : ℝ → ℝ) : HeadInterpretation ℝ := functionValuesWithRewrites fun _ => g

/-- The condition of RUBI 1.1.2.7 #35 for the expansion `g`. -/
def IsExpansion (g : ℝ → ℝ) : Prop :=
  ∀ c ∈ rubi01_01_02_07Rule035LinearPowerOverQuadraticBinomialRewritingAssumedExpansion.conditions,
    ConditionHoldsWithPowers (FieldInterpretation.real.withHeadInterpretation (functions g)) (PowerExtension.realWithHeads (functions g)) parameters c

/-- The integrand has a value where `x > 0` and `x^2 ≠ 1`. -/
theorem integrand_defined_iff (g : ℝ → ℝ) (v : ℝ) :
    DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation (functions g)) (PowerExtension.realWithHeads (functions g))
      (Function.update parameters "x" v) rubi01_01_02_07Rule035LinearPowerOverQuadraticBinomialRewritingAssumedExpansion.body ↔
        0 < v ∧ -1 + v ^ 2 ≠ 0 := by
  have h₁ : ¬ ∃ k : ℤ, (2 : ℝ)⁻¹ = k := by
    rintro ⟨k, hk⟩
    have h₂ : (1 : ℝ) = 2 * k := by linarith
    have h₃ : (1 : ℤ) = 2 * k := by exact_mod_cast h₂
    omega
  constructor
  · intro h
    have h₃ := h.1.2.2
    have h₄ := ne_zero_of_inverse_defined (PowerDerivativeLaws.realWithHeads (functions g)) h.2
    refine ⟨?_, by simpa [evalWithPowers, PowerExtension.realWithHeads, parameters] using h₄⟩
    rcases h₃ with ⟨hn, -⟩ | h₃
    · exact absurd hn (by decide)
    · have h₅ : 0 < v ∨ (v ≠ 0 ∧ ∃ k : ℤ, (2 : ℝ)⁻¹ = k) := by
        simpa [evalWithPowers, PowerExtension.realWithHeads, parameters] using h₃
      exact h₅.resolve_right fun h₆ => h₁ h₆.2
  · rintro ⟨hv, hv'⟩
    simp [rubi01_01_02_07Rule035LinearPowerOverQuadraticBinomialRewritingAssumedExpansion, rubi01_01_02_07Rule035LinearPowerOverQuadraticBinomialRewriting, DefinedWithPowers, evalWithPowers, PowerExtension.realWithHeads, parameters, hv, hv']

theorem integrand_value (g : ℝ → ℝ) (v : ℝ) :
    evalWithPowers (FieldInterpretation.real.withHeadInterpretation (functions g)) (PowerExtension.realWithHeads (functions g))
      (Function.update parameters "x" v) rubi01_01_02_07Rule035LinearPowerOverQuadraticBinomialRewritingAssumedExpansion.body =
        v ^ (1 / 2 : ℝ) * (-1 + v ^ 2)⁻¹ := by
  simp [rubi01_01_02_07Rule035LinearPowerOverQuadraticBinomialRewritingAssumedExpansion, rubi01_01_02_07Rule035LinearPowerOverQuadraticBinomialRewriting, evalWithPowers, PowerExtension.realWithHeads, parameters, Real.rpow_neg_one]

/-- In plain terms: `g` has the value of the integrand near every point near which that has one. -/
theorem is_expansion_iff (g : ℝ → ℝ) : IsExpansion g ↔
    ∀ t : ℝ, (∀ᶠ v in 𝓝 t, 0 < v ∧ -1 + v ^ 2 ≠ 0) →
      ∀ᶠ v in 𝓝 t, v ^ (1 / 2 : ℝ) * (-1 + v ^ 2)⁻¹ = g v := by
  have hR := admits_function_values_with_rewrites (fun _ => g) rewrites List.mem_cons_self _ rfl
  constructor
  · intro h t ht
    have h₁ := (hR _ _).1 (h _ List.mem_cons_self).2.2 t
      (ht.mono fun v hv => (integrand_defined_iff g v).2 hv)
    exact h₁.mono fun v hv => (integrand_value g v).symm.trans hv.2
  · intro h c hc
    obtain rfl := List.mem_singleton.1 hc
    refine ⟨trivial, ⟨⟨2, (integrand_defined_iff g 2).2 (by norm_num)⟩, ⟨2, ⟨trivial, trivial⟩, trivial⟩,
      trivial⟩, (hR _ _).2 fun t ht => ?_⟩
    exact (h t (ht.mono fun v hv => (integrand_defined_iff g v).1 hv)).mono fun v hv =>
      ⟨⟨⟨trivial, trivial⟩, trivial⟩, (integrand_value g v).trans hv⟩

/-- Partial fractions are a right expansion. -/
theorem is_expansion_partial_fractions {g : ℝ → ℝ} (hg : ∀ v, 0 < v → -1 + v ^ 2 ≠ 0 →
    g v = v ^ (1 / 2 : ℝ) * (1 / (2 * (v - 1)) - 1 / (2 * (v + 1)))) : IsExpansion g := by
  refine (is_expansion_iff g).2 fun t ht => ht.mono fun v hv => ?_
  have h₁ : v + 1 ≠ 0 := by linarith [hv.1]
  have h₂ : v - 1 ≠ 0 := fun h => hv.2 (by rw [sub_eq_zero.1 h]; norm_num)
  have h₃ : -1 + v ^ 2 = (v - 1) * (v + 1) := by ring
  rw [hg v hv.1 hv.2, h₃]
  field_simp
  ring

/-- `∫ √x/(x^2 - 1) dx = ∫ g dx` at every `t > 0` with `t^2 ≠ 1`, for a right expansion `g`. -/
theorem integral_of_is_expansion {g : ℝ → ℝ} (hg : IsExpansion g) {t : ℝ} (ht : 0 < t)
    (ht' : -1 + t ^ 2 ≠ 0) (Φ : ℝ → ℝ) (h : HasDerivAt Φ (g t) t) :
    HasDerivAt Φ (t ^ (1 / 2 : ℝ) * (-1 + t ^ 2)⁻¹) t := by
  have H := rubi01_01_02_07Rule035LinearPowerOverQuadraticBinomialRewritingAssumedExpansion_holds_real.2 (functions g)
    (admits_function_values_with_rewrites fun _ => g)
  have hc : ContinuousAt (fun v : ℝ => -1 + v ^ 2) t := by fun_prop
  have hd := ((lt_mem_nhds ht).and (hc.eventually_ne ht')).mono fun v hv =>
    (integrand_defined_iff g v).2 hv
  have h₁ := ((H parameters hg t hd).2 (fun _ => Φ) (fun i hi => by
    obtain rfl := List.mem_singleton.1 hi
    simpa [rubi01_01_02_07Rule035LinearPowerOverQuadraticBinomialRewritingAssumedExpansion,
      rubi01_01_02_07Rule035LinearPowerOverQuadraticBinomialRewriting, evalWithPowers, evalArgumentsWithPowers,
      functions, functionValuesWithRewrites, FieldInterpretation.withHeadInterpretation] using h)).2
  have h₂ := integrand_value g t
  rw [← h₂]
  exact h₁

/-- `∫ √x/(x^2 - 1) dx = ∫ √x (1/(2 (x - 1)) - 1/(2 (x + 1))) dx`. -/
theorem root_over_quadratic {t : ℝ} (ht : 0 < t) (ht' : -1 + t ^ 2 ≠ 0) (Φ : ℝ → ℝ)
    (h : HasDerivAt Φ (t ^ (1 / 2 : ℝ) * (1 / (2 * (t - 1)) - 1 / (2 * (t + 1)))) t) :
    HasDerivAt Φ (t ^ (1 / 2 : ℝ) * (-1 + t ^ 2)⁻¹) t :=
  integral_of_is_expansion
    (g := fun v => v ^ (1 / 2 : ℝ) * (1 / (2 * (v - 1)) - 1 / (2 * (v + 1))))
    (is_expansion_partial_fractions fun _ _ _ => rfl) ht ht' Φ h

/-- The integrand itself meets the condition, so the rule doesn't say that anything is expanded. -/
theorem is_expansion_self : IsExpansion fun v => v ^ (1 / 2 : ℝ) * (-1 + v ^ 2)⁻¹ :=
  (is_expansion_iff _).2 fun _ _ => .of_forall fun _ => rfl

/-- Must fail: a `g` with another value than the integrand at `x = 4`. -/
theorem not_is_expansion_of_different_value {g : ℝ → ℝ}
    (hg : g 4 ≠ (4 : ℝ) ^ (1 / 2 : ℝ) * (-1 + 4 ^ 2)⁻¹) : ¬ IsExpansion g := fun h => by
  have hc : ContinuousAt (fun v : ℝ => -1 + v ^ 2) 4 := by fun_prop
  have h₁ := (is_expansion_iff g).1 h 4
    ((lt_mem_nhds (by norm_num : (0 : ℝ) < 4)).and (hc.eventually_ne (by norm_num)))
  exact hg h₁.self_of_nhds.symm

/-- Must fail: the claim itself for a `g` that is 0 at `x = 4`. -/
theorem not_integral_of_different_value : ¬ ∀ Φ : ℝ → ℝ, HasDerivAt Φ 0 4 →
    HasDerivAt Φ ((4 : ℝ) ^ (1 / 2 : ℝ) * (-1 + 4 ^ 2)⁻¹) 4 := fun h => by
  have h₁ := (h (fun _ => 0) (hasDerivAt_const 4 0)).unique (hasDerivAt_const (4 : ℝ) (0 : ℝ))
  have h₂ : 0 < (4 : ℝ) ^ (1 / 2 : ℝ) * (-1 + 4 ^ 2)⁻¹ :=
    mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (by norm_num)
  exact h₂.ne' h₁

end OSRTest.AssumedExpansions
