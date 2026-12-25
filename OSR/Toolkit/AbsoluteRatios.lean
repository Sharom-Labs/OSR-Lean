module

public import OSR.Toolkit.ReductionFormula
import Mathlib.Tactic.Linter.Style
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.ConstantFactor

@[expose] public section

/-!
# Powers over ℝ of a multiple of a function, with absolute values

Near a point where `(κ w) ^ p` has a value, it is a number times `|w| ^ p`.  So a factor such as
`(κ w) ^ p / |w| ^ p` can be taken out of an integral over ℝ, also where `w` is negative.
-/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

theorem exists_eventually_rpow_eq_mul_abs_rpow {u w : ℝ → ℝ} {κ p t : ℝ} (hw : ContinuousAt w t)
    (e : ∀ᶠ x in 𝓝 t, u x = κ * w x) (h : 0 < u t ∨ u t ≠ 0 ∧ ∃ k : ℤ, p = k) :
    ∃ K : ℝ, ∀ᶠ x in 𝓝 t, w x ≠ 0 ∧ u x ^ p = K * |w x| ^ p := by
  rw [e.self_of_nhds] at h
  obtain ⟨s, hs⟩ := eventually_rpow_eq_const_mul_abs_rpow (q := fun x => κ * w x) (hw.const_mul κ) h
  refine ⟨s * |κ| ^ p, (hs.and e).mono fun x hx => ⟨(mul_ne_zero_iff.1 hx.1.1).2, ?_⟩⟩
  rw [hx.2, hx.1.2, abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _), mul_assoc]

theorem exists_eventually_sqrt_eq_mul_sqrt_abs {u w : ℝ → ℝ} {κ t : ℝ} (hw : ContinuousAt w t)
    (e : ∀ᶠ x in 𝓝 t, u x = κ * w x) (h : 0 < u t) :
    ∃ K : ℝ, K ≠ 0 ∧ ∀ᶠ x in 𝓝 t, w x ≠ 0 ∧ √(u x) = K * √|w x| := by
  rw [e.self_of_nhds] at h
  have k0 : κ ≠ 0 := (mul_ne_zero_iff.1 h.ne').1
  refine ⟨√|κ|, (Real.sqrt_pos.2 (abs_pos.2 k0)).ne',
    (((hw.const_mul κ).eventually_const_lt h).and e).mono fun x hx =>
      ⟨(mul_ne_zero_iff.1 (ne_of_gt hx.1)).2, ?_⟩⟩
  rw [hx.2, ← Real.sqrt_mul (abs_nonneg _), ← abs_mul, abs_of_pos hx.1]

/-- Near a point where a continuous function is not 0, its absolute value is a sign times it. -/
theorem exists_sign_eventually_abs_eq_mul {w : ℝ → ℝ} {t : ℝ} (hw : ContinuousAt w t) (h : w t ≠ 0) :
    ∃ σ : ℝ, σ * σ = 1 ∧ ∀ᶠ x in 𝓝 t, w x ≠ 0 ∧ |w x| = σ * w x := by
  rcases lt_or_gt_of_ne h with h | h
  · exact ⟨-1, by norm_num, (hw.eventually_lt_const h).mono fun x hx =>
      ⟨hx.ne, by rw [abs_of_neg hx, neg_one_mul]⟩⟩
  · exact ⟨1, by norm_num, (hw.eventually_const_lt h).mono fun x hx =>
      ⟨hx.ne', by rw [abs_of_pos hx, one_mul]⟩⟩

/-- The base of a real power that has a value is not zero. -/
theorem base_ne_zero_of_rpow_defined {u p : ℝ} (h : 0 < u ∨ u ≠ 0 ∧ ∃ j : ℤ, p = j) : u ≠ 0 :=
  h.elim (fun h => h.ne') fun h => h.1

theorem abs_mul_rpow (x y p : ℝ) : |x * y| ^ p = |x| ^ p * |y| ^ p := by
  rw [abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]

theorem abs_inv_rpow (x p : ℝ) : |x⁻¹| ^ p = (|x| ^ p)⁻¹ := by
  rw [abs_inv, Real.inv_rpow (abs_nonneg _)]

theorem abs_rpow_add {x : ℝ} (h : x ≠ 0) (p q : ℝ) : |x| ^ (p + q) = |x| ^ p * |x| ^ q :=
  Real.rpow_add (abs_pos.2 h) p q

theorem abs_rpow_ne {x : ℝ} (h : x ≠ 0) (p : ℝ) : |x| ^ p ≠ 0 :=
  (Real.rpow_pos_of_pos (abs_pos.2 h) p).ne'

theorem sqrt_abs_mul_inv (x y : ℝ) : √|x * y⁻¹| = √|x| * (√|y|)⁻¹ := by
  rw [abs_mul, abs_inv, Real.sqrt_mul (abs_nonneg _), Real.sqrt_inv]

theorem sqrt_abs_ne {x : ℝ} (h : x ≠ 0) : √|x| ≠ 0 := (Real.sqrt_pos.2 (abs_pos.2 h)).ne'

/-- If `b tan (e + f x)` is not negative around a point, it is positive there. -/
theorem mul_tan_linear_pos_of_eventually_nonneg {b e f t : ℝ} (hb : b ≠ 0) (hf : f ≠ 0)
    (h : ∀ᶠ x in 𝓝 t, Real.cos (e + f * x) ≠ 0 ∧
      0 ≤ b * (Real.sin (e + f * x) * (Real.cos (e + f * x))⁻¹)) :
    0 < b * (Real.sin (e + f * t) * (Real.cos (e + f * t))⁻¹) := by
  refine lt_of_le_of_ne h.self_of_nhds.2 fun h0 => ?_
  have hc := h.self_of_nhds.1
  have ht : ∀ x, b * (Real.sin (e + f * x) * (Real.cos (e + f * x))⁻¹) = b * Real.tan (e + f * x) :=
    fun x => by rw [Real.tan_eq_sin_div_cos, div_eq_mul_inv]
  have hm : IsLocalMin (fun x => b * Real.tan (e + f * x)) t := h.mono fun x hx => by
    show b * Real.tan (e + f * t) ≤ b * Real.tan (e + f * x)
    rw [← ht, ← ht, ← h0]
    exact hx.2
  have hp : HasDerivAt (fun x => e + f * x) f t :=
    (((hasDerivAt_id' t).const_mul f).const_add e).congr_deriv (mul_one f)
  have hd := ((Real.hasDerivAt_tan hc).comp t hp).const_mul b
  exact mul_ne_zero hb (mul_ne_zero (one_div_ne_zero (pow_ne_zero 2 hc)) hf)
    (hm.hasDerivAt_eq_zero hd)

/-- `InterpretationLaws.reduction_holds_of_factor_values`, for an integrand that is defined around the point. -/
theorem InterpretationLaws.reduction_holds_of_factor_values_near {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
    [CharZero 𝕜] (L : InterpretationLaws I P) {cs : List Condition} {F C H : Expr}
    {n : String} (hn : n ≠ "x" ∧ containsNoIntegral [n] C = true)
    (h : ∀ env : String → 𝕜, AllConditionsHold I P env cs → ∀ t : 𝕜,
      (∀ᶠ x in 𝓝 t, TermIsDefined I P (Function.update env "x" x) F) → ∃ K : 𝕜, ∀ᶠ x in 𝓝 t,
        TermIsDefined I P (Function.update env "x" x) F →
          AllIntegrandsDefined I P (Function.update env "x" x) [(n, H)] ∧ TermIsDefined I P (Function.update env "x" x) C ∧
            exprValue I P (Function.update env "x" x) C = K ∧
              K * exprValue I P (Function.update env "x" x) H = exprValue I P (Function.update env "x" x) F) :
    ReductionHoldsForAllExponents I P "x" cs F (.app2 .mul C (.var n)) [(n, H)] := by
  intro env hc t hF
  have hc' : ∀ cs : List Condition, (∀ c ∈ cs, ConditionHoldsWithPowers I P env c) → AllConditionsHold I P env cs := by
    intro cs
    induction cs with
    | nil => exact fun _ => trivial
    | cons c cs ih =>
      exact fun h => ⟨(L.conditionHoldsWithPowers_iff_conditionHolds env c).1 (h c (by simp)), ih fun d hd => h d (by simp [hd])⟩
  have hF' : ∀ᶠ v in 𝓝 t, TermIsDefined I P (Function.update env "x" v) F :=
    hF.mono fun v hv => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hv
  obtain ⟨K, hK⟩ := h env (hc' cs hc) t hF'
  have hA := hF'.and hK
  refine ⟨fun i hi => ?_, fun Φ hΦ => ?_⟩
  · obtain rfl := List.mem_singleton.1 hi
    exact hA.mono fun v hv => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 (hv.2 hv.1).1.1
  refine ⟨hA.mono fun v hv => (L.evalWithPowers_mul_integral_variable hn env Φ v).2 (hv.2 hv.1).2.1, ?_⟩
  have hd := (hΦ (n, H) (by simp)).const_mul K
  have hf : (fun v => evalWithPowers I P (assignmentWithIntegralValues env [n] Φ "x" v) (.app2 .mul C (.var n))) =ᶠ[𝓝 t]
      fun v => K * Φ n v := hA.mono fun v hv => by
    show evalWithPowers I P (assignmentWithIntegralValues env [n] Φ "x" v) (.app2 .mul C (.var n)) = _
    rw [(L.evalWithPowers_mul_integral_variable hn env Φ v).1, (hv.2 hv.1).2.2.1]
  refine (hd.congr_of_eventuallyEq hf).congr_deriv ?_
  have ht := hA.self_of_nhds
  simp only []
  rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1, (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
  exact (ht.2 ht.1).2.2.2

/-- `(κ w ^ 2) ^ p = κ ^ p |w| ^ (2 p)`, also where `w` is negative. -/
theorem mul_sq_rpow_eq_mul_abs_rpow {κ w p : ℝ} (h : 0 < κ * w ^ 2 ∨ κ * w ^ 2 ≠ 0 ∧ ∃ k : ℤ, p = k) :
    w ≠ 0 ∧ (κ * w ^ 2) ^ p = κ ^ p * |w| ^ (2 * p) := by
  have h0 : κ * w ^ 2 ≠ 0 := h.elim (fun h => h.ne') fun h => h.1
  have w0 : w ≠ 0 := by rintro rfl; exact h0 (by ring)
  have e : |w| ^ (2 * p) = (w ^ 2) ^ p := by
    rw [Real.rpow_mul (abs_nonneg w), Real.rpow_two, sq_abs]
  refine ⟨w0, ?_⟩
  rw [e]
  rcases h with h | ⟨-, k, rfl⟩
  · exact Real.mul_rpow (pos_of_mul_pos_left h (sq_nonneg w)).le (sq_nonneg w)
  · simp only [Real.rpow_intCast, mul_zpow]

end OSR.Toolkit
