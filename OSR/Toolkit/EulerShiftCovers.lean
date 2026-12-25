module

public import OSR.HeadSemantics
import OSR.Toolkit.EulerShift

@[expose] public section

/-!
# Euler's substitution over ℝ where `y` varies

For `b² = 4 a c`, `y = d + e x + f √(a + b x + c x²)` with `e² = c f²` is constant on one side of a point.
`exists_eventually_euler_substitution_nondegenerate` shows that a rule that leaves out that side still speaks about an interval (`BranchCutsLeaveAPoint`).
-/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- Over ℝ, `y = d + e x + f √(a + b x + c x²)` with `e² = c f²` varies on some interval. If `y` is constant near one point,
it varies on the other side of `x = -b/(2 c)`, and its values there come as close to the constant as one likes. `S` is a
condition on `y` that is stable under small changes. -/
theorem exists_eventually_euler_substitution_nondegenerate {a b c d e f t : ℝ} (he : e ^ 2 + -1 * c * f ^ 2 = 0) (f0 : f ≠ 0) (hbc : c ≠ 0 ∨ b ≠ 0) {S : ℝ → Prop}
    (hS : ∀ y, S y → ∀ᶠ z in 𝓝 y, S z) (h : ∀ᶠ v in 𝓝 t, 0 ≤ a + b * v + c * v ^ 2 ∧ S (d + e * v + f * √(a + b * v + c * v ^ 2))) :
    ∃ s, ∀ᶠ v in 𝓝 s, 0 < a + b * v + c * v ^ 2 ∧ S (d + e * v + f * √(a + b * v + c * v ^ 2)) ∧
      -2 * d * e + b * f ^ 2 + 2 * e * (d + e * v + f * √(a + b * v + c * v ^ 2)) ≠ 0 := by
  suffices ∃ s, 0 < a + b * s + c * s ^ 2 ∧ S (d + e * s + f * √(a + b * s + c * s ^ 2)) ∧
      -2 * d * e + b * f ^ 2 + 2 * e * (d + e * s + f * √(a + b * s + c * s ^ 2)) ≠ 0 by
    obtain ⟨s, h1, h2, h3⟩ := this
    refine ⟨s, ?_⟩
    have c1 : Continuous fun v : ℝ => a + b * v + c * v ^ 2 := by fun_prop
    have c2 : Continuous fun v : ℝ => d + e * v + f * √(a + b * v + c * v ^ 2) := by fun_prop
    have c3 : Continuous fun v : ℝ => -2 * d * e + b * f ^ 2 + 2 * e * (d + e * v + f * √(a + b * v + c * v ^ 2)) := by fun_prop
    exact (c1.continuousAt.eventually_const_lt h1).and ((c2.continuousAt.eventually (hS _ h2)).and (c3.continuousAt.eventually_ne h3))
  by_cases D0 : b ^ 2 + -1 * 4 * a * c ≠ 0
  · obtain ⟨⟨h1, h2, h3, -⟩, h4, h5⟩ := ((InterpretationLaws.real.eventually_hasStrictDerivAt_euler_substitution .real (d := d) D0 he f0
      (h.mono fun v h => ⟨by simp [intValue?_eq_some_iff], h.1⟩)).and h).self_of_nhds
    refine ⟨t, lt_of_le_of_ne h4 fun h => h2 ?_, h5, h3⟩
    rw [← h] at h1 ⊢
    exact pow_eq_zero_iff two_ne_zero |>.1 h1
  rw [not_not] at D0
  have c0 : c ≠ 0 := by
    rcases hbc with h0 | h0
    · exact h0
    · rintro rfl; exact h0 ((pow_eq_zero_iff two_ne_zero).1 (by linear_combination D0 : b ^ 2 = 0))
  obtain ⟨p, hp⟩ : ∃ p, p = b / (2 * c) := ⟨_, rfl⟩
  have hb : b = 2 * c * p := by rw [hp]; field_simp
  have ha : a = c * p ^ 2 := by
    refine mul_left_cancel₀ c0 ?_
    rw [hb] at D0; linear_combination (-1 / 4 : ℝ) * D0
  have hq : ∀ v, a + b * v + c * v ^ 2 = c * (v + p) ^ 2 := fun v => by rw [ha, hb]; ring
  obtain ⟨v, ⟨h1, h2⟩, h3⟩ : ∃ v, (0 ≤ a + b * v + c * v ^ 2 ∧ S (d + e * v + f * √(a + b * v + c * v ^ 2))) ∧ v ≠ -p := by
    obtain ⟨v, h1, h2⟩ := (dense_compl_singleton (-p)).inter_nhds_nonempty h
    exact ⟨v, h2, h1⟩
  have h4 : v + p ≠ 0 := fun h => h3 (by linear_combination h)
  rw [hq] at h1 h2
  have cp : 0 < c := lt_of_le_of_ne (le_of_mul_le_mul_right (by simpa using h1) (pow_pos (abs_pos.2 h4) 2 |>.trans_eq (sq_abs _))) c0.symm
  have hr : ∀ w, √(c * (w + p) ^ 2) = √c * |w + p| := fun w => by rw [Real.sqrt_mul cp.le, Real.sqrt_sq_eq_abs]
  have r0 : √c ≠ 0 := (Real.sqrt_pos.2 cp).ne'
  have r2 : √c ^ 2 = c := Real.sq_sqrt cp.le
  obtain ⟨σ, s2, hσ⟩ : ∃ σ : ℝ, σ ^ 2 = 1 ∧ e = σ * √c * f := by
    refine ⟨e / (√c * f), ?_, by field_simp⟩
    rw [div_pow, mul_pow, r2, div_eq_one_iff_eq (mul_ne_zero c0 (pow_ne_zero 2 f0))]; linear_combination he
  have e0 : e ≠ 0 := by rw [hσ]; exact mul_ne_zero (mul_ne_zero (fun h => by simp [h] at s2) r0) f0
  have hW : ∀ y, -2 * d * e + b * f ^ 2 + 2 * e * y = 2 * e * (y - (d - e * p)) := fun y => by rw [hb]; linear_combination -2 * p * he
  simp only [hq, hW, hr] at h2 ⊢
  by_cases h5 : d + e * v + f * (√c * |v + p|) - (d - e * p) = 0
  · have h6 : S (d - e * p) := sub_eq_zero.1 h5 ▸ h2
    have hc : ContinuousAt (fun δ : ℝ => d - e * p + 2 * f * √c * δ) 0 := by fun_prop
    have h7 := (hc.eventually (by simpa using hS _ h6)).filter_mono (nhdsWithin_le_nhds (s := Set.Ioi 0))
    obtain ⟨δ, h8, h9⟩ := (h7.and self_mem_nhdsWithin).exists
    have h9 : 0 < δ := h9
    have sa : |σ * δ| = δ := by
      rw [abs_mul, abs_of_pos h9, (pow_eq_one_iff_of_nonneg (abs_nonneg σ) two_ne_zero).1 (by rw [sq_abs, s2]), one_mul]
    have k : d + e * (σ * δ - p) + f * (√c * |σ * δ - p + p|) = d - e * p + 2 * f * √c * δ := by
      rw [sub_add_cancel, sa, hσ]; linear_combination √c * f * δ * s2
    have q0 : σ * δ ≠ 0 := fun h => by rw [h, abs_zero] at sa; exact h9.ne sa
    refine ⟨σ * δ - p, by rw [sub_add_cancel]; exact mul_pos cp (by positivity), by rw [k]; exact h8, ?_⟩
    rw [k, add_sub_cancel_left]
    exact mul_ne_zero (mul_ne_zero two_ne_zero e0) (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero f0) r0) h9.ne')
  · exact ⟨v, mul_pos cp (by positivity), h2, mul_ne_zero (mul_ne_zero two_ne_zero e0) h5⟩

/-- A power has a value at every point near one where it has a value. -/
theorem eventually_powDefined_of_continuousAt (E : HeadInterpretation ℝ) {u : ℝ → ℝ} {p y : ℝ} (hu : ContinuousAt u y) (h : (PowerExtension.realWithHeads E).powDefined (u y) p) :
    ∀ᶠ z in 𝓝 y, (PowerExtension.realWithHeads E).powDefined (u z) p := by
  rcases h with h | ⟨h, k⟩
  · exact (hu.eventually_const_lt h).mono fun z h => .inl h
  · exact (hu.eventually_ne h).mono fun z h => .inr ⟨h, k⟩

/-- A rule over ℝ for a substitution that leaves out intervals. -/
theorem holdsForAllExponentsWithHeads_substitution_covers {hs : List HeadSemantics} {r : CalculusRule} {e : Expr} {es : List Expr}
    (hr : r.shape = .antiderivSubst ∧ r.x = "x" ∧ r.offCutReal = e :: es ∧ r.excluded = []) (hsup : AllHeadsHaveMeaning HeadSemantics.real hs)
    (hcov : ∀ E : HeadInterpretation ℝ, BranchCutsLeaveAPoint (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) "x" r.conditions r.body (e :: es))
    (h : ∀ E : HeadInterpretation ℝ, SubstitutionHoldsForAllExponents (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) "x"
      r.conditions (undefinedOnBranchCutsOf r.body (e :: es)) r.result r.integrals r.substs) :
    CalculusRule.HoldsForAllExponentsWithHeads hs r .real := by
  obtain ⟨h1, h2, h3, h4⟩ := hr
  refine ⟨hsup, fun E _ => ?_⟩
  rw [h3]
  refine ⟨by rw [h2]; exact hcov E, ?_⟩
  simp only [CalculusRule.HoldsAwayFromExcludedPointsWithPowers, CalculusRule.HoldsForIntegrandWithPowers, CalculusRule.awayFromBranchCuts, h1, h2, h4]
  exact h E

end OSR.Toolkit
