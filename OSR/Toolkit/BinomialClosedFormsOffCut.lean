module

public import OSR.Toolkit.Hypergeometric2F1Calc
import OSR.Toolkit.BranchCuts

/-!
# Closed forms of binomials with `₂F₁` and `F₁` off their cuts, for every integer exponent

`(a + b w)^p = a^p (1 - z)^p` with `z = -b w/a` holds for every integer `p`, and for `a > 0`. The antiderivative with `₂F₁(-p, B; B + 1; z)` needs `z` off
the cut `[1, ∞)` if `p` is a negative integer, so a rule for all of these exponents lists `1 - z` as a branch cut. The same holds for each argument of the
Appell function `F₁`.
-/

@[expose] public section

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

section Laws

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} {F : 𝕜 → 𝕜 → 𝕜 → 𝕜 → 𝕜} {Off : 𝕜 → Prop}

namespace Hypergeometric2F1DerivativeLaws

/-- The power of `u = e (e⁻¹ u)` for an integer exponent or `e > 0`. -/
theorem pow_eq_mul_pow_inv_mul_of_int_or_pos (H : Hypergeometric2F1DerivativeLaws I P F Off) (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P)
    {e p u : 𝕜} (h0 : e ≠ 0) (h1 : (∃ k : ℤ, p = k) ∨ I.lt 0 e) (hd : P.powDefined u p) :
    P.powDefined e p ∧ P.pow u p = P.pow e p * P.pow (e⁻¹ * u) p := by
  rcases h1 with ⟨k, rfl⟩ | h1
  · exact ⟨K.int_defined e k h0, by rw [K.pow_int, K.pow_int, K.pow_int, ← mul_zpow, mul_inv_cancel_left₀ h0]⟩
  · exact (H.split A h1 hd).2

/-- `hasDerivAt_binomial_power_antiderivative` for an integer exponent or `a > 0`, at a point off the cut. -/
theorem hasDerivAt_binomial_power_antiderivative_of_off (H : Hypergeometric2F1DerivativeLaws I P F Off) (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) {a b B c p ρ t : 𝕜} {w y : 𝕜 → 𝕜} (h0 : a ≠ 0) (h1 : (∃ k : ℤ, p = k) ∨ I.lt 0 a) (hB : ¬IsNonpositiveInteger B)
    (hc : c = B + 1) (hd : P.powDefined (a + b * w t) p) (ho : Off (-(b * w t * a⁻¹))) (hw : HasDerivAt w (ρ * w t) t)
    (hy : HasDerivAt y (B * ρ * y t) t) :
    HasDerivAt (fun v => P.pow a p * (y v * F (-p) B c (-(b * w v * a⁻¹)))) (B * ρ * y t * P.pow (a + b * w t) p) t := by
  obtain ⟨-, h2⟩ := H.pow_eq_mul_pow_inv_mul_of_int_or_pos K A h0 h1 hd
  have e : a⁻¹ * (a + b * w t) = 1 - -(b * w t * a⁻¹) := by field_simp; ring
  subst hc
  obtain ⟨F', h4, h5⟩ := H.deriv (-p) B _ hB (.inl ho)
  have hz := ((hw.const_mul b).mul_const a⁻¹).fun_neg
  refine ((hy.fun_mul (h4.comp t hz)).const_mul (P.pow a p)).congr_deriv ?_
  rw [h2, e]
  rw [neg_neg] at h5
  simp only [Function.comp]
  linear_combination P.pow a p * ρ * y t * h5

end Hypergeometric2F1DerivativeLaws

/-- `AppellF1DerivativeLaws.pow_one_sub_eq_mul_pow` for an integer exponent or `l > 0`, without a statement about the cut. -/
theorem PowerOffCutLaws.pow_one_sub_eq_mul_pow_of_int_or_pos (H : PowerOffCutLaws I P Off)
    (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P) {l p u z : 𝕜} (hl : l ≠ 0) (h : (∃ k : ℤ, p = k) ∨ I.lt 0 l) (hd : P.powDefined u p)
    (hz : 1 - z = l * u) : P.powDefined l p ∧ P.pow l p ≠ 0 ∧ P.pow (1 - z) p = P.pow l p * P.pow u p := by
  rw [hz]
  rcases h with ⟨k, rfl⟩ | h
  · refine ⟨K.int_defined l k hl, ?_, by rw [K.pow_int, K.pow_int, K.pow_int, mul_zpow]⟩
    rw [K.pow_int]
    exact zpow_ne_zero k hl
  · obtain ⟨h1, h2⟩ := A.mul_base l u p (.inr h) (H.scale _ _ _ h hd) hd
    exact ⟨h1, A.ne_zero _ _ h1, h2⟩

/-- `₂F₁(k + 1, B; B + 1; z)`, `k = 0, 1, 2, …`, has no value for `z` on the cut. -/
theorem not_hypergeometric2F1Domain_of_not_off [CharZero 𝕜] {B z : 𝕜} (k : ℕ) (hz : ¬Off z) : ¬Hypergeometric2F1Domain Off ((k : 𝕜) + 1) B (B + 1) z := by
  have h0 : ¬IsNonpositiveInteger ((k : 𝕜) + 1) := fun ⟨n, h⟩ => by
    have h1 : ((k + 1 + n : ℕ) : 𝕜) = 0 := by push_cast; rw [h]; ring
    exact absurd (Nat.cast_eq_zero.1 h1) (by omega)
  rintro (⟨-, -, h⟩ | ⟨h1, -, h⟩)
  · exact h0 (h.resolve_left hz)
  · exact h0 (add_right_cancel h1 ▸ h.resolve_left hz)

end Laws

section Statements

variable {hs : List HeadSemantics} {r : CalculusRule}

/-- A real rule with listed branch cuts from its derivative at each point where the listed expressions are positive. -/
theorem holdsForAllExponentsWithHeads_real_off_cut_of_point (hsh : r.shape = .antideriv) (hex : r.excluded = []) (hne : r.offCutReal ≠ [])
    (hsup : AllHeadsHaveMeaning HeadSemantics.real hs)
    (hleave : ∀ E : HeadInterpretation ℝ, BranchCutsLeaveAPoint (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E)
      r.x r.conditions r.body r.offCutReal)
    (h : ∀ E : HeadInterpretation ℝ, E.Admits HeadSemantics.real hs → ∀ env : String → ℝ,
      (∀ c ∈ r.conditions, ConditionHoldsWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) env c) →
      ∀ t : ℝ, (∀ᶠ v in 𝓝 t, DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E)
        (Function.update env r.x v) r.body) →
      (∀ᶠ v in 𝓝 t, ∀ e ∈ r.offCutReal, DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E)
          (PowerExtension.realWithHeads E) (Function.update env r.x v) e ∧
        0 < evalWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) (Function.update env r.x v) e) →
      (∀ᶠ v in 𝓝 t, DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E)
        (Function.update env r.x v) r.result) ∧
        HasDerivAt (fun v => evalWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E)
          (Function.update env r.x v) r.result)
          (evalWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E)
            (Function.update env r.x t) r.body) t) :
    r.HoldsForAllExponentsWithHeads hs .real := by
  refine ⟨hsup, fun E hE => ?_⟩
  have h1 := hleave E
  have h2 := h E hE
  rcases hes : r.offCutReal with _ | ⟨e, es⟩
  · exact absurd hes hne
  rw [hes] at h1 h2
  refine ⟨h1, ?_⟩
  simp only [CalculusRule.HoldsAwayFromExcludedPointsWithPowers, CalculusRule.awayFromBranchCuts, hex, CalculusRule.HoldsForIntegrandWithPowers, hsh]
  intro env hc t ht
  have ht' := ht.mono fun v hv => (definedWithPowers_undefinedOnBranchCutsOf_real r.body (e :: es)).1 hv
  obtain ⟨h3, h4⟩ := h2 env hc t (ht'.mono fun v hv => hv.1) (ht'.mono fun v hv => hv.2)
  exact ⟨h3, by simpa only [evalWithPowers_undefinedOnBranchCutsOf] using h4⟩

/-- A complex rule with listed branch cuts from its derivative at each point where the listed expressions are off the cut, for a result with heads. -/
theorem holdsForAllExponentsWithHeads_complex_off_cut_of_point (hsh : r.shape = .antideriv) (hex : r.excluded = []) (hne : r.offCutComplex ≠ [])
    (hsup : AllHeadsHaveMeaning HeadSemantics.complex hs)
    (hthin : ∀ E : HeadInterpretation ℂ, BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      r.x r.conditions r.body r.offCutComplex)
    (h : ∀ E : HeadInterpretation ℂ, E.Admits HeadSemantics.complex hs → ∀ env : String → ℂ,
      (∀ c ∈ r.conditions, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env c) →
      ∀ t : ℂ, (∀ᶠ v in 𝓝 t, DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
        (Function.update env r.x v) r.body) →
      (∀ᶠ v in 𝓝 t, ∀ e ∈ r.offCutComplex, DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
          (PowerExtension.complexWithHeads E) (Function.update env r.x v) e ∧
        evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) (Function.update env r.x v) e ∈
          Complex.slitPlane) →
      (∀ᶠ v in 𝓝 t, DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
        (Function.update env r.x v) r.result) ∧
        HasDerivAt (fun v => evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
          (Function.update env r.x v) r.result)
          (evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
            (Function.update env r.x t) r.body) t) :
    r.HoldsForAllExponentsWithHeads hs .complex := by
  refine ⟨hsup, fun E hE => ?_⟩
  have h1 := hthin E
  have h2 := h E hE
  rcases hes : r.offCutComplex with _ | ⟨e, es⟩
  · exact absurd hes hne
  rw [hes] at h1 h2
  refine ⟨h1, ?_⟩
  simp only [CalculusRule.HoldsAwayFromExcludedPointsWithPowers, CalculusRule.awayFromBranchCuts, hex, CalculusRule.HoldsForIntegrandWithPowers, hsh]
  intro env hc t ht
  have ht' := ht.mono fun v hv => (definedWithPowers_undefinedOnBranchCutsOf_complex r.body (e :: es)).1 hv
  obtain ⟨h3, h4⟩ := h2 env hc t (ht'.mono fun v hv => hv.1) (ht'.mono fun v hv => hv.2)
  exact ⟨h3, by simpa only [evalWithPowers_undefinedOnBranchCutsOf] using h4⟩

end Statements

/-- Along the ray from `0` through `t` there is a point near which `r (x/t)^n` is small. -/
theorem exists_nhds_pos_ratio_and_abs_mul_rpow_lt_one {n r t : ℝ} (hn : n ≠ 0) (ht : t ≠ 0) :
    ∃ s, ∀ᶠ x in 𝓝 s, 0 < x * t⁻¹ ∧ |r * (x * t⁻¹) ^ n| < 1 := by
  have key : ∃ s : ℝ, 0 < s ∧ |r * s ^ n| < 1 := by
    rcases lt_or_gt_of_ne hn with h | h
    · have h1 : Tendsto (fun s : ℝ => |r * s ^ n|) atTop (𝓝 |r * 0|) := by
        have := (tendsto_rpow_neg_atTop (y := -n) (by linarith)).const_mul r
        simp only [neg_neg] at this
        exact this.abs
      obtain ⟨s, h2, h3⟩ := ((h1.eventually (gt_mem_nhds (by simp : |r * 0| < 1))).and (eventually_gt_atTop 0)).exists
      exact ⟨s, h3, h2⟩
    · have h1 : Tendsto (fun s : ℝ => |r * s ^ n|) (𝓝[>] 0) (𝓝 |r * 0 ^ n|) :=
        (((Real.continuousAt_rpow_const 0 n (.inr h.le)).tendsto.mono_left nhdsWithin_le_nhds).const_mul r).abs
      obtain ⟨s, h2, h3⟩ := ((h1.eventually (gt_mem_nhds (by simp [Real.zero_rpow hn] : |r * 0 ^ n| < 1))).and self_mem_nhdsWithin).exists
      exact ⟨s, h3, h2⟩
  obtain ⟨s, h1, h2⟩ := key
  refine ⟨s * t, ?_⟩
  have e : s * t * t⁻¹ = s := by field_simp
  have c1 : ContinuousAt (fun x : ℝ => x * t⁻¹) (s * t) := by fun_prop
  have c2 : ContinuousAt (fun x : ℝ => |r * (x * t⁻¹) ^ n|) (s * t) :=
    ((c1.rpow_const (.inl (by rw [e]; exact h1.ne'))).const_mul r).abs
  exact (c1.eventually (lt_mem_nhds (by simpa only [e] using h1))).and (c2.eventually (gt_mem_nhds (by simpa only [e] using h2)))

/-- For a binomial `a + b x^n` with an exponent that is an integer, or `a > 0`: wherever `t^n` has a value, some points `x = σ t`, `σ > 0`, form an open
set on which the power of the binomial has a value and `1 + b x^n/a` is positive. -/
theorem real_binomial_off_cut_leaves_a_point (E : HeadInterpretation ℝ) {a b n p t : ℝ} (h0 : a ≠ 0) (hn : n ≠ 0) (h1 : (∃ k : ℤ, p = k) ∨ 0 < a)
    (ht : (PowerExtension.realWithHeads E).powDefined t n) :
    ∃ s, ∀ᶠ x in 𝓝 s, (∃ σ, 0 < σ ∧ x = σ * t) ∧ (PowerExtension.realWithHeads E).powDefined x n ∧
      (PowerExtension.realWithHeads E).powDefined (a + b * x ^ n) p ∧ 0 < 1 + b * x ^ n * a⁻¹ := by
  have t0 : t ≠ 0 := ht.elim (·.ne') (·.1)
  obtain ⟨s, hs⟩ := exists_nhds_pos_ratio_and_abs_mul_rpow_lt_one (n := n) (r := b * t ^ n * a⁻¹) hn t0
  refine ⟨s, hs.mono fun x ⟨h2, h3⟩ => ?_⟩
  have e : x = x * t⁻¹ * t := by field_simp
  have e1 : x ^ n = (x * t⁻¹) ^ n * t ^ n := by
    rcases ht with ht | ⟨-, k, rfl⟩
    · rw [← Real.mul_rpow h2.le ht.le, ← e]
    · rw [Real.rpow_intCast, Real.rpow_intCast, Real.rpow_intCast, ← mul_zpow, ← e]
  have h4 : 0 < 1 + b * x ^ n * a⁻¹ := by
    rw [e1]
    have := (abs_lt.1 h3).1
    linarith [show b * ((x * t⁻¹) ^ n * t ^ n) * a⁻¹ = b * t ^ n * a⁻¹ * (x * t⁻¹) ^ n by ring]
  have e2 : a + b * x ^ n = a * (1 + b * x ^ n * a⁻¹) := by field_simp
  refine ⟨⟨_, h2, e⟩, ?_, ?_, h4⟩
  · rw [e]
    exact (PowerOffCutLaws.real E).scale _ _ _ h2 ht
  · rw [e2]
    exact h1.elim (fun h => .inr ⟨mul_ne_zero h0 h4.ne', h⟩) fun h => .inl (mul_pos h h4)

/-- Points `x` where `a + b x` is a small positive multiple of its value at `t`. -/
theorem exists_affine_scaled_and_small {a b t : ℝ} (hb : b ≠ 0) (ht : a + b * t ≠ 0) (r q : ℝ) :
    ∃ s, ∀ᶠ x in 𝓝 s, (∃ σ, 0 < σ ∧ σ * (a + b * t) = a + b * x) ∧ 0 < 1 + r * (a + b * x) ∧ 0 < 1 + q * (a + b * x) := by
  have key : ∀ r : ℝ, ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < 1 + r * (s * (a + b * t)) := fun r => by
    have h : ContinuousAt (fun s : ℝ => 1 + r * (s * (a + b * t))) 0 := by fun_prop
    exact (h.eventually (lt_mem_nhds (by simp))).filter_mono nhdsWithin_le_nhds
  obtain ⟨σ, ⟨h1, h2⟩, h3⟩ := (((key r).and (key q)).and self_mem_nhdsWithin).exists
  have h3 : 0 < σ := h3
  have e : a + b * ((σ * (a + b * t) - a) * b⁻¹) = σ * (a + b * t) := by field_simp; ring
  refine ⟨(σ * (a + b * t) - a) * b⁻¹, ?_⟩
  have c0 : ContinuousAt (fun x : ℝ => (a + b * x) * (a + b * t)⁻¹) ((σ * (a + b * t) - a) * b⁻¹) := by fun_prop
  have c1 : ∀ r : ℝ, ContinuousAt (fun x : ℝ => 1 + r * (a + b * x)) ((σ * (a + b * t) - a) * b⁻¹) := fun r => by fun_prop
  refine Filter.Eventually.and ?_ (((c1 r).eventually (lt_mem_nhds (by simpa only [e] using h1))).and
    ((c1 q).eventually (lt_mem_nhds (by simpa only [e] using h2))))
  refine (c0.eventually (lt_mem_nhds (a := 0) (by simp only [e]; field_simp; exact h3))).mono fun x hx => ⟨_, hx, by field_simp⟩

/-- `1 + r w` is off the cut if `r` is a positive real number and `w` is off the cut. -/
theorem one_sub_neg_mul_mem_slitPlane {r w : ℂ} (hr : 0 < r.re ∧ r.im = 0) (hw : w ∈ Complex.slitPlane) : 1 - -(r * w) ∈ Complex.slitPlane := by
  rw [sub_neg_eq_add]
  rw [Complex.mem_slitPlane_iff] at hw ⊢
  simp only [Complex.add_re, Complex.one_re, Complex.mul_re r, Complex.add_im, Complex.one_im, Complex.mul_im r, hr.2, zero_mul, sub_zero, add_zero, zero_add]
  exact hw.imp (fun h => by linarith [mul_pos hr.1 h]) fun h => mul_ne_zero hr.1.ne' h

end OSR.Toolkit
