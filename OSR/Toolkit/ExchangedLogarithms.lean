module

public import OSR.Toolkit.AssumedExpansions
public import OSR.Toolkit.LogarithmFactor

@[expose] public section

/-!
# Another term in a logarithm of the integrand

RUBI 3.2.2 #16 and 3.3 #61 integrate `w (a + b ln T)^p` with another term `S` in place of `T`, and
then write `T` for `S` in the result (`Subst[Int[…, x], S, T]`).  For 3.2.2 #16 these are
`T = e u^n v^(-n)` and `S = e (u/v)^n`, and for 3.3 #61 `T = c (d z^m)^n` and `S = c d^n z^(m n)`.
RUBI's step is right where `T/S` doesn't change with `x`.

* `holdsForAllExponentsWithHeads_real_of_exchanged_logarithm`, `holdsForAllExponentsWithHeads_complex_of_exchanged_logarithm`:
  `∫ w (a + b ln T)^p dx = ∫ w (a + b ln S)^p dx` with the condition that `T` can be written as `S`;
* `real_power_of_quotient`: over ℝ, `(a/b)^n = a^n b^(-n)` wherever the two powers have values;
* `real_power_of_scaled_power`: over ℝ, `d^n z^(m n) = (d z^m)^n` where the powers on both sides of
  RUBI's rule have values, if `n` is an integer, or `m` is not an even integer, or `m n` is an even
  integer.
-/

namespace OSR

/-- `w (a + b ln T)^p`. -/
def Expr.logarithmPower (w a b p T : Expr) : Expr :=
  .app2 .mul w (.pow (.app2 .add a (.app2 .mul b (.app1 .ln T))) p)

end OSR

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

section Statement

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem definedWithPowers_of_logarithmPower {ρ : String → 𝕜} {w a b p T : Expr}
    (h : DefinedWithPowers I P ρ (.logarithmPower w a b p T)) : DefinedWithPowers I P ρ T := by
  simp only [Expr.logarithmPower, DefinedWithPowers] at h
  obtain ⟨-, ⟨-, -, hT, -⟩, -⟩ := h
  exact hT

/-- `w (a + b ln S)^p` has the value of `w (a + b ln T)^p` if `S` has the value of `T`. -/
theorem logarithmPower_same_value {ρ : String → 𝕜} {w a b p T S : Expr}
    (hS : DefinedWithPowers I P ρ T → DefinedWithPowers I P ρ S ∧ evalWithPowers I P ρ S = evalWithPowers I P ρ T)
    (h : DefinedWithPowers I P ρ (.logarithmPower w a b p T)) :
    DefinedWithPowers I P ρ (.logarithmPower w a b p S) ∧
      evalWithPowers I P ρ (.logarithmPower w a b p S) = evalWithPowers I P ρ (.logarithmPower w a b p T) := by
  obtain ⟨h₁, h₂⟩ := hS (definedWithPowers_of_logarithmPower h)
  constructor
  · simp only [Expr.logarithmPower, DefinedWithPowers, evalWithPowers] at h ⊢
    obtain ⟨hw, ⟨ha, hb, -, hl⟩, hp⟩ := h
    rw [h₂]
    exact ⟨hw, ⟨ha, hb, h₁, hl⟩, hp⟩
  · simp only [Expr.logarithmPower, evalWithPowers, h₂]

end Statement

/-- The rule `r` is `∫ w (a + b ln T)^p dx = ∫ w (a + b ln S)^p dx`, with the one condition that `T`
can be written as `S`. -/
structure IsExchangedLogarithm (r : CalculusRule) (w a b p T S : Expr) : Prop where
  shape : r.shape = .antiderivRec := by rfl
  x : r.x = "x" := by rfl
  body : r.body = .logarithmPower w a b p T := by rfl
  result : r.result = .var "I1" := by rfl
  integrals : r.integrals = [("I1", .logarithmPower w a b p S)] := by rfl
  conditions : r.conditions =
    [.pred Heads.rewritesSymbol "x" (.cons T (.cons S .nil)) .nil] := by rfl
  excluded : r.excluded = [] := by rfl
  offCutReal : r.offCutReal = [] := by rfl
  offCutComplex : r.offCutComplex = [] := by rfl

variable {r : CalculusRule}

theorem holdsAwayFromExcludedPointsWithPowers_of_exchanged_logarithm {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜}
    {P : PowerExtension I} (hR : ReadsRewrites I) {w a b p T S : Expr}
    (hr : IsExchangedLogarithm r w a b p T S) : r.HoldsAwayFromExcludedPointsWithPowers I P := by
  have h : ReductionHoldsForAllExponents I P "x"
      [.pred Heads.rewritesSymbol "x" (.cons T (.cons S .nil)) .nil]
      (.logarithmPower w a b p T) (.var "I1") [("I1", .logarithmPower w a b p S)] := by
    refine reductionHoldsForAllExponents_of_eventually_same_value (by decide) fun env hc t hF => ?_
    have h₀ : ConditionHoldsWithPowers I P env (.pred Heads.rewritesSymbol "x" (.cons T (.cons S .nil)) .nil) :=
      hc _ List.mem_cons_self
    have hS := hR _ _ h₀.2.2 t (hF.mono fun _ hv => definedWithPowers_of_logarithmPower hv)
    exact (hF.and hS).mono fun _ hv =>
      logarithmPower_same_value (fun _ => ⟨hv.2.1, hv.2.2.symm⟩) hv.1
  simp only [CalculusRule.HoldsAwayFromExcludedPointsWithPowers, hr.excluded, CalculusRule.HoldsForIntegrandWithPowers, hr.shape, hr.x, hr.result]
  rw [hr.integrals, hr.conditions, hr.body]
  exact h

/-- **A rule that exchanges the term in a logarithm holds over ℝ.** -/
theorem holdsForAllExponentsWithHeads_real_of_exchanged_logarithm (w a b p T S : Expr)
    (hr : IsExchangedLogarithm r w a b p T S) : r.HoldsForAllExponentsWithHeads [Heads.rewrites] .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, Heads.rewrites], fun E hE => ?_⟩
  rw [hr.offCutReal]
  exact holdsAwayFromExcludedPointsWithPowers_of_exchanged_logarithm (reads_rewrites_real List.mem_cons_self hE) hr

/-- **A rule that exchanges the term in a logarithm holds over ℂ.** -/
theorem holdsForAllExponentsWithHeads_complex_of_exchanged_logarithm (w a b p T S : Expr)
    (hr : IsExchangedLogarithm r w a b p T S) : r.HoldsForAllExponentsWithHeads [Heads.rewrites] .complex := by
  refine ⟨by simp [AllHeadsHaveMeaning, Heads.rewrites], fun E hE => ?_⟩
  rw [hr.offCutComplex]
  exact holdsAwayFromExcludedPointsWithPowers_of_exchanged_logarithm (reads_rewrites_complex List.mem_cons_self hE) hr

section Real

/-- `(a/b)^n = a^n b^(-n)` over ℝ, wherever `a^n` and `b^(-n)` have values. -/
theorem real_power_of_quotient {a b n m : ℝ} (h : n + m = 0)
    (ha : 0 < a ∨ a ≠ 0 ∧ ∃ k : ℤ, n = k) (hb : 0 < b ∨ b ≠ 0 ∧ ∃ k : ℤ, m = k) :
    (0 < a * b⁻¹ ∨ a * b⁻¹ ≠ 0 ∧ ∃ k : ℤ, n = k) ∧ (a * b⁻¹) ^ n = a ^ n * b ^ m := by
  obtain rfl : m = -n := by linarith
  have ha₀ : a ≠ 0 := ha.elim (fun h => h.ne') (fun h => h.1)
  have hb₀ : b ≠ 0 := hb.elim (fun h => h.ne') (fun h => h.1)
  by_cases hn : ∃ k : ℤ, n = k
  · refine ⟨.inr ⟨mul_ne_zero ha₀ (inv_ne_zero hb₀), hn⟩, ?_⟩
    obtain ⟨k, rfl⟩ := hn
    rw [← Int.cast_neg, Real.rpow_intCast, Real.rpow_intCast, Real.rpow_intCast, mul_zpow,
      inv_zpow, zpow_neg]
  · have ha₁ : 0 < a := ha.resolve_right fun h => hn h.2
    have hb₁ : 0 < b := hb.resolve_right fun ⟨_, k, hk⟩ => hn ⟨-k, by push_cast; linarith⟩
    refine ⟨.inl (mul_pos ha₁ (inv_pos.2 hb₁)), ?_⟩
    rw [Real.mul_rpow ha₁.le (inv_pos.2 hb₁).le, Real.inv_rpow hb₁.le, Real.rpow_neg hb₁.le]

theorem real_mul_power {d w n : ℝ} (hd : 0 < d ∨ d ≠ 0 ∧ ∃ k : ℤ, n = k) (hw : 0 < w) :
    d ^ n * w ^ n = (d * w) ^ n := by
  rcases hd with hd | ⟨-, k, rfl⟩
  · exact (Real.mul_rpow hd.le hw.le).symm
  · rw [Real.rpow_intCast, Real.rpow_intCast, Real.rpow_intCast, mul_zpow]

/-- `d^n z^(m n) = (d z^m)^n` over ℝ for a positive `z`. -/
theorem real_power_of_scaled_power_of_pos {d z m n : ℝ} (hd : 0 < d ∨ d ≠ 0 ∧ ∃ k : ℤ, n = k)
    (hz : 0 < z) : d ^ n * z ^ (m * n) = (d * z ^ m) ^ n := by
  rw [Real.rpow_mul hz.le]
  exact real_mul_power hd (Real.rpow_pos_of_pos hz m)

/-- `d^n z^(m n) = (d z^m)^n` over ℝ, wherever `d^n`, `z^m`, and `(d z^m)^n` have values, unless `m`
is an even integer, `n` is no integer, and `m n` is no even integer.  In that case the formula fails
for every negative `z`: `z^(m n)` has no value there, or it is negative. -/
theorem real_power_of_scaled_power {d z m n : ℝ} (hd : 0 < d ∨ d ≠ 0 ∧ ∃ k : ℤ, n = k)
    (hz : 0 < z ∨ z ≠ 0 ∧ ∃ k : ℤ, m = k)
    (hq : 0 < d * z ^ m ∨ d * z ^ m ≠ 0 ∧ ∃ k : ℤ, n = k)
    (h : (∃ k : ℤ, n = k) ∨ (¬∃ k : ℤ, m * 2⁻¹ = k) ∨ ∃ k : ℤ, m * n * 2⁻¹ = k) :
    (0 < z ∨ z ≠ 0 ∧ ∃ k : ℤ, m * n = k) ∧ d ^ n * z ^ (m * n) = (d * z ^ m) ^ n := by
  rcases lt_or_ge 0 z with hz₁ | hz₁
  · exact ⟨.inl hz₁, real_power_of_scaled_power_of_pos hd hz₁⟩
  obtain ⟨hz₀, j, rfl⟩ := hz.resolve_left hz₁.not_gt
  by_cases hn : ∃ k : ℤ, n = k
  · obtain ⟨k, rfl⟩ := hn
    refine ⟨.inr ⟨hz₀, j * k, by push_cast; rfl⟩, ?_⟩
    rw [← Int.cast_mul, Real.rpow_intCast, Real.rpow_intCast, Real.rpow_intCast,
      Real.rpow_intCast, zpow_mul, mul_zpow]
  have hd₁ : 0 < d := hd.resolve_right fun h => hn h.2
  have hq₁ : 0 < d * z ^ j := by
    rw [← Real.rpow_intCast]
    exact hq.resolve_right fun h => hn h.2
  have hj : Even j := Int.not_odd_iff_even.1 fun hj =>
    (hj.zpow_neg (lt_of_le_of_ne hz₁ hz₀)).not_gt (pos_of_mul_pos_right hq₁ hd₁.le)
  obtain ⟨i, hi⟩ := id hj
  obtain ⟨l, hl⟩ := (h.resolve_left hn).resolve_left fun h => h ⟨i, by
    rw [hi]
    push_cast
    ring⟩
  have hl' : (j : ℝ) * n = ((2 * l : ℤ) : ℝ) := by
    push_cast
    linarith
  refine ⟨.inr ⟨hz₀, 2 * l, hl'⟩, ?_⟩
  have h₁ := real_power_of_scaled_power_of_pos (m := j) hd (abs_pos.2 hz₀)
  rwa [hl', Real.rpow_intCast, Real.rpow_intCast, (even_two_mul l).zpow_abs, hj.zpow_abs,
    ← Real.rpow_intCast z, ← Real.rpow_intCast z, ← hl'] at h₁

end Real

end OSR.Toolkit
