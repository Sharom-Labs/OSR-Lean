module

public import OSR.FractionalPower.Functions
public import OSR.HeadSemantics
import OSR.Toolkit.BranchCuts

/-!
# Moving a power of `x` out of a sum, for every exponent

RUBI writes `(a x^r + b x^s + …)^p` as `x^(r p) (a + b x^(s - r) + …)^p`. For an integer `p` this always holds. For other exponents:

* `PowerMovesOut P x r w p`: where `(x^r w)^p` has a value, so do `x^(r p)` and `w^p`, and it is their product; `TwoPowersMoveOut` is the same for
  `(x^n w)^p (x^n z)^q`, where only the sum `n (p + q)` matters for the sign;
* `powerMovesOut_real_values`, `twoPowersMoveOut_real_values`: over ℝ it holds for `x > 0`, and for even `r` and `r p`;
* `real_pow_mul_eq_abs`: over ℝ the powers of the absolute values always give the value, if `p` is not an integer;
* `powerMovesOut_complex_of_isInSector`: over ℂ it holds off the negative real axis if `-1 ≤ r ≤ 1` and `w` is a sum of powers of `x` with exponents between
  `0` and the smaller of `1` and `1 - r`, and coefficients that are not negative; `powerMovesOut_complex_of_real_binomial` is the case of two terms with
  real coefficients, for `-1 ≤ r ≤ 1`;
* `fourth_power_root_ne`: over ℂ it fails for `r = 4` and `p = 1/2`;
* `ReductionAt`: the statement of a reduction rule at one point, with the lemmas that give the whole statement off a cut, or refute it at one point.
-/

@[expose] public section
noncomputable section

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

section Laws

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- Where `(x^r w)^p` has a value, so do `x^(r p)` and `w^p`, and it is their product. -/
def PowerMovesOut (P : PowerExtension I) (x r w p : 𝕜) : Prop :=
  P.powDefined (P.pow x r * w) p →
    P.powDefined x (r * p) ∧ P.powDefined w p ∧ P.pow (P.pow x r * w) p = P.pow x (r * p) * P.pow w p

theorem PowerMovesOut.of_int (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P) {x r w p : 𝕜} (hx : P.powDefined x r)
    (hp : ∃ k : ℤ, p = k) : PowerMovesOut P x r w p := by
  obtain ⟨k, rfl⟩ := hp
  intro h
  have h1 := K.ne_zero _ _ h
  exact ⟨(A.mul_int x r k hx).1, K.int_defined _ k (right_ne_zero_of_mul h1), by
    rw [K.pow_int, K.pow_int, mul_zpow, (A.mul_int x r k hx).2]⟩

/-- Where `(x^n w)^p (x^n z)^q` has a value, so do `x^(n (p + q))`, `w^p` and `z^q`, and it is their product. -/
def TwoPowersMoveOut (P : PowerExtension I) (x n w p z q : 𝕜) : Prop :=
  P.powDefined (P.pow x n * w) p → P.powDefined (P.pow x n * z) q →
    P.powDefined x (n * (p + q)) ∧ P.powDefined w p ∧ P.powDefined z q ∧
      P.pow (P.pow x n * w) p * P.pow (P.pow x n * z) q = P.pow x (n * (p + q)) * (P.pow w p * P.pow z q)

theorem PowerMovesOut.two (A : PowerAlgebraLaws I P) {x n w p z q : 𝕜} (h1 : PowerMovesOut P x n w p) (h2 : PowerMovesOut P x n z q) :
    TwoPowersMoveOut P x n w p z q := fun h3 h4 => by
  obtain ⟨d1, d2, e1⟩ := h1 h3
  obtain ⟨d3, d4, e2⟩ := h2 h4
  obtain ⟨d5, e3⟩ := A.add x _ _ d1 d3
  rw [← mul_add] at d5 e3
  exact ⟨d5, d2, d4, by rw [e1, e2, e3]; ring⟩

/-- `(e v)^(m + q) = (e v)^m e^q v^q` for `e > 0` or an integer `q`. -/
theorem pow_mul_add_eq (A : PowerAlgebraLaws I P) {e v m q : 𝕜} (hc : (∃ k : ℤ, q = k) ∨ I.lt 0 e) (hm : P.powDefined (e * v) m)
    (hq : P.powDefined v q) (hs : P.powDefined v q → P.powDefined (e * v) q) :
    P.powDefined (e * v) (m + q) ∧ P.powDefined e q ∧ P.pow (e * v) (m + q) = P.pow (e * v) m * (P.pow e q * P.pow v q) := by
  obtain ⟨h1, h2⟩ := A.mul_base e v q hc (hs hq) hq
  obtain ⟨h3, h4⟩ := A.add (e * v) m q hm (hs hq)
  exact ⟨h3, h1, by rw [h4, h2]⟩

/-- The statement of a reduction rule at the point `t`. -/
def ReductionAt (I : FieldInterpretation 𝕜) (P : PowerExtension I) (env : String → 𝕜) (x : String) (F G : Expr) (ints : List (String × Expr)) (t : 𝕜) : Prop :=
  (∀ i ∈ ints, ∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env x v) i.2) ∧
    ∀ Φ : String → 𝕜 → 𝕜,
      (∀ i ∈ ints, HasDerivAt (Φ i.1) (evalWithPowers I P (Function.update env x t) i.2) t) →
        (∀ᶠ v in 𝓝 t, DefinedWithPowers I P (assignmentWithIntegralValues env (ints.map (·.1)) Φ x v) G) ∧
          HasDerivAt (fun v => evalWithPowers I P (assignmentWithIntegralValues env (ints.map (·.1)) Φ x v) G)
            (evalWithPowers I P (Function.update env x t) F) t

theorem conditionHoldsWithPowers_int {env : String → 𝕜} {e : Expr} (h : DefinedWithPowers I P env e) (k : ℤ) (hk : evalWithPowers I P env e = k) :
    ConditionHoldsWithPowers I P env (.int e) :=
  ⟨h, k, (I.toInt?_eq _ _).2 hk⟩

/-- A rewriting rule fails at `t` if the two integrands have different values there. -/
theorem not_reductionAt_of_value_ne {env : String → 𝕜} {x n : String} (hn : n ≠ x) {F H : Expr} {t : 𝕜}
    (h : evalWithPowers I P (Function.update env x t) H ≠ evalWithPowers I P (Function.update env x t) F) :
    ¬ReductionAt I P env x F (.var n) [(n, H)] t := fun h1 => by
  have h2 := (h1.2 (fun _ v => v * evalWithPowers I P (Function.update env x t) H) fun i hi => by
    obtain rfl := List.mem_singleton.1 hi
    simpa using (hasDerivAt_id t).mul_const (evalWithPowers I P (Function.update env x t) H)).2
  have h3 : HasDerivAt (fun v => v * evalWithPowers I P (Function.update env x t) H) (evalWithPowers I P (Function.update env x t) H) t := by
    simpa using (hasDerivAt_id t).mul_const (evalWithPowers I P (Function.update env x t) H)
  refine h (h3.unique ?_)
  simpa [evalWithPowers, assignmentWithIntegralValues, Function.update_of_ne hn] using h2

/-- The same for a result that has the value of the new integral. -/
theorem not_reductionAt_of_value_ne' {env : String → 𝕜} {x n : String} {F G H : Expr} {t : 𝕜}
    (hG : ∀ Φ : String → 𝕜 → 𝕜, ∀ v, evalWithPowers I P (assignmentWithIntegralValues env [n] Φ x v) G = Φ n v)
    (h : evalWithPowers I P (Function.update env x t) H ≠ evalWithPowers I P (Function.update env x t) F) :
    ¬ReductionAt I P env x F G [(n, H)] t := fun h1 => by
  have h3 : HasDerivAt (fun v => v * evalWithPowers I P (Function.update env x t) H) (evalWithPowers I P (Function.update env x t) H) t := by
    simpa using (hasDerivAt_id t).mul_const (evalWithPowers I P (Function.update env x t) H)
  have h2 := (h1.2 (fun _ v => v * evalWithPowers I P (Function.update env x t) H) fun i hi => by
    obtain rfl := List.mem_singleton.1 hi
    exact h3).2
  simp only [List.map_cons, List.map_nil, hG] at h2
  exact h (h3.unique h2)

end Laws

section Real

/-- Over ℝ the power moves out if `p` is an integer, if `x > 0`, or if `r` and `r p` are even. -/
theorem powerMovesOut_real_values {x r w p : ℝ} (hx : 0 < x ∨ x ≠ 0 ∧ ∃ k : ℤ, r = k)
    (h : (∃ k : ℤ, p = k) ∨ 0 < x ∨ (∃ j : ℤ, r = 2 * j) ∧ ∃ j : ℤ, r * p = 2 * j)
    (hF : 0 < x ^ r * w ∨ x ^ r * w ≠ 0 ∧ ∃ k : ℤ, p = k) :
    (0 < x ∨ x ≠ 0 ∧ ∃ k : ℤ, r * p = k) ∧ (0 < w ∨ w ≠ 0 ∧ ∃ k : ℤ, p = k) ∧ (x ^ r * w) ^ p = x ^ (r * p) * w ^ p := by
  have hpos : ∀ {x : ℝ}, 0 < x → (0 < x ^ r * w ∨ x ^ r * w ≠ 0 ∧ ∃ k : ℤ, p = k) →
      (0 < w ∨ w ≠ 0 ∧ ∃ k : ℤ, p = k) ∧ (x ^ r * w) ^ p = x ^ (r * p) * w ^ p := by
    clear hF h hx
    intro x hx hG
    have h0 := Real.rpow_pos_of_pos hx r
    rcases hG with hG | ⟨hG, k, rfl⟩
    · have hw := (pos_iff_pos_of_mul_pos hG).1 h0
      exact ⟨.inl hw, by rw [Real.mul_rpow h0.le hw.le, Real.rpow_mul hx.le]⟩
    · exact ⟨.inr ⟨right_ne_zero_of_mul hG, k, rfl⟩, by
        rw [Real.rpow_mul hx.le, Real.rpow_intCast, Real.rpow_intCast, Real.rpow_intCast, mul_zpow]⟩
  rcases hx with hx | ⟨hx, j, rfl⟩
  · exact ⟨.inl hx, hpos hx hF⟩
  rcases h with ⟨k, rfl⟩ | h | ⟨⟨i, hi⟩, l, hl⟩
  · have hF' : x ^ (j : ℝ) * w ≠ 0 := by
      rcases hF with hF | hF
      exacts [hF.ne', hF.1]
    exact ⟨.inr ⟨hx, j * k, by push_cast; ring⟩, .inr ⟨right_ne_zero_of_mul hF', k, rfl⟩, by
      rw [← Int.cast_mul, Real.rpow_intCast, Real.rpow_intCast, Real.rpow_intCast, Real.rpow_intCast, mul_zpow, zpow_mul]⟩
  · exact ⟨.inl h, hpos h hF⟩
  · have e : ∀ l : ℤ, x ^ (2 * l : ℝ) = |x| ^ (2 * l : ℝ) := fun l => by
      have h2 : (2 * l : ℝ) = ((2 * l : ℤ) : ℝ) := by push_cast; ring
      rw [h2, Real.rpow_intCast, Real.rpow_intCast, (even_two_mul l).zpow_abs]
    refine ⟨.inr ⟨hx, 2 * l, by rw [hl]; push_cast; ring⟩, ?_⟩
    rw [hl, hi, e, e, ← hl, ← hi]
    rw [hi, e, ← hi] at hF
    exact hpos (abs_pos.2 hx) hF

/-- Over ℝ the power moves out of two factors if `p` and `q` are integers, if `x > 0`, or if `n` and `n (p + q)` are even. -/
theorem twoPowersMoveOut_real_values {x n w p z q : ℝ} (hx : 0 < x ∨ x ≠ 0 ∧ ∃ k : ℤ, n = k)
    (h : ((∃ k : ℤ, p = k) ∧ ∃ k : ℤ, q = k) ∨ 0 < x ∨ (∃ j : ℤ, n = 2 * j) ∧ ∃ j : ℤ, n * (p + q) = 2 * j)
    (h1 : 0 < x ^ n * w ∨ x ^ n * w ≠ 0 ∧ ∃ k : ℤ, p = k) (h2 : 0 < x ^ n * z ∨ x ^ n * z ≠ 0 ∧ ∃ k : ℤ, q = k) :
    (0 < x ∨ x ≠ 0 ∧ ∃ k : ℤ, n * (p + q) = k) ∧ (0 < w ∨ w ≠ 0 ∧ ∃ k : ℤ, p = k) ∧ (0 < z ∨ z ≠ 0 ∧ ∃ k : ℤ, q = k) ∧
      (x ^ n * w) ^ p * (x ^ n * z) ^ q = x ^ (n * (p + q)) * (w ^ p * z ^ q) := by
  have A := PowerAlgebraLaws.real
  have two : ∀ {x : ℝ}, (0 < x ∨ x ≠ 0 ∧ ∃ k : ℤ, n = k) → (((∃ k : ℤ, p = k) ∧ ∃ k : ℤ, q = k) ∨ 0 < x) →
      (0 < x ^ n * w ∨ x ^ n * w ≠ 0 ∧ ∃ k : ℤ, p = k) → (0 < x ^ n * z ∨ x ^ n * z ≠ 0 ∧ ∃ k : ℤ, q = k) →
      (0 < x ∨ x ≠ 0 ∧ ∃ k : ℤ, n * (p + q) = k) ∧ (0 < w ∨ w ≠ 0 ∧ ∃ k : ℤ, p = k) ∧ (0 < z ∨ z ≠ 0 ∧ ∃ k : ℤ, q = k) ∧
      (x ^ n * w) ^ p * (x ^ n * z) ^ q = x ^ (n * (p + q)) * (w ^ p * z ^ q) := fun {x} hx h => by
    refine PowerMovesOut.two (P := PowerExtension.real) A (x := x) ?_ ?_
    · exact powerMovesOut_real_values hx (h.imp (·.1) .inl)
    · exact powerMovesOut_real_values hx (h.imp (·.2) .inl)
  rcases h with h | h | ⟨⟨i, hi⟩, l, hl⟩
  · exact two hx (.inl h) h1 h2
  · exact two hx (.inr h) h1 h2
  · have h0 : x ≠ 0 := hx.elim (fun h => h.ne') fun h => h.1
    have e : ∀ l : ℤ, x ^ (2 * l : ℝ) = |x| ^ (2 * l : ℝ) := fun l => by
      have h2 : (2 * l : ℝ) = ((2 * l : ℤ) : ℝ) := by push_cast; ring
      rw [h2, Real.rpow_intCast, Real.rpow_intCast, (even_two_mul l).zpow_abs]
    have e1 : x ^ n = |x| ^ n := by rw [hi, e]
    have e2 : x ^ (n * (p + q)) = |x| ^ (n * (p + q)) := by rw [hl, e]
    rw [e1] at h1 h2
    have h3 := two (.inl (abs_pos.2 h0)) (.inr (abs_pos.2 h0)) h1 h2
    rw [e1, e2]
    exact ⟨.inr ⟨h0, 2 * l, by rw [hl]; push_cast; ring⟩, h3.2⟩

/-- For an exponent that is no integer, over ℝ: the powers of the absolute values. -/
theorem real_pow_mul_eq_abs {x r w p : ℝ} (hx : 0 < x ∨ x ≠ 0 ∧ ∃ k : ℤ, r = k) (hF : 0 < x ^ r * w) :
    0 < |x| ∧ 0 < |w| ∧ (x ^ r * w) ^ p = |x| ^ (r * p) * |w| ^ p := by
  have h0 : x ≠ 0 := hx.elim (fun h => h.ne') fun h => h.1
  have hw := right_ne_zero_of_mul hF.ne'
  have e : |x ^ r| = |x| ^ r := by
    rcases hx with hx | ⟨-, k, rfl⟩
    · rw [abs_of_pos hx, abs_of_pos (Real.rpow_pos_of_pos hx r)]
    · rw [Real.rpow_intCast, Real.rpow_intCast, abs_zpow]
  refine ⟨abs_pos.2 h0, abs_pos.2 hw, ?_⟩
  rw [← abs_of_pos hF, abs_mul, e, Real.mul_rpow (Real.rpow_nonneg (abs_nonneg x) r) (abs_nonneg w), Real.rpow_mul (abs_nonneg x)]

/-- Two factors `a + b z` and `c + d z` that are positive, or not zero with an integer exponent, at some `z < 0` are so for all small `z > 0`. -/
theorem eventually_pos_or_ne_zero_nhdsGT {a b p z : ℝ} (hz : z < 0) (hab : 0 < a ∨ 0 < b)
    (h : 0 < a + b * z ∨ a + b * z ≠ 0 ∧ ∃ k : ℤ, p = k) : ∀ᶠ y in 𝓝[>] (0 : ℝ), 0 < a + b * y ∨ a + b * y ≠ 0 ∧ ∃ k : ℤ, p = k := by
  have hc : Tendsto (fun y : ℝ => a + b * y) (𝓝[>] 0) (𝓝 a) := by
    have : ContinuousAt (fun y : ℝ => a + b * y) 0 := by fun_prop
    simpa using this.tendsto.mono_left nhdsWithin_le_nhds
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · have hb := hab.resolve_left ha.not_gt
    have hp := (h.resolve_left (by nlinarith)).2
    exact (hc.eventually_ne ha.ne).mono fun y hy => .inr ⟨hy, hp⟩
  · have hb := hab.resolve_left (lt_irrefl 0)
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact .inl (by rw [zero_add]; exact mul_pos hb hy)
  · exact (hc.eventually (lt_mem_nhds ha)).mono fun y hy => .inl hy

/-- Two binomials in `x^n` that have a value at some `t` have one at a point `s > 0`. -/
theorem exists_pos_of_two_real_binomials {a b c d n p q t : ℝ} (hab : 0 < a ∨ 0 < b) (hcd : 0 < c ∨ 0 < d) (ht : 0 < t ∨ t ≠ 0 ∧ ∃ k : ℤ, n = k)
    (h1 : 0 < a + b * t ^ n ∨ a + b * t ^ n ≠ 0 ∧ ∃ k : ℤ, p = k) (h2 : 0 < c + d * t ^ n ∨ c + d * t ^ n ≠ 0 ∧ ∃ k : ℤ, q = k) :
    ∃ s : ℝ, 0 < s ∧ (0 < a + b * s ^ n ∨ a + b * s ^ n ≠ 0 ∧ ∃ k : ℤ, p = k) ∧ (0 < c + d * s ^ n ∨ c + d * s ^ n ≠ 0 ∧ ∃ k : ℤ, q = k) := by
  rcases ht with ht | ⟨ht, k, rfl⟩
  · exact ⟨t, ht, h1, h2⟩
  have e : |t ^ (k : ℝ)| = |t| ^ (k : ℝ) := by rw [Real.rpow_intCast, Real.rpow_intCast, abs_zpow]
  have h0 : t ^ (k : ℝ) ≠ 0 := by rw [Real.rpow_intCast]; exact zpow_ne_zero k ht
  rcases h0.lt_or_gt with h0 | h0
  · have hk : (k : ℝ) ≠ 0 := fun hk => by rw [hk, Real.rpow_zero] at h0; linarith
    obtain ⟨y, ⟨h3, h4⟩, hy⟩ := (((eventually_pos_or_ne_zero_nhdsGT h0 hab h1).and (eventually_pos_or_ne_zero_nhdsGT h0 hcd h2)).and
      self_mem_nhdsWithin).exists
    have hy : 0 < y := hy
    have e2 : (y ^ (k : ℝ)⁻¹) ^ (k : ℝ) = y := Real.rpow_inv_rpow hy.le hk
    exact ⟨y ^ (k : ℝ)⁻¹, Real.rpow_pos_of_pos hy _, by rwa [e2], by rwa [e2]⟩
  · rw [← abs_of_pos h0, e] at h1 h2
    exact ⟨|t|, abs_pos.2 ht, h1, h2⟩

/-- The first term of a sum of real powers wins near `0`, or near `∞`. -/
theorem exists_pos_of_extreme_term {a b c d r s t q : ℝ} (ha : 0 < a)
    (h : (0 < s - r ∧ 0 < t - r ∧ 0 < q - r) ∨ (0 < r - s ∧ 0 < r - t ∧ 0 < r - q)) :
    ∃ x : ℝ, 0 < x ∧ 0 < a * x ^ r + b * x ^ s + c * x ^ t + d * x ^ q := by
  have key : ∀ {s t q : ℝ}, 0 < s → 0 < t → 0 < q → ∃ x : ℝ, 0 < x ∧ 0 < a + b * x ^ s + c * x ^ t + d * x ^ q := by
    intro s t q hs ht hq
    have h1 : ContinuousAt (fun x : ℝ => a + b * x ^ s + c * x ^ t + d * x ^ q) 0 :=
      ((continuousAt_const.add (continuousAt_const.mul (Real.continuousAt_rpow_const _ _ (.inr hs.le)))).add
        (continuousAt_const.mul (Real.continuousAt_rpow_const _ _ (.inr ht.le)))).add (continuousAt_const.mul (Real.continuousAt_rpow_const _ _ (.inr hq.le)))
    have h2 := (h1.eventually (lt_mem_nhds (show 0 < _ by simpa [Real.zero_rpow, hs.ne', ht.ne', hq.ne'] using ha))).filter_mono
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
    obtain ⟨x, h3, h4⟩ := (h2.and self_mem_nhdsWithin).exists
    exact ⟨x, h4, h3⟩
  have e : ∀ {x : ℝ}, 0 < x → a * x ^ r + b * x ^ s + c * x ^ t + d * x ^ q =
      x ^ r * (a + b * x ^ (s - r) + c * x ^ (t - r) + d * x ^ (q - r)) := fun {x} hx => by
    have := (Real.rpow_pos_of_pos hx r).ne'
    rw [Real.rpow_sub hx, Real.rpow_sub hx, Real.rpow_sub hx]; field_simp
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · obtain ⟨x, hx, h4⟩ := key h1 h2 h3
    exact ⟨x, hx, by rw [e hx]; exact mul_pos (Real.rpow_pos_of_pos hx r) h4⟩
  · obtain ⟨x, hx, h4⟩ := key h1 h2 h3
    have hx' := inv_pos.2 hx
    have g : ∀ y : ℝ, (x⁻¹) ^ (y - r) = x ^ (r - y) := fun y => by
      rw [Real.inv_rpow hx.le, ← Real.rpow_neg hx.le, neg_sub]
    exact ⟨x⁻¹, hx', by rw [e hx', g, g, g]; exact mul_pos (Real.rpow_pos_of_pos hx' r) h4⟩

theorem powDefined_mul_real_values {e v q : ℝ} (he : e ≠ 0) (hc : (∃ k : ℤ, q = k) ∨ 0 < e) (h : 0 < v ∨ v ≠ 0 ∧ ∃ k : ℤ, q = k) :
    0 < e * v ∨ e * v ≠ 0 ∧ ∃ k : ℤ, q = k := by
  have h0 : v ≠ 0 := h.elim (fun h => h.ne') fun h => h.1
  rcases hc with hc | hc
  · exact .inr ⟨mul_ne_zero he h0, hc⟩
  · exact h.imp (mul_pos hc) fun h => ⟨mul_ne_zero he h0, h.2⟩

end Real

section Complex

open Complex

/-- Over ℂ the power moves out where the arguments add up to an argument. -/
theorem powerMovesOut_complex_values {x w p r : ℂ} {ρ : ℝ} (hr : r = ρ) (hx : x ∈ slitPlane) (h1 : |ρ * x.arg| < Real.pi)
    (h2 : -Real.pi < ρ * x.arg + w.arg ∧ ρ * x.arg + w.arg ≤ Real.pi) (h3 : x ^ r * w ∈ slitPlane → w ∈ slitPlane)
    (hF : x ^ r * w ∈ slitPlane ∨ x ^ r * w ≠ 0 ∧ ∃ k : ℤ, p = k) :
    (x ∈ slitPlane ∨ x ≠ 0 ∧ ∃ k : ℤ, r * p = k) ∧ (w ∈ slitPlane ∨ w ≠ 0 ∧ ∃ k : ℤ, p = k) ∧ (x ^ r * w) ^ p = x ^ (r * p) * w ^ p := by
  have hx0 := slitPlane_ne_zero hx
  have hF0 : x ^ r * w ≠ 0 := hF.elim slitPlane_ne_zero fun h => h.1
  have hz := left_ne_zero_of_mul hF0
  have hw := right_ne_zero_of_mul hF0
  obtain ⟨h4, h5⟩ := abs_lt.1 h1
  have him : (Complex.log x * r).im = ρ * x.arg := by
    rw [hr, Complex.mul_im]; simp [Complex.log_im]; ring
  have hl : Complex.log (x ^ r) = Complex.log x * r := by
    rw [Complex.cpow_def_of_ne_zero hx0, Complex.log_exp (by rw [him]; exact h4) (by rw [him]; exact h5.le)]
  have ha : (x ^ r).arg = ρ * x.arg := by rw [← Complex.log_im, hl, him]
  refine ⟨.inl hx, hF.imp h3 fun h => ⟨hw, h.2⟩, ?_⟩
  rw [Complex.cpow_mul _ (by rw [him]; exact h4) (by rw [him]; exact h5.le), Complex.cpow_def_of_ne_zero hF0,
    Complex.cpow_def_of_ne_zero hz, Complex.cpow_def_of_ne_zero hw, (Complex.log_mul_eq_add_log_iff hz hw).2 (by rw [ha]; exact h2), add_mul,
    Complex.exp_add]

/-- `arg (a + b z) = arg z + arg (b + a/z)` for real `a`, `b` that are not both `≤ 0`, off the cut. -/
theorem arg_add_arg_of_real_binomial {a b z : ℂ} (ha : a.im = 0) (hb : b.im = 0) (hab : 0 < a.re ∨ 0 < b.re) (hz : z ∈ slitPlane)
    (h0 : z * (b + a * z⁻¹) ≠ 0) :
    (-Real.pi < z.arg + (b + a * z⁻¹).arg ∧ z.arg + (b + a * z⁻¹).arg ≤ Real.pi) ∧
      (z * (b + a * z⁻¹) ∈ slitPlane → b + a * z⁻¹ ∈ slitPlane) := by
  have hz0 := slitPlane_ne_zero hz
  have hn : 0 < normSq z := normSq_pos.2 hz0
  have hw := right_ne_zero_of_mul h0
  have him : (b + a * z⁻¹).im = -(a.re * z.im / normSq z) := by
    simp [Complex.add_im, Complex.mul_im, Complex.inv_im, ha, hb]; ring
  have hF : (z * (b + a * z⁻¹)).im = b.re * z.im := by
    have : z * (b + a * z⁻¹) = a + b * z := by field_simp; ring
    rw [this]; simp [Complex.mul_im, ha, hb]
  have h1 := neg_pi_lt_arg (b + a * z⁻¹)
  have h2 := arg_le_pi (b + a * z⁻¹)
  have h3 := neg_pi_lt_arg z
  have h4 := arg_lt_pi_iff.2 (Complex.mem_slitPlane_iff.1 hz |>.imp (·.le) id)
  have hs : ‖z‖ * ‖b + a * z⁻¹‖ * Real.sin (z.arg + (b + a * z⁻¹).arg) = b.re * z.im := by
    rw [← hF, Real.sin_add, Complex.mul_im]
    have e1 := norm_mul_cos_arg z
    have e2 := norm_mul_sin_arg z
    have e3 := norm_mul_cos_arg (b + a * z⁻¹)
    have e4 := norm_mul_sin_arg (b + a * z⁻¹)
    generalize b + a * z⁻¹ = w at *
    rw [← e1, ← e2, ← e3, ← e4]; ring
  have hp : 0 < ‖z‖ * ‖b + a * z⁻¹‖ := mul_pos (norm_pos_iff.2 hz0) (norm_pos_iff.2 hw)
  have hslit : (b + a * z⁻¹).im ≠ 0 → b + a * z⁻¹ ∈ slitPlane := fun h => Complex.mem_slitPlane_iff.2 (.inr h)
  have hpi := Real.pi_pos
  rcases lt_trichotomy z.im 0 with hi | hi | hi
  · have h5 : z.arg < 0 := arg_neg_iff.2 hi
    rcases lt_trichotomy a.re 0 with ha0 | ha0 | ha0
    · have h6 : (b + a * z⁻¹).im < 0 := by rw [him]; have := div_pos (mul_pos_of_neg_of_neg ha0 hi) hn; linarith
      have h7 : (b + a * z⁻¹).arg < 0 := arg_neg_iff.2 h6
      refine ⟨⟨?_, by linarith⟩, fun _ => hslit h6.ne⟩
      by_contra hcon
      push Not at hcon
      have h8 : 0 ≤ Real.sin (z.arg + (b + a * z⁻¹).arg) := by
        rw [← Real.sin_add_two_pi]; exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      have h9 := mul_nonneg hp.le h8
      have h10 := mul_neg_of_pos_of_neg (hab.resolve_left ha0.not_gt) hi
      linarith
    · have h6 : b + a * z⁻¹ = b := by rw [Complex.ext (show a.re = (0 : ℂ).re from ha0) (show a.im = (0 : ℂ).im from ha)]; simp
      have h7 : b ∈ slitPlane := Complex.mem_slitPlane_iff.2 (.inl (hab.resolve_left (by simp [ha0])))
      have h8 : b.arg = 0 := arg_eq_zero_iff.2 ⟨(hab.resolve_left (by simp [ha0])).le, hb⟩
      rw [h6, h8]
      exact ⟨⟨by linarith, by linarith⟩, fun _ => h7⟩
    · have h6 : 0 < (b + a * z⁻¹).im := by rw [him]; have := div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg ha0 hi) hn; linarith
      have h7 : 0 ≤ (b + a * z⁻¹).arg := arg_nonneg_iff.2 h6.le
      exact ⟨⟨by linarith, by linarith⟩, fun _ => hslit h6.ne'⟩
  · have hz1 : 0 < z.re := (Complex.mem_slitPlane_iff.1 hz).resolve_right (by simp [hi])
    have h5 : z.arg = 0 := arg_eq_zero_iff.2 ⟨hz1.le, hi⟩
    rw [h5, zero_add]
    refine ⟨⟨h1, h2⟩, fun h => ?_⟩
    rw [Complex.mem_slitPlane_iff, Complex.mul_re, Complex.mul_im, hi, zero_mul, zero_mul, sub_zero, add_zero] at h
    exact Complex.mem_slitPlane_iff.2 (h.imp (fun h => (pos_iff_pos_of_mul_pos h).1 hz1) right_ne_zero_of_mul)
  · have h5 : 0 ≤ z.arg := arg_nonneg_iff.2 hi.le
    rcases lt_trichotomy a.re 0 with ha0 | ha0 | ha0
    · have h6 : 0 < (b + a * z⁻¹).im := by rw [him]; have := div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos ha0 hi) hn; linarith
      have h7 : 0 ≤ (b + a * z⁻¹).arg := arg_nonneg_iff.2 h6.le
      refine ⟨⟨by linarith, ?_⟩, fun _ => hslit h6.ne'⟩
      by_contra hcon
      push Not at hcon
      have h8 : Real.sin (z.arg + (b + a * z⁻¹).arg) ≤ 0 := by
        rw [← Real.sin_sub_two_pi]; exact Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith)
      have h9 := mul_nonpos_of_nonneg_of_nonpos hp.le h8
      have h10 := mul_pos (hab.resolve_left ha0.not_gt) hi
      linarith
    · have h6 : b + a * z⁻¹ = b := by rw [Complex.ext (show a.re = (0 : ℂ).re from ha0) (show a.im = (0 : ℂ).im from ha)]; simp
      have h7 : b ∈ slitPlane := Complex.mem_slitPlane_iff.2 (.inl (hab.resolve_left (by simp [ha0])))
      have h8 : b.arg = 0 := arg_eq_zero_iff.2 ⟨(hab.resolve_left (by simp [ha0])).le, hb⟩
      rw [h6, h8]
      exact ⟨⟨by linarith, by linarith⟩, fun _ => h7⟩
    · have h6 : (b + a * z⁻¹).im < 0 := by rw [him]; have := div_pos (mul_pos ha0 hi) hn; linarith
      have h7 : (b + a * z⁻¹).arg < 0 := arg_neg_iff.2 h6
      exact ⟨⟨by linarith, by linarith⟩, fun _ => hslit h6.ne⟩

/-- The numbers with an argument in `[α, β]`, and `0`. -/
def IsInSector (α β : ℝ) (w : ℂ) : Prop :=
  ∃ ρ φ : ℝ, 0 ≤ ρ ∧ α ≤ φ ∧ φ ≤ β ∧ w = ρ * Complex.exp (φ * Complex.I)

/-- A sector of less than a half-plane is closed under addition. -/
theorem IsInSector.add {α β : ℝ} (h : β - α < Real.pi) {w z : ℂ} (hw : IsInSector α β w) (hz : IsInSector α β z) : IsInSector α β (w + z) := by
  wlog hle : hw.choose_spec.choose ≤ hz.choose_spec.choose generalizing w z
  · rw [add_comm]; exact this hz hw (le_of_not_ge hle)
  obtain ⟨h1, h2, h3, h4⟩ := hw.choose_spec.choose_spec
  obtain ⟨g1, g2, g3, g4⟩ := hz.choose_spec.choose_spec
  generalize hw.choose = ρ, hw.choose_spec.choose = φ, hz.choose = σ, hz.choose_spec.choose = ψ at *
  subst h4 g4
  have hpi := Real.pi_pos
  set v : ℂ := ρ + σ * Complex.exp ((ψ - φ : ℝ) * Complex.I) with hv
  have e : (ρ * Complex.exp (φ * Complex.I) + σ * Complex.exp (ψ * Complex.I) : ℂ) = v * Complex.exp (φ * Complex.I) := by
    rw [hv, add_mul, mul_assoc, ← Complex.exp_add]; congr 3; push_cast; ring
  have hE : Complex.exp ((ψ - φ : ℝ) * Complex.I) = (Real.cos (ψ - φ) : ℂ) + Real.sin (ψ - φ) * Complex.I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have him : v.im = σ * Real.sin (ψ - φ) := by
    rw [hv, hE]
    generalize Real.cos (ψ - φ) = c, Real.sin (ψ - φ) = d
    simp
  have hre : v.re = ρ + σ * Real.cos (ψ - φ) := by
    rw [hv, hE]
    generalize Real.cos (ψ - φ) = c, Real.sin (ψ - φ) = d
    simp
  have hδ : 0 ≤ ψ - φ := by linarith
  have hδ' : ψ - φ < Real.pi := by linarith
  have hsin : 0 ≤ Real.sin (ψ - φ) := Real.sin_nonneg_of_nonneg_of_le_pi hδ hδ'.le
  have ha0 : 0 ≤ v.arg := arg_nonneg_iff.2 (him ▸ mul_nonneg g1 hsin)
  have key : v.arg ≤ ψ - φ := by
    by_contra hcon
    push Not at hcon
    have hv0 : v ≠ 0 := fun h => by rw [h, arg_zero] at hcon; linarith
    have h5 : ‖v‖ * Real.sin (v.arg - (ψ - φ)) = -(ρ * Real.sin (ψ - φ)) := by
      have e1 := norm_mul_cos_arg v
      have e2 := norm_mul_sin_arg v
      rw [Real.sin_sub, mul_sub, ← mul_assoc, ← mul_assoc, e1, e2, him, hre]; ring
    have h6 : 0 < Real.sin (v.arg - (ψ - φ)) := by
      rcases hδ.eq_or_lt with h0 | h0
      · have : v.arg = 0 := arg_eq_zero_iff.2 ⟨by rw [hre, ← h0]; simp; linarith, by rw [him, ← h0]; simp⟩
        linarith
      · exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [arg_le_pi v])
    have h7 := mul_pos (norm_pos_iff.2 hv0) h6
    have h8 := mul_nonneg h1 hsin
    linarith
  refine ⟨‖v‖, v.arg + φ, norm_nonneg _, by linarith, by linarith, ?_⟩
  rw [e]
  conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I v]
  rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring

theorem IsInSector.arg_mem {α β : ℝ} {w : ℂ} (h : IsInSector α β w) (hw : w ≠ 0) (hα : -Real.pi < α) (hβ : β < Real.pi) :
    α ≤ w.arg ∧ w.arg ≤ β := by
  obtain ⟨ρ, φ, h1, h2, h3, rfl⟩ := h
  have h0 : ρ ≠ 0 := fun h => hw (by simp [h])
  rw [Complex.exp_mul_I, Complex.arg_mul_cos_add_sin_mul_I (lt_of_le_of_ne h1 (Ne.symm h0)) ⟨by linarith, by linarith⟩]
  exact ⟨h2, h3⟩

/-- A constant `c ≥ 0` lies in the sector between `0` and `D arg x`. -/
theorem isInSector_const {c x : ℂ} (D : ℝ) (hc : 0 ≤ c.re ∧ c.im = 0) : IsInSector (min 0 (D * x.arg)) (max 0 (D * x.arg)) c :=
  ⟨c.re, 0, hc.1, min_le_left _ _, le_max_left _ _, Complex.ext (by simp) (by simp [hc.2])⟩

/-- A term `c x^s` with `c ≥ 0` and `0 ≤ s ≤ D` lies in the sector between `0` and `D arg x`. -/
theorem isInSector_term {c x s : ℂ} {σ D : ℝ} (hx : x ≠ 0) (hc : 0 ≤ c.re ∧ c.im = 0) (hs : s = σ) (h0 : 0 ≤ σ) (h1 : σ ≤ D) :
    IsInSector (min 0 (D * x.arg)) (max 0 (D * x.arg)) (c * x ^ s) := by
  refine ⟨c.re * ‖x‖ ^ σ, σ * x.arg, mul_nonneg hc.1 (Real.rpow_nonneg (norm_nonneg x) σ), ?_, ?_, ?_⟩
  · rcases le_total 0 x.arg with h | h
    · exact (min_le_left _ _).trans (mul_nonneg h0 h)
    · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_right h1 h)
  · rcases le_total 0 x.arg with h | h
    · exact (mul_le_mul_of_nonneg_right h1 h).trans (le_max_right _ _)
    · exact (mul_nonpos_of_nonneg_of_nonpos h0 h).trans (le_max_left _ _)
  · have e : c = (c.re : ℂ) := Complex.ext (by simp) (by simp [hc.2])
    rw [hs, Complex.cpow_def_of_ne_zero hx, Complex.log, add_mul, Complex.exp_add]
    conv_lhs => rw [e]
    have e2 : Complex.exp ((Real.log ‖x‖ : ℂ) * σ) = ((‖x‖ ^ σ : ℝ) : ℂ) := by
      rw [Real.rpow_def_of_pos (norm_pos_iff.2 hx)]; push_cast; ring_nf
    have e3 : (x.arg : ℂ) * Complex.I * σ = ((σ * x.arg : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [e2, e3, Complex.ofReal_mul c.re]; ring

/-- Over ℂ the power `x^r` moves out of a sum with nonnegative coefficients whose exponents lie between `r ≥ -1` and `r + D ≤ 1`, where `D ≤ 1`. -/
theorem powerMovesOut_complex_of_isInSector {x w p r : ℂ} {ρ D : ℝ} (hr : r = ρ) (hx : x ∈ slitPlane) (h1 : -1 ≤ ρ) (h2 : 0 ≤ D) (h3 : D ≤ 1)
    (h4 : ρ + D ≤ 1) (hw : IsInSector (min 0 (D * x.arg)) (max 0 (D * x.arg)) w) (hF : x ^ r * w ∈ slitPlane ∨ x ^ r * w ≠ 0 ∧ ∃ k : ℤ, p = k) :
    (x ∈ slitPlane ∨ x ≠ 0 ∧ ∃ k : ℤ, r * p = k) ∧ (w ∈ slitPlane ∨ w ≠ 0 ∧ ∃ k : ℤ, p = k) ∧ (x ^ r * w) ^ p = x ^ (r * p) * w ^ p := by
  have hpi := Real.pi_pos
  have hθ : |x.arg| < Real.pi := lt_of_le_of_ne (abs_arg_le_pi x) fun h => by
    rcases (abs_eq hpi.le).1 h with h | h
    · exact slitPlane_arg_ne_pi hx h
    · exact (neg_pi_lt_arg x).ne' h
  obtain ⟨g1, g2⟩ := abs_lt.1 hθ
  have hw0 : w ≠ 0 := right_ne_zero_of_mul (hF.elim slitPlane_ne_zero fun h => h.1)
  have key : ∀ q : ℝ, -1 ≤ q → q ≤ 1 → -Real.pi < q * x.arg ∧ q * x.arg < Real.pi := fun q hq hq' => by
    refine abs_lt.1 ?_
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (abs_le.2 ⟨hq, hq'⟩)).trans_lt hθ
  have hD := key D (by linarith) h3
  have hρ := key ρ h1 (by linarith)
  have hs := key (ρ + D) (by linarith) h4
  rw [add_mul] at hs
  obtain ⟨h5, h6⟩ := hw.arg_mem hw0 (lt_min (by linarith) hD.1) (max_lt hpi hD.2)
  refine powerMovesOut_complex_values hr hx (abs_lt.2 hρ) ⟨?_, ?_⟩ (fun _ => mem_slitPlane_iff_arg.2 ⟨fun h => ?_, hw0⟩) hF
  · rcases min_choice 0 (D * x.arg) with h | h <;> rw [h] at h5 <;> linarith
  · rcases max_choice 0 (D * x.arg) with h | h <;> rw [h] at h6 <;> linarith
  · exact absurd (h ▸ h6) (not_le.2 (max_lt hpi hD.2))

/-- Over ℂ the power `x^n` with `-1 ≤ n ≤ 1` moves out of `a + b x^n` for real `a`, `b` that are not both `≤ 0`. -/
theorem powerMovesOut_complex_of_real_binomial {x a b n p : ℂ} {ν : ℝ} (hn : n = ν) (hx : x ∈ slitPlane) (h1 : -1 ≤ ν) (h2 : ν ≤ 1) (ha : a.im = 0)
    (hb : b.im = 0) (hab : 0 < a.re ∨ 0 < b.re)
    (hF : x ^ n * (b + a * x ^ (-n)) ∈ slitPlane ∨ x ^ n * (b + a * x ^ (-n)) ≠ 0 ∧ ∃ k : ℤ, p = k) :
    (x ∈ slitPlane ∨ x ≠ 0 ∧ ∃ k : ℤ, n * p = k) ∧ (b + a * x ^ (-n) ∈ slitPlane ∨ b + a * x ^ (-n) ≠ 0 ∧ ∃ k : ℤ, p = k) ∧
      (x ^ n * (b + a * x ^ (-n))) ^ p = x ^ (n * p) * (b + a * x ^ (-n)) ^ p := by
  have hpi := Real.pi_pos
  have hθ : |x.arg| < Real.pi := lt_of_le_of_ne (abs_arg_le_pi x) fun h => by
    rcases (abs_eq hpi.le).1 h with h | h
    · exact slitPlane_arg_ne_pi hx h
    · exact (neg_pi_lt_arg x).ne' h
  have hν : |ν * x.arg| < Real.pi := by
    rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) (abs_le.2 ⟨h1, h2⟩)).trans_lt hθ
  obtain ⟨h4, h5⟩ := abs_lt.1 hν
  have hx0 := slitPlane_ne_zero hx
  have ha' : (x ^ n).arg = ν * x.arg := by
    have him : (Complex.log x * n).im = ν * x.arg := by
      rw [hn, Complex.mul_im]; simp [Complex.log_im]; ring
    rw [← Complex.log_im, Complex.cpow_def_of_ne_zero hx0, Complex.log_exp (by rw [him]; exact h4) (by rw [him]; exact h5.le), him]
  have hz0 : x ^ n ≠ 0 := by simp [Complex.cpow_eq_zero_iff, hx0]
  have hz : x ^ n ∈ slitPlane := mem_slitPlane_iff_arg.2 ⟨by rw [ha']; exact h5.ne, hz0⟩
  have hF0 : x ^ n * (b + a * x ^ (-n)) ≠ 0 := hF.elim slitPlane_ne_zero fun h => h.1
  have h6 := arg_add_arg_of_real_binomial ha hb hab hz (by rwa [← Complex.cpow_neg])
  rw [← Complex.cpow_neg, ha'] at h6
  exact powerMovesOut_complex_values hn hx hν h6.1 h6.2 hF

/-- The sector between `0` and `D arg x` is less than a half-plane. -/
theorem sector_width_lt {x : ℂ} {D : ℝ} (hx : x ∈ slitPlane) (h2 : 0 ≤ D) (h3 : D ≤ 1) :
    max 0 (D * x.arg) - min 0 (D * x.arg) < Real.pi := by
  have hpi := Real.pi_pos
  have h5 : |x.arg| < Real.pi := lt_of_le_of_ne (abs_arg_le_pi x) fun h => by
    rcases (abs_eq hpi.le).1 h with h | h
    · exact slitPlane_arg_ne_pi hx h
    · exact (neg_pi_lt_arg x).ne' h
  have h6 : |D * x.arg| < Real.pi := by
    rw [abs_mul, abs_of_nonneg h2]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) h3) h5
  rcases le_total 0 (D * x.arg) with h | h
  · rw [max_eq_right h, min_eq_left h, sub_zero, ← abs_of_nonneg h]; exact h6
  · rw [max_eq_left h, min_eq_right h, zero_sub, ← abs_of_nonpos h]; exact h6

theorem powDefined_mul_complex_values {e v q : ℂ} (hc : 0 < e.re ∧ e.im = 0) (h : v ∈ slitPlane ∨ v ≠ 0 ∧ ∃ k : ℤ, q = k) :
    e * v ∈ slitPlane ∨ e * v ≠ 0 ∧ ∃ k : ℤ, q = k := by
  have he : e ≠ 0 := fun h => by simp [h] at hc
  refine h.imp (fun h => ?_) fun h => ⟨mul_ne_zero he h.1, h.2⟩
  rw [Complex.mem_slitPlane_iff, Complex.mul_re, Complex.mul_im, hc.2, zero_mul, zero_mul, sub_zero, add_zero] at *
  exact h.imp (mul_pos hc.1) (mul_ne_zero hc.1.ne')

end Complex

section Order

variable {E : HeadInterpretation ℂ} {u : ℂ}

/-- A complex number that can be compared with `0` is real. -/
theorem im_eq_zero_of_comparable (h : ((FieldInterpretation.complex.withHeadInterpretation E).lt 0 u ∨ u = 0) ∨
    (FieldInterpretation.complex.withHeadInterpretation E).lt u 0 ∨ 0 = u) : u.im = 0 := by
  rcases h with (h | rfl) | h | rfl
  exacts [h.2.1, rfl, h.1, rfl]

theorem exists_real_of_mem_Icc (h1 : (FieldInterpretation.complex.withHeadInterpretation E).lt (-1) u ∨ u = -1)
    (h2 : (FieldInterpretation.complex.withHeadInterpretation E).lt u 1 ∨ 1 = u) : ∃ ν : ℝ, u = ν ∧ -1 ≤ ν ∧ ν ≤ 1 := by
  refine ⟨u.re, Complex.ext rfl ?_, ?_, ?_⟩
  · rcases h1 with h | rfl
    exacts [h.2.1, by simp]
  · rcases h1 with h | rfl
    exacts [by simpa using h.2.2.le, by simp]
  · rcases h2 with h | rfl
    exacts [by simpa using h.2.2.le, by simp]

theorem im_eq_and_re_le_of_ge {v : ℂ} (h : (FieldInterpretation.complex.withHeadInterpretation E).lt u v ∨ v = u) (hu : u.im = 0) :
    v.im = 0 ∧ u.re ≤ v.re := by
  rcases h with h | rfl
  exacts [⟨h.2.1, h.2.2.le⟩, ⟨hu, le_rfl⟩]

/-- The two bounds for real coefficients in the form of the conditions. -/
theorem re_pos_or_re_pos_of_lt {v : ℂ} (h : (FieldInterpretation.complex.withHeadInterpretation E).lt 0 u ∨
    (FieldInterpretation.complex.withHeadInterpretation E).lt 0 v) : 0 < u.re ∨ 0 < v.re :=
  h.imp (fun h => h.2.2) fun h => h.2.2

theorem fourth_power_eq : (1 + 2 * Complex.I) ^ 4 = (3 - 4 * Complex.I) ^ 2 := by
  ring_nf; simp [Complex.I_sq, Complex.I_pow_four, Complex.I_pow_three]; ring_nf

/-- The root of `(1 + 2 i)⁴ = -7 - 24 i` is `3 - 4 i`, not `(1 + 2 i)²`. -/
theorem fourth_power_root_ne : (1 + 2 * Complex.I) ^ 2 ≠ ((1 + 2 * Complex.I) ^ 4) ^ (2 : ℂ)⁻¹ := by
  rw [fourth_power_eq, Complex.sq_cpow_two_inv (by simp)]
  intro h
  have := congrArg Complex.re h
  norm_num [pow_two] at this

theorem eventually_fourth_power_mem_slitPlane : ∀ᶠ v in 𝓝 (1 + 2 * Complex.I), v ^ 4 ∈ Complex.slitPlane ∧ v ≠ 0 := by
  have h1 : ContinuousAt (fun v : ℂ => v ^ 4) (1 + 2 * Complex.I) := by fun_prop
  have h2 : (1 + 2 * Complex.I) ^ 4 ∈ Complex.slitPlane := by
    rw [fourth_power_eq]; exact Complex.mem_slitPlane_iff.2 (.inr (by norm_num [pow_two]))
  have h3 : (1 + 2 * Complex.I) ≠ 0 := fun h => by simpa using congrArg Complex.re h
  exact (h1.eventually (Complex.isOpen_slitPlane.mem_nhds h2)).and (continuousAt_id.eventually_ne h3)

theorem two_inv_ne_int (k : ℤ) : ¬(2 : ℂ)⁻¹ = k := fun h => by
  have h2 : (2 * k : ℂ) = 1 := by rw [← h]; norm_num
  have h3 : 2 * k = 1 := by exact_mod_cast h2
  omega

/-- The root of `i` is not the root of `|i| = 1`. -/
theorem root_I_mul_self : Complex.I ^ (2 : ℂ)⁻¹ * Complex.I ^ (2 : ℂ)⁻¹ = Complex.I := by
  have h : (Complex.I ^ (2 : ℂ)⁻¹) ^ 2 = Complex.I := by simp
  rwa [pow_two] at h

theorem one_ne_root_I : ¬1 = Complex.I ^ (2 : ℂ)⁻¹ := fun h => by
  have h1 := root_I_mul_self
  rw [← h, mul_one] at h1
  simp [Complex.ext_iff] at h1

end Order

section Statements

variable {hs : List HeadSemantics} {r : CalculusRule}

/-- A real rule for `x > 0` from the reduction at each point `t > 0`. -/
theorem holdsForAllExponentsWithHeads_real_of_reductionAt_pos (hsh : r.shape = .antiderivRec) (hex : r.excluded = []) (hcut : r.offCutReal = [.var r.x])
    (hsup : AllHeadsHaveMeaning HeadSemantics.real hs)
    (hleave : ∀ E : HeadInterpretation ℝ, ∀ env : String → ℝ,
      (∀ c ∈ r.conditions, ConditionHoldsWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) env c) →
      ∀ t : ℝ, DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) (Function.update env r.x t) r.body →
      ∃ s : ℝ, 0 < s ∧ ∀ᶠ v in 𝓝 s, DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E)
        (Function.update env r.x v) r.body)
    (h : ∀ E : HeadInterpretation ℝ, ∀ env : String → ℝ,
      (∀ c ∈ r.conditions, ConditionHoldsWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) env c) →
      ∀ t : ℝ, 0 < t → (∀ᶠ v in 𝓝 t, DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E)
        (Function.update env r.x v) r.body) →
      ReductionAt (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) env r.x r.body r.result r.integrals t) :
    r.HoldsForAllExponentsWithHeads hs .real := by
  have hvar : ∀ (E : HeadInterpretation ℝ) (env : String → ℝ) (v : ℝ), (∀ e ∈ [Expr.var r.x],
      DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) (Function.update env r.x v) e ∧
        0 < evalWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) (Function.update env r.x v) e) ↔ 0 < v := by
    intro E env v; simp [DefinedWithPowers, evalWithPowers]
  refine ⟨hsup, fun E _ => ?_⟩
  rw [hcut]
  refine ⟨fun env hc ⟨t, ht⟩ => ?_, ?_⟩
  · obtain ⟨s, h1, h2⟩ := hleave E env hc t ht.self_of_nhds
    refine ⟨s, ?_⟩
    filter_upwards [lt_mem_nhds h1, h2] with v h3 h4
    exact (definedWithPowers_undefinedOnBranchCutsOf_real r.body _).2 ⟨h4, (hvar E env v).2 h3⟩
  simp only [CalculusRule.HoldsAwayFromExcludedPointsWithPowers, CalculusRule.awayFromBranchCuts, hex, CalculusRule.HoldsForIntegrandWithPowers, hsh]
  intro env hc t ht
  have ht' := ht.mono fun v hv => (definedWithPowers_undefinedOnBranchCutsOf_real r.body _).1 hv
  have h1 := h E env hc t ((hvar E env t).1 ht'.self_of_nhds.2) (ht'.mono fun v hv => hv.1)
  rw [evalWithPowers_undefinedOnBranchCutsOf]
  exact h1

/-- A complex rule off the negative real axis from the reduction at each point off it. -/
theorem holdsForAllExponentsWithHeads_complex_of_reductionAt_slitPlane (hsh : r.shape = .antiderivRec) (hex : r.excluded = [])
    (hcut : r.offCutComplex = [.var r.x]) (hsup : AllHeadsHaveMeaning HeadSemantics.complex hs)
    (h : ∀ E : HeadInterpretation ℂ, ∀ env : String → ℂ,
      (∀ c ∈ r.conditions, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env c) →
      ∀ t : ℂ, t ∈ Complex.slitPlane → (∀ᶠ v in 𝓝 t, DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) (Function.update env r.x v) r.body) →
      ReductionAt (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env r.x r.body r.result r.integrals t) :
    r.HoldsForAllExponentsWithHeads hs .complex := by
  refine ⟨hsup, fun E _ => ?_⟩
  rw [hcut]
  refine ⟨branchCutsAreThin_of_hasNonzeroDerivativeNear fun env _ t _ e he => ?_, ?_⟩
  · obtain rfl := List.mem_singleton.1 he
    simpa [DefinedWithPowers, evalWithPowers] using HasNonzeroDerivativeNear.var t
  simp only [CalculusRule.HoldsAwayFromExcludedPointsWithPowers, CalculusRule.awayFromBranchCuts, hex, CalculusRule.HoldsForIntegrandWithPowers, hsh]
  intro env hc t ht
  have ht' := ht.mono fun v hv => (definedWithPowers_undefinedOnBranchCutsOf_complex r.body _).1 hv
  have h0 : t ∈ Complex.slitPlane := by
    simpa [DefinedWithPowers, evalWithPowers] using ht'.self_of_nhds.2
  have h1 := h E env hc t h0 (ht'.mono fun v hv => hv.1)
  rw [evalWithPowers_undefinedOnBranchCutsOf]
  exact h1

/-- A complex rule off the negative real axis is refuted at a point off it. -/
theorem not_holdsForAllExponentsWithHeads_complex_of_not_reductionAt (hsh : r.shape = .antiderivRec) (hex : r.excluded = [])
    (hcut : r.offCutComplex = [.var r.x]) (env : String → ℂ) {t : ℂ} (ht : t ∈ Complex.slitPlane)
    (h : ∀ E : HeadInterpretation ℂ, (∀ c ∈ r.conditions, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) env c) ∧
      (∀ᶠ v in 𝓝 t, DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
        (Function.update env r.x v) r.body) ∧
      ¬ReductionAt (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env r.x r.body r.result r.integrals t) :
    ¬r.HoldsForAllExponentsWithHeads hs .complex := by
  intro hr
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ hr.1
  obtain ⟨h1, h2, h3⟩ := h E
  have h4 := hr.2 E hE
  rw [hcut] at h4
  replace h4 := h4.2
  simp only [CalculusRule.HoldsAwayFromExcludedPointsWithPowers, CalculusRule.awayFromBranchCuts, hex, CalculusRule.HoldsForIntegrandWithPowers, hsh] at h4
  have h5 := h4 env h1 t (by
    filter_upwards [h2, Complex.isOpen_slitPlane.mem_nhds ht] with v h5 h6
    exact (definedWithPowers_undefinedOnBranchCutsOf_complex r.body _).2 ⟨h5, by simpa [DefinedWithPowers, evalWithPowers] using h6⟩)
  rw [evalWithPowers_undefinedOnBranchCutsOf] at h5
  exact h3 h5

/-- Every function of `x` in a rule is the constant `1`. -/
def functionsEqualOne (𝕜 : Type) [Zero 𝕜] [One 𝕜] : HeadInterpretation 𝕜 where
  head _ _ := 0
  headDefined _ _ := False
  bind _ _ _ := 0
  bindDefined _ _ _ := False
  pred _ _ _ := False
  fn _ _ := 1
  fnDefined _ _ := True

/-- A complex rule without heads and without cuts is refuted at one point, for one choice of its functions. -/
theorem not_holdsForAllExponentsWithHeads_nil_complex_of_not_reductionAt (E : HeadInterpretation ℂ) (hsh : r.shape = .antiderivRec) (hex : r.excluded = [])
    (hcut : r.offCutComplex = []) (env : String → ℂ) {t : ℂ}
    (h1 : ∀ c ∈ r.conditions, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env c)
    (h2 : ∀ᶠ v in 𝓝 t, DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) (Function.update env r.x v) r.body)
    (h3 : ¬ReductionAt (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env r.x r.body r.result r.integrals t) :
    ¬r.HoldsForAllExponentsWithHeads [] .complex := by
  intro hr
  have h4 := hr.2 E (by simp [HeadInterpretation.Admits])
  rw [hcut] at h4
  simp only [CalculusRule.HoldsOffBranchCutsWithPowers, CalculusRule.HoldsAwayFromExcludedPointsWithPowers, hex, CalculusRule.HoldsForIntegrandWithPowers, hsh] at h4
  exact h3 (h4 env h1 t h2)

/-- The same over ℝ. -/
theorem not_holdsForAllExponentsWithHeads_nil_real_of_not_reductionAt (E : HeadInterpretation ℝ) (hsh : r.shape = .antiderivRec) (hex : r.excluded = [])
    (hcut : r.offCutReal = []) (env : String → ℝ) {t : ℝ}
    (h1 : ∀ c ∈ r.conditions, ConditionHoldsWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) env c)
    (h2 : ∀ᶠ v in 𝓝 t, DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) (Function.update env r.x v) r.body)
    (h3 : ¬ReductionAt (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) env r.x r.body r.result r.integrals t) :
    ¬r.HoldsForAllExponentsWithHeads [] .real := by
  intro hr
  have h4 := hr.2 E (by simp [HeadInterpretation.Admits])
  rw [hcut] at h4
  simp only [CalculusRule.HoldsOffBranchCutsWithPowers, CalculusRule.HoldsAwayFromExcludedPointsWithPowers, hex, CalculusRule.HoldsForIntegrandWithPowers, hsh] at h4
  exact h3 (h4 env h1 t h2)

end Statements

end OSR.Toolkit
