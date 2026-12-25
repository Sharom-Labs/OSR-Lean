module

public import OSR.Toolkit.BranchCuts
public import OSR.Toolkit.LinearCombination
import OSR.Toolkit.AbsoluteMonomial
import OSR.Toolkit.AddedTerm
import OSR.Toolkit.ExponentialRules
import OSR.Toolkit.PowerWeight

@[expose] public section

/-!
# A quadratic power split into two linear factors

`eventually_pow_div_mul_pow_eq` shows that `Q^p/(U^p V^p)` is constant near a point when `Q` is a constant times `U V`; `eventually_pow_div_mul_abs_pow_eq` is
the version over ℝ with `|U|` and `|V|`. The other lemmas are for the factors `1 - (d + e x)/A`.
-/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- `Q^p/(U^p V^p)` is constant near a point for `Q = K U V`, wherever the three powers have a value. -/
theorem eventually_pow_div_mul_pow_eq {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {Q U V U' V' : 𝕜 → 𝕜} {K p t : 𝕜}
    (hK : K ≠ 0) (h : ∀ᶠ v in 𝓝 t, Q v = K * (U v * V v) ∧ HasStrictDerivAt U (U' v) v ∧ HasStrictDerivAt V (V' v) v ∧
      P.powDefined (Q v) p ∧ P.powDefined (U v) p ∧ P.powDefined (V v) p) (e : 𝕜) :
    ∀ᶠ v in 𝓝 t, P.pow (Q v) p * (e * P.pow (U v) p * P.pow (V v) p)⁻¹ = P.pow (Q t) p * (e * P.pow (U t) p * P.pow (V t) p)⁻¹ := by
  rcases eq_or_ne e 0 with rfl | e0
  · simp
  refine eventually_const_of_hasDerivAt_zero (κ := fun v => P.pow (Q v) p * (e * P.pow (U v) p * P.pow (V v) p)⁻¹) ?_
  filter_upwards [h.eventually_nhds] with v hv
  obtain ⟨hQ, hU, hV, q1, u1, v1⟩ := hv.self_of_nhds
  have q0 := L.pow.ne_zero _ _ q1
  have u0 := L.pow.ne_zero _ _ u1
  have v0 := L.pow.ne_zero _ _ v1
  have hq : HasStrictDerivAt Q (K * (U' v * V v + U v * V' v)) v :=
    ((hU.fun_mul hV).const_mul K).congr_of_eventuallyEq (hv.mono fun w hw => hw.1.symm)
  have e1 := (hasStrictDerivAt_powerExtension_comp L.pow hq q1).hasDerivAt
  have e2 := (hasStrictDerivAt_powerExtension_comp L.pow hU u1).hasDerivAt
  have e3 := (hasStrictDerivAt_powerExtension_comp L.pow hV v1).hasDerivAt
  have u2 := L.alg.ne_zero _ _ u1
  have v2 := L.alg.ne_zero _ _ v1
  refine (e1.fun_mul (((e2.const_mul e).fun_mul e3).fun_inv (mul_ne_zero (mul_ne_zero e0 u2) v2))).congr_deriv ?_
  rw [hQ] at q0 ⊢
  generalize P.pow (U v) p = X at u2 ⊢
  generalize P.pow (V v) p = Y at v2 ⊢
  generalize P.pow (K * (U v * V v)) p = Z
  field_simp
  ring


/-- `eventually_pow_div_mul_pow_eq` with `|U|` and `|V|`. -/
theorem eventually_pow_div_mul_abs_pow_eq (E : HeadInterpretation ℝ) {Q U V U' V' : ℝ → ℝ} {K p t : ℝ}
    (hK : K ≠ 0) (h : ∀ᶠ v in 𝓝 t, Q v = K * (U v * V v) ∧ HasStrictDerivAt U (U' v) v ∧ HasStrictDerivAt V (V' v) v ∧
      (PowerExtension.realWithHeads E).powDefined (Q v) p) (e : ℝ) :
    ∀ᶠ v in 𝓝 t, (PowerExtension.realWithHeads E).powDefined |U v| p ∧ (PowerExtension.realWithHeads E).powDefined |V v| p ∧
      (PowerExtension.realWithHeads E).pow (Q v) p * (e * (PowerExtension.realWithHeads E).pow |U v| p * (PowerExtension.realWithHeads E).pow |V v| p)⁻¹ =
        (PowerExtension.realWithHeads E).pow (Q t) p * (e * (PowerExtension.realWithHeads E).pow |U t| p * (PowerExtension.realWithHeads E).pow |V t| p)⁻¹ := by
  have L := InterpretationLaws.realWithHeads E
  have hn : ∀ᶠ v in 𝓝 t, U v ≠ 0 ∧ V v ≠ 0 := h.mono fun v ⟨h1, _, _, h2⟩ => by
    have := L.pow.ne_zero _ _ h2
    rw [h1] at this
    exact ⟨left_ne_zero_of_mul (right_ne_zero_of_mul this), right_ne_zero_of_mul (right_ne_zero_of_mul this)⟩
  obtain ⟨-, hU, hV, -⟩ := h.self_of_nhds
  obtain ⟨u0, v0⟩ := hn.self_of_nhds
  obtain ⟨s, s0, hs⟩ := exists_ne_zero_eventually_abs_eq_mul hU.hasDerivAt.continuousAt u0
  obtain ⟨r, r0, hr⟩ := exists_ne_zero_eventually_abs_eq_mul hV.hasDerivAt.continuousAt v0
  have key := eventually_pow_div_mul_pow_eq L (Q := Q) (U := fun v => |U v|) (V := fun v => |V v|) (U' := fun v => s * U' v) (V' := fun v => r * V' v)
    (K := K * s⁻¹ * r⁻¹) (p := p) (t := t) (mul_ne_zero (mul_ne_zero hK (inv_ne_zero s0)) (inv_ne_zero r0)) (by
      filter_upwards [h, hn, hs.eventually_nhds, hr.eventually_nhds] with v ⟨h1, h2, h3, h4⟩ ⟨n1, n2⟩ hs hr
      refine ⟨?_, (h2.const_mul s).congr_of_eventuallyEq (hs.mono fun w hw => hw.symm), (h3.const_mul r).congr_of_eventuallyEq (hr.mono fun w hw => hw.symm),
        h4, .inl (abs_pos.2 n1), .inl (abs_pos.2 n2)⟩
      simp only [hs.self_of_nhds, hr.self_of_nhds, h1]
      field_simp) e
  filter_upwards [key, hn] with v hv ⟨n1, n2⟩ using ⟨.inl (abs_pos.2 n1), .inl (abs_pos.2 n2), hv⟩

/-- Two factors `U = 1 - y/A` and `V = 1 - y/B` with `A B < 0` and `U V > 0` are positive. -/
theorem one_sub_div_pos_of_mul_pos {y A B : ℝ} (hAB : A * B < 0) (h : 0 < (1 + -1 * y * A⁻¹) * (1 + -1 * y * B⁻¹)) :
    0 < 1 + -1 * y * A⁻¹ ∧ 0 < 1 + -1 * y * B⁻¹ := by
  have hA : A ≠ 0 := left_ne_zero_of_mul hAB.ne
  have hB : B ≠ 0 := right_ne_zero_of_mul hAB.ne
  refine (pos_and_pos_or_neg_and_neg_of_mul_pos h).resolve_right fun ⟨h1, h2⟩ => ?_
  have e1 : 1 < y * A⁻¹ := by linarith
  have e2 : 1 < y * B⁻¹ := by linarith
  have e3 : 0 < (y * A⁻¹) * (y * B⁻¹) := mul_pos (by linarith) (by linarith)
  have e4 : (y * A⁻¹) * (y * B⁻¹) * (A * B) = y ^ 2 := by field_simp
  nlinarith [sq_nonneg y, mul_neg_of_pos_of_neg e3 hAB]

theorem quadratic_eq_mul_one_sub_div_factors {𝕜 : Type} [Field 𝕜] {l N A B e y Q : 𝕜} (hA : A ≠ 0) (hB : B ≠ 0) (he : e ≠ 0) (h1 : l * (A * B) = N)
    (h2 : l * ((A - y) * (B - y)) = e ^ 2 * Q) : Q = N * (e ^ 2)⁻¹ * ((1 + -1 * y * A⁻¹) * (1 + -1 * y * B⁻¹)) := by
  rw [← h1]
  field_simp
  linear_combination -h2

theorem hasStrictDerivAt_one_sub_linear_div {𝕜 : Type} [NontriviallyNormedField 𝕜] (d e A v : 𝕜) :
    HasStrictDerivAt (fun w => 1 + -1 * (d + e * w) * A⁻¹) (-1 * e * A⁻¹) v :=
  (((((hasStrictDerivAt_id v).const_mul e).const_add d).const_mul (-1)).mul_const A⁻¹ |>.const_add 1).congr_deriv (by simp)

/-- For `Q = l (y - A)(y - B)/e²` with `l < 0 < l A B`, both factors `1 - y/A` and `1 - y/B` are positive where `Q` is. -/
theorem pow_defined_one_sub_div_factors (E : HeadInterpretation ℝ) {l N A B e y Q p : ℝ} (he : e ≠ 0) (h1 : l * (A * B) = N)
    (hQ : Q = N * (e ^ 2)⁻¹ * ((1 + -1 * y * A⁻¹) * (1 + -1 * y * B⁻¹))) (hl : (∃ n : ℤ, p = n) ∨ l < 0) (hN : (∃ n : ℤ, p = n) ∨ 0 < N)
    (hd : (PowerExtension.realWithHeads E).powDefined Q p) :
    (PowerExtension.realWithHeads E).powDefined (1 + -1 * y * A⁻¹) p ∧ (PowerExtension.realWithHeads E).powDefined (1 + -1 * y * B⁻¹) p := by
  have L := InterpretationLaws.realWithHeads E
  have Q0 := L.pow.ne_zero _ _ hd
  have hi : (∃ n : ℤ, p = n) → (PowerExtension.realWithHeads E).powDefined (1 + -1 * y * A⁻¹) p ∧ (PowerExtension.realWithHeads E).powDefined (1 + -1 * y * B⁻¹) p := by
    rintro ⟨n, rfl⟩
    rw [hQ] at Q0
    exact ⟨L.pow.int_defined _ n (left_ne_zero_of_mul (right_ne_zero_of_mul Q0)), L.pow.int_defined _ n (right_ne_zero_of_mul (right_ne_zero_of_mul Q0))⟩
  rcases hl with hl | hl
  · exact hi hl
  rcases hN with hN | hN
  · exact hi hN
  rcases hd with hd | ⟨_, n, hn⟩
  · have hAB : A * B < 0 := by
      by_contra h
      nlinarith [mul_nonneg (neg_nonneg.2 hl.le) (not_lt.1 h)]
    have hUV : 0 < (1 + -1 * y * A⁻¹) * (1 + -1 * y * B⁻¹) := by
      rw [hQ] at hd
      exact pos_of_mul_pos_right hd (by positivity)
    exact ⟨.inl (one_sub_div_pos_of_mul_pos hAB hUV).1, .inl (one_sub_div_pos_of_mul_pos hAB hUV).2⟩
  · exact hi ⟨n, hn⟩

theorem hasNonzeroDerivativeNear_one_sub_linear_div {t d e A : ℂ} (he : e ≠ 0) (hA : A ≠ 0) : HasNonzeroDerivativeNear t fun v => 1 + -1 * (d + e * v) * A⁻¹ :=
  hasNonzeroDerivativeNear_of_hasDerivAt (f' := fun _ => -1 * e * A⁻¹) (fun v => (hasStrictDerivAt_one_sub_linear_div d e A v).hasDerivAt)
    (.of_forall fun _ => mul_ne_zero (mul_ne_zero (by norm_num) he) (inv_ne_zero hA))

end OSR.Toolkit
