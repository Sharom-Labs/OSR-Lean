module

public import OSR.Toolkit.BranchCuts
public import OSR.Toolkit.LinearCombination
import OSR.Toolkit.AbsoluteMonomial
import OSR.Toolkit.EllipticPiComplex
import OSR.Toolkit.ExponentialRules
import OSR.Toolkit.InverseTangentSubstitution
import OSR.Toolkit.PowerWeight

@[expose] public section

/-!
# The substitution `y = 1/(d + e x)`

A quadratic is `l e⁻² y⁻² (1 - A y) (1 - B y)`. `reciprocal_power_ratio` shows that the factor in front of the new integral is constant
near a point, `reciprocal_power_ratio_abs` is the version over ℝ with absolute values, and `termIsDefined_and_mem_slitPlane_of_undefinedOnBranchCutsOf_triple` reads three cuts.
-/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- `y^(2p) Q^p/(e U^p V^p)` is constant near a point for `Q y² = K U V`, wherever the powers have a value. -/
theorem reciprocal_power_ratio {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {Q U V y Q' U' V' y' : 𝕜 → 𝕜} {K p t : 𝕜}
    (hK : K ≠ 0) (h : ∀ᶠ v in 𝓝 t, Q v * y v ^ 2 = K * (U v * V v) ∧ HasStrictDerivAt Q (Q' v) v ∧ HasStrictDerivAt y (y' v) v ∧
      HasStrictDerivAt U (U' v) v ∧ HasStrictDerivAt V (V' v) v ∧
      P.powDefined (y v) (2 * p) ∧ P.powDefined (Q v) p ∧ P.powDefined (U v) p ∧ P.powDefined (V v) p) {e : 𝕜} (e0 : e ≠ 0) :
    ∀ᶠ v in 𝓝 t, P.pow (y v) (2 * p) * P.pow (Q v) p * (e * P.pow (U v) p * P.pow (V v) p)⁻¹ =
      P.pow (y t) (2 * p) * P.pow (Q t) p * (e * P.pow (U t) p * P.pow (V t) p)⁻¹ := by
  refine eventually_const_of_hasDerivAt_zero (κ := fun v => P.pow (y v) (2 * p) * P.pow (Q v) p * (e * P.pow (U v) p * P.pow (V v) p)⁻¹) ?_
  filter_upwards [h.eventually_nhds] with v hv
  obtain ⟨hQ, dQ, dy, dU, dV, y1, q1, u1, v1⟩ := hv.self_of_nhds
  have q0 := L.pow.ne_zero _ _ q1
  have y0 := L.pow.ne_zero _ _ y1
  have u0 := L.pow.ne_zero _ _ u1
  have v0 := L.pow.ne_zero _ _ v1
  have hs : Q' v * y v ^ 2 + Q v * (2 * y v * y' v) = K * (U' v * V v + U v * V' v) := by
    have h1 := (dQ.fun_mul (dy.fun_pow 2)).hasDerivAt
    have h2 := ((dU.fun_mul dV).const_mul K).hasDerivAt
    have h3 := h1.unique (h2.congr_of_eventuallyEq (hv.mono fun w hw => hw.1))
    rw [← h3]; simp
  have e1 := (hasStrictDerivAt_powerExtension_comp L.pow dQ q1).hasDerivAt
  have e2 := (hasStrictDerivAt_powerExtension_comp L.pow dU u1).hasDerivAt
  have e3 := (hasStrictDerivAt_powerExtension_comp L.pow dV v1).hasDerivAt
  have e4 := (hasStrictDerivAt_powerExtension_comp L.pow dy y1).hasDerivAt
  have u2 := L.alg.ne_zero _ _ u1
  have v2 := L.alg.ne_zero _ _ v1
  refine ((e4.fun_mul e1).fun_mul (((e2.const_mul e).fun_mul e3).fun_inv (mul_ne_zero (mul_ne_zero e0 u2) v2))).congr_deriv ?_
  have key : 2 * y' v * (y v)⁻¹ + Q' v * (Q v)⁻¹ = U' v * (U v)⁻¹ + V' v * (V v)⁻¹ := by
    have a1 : 2 * y' v * (y v)⁻¹ + Q' v * (Q v)⁻¹ = (Q' v * y v ^ 2 + Q v * (2 * y v * y' v)) * (Q v * y v ^ 2)⁻¹ := by field_simp; ring
    rw [a1, hs, hQ]; field_simp
  generalize P.pow (U v) p = X at u2 ⊢
  generalize P.pow (V v) p = Y at v2 ⊢
  generalize P.pow (Q v) p = Z
  generalize P.pow (y v) (2 * p) = W
  trans p * W * Z * (e * X * Y)⁻¹ * ((2 * y' v * (y v)⁻¹ + Q' v * (Q v)⁻¹) - (U' v * (U v)⁻¹ + V' v * (V v)⁻¹))
  · field_simp; ring
  · rw [key, sub_self, mul_zero]

theorem quadratic_mul_inv_sq_eq_reciprocal_factors {𝕜 : Type} [Field 𝕜] {l A B e w Q : 𝕜} (he : e ≠ 0) (hw : w ≠ 0)
    (h2 : l * ((A - w) * (B - w)) = e ^ 2 * Q) :
    Q * w⁻¹ ^ 2 = l * (e ^ 2)⁻¹ * ((1 + -1 * A * w⁻¹) * (1 + -1 * B * w⁻¹)) := by
  field_simp
  linear_combination -h2

theorem hasStrictDerivAt_inv_linear {𝕜 : Type} [NontriviallyNormedField 𝕜] (d e v : 𝕜) (h : d + e * v ≠ 0) :
    HasStrictDerivAt (fun w => (d + e * w)⁻¹) (-e * (d + e * v)⁻¹ ^ 2) v := by
  have h1 : HasStrictDerivAt (fun w => d + e * w) e v := (((hasStrictDerivAt_id v).const_mul e).const_add d).congr_deriv (by simp)
  have h2 : HasStrictDerivAt (fun w => (d + e * w)⁻¹) (-((d + e * v) ^ 2)⁻¹ * e) v := (hasStrictDerivAt_inv h).comp v h1
  exact h2.congr_deriv (by field_simp)

theorem hasStrictDerivAt_one_sub_mul_inv_linear {𝕜 : Type} [NontriviallyNormedField 𝕜] (A d e v : 𝕜) (h : d + e * v ≠ 0) :
    HasStrictDerivAt (fun w => 1 + -1 * A * (d + e * w)⁻¹) (-1 * A * (-e * (d + e * v)⁻¹ ^ 2)) v :=
  ((hasStrictDerivAt_inv_linear d e v h).const_mul (-1 * A)).const_add 1

/-- For `Q = l (w - A)(w - B)/e²` with `l > 0 > A B`, both factors `1 - A/w` and `1 - B/w` are positive where `Q` is. -/
theorem reciprocal_factors_defined (E : HeadInterpretation ℝ) {l A B e y Q p : ℝ} (y0 : y ≠ 0) (e0 : e ≠ 0)
    (hQ : Q * y ^ 2 = l * (e ^ 2)⁻¹ * ((1 + -1 * A * y) * (1 + -1 * B * y))) (hl : (∃ n : ℤ, p = n) ∨ 0 < l)
    (hN : (∃ n : ℤ, p = n) ∨ l * (A * B) < 0) (hd : (PowerExtension.realWithHeads E).powDefined Q p) :
    (PowerExtension.realWithHeads E).powDefined (1 + -1 * A * y) p ∧ (PowerExtension.realWithHeads E).powDefined (1 + -1 * B * y) p := by
  have L := InterpretationLaws.realWithHeads E
  have Q0 := L.pow.ne_zero _ _ hd
  have hi : (∃ n : ℤ, p = n) → (PowerExtension.realWithHeads E).powDefined (1 + -1 * A * y) p ∧ (PowerExtension.realWithHeads E).powDefined (1 + -1 * B * y) p := by
    rintro ⟨n, rfl⟩
    have h0 : Q * y ^ 2 ≠ 0 := mul_ne_zero Q0 (pow_ne_zero 2 y0)
    rw [hQ] at h0
    exact ⟨L.pow.int_defined _ n (left_ne_zero_of_mul (right_ne_zero_of_mul h0)), L.pow.int_defined _ n (right_ne_zero_of_mul (right_ne_zero_of_mul h0))⟩
  rcases hl with hl | hl
  · exact hi hl
  rcases hN with hN | hN
  · exact hi hN
  rcases hd with hd | ⟨_, n, hn⟩
  · have hAB : A * B < 0 := by
      by_contra h
      nlinarith [mul_nonneg hl.le (not_lt.1 h)]
    have hUV : 0 < (1 + -1 * A * y) * (1 + -1 * B * y) := by
      have h1 : 0 < Q * y ^ 2 := mul_pos hd (by positivity)
      rw [hQ] at h1
      exact pos_of_mul_pos_right h1 (by positivity)
    have := (pos_and_pos_or_neg_and_neg_of_mul_pos hUV).resolve_right fun ⟨h1, h2⟩ => by
      have e1 : 1 < A * y := by linarith
      have e2 : 1 < B * y := by linarith
      nlinarith [mul_pos (sub_pos.2 e1) (sub_pos.2 e2), mul_nonneg (neg_nonneg.2 hAB.le) (sq_nonneg y)]
    exact ⟨.inl this.1, .inl this.2⟩
  · exact hi ⟨n, hn⟩

/-- `w^m = y^(2p) y^(-m-2p-2) y²` for `y = 1/w` and an integer `m`. -/
theorem reciprocal_powers {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {w p r : 𝕜} {m : ℤ} (w0 : w ≠ 0)
    (h : P.powDefined w⁻¹ (2 * p)) (hr : r = -m - 2 * p - 2) :
    P.powDefined w⁻¹ r ∧ P.pow w⁻¹ (2 * p) * P.pow w⁻¹ r * w⁻¹ ^ 2 = P.pow w (m : 𝕜) := by
  have y0 : w⁻¹ ≠ 0 := by simpa using w0
  obtain ⟨h1, h2⟩ := L.alg.mul_int _ _ (-1) h
  have h3 := L.pow.defined_of_eq_add_int (q := r) (-m - 2) h1 (by push_cast; rw [hr]; ring)
  refine ⟨h3, ?_⟩
  rw [L.pow.pow_eq_pow_mul_zpow (p := 2 * p * ((-1 : ℤ) : 𝕜)) (q := r) (-m - 2) y0 (by push_cast; rw [hr]; ring), h2, L.pow.pow_int]
  have W0 := L.alg.ne_zero _ _ h
  generalize P.pow w⁻¹ (2 * p) = Z at W0 ⊢
  rw [zpow_neg_one, ← mul_assoc, mul_inv_cancel₀ W0, one_mul, ← zpow_natCast, ← zpow_add₀ (inv_ne_zero w0), inv_zpow', Nat.cast_ofNat]
  congr 1; ring

/-- `reciprocal_powers` with the power in the denominator. -/
theorem reciprocal_powers_inv {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {w p r : 𝕜} {m : ℤ} (w0 : w ≠ 0)
    (h : P.powDefined w⁻¹ (2 * p)) (hr : r = m + 2 * p + 2) :
    P.powDefined w⁻¹ r ∧ P.pow w⁻¹ (2 * p) * (P.pow w⁻¹ r)⁻¹ * w⁻¹ ^ 2 = P.pow w (m : 𝕜) := by
  have y0 : w⁻¹ ≠ 0 := by simpa using w0
  refine ⟨L.pow.defined_of_eq_add_int (m + 2) h (by push_cast; rw [hr]; ring), ?_⟩
  rw [L.pow.pow_eq_pow_mul_zpow (p := 2 * p) (q := r) (m + 2) y0 (by push_cast; rw [hr]; ring), L.pow.pow_int]
  have W0 := L.alg.ne_zero _ _ h
  generalize P.pow w⁻¹ (2 * p) = Z at W0 ⊢
  rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ W0, one_mul, ← zpow_neg, ← zpow_natCast, ← zpow_add₀ y0, inv_zpow', Nat.cast_ofNat]
  congr 1; ring

/-- `y^(2p) Q^p/(e |U|^p |V|^p)` with `|y|` for `y`. -/
theorem reciprocal_power_ratio_abs (E : HeadInterpretation ℝ) {Q U V y Q' U' V' y' : ℝ → ℝ} {K p t : ℝ}
    (hK : K ≠ 0) (h : ∀ᶠ v in 𝓝 t, Q v * y v ^ 2 = K * (U v * V v) ∧ HasStrictDerivAt Q (Q' v) v ∧ HasStrictDerivAt y (y' v) v ∧
      HasStrictDerivAt U (U' v) v ∧ HasStrictDerivAt V (V' v) v ∧ y v ≠ 0 ∧ (PowerExtension.realWithHeads E).powDefined (Q v) p) {e : ℝ} (e0 : e ≠ 0) :
    ∀ᶠ v in 𝓝 t, (PowerExtension.realWithHeads E).powDefined |U v| p ∧ (PowerExtension.realWithHeads E).powDefined |V v| p ∧
      (PowerExtension.realWithHeads E).pow |y v| (2 * p) * (PowerExtension.realWithHeads E).pow (Q v) p *
          (e * (PowerExtension.realWithHeads E).pow |U v| p * (PowerExtension.realWithHeads E).pow |V v| p)⁻¹ =
        (PowerExtension.realWithHeads E).pow |y t| (2 * p) * (PowerExtension.realWithHeads E).pow (Q t) p *
          (e * (PowerExtension.realWithHeads E).pow |U t| p * (PowerExtension.realWithHeads E).pow |V t| p)⁻¹ := by
  have L := InterpretationLaws.realWithHeads E
  have hn : ∀ᶠ v in 𝓝 t, U v ≠ 0 ∧ V v ≠ 0 := h.mono fun v ⟨h1, _, _, _, _, h2, h3⟩ => by
    have := mul_ne_zero (L.pow.ne_zero _ _ h3) (pow_ne_zero 2 h2)
    rw [h1] at this
    exact ⟨left_ne_zero_of_mul (right_ne_zero_of_mul this), right_ne_zero_of_mul (right_ne_zero_of_mul this)⟩
  obtain ⟨-, -, hy, hU, hV, y0, -⟩ := h.self_of_nhds
  obtain ⟨u0, v0⟩ := hn.self_of_nhds
  obtain ⟨s, s0, hs⟩ := exists_ne_zero_eventually_abs_eq_mul hU.hasDerivAt.continuousAt u0
  obtain ⟨r, r0, hr⟩ := exists_ne_zero_eventually_abs_eq_mul hV.hasDerivAt.continuousAt v0
  obtain ⟨q, q0, hq⟩ := exists_ne_zero_eventually_abs_eq_mul hy.hasDerivAt.continuousAt y0
  have key := reciprocal_power_ratio L (Q := Q) (U := fun v => |U v|) (V := fun v => |V v|) (y := fun v => |y v|) (U' := fun v => s * U' v)
    (V' := fun v => r * V' v) (y' := fun v => q * y' v) (Q' := Q') (K := K * s⁻¹ * r⁻¹) (p := p) (t := t)
    (mul_ne_zero (mul_ne_zero hK (inv_ne_zero s0)) (inv_ne_zero r0)) (by
      filter_upwards [h, hn, hs.eventually_nhds, hr.eventually_nhds, hq.eventually_nhds] with v ⟨h1, h2, h3, h4, h5, h6, h7⟩ ⟨n1, n2⟩ hs hr hq
      refine ⟨?_, h2, (h3.const_mul q).congr_of_eventuallyEq (hq.mono fun w hw => hw.symm),
        (h4.const_mul s).congr_of_eventuallyEq (hs.mono fun w hw => hw.symm), (h5.const_mul r).congr_of_eventuallyEq (hr.mono fun w hw => hw.symm),
        .inl (abs_pos.2 h6), h7, .inl (abs_pos.2 n1), .inl (abs_pos.2 n2)⟩
      simp only [hs.self_of_nhds, hr.self_of_nhds, sq_abs, h1]
      field_simp) e0
  filter_upwards [key, hn] with v hv ⟨n1, n2⟩ using ⟨.inl (abs_pos.2 n1), .inl (abs_pos.2 n2), hv⟩

/-- The powers of `y = 1/w` and `|y|` in the two forms of the new integrand. -/
theorem reciprocal_powers_abs (E : HeadInterpretation ℝ) {w p : ℝ} {m : ℤ} (w0 : w ≠ 0) :
    ((PowerExtension.realWithHeads E).powDefined w⁻¹ (m + 2) ∧ (PowerExtension.realWithHeads E).pow w⁻¹ (m + 2) ≠ 0 ∧
      (PowerExtension.realWithHeads E).pow |w⁻¹| (2 * p) * ((PowerExtension.realWithHeads E).pow w⁻¹ (m + 2) * (PowerExtension.realWithHeads E).pow |w⁻¹| (2 * p))⁻¹ * w⁻¹ ^ 2 =
        (PowerExtension.realWithHeads E).pow w m) ∧
    ((PowerExtension.realWithHeads E).powDefined w⁻¹ (-1 * m + -2) ∧ (PowerExtension.realWithHeads E).pow |w⁻¹| (2 * p) *
      ((PowerExtension.realWithHeads E).pow w⁻¹ (-1 * m + -2) * (PowerExtension.realWithHeads E).pow |w⁻¹| (-1 * (2 * p))) * w⁻¹ ^ 2 = (PowerExtension.realWithHeads E).pow w m) := by
  have L := InterpretationLaws.realWithHeads E
  have y0 : w⁻¹ ≠ 0 := by simpa using w0
  have h : (PowerExtension.realWithHeads E).powDefined |w⁻¹| (2 * p) := .inl (abs_pos.2 y0)
  have W0 := L.alg.ne_zero _ _ h
  have h2 := (L.alg.mul_int _ _ (-1) h).2
  rw [show 2 * p * ((-1 : ℤ) : ℝ) = -1 * (2 * p) by push_cast; ring] at h2
  have a1 : (m : ℝ) + 2 = ((m + 2 : ℤ) : ℝ) := by push_cast; ring
  have a2 : -1 * (m : ℝ) + -2 = ((-m - 2 : ℤ) : ℝ) := by push_cast; ring
  rw [h2, a1, a2]
  simp only [L.pow.pow_int]
  generalize (PowerExtension.realWithHeads E).pow |w⁻¹| (2 * p) = Z at W0 ⊢
  refine ⟨⟨L.pow.int_defined _ _ y0, zpow_ne_zero _ y0, ?_⟩, L.pow.int_defined _ _ y0, ?_⟩
  · rw [mul_inv, mul_left_comm, mul_inv_cancel₀ W0, mul_one, ← zpow_neg, ← zpow_natCast, ← zpow_add₀ y0, inv_zpow', Nat.cast_ofNat]
    congr 1; ring
  · rw [zpow_neg_one, mul_left_comm, mul_inv_cancel₀ W0, mul_one, ← zpow_natCast, ← zpow_add₀ y0, inv_zpow', Nat.cast_ofNat]
    congr 1; ring

theorem HasNonzeroDerivativeNear.of_eventuallyEq {t : ℂ} {f g : ℂ → ℂ} (h : HasNonzeroDerivativeNear t g) (e : ∀ᶠ v in 𝓝 t, f v = g v) : HasNonzeroDerivativeNear t f :=
  ⟨h.choose, (h.choose_spec.and (e.eventually_nhds.filter_mono nhdsWithin_le_nhds)).mono fun _ ⟨h1, h2⟩ => ⟨h1.1.congr_of_eventuallyEq h2, h1.2⟩⟩

theorem hasNonzeroDerivativeNear_or_mem_slitPlane_reciprocal_factor {t d e A : ℂ} (he : e ≠ 0) (h : ∀ᶠ v in 𝓝 t, d + e * v ≠ 0) :
    (HasNonzeroDerivativeNear t fun v => 1 + -1 * A * (d + e * v)⁻¹) ∨ ∀ᶠ v in 𝓝 t, 1 + -1 * A * (d + e * v)⁻¹ ∈ Complex.slitPlane := by
  rcases eq_or_ne A 0 with rfl | hA
  · exact .inr (.of_forall fun v => by simp)
  · exact .inl ⟨_, (h.filter_mono nhdsWithin_le_nhds).mono fun v hv => ⟨(hasStrictDerivAt_one_sub_mul_inv_linear A d e v hv).hasDerivAt,
      mul_ne_zero (mul_ne_zero (by norm_num) hA) (mul_ne_zero (neg_ne_zero.2 he) (pow_ne_zero 2 (by simpa using hv)))⟩⟩

theorem hasNonzeroDerivativeNear_reciprocal_linear {t d e : ℂ} (he : e ≠ 0) (h : ∀ᶠ v in 𝓝 t, d + e * v ≠ 0) : HasNonzeroDerivativeNear t fun v => (d + e * v)⁻¹ :=
  ⟨_, (h.filter_mono nhdsWithin_le_nhds).mono fun v hv => ⟨(hasStrictDerivAt_inv_linear d e v hv).hasDerivAt,
    mul_ne_zero (neg_ne_zero.2 he) (pow_ne_zero 2 (by simpa using hv))⟩⟩

/-- `branchCutsAreThin_of_hasNonzeroDerivativeNear_or_mem_slitPlane` with the values as the rules read them. -/
theorem branchCutsAreThin_of_varying_or_slitPlane_bases {E : HeadInterpretation ℂ} {cs : List Condition} {F : Expr} {es : List Expr}
    (h : ∀ env : String → ℂ, AllConditionsHold (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env cs → ∀ t : ℂ,
      (∀ᶠ v in 𝓝 t, TermIsDefined (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) (Function.update env "x" v) F) → ∀ e ∈ es,
        (∀ᶠ v in 𝓝 t, TermIsDefined (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) (Function.update env "x" v) e) ∧
        ((HasNonzeroDerivativeNear t fun v => exprValue (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) (Function.update env "x" v) e) ∨
          ∀ᶠ v in 𝓝 t, exprValue (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) (Function.update env "x" v) e ∈ Complex.slitPlane)) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x" cs F es := by
  have L := InterpretationLaws.complexWithHeads E
  refine branchCutsAreThin_of_hasNonzeroDerivativeNear_or_mem_slitPlane fun env hc t hF e he => ?_
  obtain ⟨h1, h2⟩ := h env (L.allConditionsHold_of_conditions hc) t (hF.mono fun v hv => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hv) e he
  simp only [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
  exact ⟨h1.mono fun v hv => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hv, h2⟩

/-- `termIsDefined_and_mem_slitPlane_of_undefinedOnBranchCutsOf` for three cuts. -/
theorem termIsDefined_and_mem_slitPlane_of_undefinedOnBranchCutsOf_triple (E : HeadInterpretation ℂ) (F e₁ e₂ e₃ : Expr) (ρ : String → ℂ)
    (h : DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) ρ (undefinedOnBranchCutsOf F [e₁, e₂, e₃])) :
    TermIsDefined (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) ρ F ∧
      exprValue (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) ρ e₁ ∈ Complex.slitPlane ∧
      exprValue (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) ρ e₂ ∈ Complex.slitPlane ∧
      exprValue (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) ρ e₃ ∈ Complex.slitPlane := by
  have L := InterpretationLaws.complexWithHeads E
  obtain ⟨h1, h2⟩ := (definedWithPowers_undefinedOnBranchCutsOf_complex F [e₁, e₂, e₃]).1 h
  exact ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h1, (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1 ▸ (h2 e₁ (by simp)).2, (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1 ▸ (h2 e₂ (by simp)).2, (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1 ▸ (h2 e₃ (by simp)).2⟩

end OSR.Toolkit
