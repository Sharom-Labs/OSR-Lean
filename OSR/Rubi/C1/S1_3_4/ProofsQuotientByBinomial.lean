module

public import OSR.Rubi.C1.S1_3_4.Stated
public import OSR.Toolkit.FlatSubstitution
public import OSR.Toolkit.ExcludedPoints
public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.ExponentialRules
public import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-!
# Rubi section 1.3.4: substitution of a quotient by a binomial

Rules with `y = x^(m + 1)/(α + β x^n)`.
-/

namespace OSR.Rubi.S1_3_4

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rule13_isolated {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) :
    ExcludedIsolatedF I P "x" rule13.conditions rule13.body rule13.excluded := by
  refine L.isolated fun env hc t hF => ?_
  simp only [rule13] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "A" = A, env "B" = B, env "n" = n, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n2" = n2 at hc hF ⊢
  obtain ⟨rfl, h1, h2, s0, A0, B0, n0⟩ := hc
  have hn : ∀ᶠ v in 𝓝 t, P.powDefined v n := hF.mono fun v hv => hv.1
  have h3 := hn.self_of_nhds
  have t0 := L.pow.ne_zero _ _ h3
  have hd : HasDerivAt (fun v => A * (n + -1 * 1) + -1 * B * P.pow v n) (-1 * B * (n * P.pow t n * 1 / t)) t :=
    (((strict_pow L.pow (hasStrictDerivAt_id t) h3).const_mul (-1 * B)).const_add (A * (n + -1 * 1))).hasDerivAt
  have h4 := eventually_ne_zero_of_hasDerivAt hd fun _ => mul_ne_zero (mul_ne_zero (by norm_num) B0)
    (div_ne_zero (mul_ne_zero (mul_ne_zero n0 (L.alg.ne_zero _ _ h3)) one_ne_zero) t0)
  filter_upwards [h4, hn.filter_mono nhdsWithin_le_nhds] with v h5 h6
  exact ⟨h6, h5⟩

theorem rule13_subst {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) :
    AntiderivSubstHoldsF I P "x" rule13.conditions (away rule13.body rule13.excluded) rule13.result rule13.integrals rule13.substs := by
  refine L.subst_flat (F := rule13.body) (fun ρ => ∀ e ∈ rule13.excluded, val I P ρ e ≠ 0) (by decide) (fun ρ h => ?_) (fun ρ => ?_)
    fun env hc t hF => ?_
  · obtain ⟨h1, h2⟩ := (definedF_away _ _ _ _ _).1 h
    exact ⟨(L.read _ _).2.1 h1, fun e he => (L.read _ _).1 ▸ (h2 e he).2⟩
  · rw [evalF_away]; exact (L.read _ _).1
  simp only [rule13, List.mem_singleton, forall_eq] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "A" = A, env "B" = B, env "n" = n, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n2" = n2 at hc hF ⊢
  obtain ⟨rfl, h1, h2, s0, A0, B0, n0⟩ := hc
  have hN := hF.self_of_nhds
  obtain ⟨⟨h3, ⟨-, h4⟩, D0⟩, E0⟩ := hN
  have t0 := L.pow.ne_zero _ _ h3
  have h5 : A * (n + -1 * 1) * c + 2 * a * B = 0 :=
    (mul_eq_zero.1 (show B * (A * (n + -1 * 1) * c + 2 * a * B) = 0 by linear_combination A * (n + -1 * 1) * h2 + 2 * h1)).resolve_left B0
  have e3 : P.pow t (2 * n) = P.pow t n ^ 2 := by
    rw [show 2 * n = n + n by ring, (L.alg.add _ _ _ h3 h3).2, sq]
  have hp1 : ∀ {p v : 𝕜}, P.powDefined v p → HasStrictDerivAt (fun w => P.pow w p) (p * P.pow v p * 1 / v) v :=
    fun h => strict_pow L.pow (hasStrictDerivAt_id _) h
  have hE : HasStrictDerivAt (fun w => A * (n + -1 * 1) + -1 * B * P.pow w n) (-1 * B * (n * P.pow t n * 1 / t)) t :=
    ((hp1 h3).const_mul (-1 * B)).const_add (A * (n + -1 * 1))
  have hd : HasDerivAt (fun w => w * (A * (n + -1 * 1) + -1 * B * P.pow w n)⁻¹)
      ((n + -1 * 1) * (A + B * P.pow t n) * ((A * (n + -1 * 1) + -1 * B * P.pow t n) ^ 2)⁻¹) t := by
    refine ((hasStrictDerivAt_id t).hasDerivAt.fun_mul (hE.hasDerivAt.fun_inv E0)).congr_deriv ?_
    simp only [id]
    generalize P.pow t n = T at E0 ⊢
    field_simp
    ring
  rw [e3] at D0 ⊢
  have key : a + A ^ 2 * b * (n + -1 * 1) ^ 2 * (t * (A * (n + -1 * 1) + -1 * B * P.pow t n)⁻¹) ^ 2 =
      A ^ 2 * (n + -1 * 1) ^ 2 * (a + b * t ^ 2 + c * P.pow t n + d * P.pow t n ^ 2) * ((A * (n + -1 * 1) + -1 * B * P.pow t n) ^ 2)⁻¹ := by
    generalize P.pow t n = T at E0 ⊢
    have e4 : a * (A * (n + -1 * 1) + -1 * B * T) ^ 2 + A ^ 2 * b * (n + -1 * 1) ^ 2 * t ^ 2 =
        A ^ 2 * (n + -1 * 1) ^ 2 * (a + b * t ^ 2 + c * T + d * T ^ 2) := by
      linear_combination T ^ 2 * h1 - A * (n + -1 * 1) * T * h5
    generalize A * (n + -1 * 1) + -1 * B * T = E at E0 e4 ⊢
    rw [← e4]
    field_simp
  have k0 : a + A ^ 2 * b * (n + -1 * 1) ^ 2 * (t * (A * (n + -1 * 1) + -1 * B * P.pow t n)⁻¹) ^ 2 ≠ 0 := by
    rw [key]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 A0) (pow_ne_zero 2 s0)) D0) (inv_ne_zero (pow_ne_zero 2 E0))
  refine ⟨A ^ 2 * (n + -1 * 1), _, hF.mono fun v hv => ⟨⟨hv.1.1, hv.2⟩, rfl⟩, hd, ?_, ?_⟩
  · exact (show Continuous fun u : 𝕜 => a + A ^ 2 * b * (n + -1 * 1) ^ 2 * u ^ 2 by fun_prop).continuousAt.eventually_ne k0
  · rw [key]
    generalize a + b * t ^ 2 + c * P.pow t n + d * P.pow t n ^ 2 = D at D0 ⊢
    generalize A * (n + -1 * 1) + -1 * B * P.pow t n = E at E0 ⊢
    generalize n + -1 * 1 = s at s0 ⊢
    field_simp

theorem rule13_v2fractional_real : rule13.HoldsFX rule13.heads .real :=
  ⟨by simp [Supported, rule13.heads], fun E _ => ⟨rule13_isolated (Laws.realWith E), rule13_subst (Laws.realWith E)⟩⟩

theorem rule13_v2fractional_complex : rule13.HoldsFX rule13.heads .complex :=
  ⟨by simp [Supported, rule13.heads], fun E _ => ⟨rule13_isolated (Laws.complexWith E), rule13_subst (Laws.complexWith E)⟩⟩

theorem rule14_isolated {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) :
    ExcludedIsolatedF I P "x" rule14.conditions rule14.body rule14.excluded := by
  refine L.isolated fun env hc t hF => ?_
  simp only [rule14] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "m" = m, env "A" = A, env "B" = B, env "n" = n, env "a" = a, env "b" = b, env "k" = k, env "c" = c, env "d" = d, env "n2" = n2 at hc hF ⊢
  obtain ⟨rfl, rfl, h1, h2, m0, s0, A0, B0, n0⟩ := hc
  have hn : ∀ᶠ v in 𝓝 t, P.powDefined v n := hF.mono fun v hv => hv.1.2
  have h3 := hn.self_of_nhds
  have t0 := L.pow.ne_zero _ _ h3
  have hd : HasDerivAt (fun v => A * (m + -1 * n + 1) + B * (m + 1) * P.pow v n) (B * (m + 1) * (n * P.pow t n * 1 / t)) t :=
    (((strict_pow L.pow (hasStrictDerivAt_id t) h3).const_mul (B * (m + 1))).const_add (A * (m + -1 * n + 1))).hasDerivAt
  have h4 := eventually_ne_zero_of_hasDerivAt hd fun _ => mul_ne_zero (mul_ne_zero B0 m0)
    (div_ne_zero (mul_ne_zero (mul_ne_zero n0 (L.alg.ne_zero _ _ h3)) one_ne_zero) t0)
  filter_upwards [h4, hn.filter_mono nhdsWithin_le_nhds] with v h5 h6
  exact ⟨h6, h5⟩

theorem rule14_subst {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) :
    AntiderivSubstHoldsF I P "x" rule14.conditions (away rule14.body rule14.excluded) rule14.result rule14.integrals rule14.substs := by
  refine L.subst_flat (F := rule14.body) (fun ρ => ∀ e ∈ rule14.excluded, val I P ρ e ≠ 0) (by decide) (fun ρ h => ?_) (fun ρ => ?_)
    fun env hc t hF => ?_
  · obtain ⟨h1, h2⟩ := (definedF_away _ _ _ _ _).1 h
    exact ⟨(L.read _ _).2.1 h1, fun e he => (L.read _ _).1 ▸ (h2 e he).2⟩
  · rw [evalF_away]; exact (L.read _ _).1
  simp only [rule14, List.mem_singleton, forall_eq] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "m" = m, env "A" = A, env "B" = B, env "n" = n, env "a" = a, env "b" = b, env "k" = k, env "c" = c, env "d" = d, env "n2" = n2 at hc hF ⊢
  obtain ⟨rfl, rfl, h1, h2, m0, s0, A0, B0, n0⟩ := hc
  have hN := hF.self_of_nhds
  obtain ⟨⟨⟨h6, h3⟩, ⟨⟨-, -⟩, h4⟩, D0⟩, E0⟩ := hN
  have t0 := L.pow.ne_zero _ _ h3
  have hX : ∀ {v : 𝕜}, P.powDefined v m → P.powDefined v (m + 1) := fun h =>
    L.pow.defined_of_eq 1 h (by push_cast; rfl)
  have e1 : P.pow t m = P.pow t (m + 1) * t⁻¹ := by
    rw [L.pow.pow_eq (p := m + 1) (-1) t0 (by push_cast; ring), zpow_neg_one]
  have e2 : P.pow t (2 * (m + 1)) = P.pow t (m + 1) ^ 2 := by
    rw [show 2 * (m + 1) = (m + 1) + (m + 1) by ring, (L.alg.add _ _ _ (hX h6) (hX h6)).2, sq]
  have h5 : A * (m + -1 * n + 1) * c + -2 * a * B * (m + 1) = 0 :=
    (mul_eq_zero.1 (show B * (m + 1) * (A * (m + -1 * n + 1) * c + -2 * a * B * (m + 1)) = 0 by
      linear_combination A * (m + -1 * n + 1) * h2 + -2 * h1)).resolve_left (mul_ne_zero B0 m0)
  have e3 : P.pow t (2 * n) = P.pow t n ^ 2 := by
    rw [show 2 * n = n + n by ring, (L.alg.add _ _ _ h3 h3).2, sq]
  have hp1 : ∀ {p v : 𝕜}, P.powDefined v p → HasStrictDerivAt (fun w => P.pow w p) (p * P.pow v p * 1 / v) v :=
    fun h => strict_pow L.pow (hasStrictDerivAt_id _) h
  have hE : HasStrictDerivAt (fun w => A * (m + -1 * n + 1) + B * (m + 1) * P.pow w n) (B * (m + 1) * (n * P.pow t n * 1 / t)) t :=
    ((hp1 h3).const_mul (B * (m + 1))).const_add (A * (m + -1 * n + 1))
  have hd : HasDerivAt (fun w => P.pow w (m + 1) * (A * (m + -1 * n + 1) + B * (m + 1) * P.pow w n)⁻¹)
      ((m + 1) * (m + -1 * n + 1) * P.pow t (m + 1) * (A + B * P.pow t n) * t⁻¹ * ((A * (m + -1 * n + 1) + B * (m + 1) * P.pow t n) ^ 2)⁻¹) t := by
    refine ((hp1 (hX h6)).hasDerivAt.fun_mul (hE.hasDerivAt.fun_inv E0)).congr_deriv ?_
    generalize P.pow t n = T at E0 ⊢
    field_simp
    ring
  rw [e3, e2] at D0 ⊢
  have key : a + A ^ 2 * b * (m + -1 * n + 1) ^ 2 * (P.pow t (m + 1) * (A * (m + -1 * n + 1) + B * (m + 1) * P.pow t n)⁻¹) ^ 2 =
      A ^ 2 * (m + -1 * n + 1) ^ 2 * (a + b * P.pow t (m + 1) ^ 2 + c * P.pow t n + d * P.pow t n ^ 2) * ((A * (m + -1 * n + 1) + B * (m + 1) * P.pow t n) ^ 2)⁻¹ := by
    generalize P.pow t n = T at E0 ⊢
    generalize P.pow t (m + 1) = X
    have e4 : a * (A * (m + -1 * n + 1) + B * (m + 1) * T) ^ 2 + A ^ 2 * b * (m + -1 * n + 1) ^ 2 * X ^ 2 =
        A ^ 2 * (m + -1 * n + 1) ^ 2 * (a + b * X ^ 2 + c * T + d * T ^ 2) := by
      linear_combination T ^ 2 * h1 - A * (m + -1 * n + 1) * T * h5
    generalize A * (m + -1 * n + 1) + B * (m + 1) * T = E at E0 e4 ⊢
    rw [← e4]
    field_simp
  have k0 : a + A ^ 2 * b * (m + -1 * n + 1) ^ 2 * (P.pow t (m + 1) * (A * (m + -1 * n + 1) + B * (m + 1) * P.pow t n)⁻¹) ^ 2 ≠ 0 := by
    rw [key]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 A0) (pow_ne_zero 2 s0)) D0) (inv_ne_zero (pow_ne_zero 2 E0))
  refine ⟨A ^ 2 * (m + -1 * n + 1) * (m + 1)⁻¹, _, hF.mono fun v hv => ⟨⟨hX hv.1.1.1, hv.1.1.2, hv.2⟩, m0, rfl⟩, hd, ?_, ?_⟩
  · exact (show Continuous fun u : 𝕜 => a + A ^ 2 * b * (m + -1 * n + 1) ^ 2 * u ^ 2 by fun_prop).continuousAt.eventually_ne k0
  · rw [key, e1]
    generalize a + b * P.pow t (m + 1) ^ 2 + c * P.pow t n + d * P.pow t n ^ 2 = D at D0 ⊢
    generalize A * (m + -1 * n + 1) + B * (m + 1) * P.pow t n = E at E0 ⊢
    generalize m + -1 * n + 1 = s at s0 ⊢
    generalize m + 1 = M at m0 ⊢
    field_simp

theorem rule14_v2fractional_real : rule14.HoldsFX rule14.heads .real :=
  ⟨by simp [Supported, rule14.heads], fun E _ => ⟨rule14_isolated (Laws.realWith E), rule14_subst (Laws.realWith E)⟩⟩

theorem rule14_v2fractional_complex : rule14.HoldsFX rule14.heads .complex :=
  ⟨by simp [Supported, rule14.heads], fun E _ => ⟨rule14_isolated (Laws.complexWith E), rule14_subst (Laws.complexWith E)⟩⟩

end OSR.Rubi.S1_3_4
