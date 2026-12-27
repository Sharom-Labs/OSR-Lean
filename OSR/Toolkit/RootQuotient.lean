module

public import OSR.Toolkit.BranchCuts
public import OSR.Toolkit.LinearCombinationNear
import OSR.Toolkit.DerivedSubstitution
import OSR.Toolkit.EllipticPiFactor
import OSR.Toolkit.LocallyConstantRatios
import OSR.Toolkit.ThreeHalves
import OSR.Toolkit.VariesQuadratic

@[expose] public section

/-!
# The substitution `y = √N/√D` with square roots in front of the new integral

`N` and `D` are linear, or `y = x/√(a + b x²)`. A factor in front has a constant square that is not 0,
so it is constant near each point (`eventually_const_of_sq`). The other lemmas give the derivative of `y`,
the radicands of the new integrand, and, over ℂ, that these radicands are not constant or are 1.
-/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- A continuous function with a constant square that is not `0` is constant near each point. -/
theorem eventually_const_of_sq {𝕜 : Type} [RCLike 𝕜] {κ : 𝕜 → 𝕜} {K t : 𝕜} (hc : ContinuousAt κ t) (K0 : K ≠ 0)
    (h : ∀ᶠ v in 𝓝 t, κ v ^ 2 = K) : ∀ᶠ v in 𝓝 t, κ v = κ t := by
  have h0 : κ t ≠ 0 := fun z => K0 (by rw [← h.self_of_nhds, z]; simp)
  have h1 : ∀ᶠ v in 𝓝 t, κ v + κ t ≠ 0 := by
    refine ContinuousAt.eventually_ne (hc.add continuousAt_const) ?_
    rw [← two_mul]; exact mul_ne_zero two_ne_zero h0
  filter_upwards [h, h1] with v h2 h3
  refine sub_eq_zero.1 ((mul_eq_zero.1 ?_).resolve_right h3)
  linear_combination h2 - h.self_of_nhds

/-- The square root of a function `u` that has no zero near `t`: its square and its derivative. -/
theorem InterpretationLaws.eventually_hasStrictDerivAt_root_comp {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {u u' : 𝕜 → 𝕜} {t : 𝕜}
    (h : ∀ᶠ v in 𝓝 t, HasStrictDerivAt u (u' v) v ∧ I.rootDefined (u v) 2 ∧ u v ≠ 0) :
    ∀ᶠ v in 𝓝 t, I.root (u v) 2 ≠ 0 ∧ I.root (u v) 2 ^ 2 = u v ∧
      HasStrictDerivAt (fun w => I.root (u w) 2) (u' v * (2 * I.root (u v) 2)⁻¹) v := by
  filter_upwards [h] with v ⟨h1, h2, h3⟩
  have h4 := L.root_sq _ h2
  have h5 : I.root (u v) 2 ≠ 0 := fun h => h3 (by rw [← h4, h]; simp)
  have hr : HasStrictDerivAt (fun u => I.root u 2) (2⁻¹ * (I.root (u v) 2 * (u v)⁻¹)) (u v) := by
    have k := L.hasDerivAt_root_comp (hasDerivAt_id' (u v)) h2 h3
    refine hasStrictDerivAt_of_hasDerivAt_of_continuousAt (f' := fun u => 2⁻¹ * (I.root u 2 * u⁻¹)) ?_
      (continuousAt_const.mul (k.1.continuousAt.mul (continuousAt_id.inv₀ h3)))
    filter_upwards [k.2, eventually_ne_nhds h3] with u k1 k2
    simpa using (L.hasDerivAt_root_comp (hasDerivAt_id' u) k1 k2).1
  refine ⟨h5, h4, (hr.comp v h1).congr_deriv ?_⟩
  generalize I.root (u v) 2 = R at *
  rw [← h4]
  field_simp

/-- The derivative of `√N/√D`. -/
theorem hasStrictDerivAt_root_div_root {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {rN rD : 𝕜 → 𝕜} {N D n d v : 𝕜} (hN : rN v ≠ 0 ∧ rN v ^ 2 = N ∧ HasStrictDerivAt rN (n * (2 * rN v)⁻¹) v)
    (hD : rD v ≠ 0 ∧ rD v ^ 2 = D ∧ HasStrictDerivAt rD (d * (2 * rD v)⁻¹) v) :
    HasStrictDerivAt (fun w => rN w * (rD w)⁻¹) ((n * D - N * d) * (2 * D * rD v * rN v)⁻¹) v := by
  obtain ⟨n0, n2, n1⟩ := hN
  obtain ⟨d0, d2, d1⟩ := hD
  have hi : HasStrictDerivAt (fun w => (rD w)⁻¹) (-(rD v ^ 2)⁻¹ * (d * (2 * rD v)⁻¹)) v := (hasStrictDerivAt_inv d0).comp v d1
  refine (n1.mul hi).congr_deriv ?_
  rw [← n2, ← d2]
  field_simp
  ring

/-- A linear radicand has no zero near a point where its root has a value. -/
theorem InterpretationLawsNearPoint.eventually_linear_radicand_ne_zero {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (O : InterpretationLawsNearPoint I P) {a b t : 𝕜}
    (h : ∀ᶠ v in 𝓝 t, I.rootDefined (a + b * v) 2) (h0 : a ≠ 0 ∨ b ≠ 0) :
    ∀ᶠ v in 𝓝 t, HasStrictDerivAt (fun v => a + b * v) b v ∧ I.rootDefined (a + b * v) 2 ∧ a + b * v ≠ 0 := by
  have hd : ∀ v, HasStrictDerivAt (fun v => a + b * v) b v := fun v => (((hasStrictDerivAt_id v).const_mul b).const_add a).congr_deriv (by simp)
  filter_upwards [h.eventually_nhds] with v hv
  refine ⟨hd v, hv.self_of_nhds, O.radicand _ _ v (hd v) hv fun h1 b0 => ?_⟩
  rw [b0] at h1 h0
  simp at h1 h0
  exact h0 h1

/-- The same for `a + b x²`. -/
theorem InterpretationLawsNearPoint.eventually_quadratic_radicand_ne_zero {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (O : InterpretationLawsNearPoint I P) {a b t : 𝕜}
    (h : ∀ᶠ v in 𝓝 t, I.rootDefined (a + b * v ^ 2) 2) (h0 : a ≠ 0) :
    ∀ᶠ v in 𝓝 t, HasStrictDerivAt (fun v => a + b * v ^ 2) (b * (2 * v)) v ∧ I.rootDefined (a + b * v ^ 2) 2 ∧ a + b * v ^ 2 ≠ 0 := by
  filter_upwards [h.eventually_nhds] with v hv
  exact ⟨(((hasStrictDerivAt_pow 2 v).const_mul b).const_add a).congr_deriv (by simp), hv.self_of_nhds,
    O.radicand_add_mul_pow_succ_ne_zero (f := fun v => a + b * v ^ 2) 1 hv (fun _ => rfl) h0⟩

/-- The derivative of `x/√(a + b x²)`. -/
theorem hasStrictDerivAt_div_root_quadratic {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {r : 𝕜 → 𝕜} {a b v : 𝕜}
    (h : r v ≠ 0 ∧ r v ^ 2 = a + b * v ^ 2 ∧ HasStrictDerivAt r (b * (2 * v) * (2 * r v)⁻¹) v) :
    HasStrictDerivAt (fun w => w * (r w)⁻¹) (a * ((a + b * v ^ 2) * r v)⁻¹) v := by
  obtain ⟨d0, d2, d1⟩ := h
  have hi : HasStrictDerivAt (fun w => (r w)⁻¹) (-(r v ^ 2)⁻¹ * (b * (2 * v) * (2 * r v)⁻¹)) v := (hasStrictDerivAt_inv d0).comp v d1
  refine ((hasStrictDerivAt_id v).mul hi).congr_deriv ?_
  rw [← d2]
  simp only [id]
  field_simp
  linear_combination d2

/-- The root of a continuous function without zeros. -/
theorem InterpretationLaws.continuousAt_root_comp {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {u : 𝕜 → 𝕜} {t : 𝕜}
    (hu : ContinuousAt u t) (h : I.rootDefined (u t) 2 ∧ u t ≠ 0) : ContinuousAt (fun v => I.root (u v) 2) t :=
  ContinuousAt.comp (g := fun z => I.root z 2) (L.hasDerivAt_root_comp (hasDerivAt_id' (u t)) h.1 h.2).1.continuousAt hu

theorem InterpretationLaws.root_sq_eq_and_root_ne_zero {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {u : 𝕜} (h : I.rootDefined u 2 ∧ u ≠ 0) :
    I.rootDefined u 2 ∧ u ≠ 0 ∧ I.root u 2 ^ 2 = u ∧ I.root u 2 ≠ 0 :=
  have k := L.root_sq _ h.1
  ⟨h.1, h.2, k, fun z => h.2 (by rw [← k, z]; simp)⟩

/-- A radicand of the new integrand is the radicand in front of it. -/
theorem one_add_mul_ratio_eq_quotient {F : Type} [Field F] {m A p X k C : F} (m0 : m ≠ 0) (A0 : A ≠ 0) (h : m * A + p * X = k * C) :
    1 + p * (X * A⁻¹) * m⁻¹ = k * C * (m * A)⁻¹ := by
  rw [← h]; field_simp

theorem sq_mul_eq_of_sq_eq_quotient {F : Type} [Field F] {m A k C r : F} (m0 : m ≠ 0) (A0 : A ≠ 0) (h : r ^ 2 = k * C * (m * A)⁻¹) : r ^ 2 * (m * A) = k * C := by
  rw [h]; field_simp

/-- `u^(3/2) = u √u`, as the statements of the rules read the exponent. -/
theorem InterpretationLaws.pow_three_halves_eq_mul_root {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {u : 𝕜}
    (h : (∃ n : ℤ, (3 * 2⁻¹ : 𝕜) = n ∧ (n < 0 → ¬u = 0)) ∨ P.powDefined u (3 * 2⁻¹)) :
    I.rootDefined u 2 ∧ P.powDefined u (3 * 2⁻¹) ∧ P.pow u (3 * 2⁻¹) = u * I.root u 2 ∧ P.pow u (3 * 2⁻¹) ≠ 0 := by
  have h1 : P.powDefined u (3 * 2⁻¹) := h.resolve_left fun ⟨n, z, _⟩ => three_half_ne_int n z
  obtain ⟨h2, h3, h4⟩ := L.pow_int_add_half_of_powDefined (j := 1) (by norm_num) h1
  exact ⟨h2, h1, by simpa using h4, L.pow_ne h1⟩

/-- `k C/(m D) > 0` over ℝ. -/
theorem rootDefined_real_quotient_of_pos {E : HeadInterpretation ℝ} {k m C D : ℝ} (h : 0 < k * m) (hC : 0 < C) (hD : 0 < D) :
    (FieldInterpretation.real.withHeadInterpretation E).rootDefined (k * C * (m * D)⁻¹) 2 ∧ k * C * (m * D)⁻¹ ≠ 0 := by
  have k0 := left_ne_zero_of_mul h.ne'
  have m0 := right_ne_zero_of_mul h.ne'
  have : k * C * (m * D)⁻¹ = k * m * (C * (m ^ 2 * D)⁻¹) := by field_simp
  have hp : 0 < k * C * (m * D)⁻¹ := by rw [this]; positivity
  exact ⟨⟨by simp [intValue?_eq_some_iff], hp.le⟩, hp.ne'⟩

theorem pos_of_rootDefined_real_of_ne_zero {E : HeadInterpretation ℝ} {u : ℝ} (h : (FieldInterpretation.real.withHeadInterpretation E).rootDefined u 2) (h0 : u ≠ 0) : 0 < u :=
  lt_of_le_of_ne h.2 h0.symm

theorem hasNonzeroDerivativeNear_square (t : ℂ) : HasNonzeroDerivativeNear t fun v => v ^ 2 := by
  refine ⟨fun v => 2 * v, ?_⟩
  have h0 : ∀ᶠ v in 𝓝[≠] t, v ≠ 0 := by
    rcases eq_or_ne t 0 with rfl | h
    · exact eventually_mem_nhdsWithin
    · exact (eventually_ne_nhds h).filter_mono nhdsWithin_le_nhds
  exact h0.mono fun v hv => ⟨by simpa using hasDerivAt_pow 2 v, mul_ne_zero two_ne_zero hv⟩

/-- `k (c + d s)/(m (a + b s))` is not constant, or it is `1`: it is `1 + p y²/m` with `y² = (x₀ + x₁ s)/(a + b s)`. -/
theorem hasNonzeroDerivativeNear_or_mem_slitPlane_linear_ratio {s : ℂ → ℂ} {k m p a b c d x₀ x₁ t : ℂ} (hs : HasNonzeroDerivativeNear t s) (m0 : m ≠ 0)
    (hA : ∀ᶠ v in 𝓝 t, a + b * s v ≠ 0) (h0 : m * a + p * x₀ = k * c) (h1 : m * b + p * x₁ = k * d)
    (hd : a * x₁ + -(x₀ * b) ≠ 0) :
    (∀ᶠ v in 𝓝 t, m * (a + b * s v) ≠ 0) ∧
      ((HasNonzeroDerivativeNear t fun v => k * (c + d * s v) * (m * (a + b * s v))⁻¹) ∨
        ∀ᶠ v in 𝓝 t, k * (c + d * s v) * (m * (a + b * s v))⁻¹ ∈ Complex.slitPlane) := by
  refine ⟨hA.mono fun v h => mul_ne_zero m0 h, ?_⟩
  rcases eq_or_ne p 0 with rfl | p0
  · refine .inr (hA.mono fun v h => ?_)
    rw [show k * (c + d * s v) = m * (a + b * s v) by linear_combination -h0 - s v * h1,
      mul_inv_cancel₀ (mul_ne_zero m0 h)]
    simp
  · refine .inl ?_
    have := hs.ratio (α := k * c) (β := k * d) (γ := m * a) (δ := m * b) (fun z => mul_ne_zero (mul_ne_zero m0 p0) hd (by
      linear_combination z - m * b * h0 + m * a * h1)) (hA.mono fun v h => by
        rw [show m * a + m * b * s v = m * (a + b * s v) by ring]; exact mul_ne_zero m0 h)
    exact this.congr_near (.of_forall fun v => by ring)

/-- `1 + β w/N + γ w²/N` with `w = Q/P` as one quotient. -/
theorem one_add_trinomial_ratio_eq_quotient {F : Type} [Field F] {N P Q β γ S : F} (N0 : N ≠ 0) (P0 : P ≠ 0)
    (h : N * P ^ 2 + β * Q * P + γ * Q ^ 2 = S) :
    1 + β * (Q * P⁻¹) * N⁻¹ + γ * (Q * P⁻¹) ^ 2 * N⁻¹ = S * (N * P ^ 2)⁻¹ := by
  rw [← h]; field_simp

/-- `1 + (β w + γ w²)/N` with `w = (q₀ + q₁ v)/(p₀ + p₁ v)` is not constant, or it is `1`. -/
theorem hasNonzeroDerivativeNear_or_mem_slitPlane_quartic_radicand {β γ N p₀ p₁ q₀ q₁ t : ℂ} {R : ℂ → ℂ} (hp : ∀ᶠ v in 𝓝 t, p₀ + p₁ * v ≠ 0)
    (hd : p₀ * q₁ + -(q₀ * p₁) ≠ 0) (hR : ∀ᶠ v in 𝓝 t, R v = 1 + (β * N⁻¹ * ((q₀ + q₁ * v) * (p₀ + p₁ * v)⁻¹) + γ * N⁻¹ * ((q₀ + q₁ * v) * (p₀ + p₁ * v)⁻¹) ^ 2)) :
    (HasNonzeroDerivativeNear t R) ∨ ∀ᶠ v in 𝓝 t, R v ∈ Complex.slitPlane := by
  by_cases h : β * N⁻¹ ≠ 0 ∨ γ * N⁻¹ ≠ 0
  · refine .inl (HasNonzeroDerivativeNear.congr_near ?_ hR)
    have h1 : HasNonzeroDerivativeNear t fun v => (q₀ + q₁ * v) * (p₀ + p₁ * v)⁻¹ :=
      (HasNonzeroDerivativeNear.var t).ratio (α := q₀) (β := q₁) (γ := p₀) (δ := p₁) (fun z => hd (by linear_combination z)) hp
    have h2 := hasNonzeroDerivativeNear_quadratic h1 (hp.mono fun v hv => by
      have : DifferentiableAt ℂ (fun v => p₀ + p₁ * v) v := by fun_prop
      exact DifferentiableAt.mul (by fun_prop) (this.inv hv)) h
    obtain ⟨f', hf⟩ := h2
    exact ⟨f', hf.mono fun v hv => ⟨hv.1.const_add 1, hv.2⟩⟩
  · push Not at h
    refine .inr (hR.mono fun v hv => ?_)
    rw [hv, h.1, h.2]
    simp

end OSR.Toolkit
