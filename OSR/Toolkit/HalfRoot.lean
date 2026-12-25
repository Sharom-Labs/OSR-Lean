module

public import OSR.Toolkit.FactoredSubstitution
public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.RootQuotient
public import OSR.Toolkit.SquareRootRatio
public import OSR.Toolkit.SubstitutionBoundaryTerm

@[expose] public section

/-!
# The substitution `y = √U` where `U + V = 1`

A quadratic with two different roots is a constant times `U V`, where `U` and `V` are linear and `U + V = 1`. Then
`√(U V) = √U √V` over ℝ and over ℂ (`root_unit_factors`). `root_multiple` and `pow_multiple` compare
roots and powers of `k f` and of `f`.
-/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- `(k f) ^ p = ρ f ^ p` near a point, with a constant `ρ`, where both powers have values. -/
theorem Laws.pow_multiple {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {f f' : 𝕜 → 𝕜} {k p t : 𝕜} (k0 : k ≠ 0)
    (hf : ∀ᶠ v in 𝓝 t, HasStrictDerivAt f (f' v) v) (h1 : ∀ᶠ v in 𝓝 t, P.powDefined (f v) p) (h2 : ∀ᶠ v in 𝓝 t, P.powDefined (k * f v) p) :
    ∃ ρ : 𝕜, ρ ≠ 0 ∧ ∀ᶠ v in 𝓝 t, P.pow (k * f v) p = ρ * P.pow (f v) p := by
  have h3 := eventually_const_of_deriv (κ := fun v => P.pow (k * f v) p * (P.pow (f v) p)⁻¹) (t := t) (by
    filter_upwards [hf, h1, h2] with v hf h1 h2
    have e1 := (strict_pow L.pow (hf.const_mul k) h2).hasDerivAt
    have e2 := (strict_pow L.pow hf h1).hasDerivAt
    have f0 := L.pow.ne_zero _ _ h1
    have u2 := L.alg.ne_zero _ _ h1
    refine (e1.fun_mul (e2.fun_inv u2)).congr_deriv ?_
    generalize P.pow (f v) p = X at u2 ⊢
    generalize P.pow (k * f v) p = Z
    field_simp
    ring)
  refine ⟨_, mul_ne_zero (L.alg.ne_zero _ _ h2.self_of_nhds) (inv_ne_zero (L.alg.ne_zero _ _ h1.self_of_nhds)), ?_⟩
  filter_upwards [h3, h1] with v h3 h1
  rw [← h3]
  have := L.alg.ne_zero _ _ h1
  field_simp

/-- Over ℝ and ℂ, a power whose exponent is not an integer has a value only where the square root has one. -/
theorem root_of_pow_real (E : Ext ℝ) {u m : ℝ} (hm : ¬∃ k : ℤ, m = k) (h : (PowerExt.realWith E).powDefined u m) :
    (Interp.real.withExt E).rootDefined u 2 ∧ u ≠ 0 := by
  rcases h with h | ⟨-, h⟩
  · exact ⟨⟨by simp [intValue?_eq], h.le⟩, h.ne'⟩
  · exact absurd h hm

theorem root_of_pow_complex (E : Ext ℂ) {u m : ℂ} (hm : ¬∃ k : ℤ, m = k) (h : (PowerExt.complexWith E).powDefined u m) :
    (Interp.complex.withExt E).rootDefined u 2 ∧ u ≠ 0 := by
  rcases h with h | ⟨-, h⟩
  · exact ⟨root_defined_slit E h, Complex.slitPlane_ne_zero h⟩
  · exact absurd h hm

theorem Laws.radicand_of_root_ne {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {u : 𝕜} (h : I.rootDefined u 2 ∧ I.root u 2 ≠ 0) :
    I.rootDefined u 2 ∧ u ≠ 0 :=
  ⟨h.1, fun z => h.2 (by have := L.root_sq _ h.1; rw [z] at this ⊢; exact pow_eq_zero_iff two_ne_zero |>.1 this)⟩

/-- `√(U V) = √U √V` for `U + V = 1`. -/
theorem NearLaws.root_unit_factors {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (O : NearLaws I P) {U V : 𝕜}
    (h : I.rootDefined (U * V) 2) (h0 : U * V ≠ 0) (h1 : U + V = 1) :
    (I.rootDefined U 2 ∧ U ≠ 0) ∧ (I.rootDefined V 2 ∧ V ≠ 0) ∧ I.root (U * V) 2 = I.root U 2 * I.root V 2 := by
  have hh : I.lt 0 (2⁻¹ : 𝕜) := O.lt_inv _ (by simpa using O.lt_nat 2 two_ne_zero)
  obtain ⟨h2, h3⟩ := O.conj U V 2⁻¹ 2⁻¹ 2⁻¹ (.inr ⟨hh, hh⟩) (by linear_combination 2⁻¹ * h1)
  have hp := O.root_pow _ 2⁻¹ h h0
  have U0 := left_ne_zero_of_mul h0
  have V0 := right_ne_zero_of_mul h0
  have h4 := h2.1 hp
  have h5 := h3 hp
  rw [O.pow_half _ h0, O.pow_half _ U0, O.pow_half _ V0] at h5
  exact ⟨⟨O.root_of_half _ _ 1 h4.1 (by push_cast; norm_num), U0⟩, ⟨O.root_of_half _ _ 1 h4.2 (by push_cast; norm_num), V0⟩, h5⟩


/-- `√(k f) = ρ √f` near a point, with a constant `ρ`, where both roots have values and `f` has no zero. -/
theorem Laws.root_multiple {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {f : 𝕜 → 𝕜} {k t : 𝕜} (k0 : k ≠ 0)
    (hf : ContinuousAt f t) (h1 : ∀ᶠ v in 𝓝 t, I.rootDefined (f v) 2 ∧ f v ≠ 0) (h2 : ∀ᶠ v in 𝓝 t, I.rootDefined (k * f v) 2) :
    ∃ ρ : 𝕜, ρ ≠ 0 ∧ ρ ^ 2 = k ∧ ∀ᶠ v in 𝓝 t, I.root (k * f v) 2 = ρ * I.root (f v) 2 := by
  have h3 : ∀ᶠ v in 𝓝 t, (I.root (k * f v) 2 * (I.root (f v) 2)⁻¹) ^ 2 = k := by
    filter_upwards [h1, h2] with v h1 h2
    obtain ⟨-, f0, e1, -⟩ := L.root_facts h1
    obtain ⟨-, -, e2, -⟩ := L.root_facts ⟨h2, mul_ne_zero k0 f0⟩
    rw [mul_pow, inv_pow, e1, e2]; field_simp
  have c1 := L.root_continuous hf h1.self_of_nhds
  have c2 := L.root_continuous (continuousAt_const.mul hf) ⟨h2.self_of_nhds, mul_ne_zero k0 h1.self_of_nhds.2⟩
  have h4 := eventually_const_of_sq (κ := fun v => I.root (k * f v) 2 * (I.root (f v) 2)⁻¹) (c2.mul (c1.inv₀ (L.root_facts h1.self_of_nhds).2.2.2)) k0 h3
  have h5 := h3.self_of_nhds
  refine ⟨_, fun z => k0 (by rw [← h5, z]; simp), h5, ?_⟩
  filter_upwards [h4, h1] with v h4 h1
  rw [← h4]
  have := (L.root_facts h1).2.2.2
  field_simp

theorem NearLaws.root_four {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (O : NearLaws I P) : I.root 4 2 = 2 := by
  have h2 : I.lt 0 (2 : 𝕜) := by simpa using O.lt_nat 2 two_ne_zero
  have h := (O.root_scale 2 2 h2 (O.root_of_pos _ (O.lt_mul _ _ h2 h2)).1).2
  rw [← pow_two (I.root 2 2), O.root_sq _ (O.root_of_pos _ h2).1] at h
  rwa [show (2 : 𝕜) * 2 = 4 by norm_num] at h

/-- `√(e U V) = √e √U √V` for `e > 0` and `U + V = 1`. -/
theorem NearLaws.root_scaled_factors {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (O : NearLaws I P) {e U V : 𝕜} (he : I.lt 0 e)
    (h : I.rootDefined (e * (U * V)) 2) (h0 : U * V ≠ 0) (h1 : U + V = 1) :
    (I.rootDefined U 2 ∧ U ≠ 0) ∧ (I.rootDefined V 2 ∧ V ≠ 0) ∧ I.root (e * (U * V)) 2 = I.root e 2 * (I.root U 2 * I.root V 2) := by
  obtain ⟨h2, h3⟩ := O.root_scale _ _ he h
  obtain ⟨h4, h5, h6⟩ := O.root_unit_factors h2 h0 h1
  exact ⟨h4, h5, by rw [h3, h6]⟩

/-- A linear function that is 1 if it is constant. -/
theorem varies_linear_or_one {α β t : ℂ} {f : ℂ → ℂ} (hf : ∀ v, f v = α + β * v) (h : β = 0 → α = 1) :
    (Varies t f) ∨ ∀ᶠ v in 𝓝 t, f v ∈ Complex.slitPlane := by
  rcases eq_or_ne β 0 with rfl | hb
  · exact .inr (.of_forall fun v => by rw [hf, h rfl]; simp)
  · refine .inl ⟨fun _ => β, .of_forall fun v => ⟨?_, hb⟩⟩
    rw [show f = fun v => α + β * v from funext hf]
    simpa using ((hasDerivAt_id v).const_mul β).const_add α

/-- A quadratic with these signs is positive at some positive point. -/
theorem positive_somewhere {a b c : ℝ} (h : 0 < a ∨ 0 < c ∨ 0 < b) (h' : 0 < a ∨ 0 < c ∨ 0 < b ^ 2 + -1 * 4 * a * c) :
    ∃ s : ℝ, 0 < s ∧ 0 < a + b * s + c * s ^ 2 := by
  rcases lt_or_ge 0 a with ha | ha
  · have k : ContinuousAt (fun v : ℝ => a + b * v + c * v ^ 2) 0 := by fun_prop
    have := (k.eventually_const_lt (u := 0) (by simpa using ha)).filter_mono (nhdsWithin_le_nhds (s := Set.Ioi 0))
    obtain ⟨s, h1, h2⟩ := (this.and self_mem_nhdsWithin).exists
    exact ⟨s, h2, h1⟩
  rcases lt_or_ge 0 c with hc | hc
  · have h1 : c * (1 + (|a| + |b|) / c) = c + |a| + |b| := by field_simp; ring
    have h2 : 0 ≤ (|a| + |b|) / c := by positivity
    generalize (|a| + |b|) / c = r at h1 h2
    refine ⟨1 + r, by linarith, ?_⟩
    have h3 : c * (1 + r) ^ 2 = (1 + r) * (c + |a| + |b|) := by rw [← h1]; ring
    nlinarith [neg_abs_le a, neg_abs_le b, abs_nonneg a, mul_nonneg h2 (abs_nonneg a), mul_nonneg h2 hc.le,
      mul_nonneg (by linarith : 0 ≤ 1 + r) (by linarith [neg_abs_le b] : 0 ≤ b + |b|)]
  have hb := (h.resolve_left ha.not_gt).resolve_left hc.not_gt
  have hd := (h'.resolve_left ha.not_gt).resolve_left hc.not_gt
  rcases hc.lt_or_eq with hc | rfl
  · refine ⟨b / (-2 * c), div_pos hb (by linarith), ?_⟩
    have : a + b * (b / (-2 * c)) + c * (b / (-2 * c)) ^ 2 = (b ^ 2 + -1 * 4 * a * c) / (-4 * c) := by
      have := hc.ne
      field_simp
      ring
    rw [this]
    exact div_pos hd (by linarith)
  · refine ⟨(1 - a) / b, div_pos (by linarith) hb, ?_⟩
    rw [mul_div_cancel₀ _ hb.ne']
    linarith

end OSR.Toolkit
