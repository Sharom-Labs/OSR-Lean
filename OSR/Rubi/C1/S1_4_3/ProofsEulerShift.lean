module

public import OSR.Rubi.C1.S1_4_3.Stated
public import OSR.Toolkit.EulerShift
public import OSR.Toolkit.SubstitutionBoundaryTerm
public import OSR.Toolkit.SubstitutionDomain
public import OSR.Toolkit.LocalSubstitution
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.LinearCombinationNear

@[expose] public section

/-!
# Rubi section 1.4.3: Euler's substitution with a linear term

Rules with `y = d + e x + f √(a + b x + c x²)`.
-/

namespace OSR.Rubi.S1_4_3

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- RUBI 1.3.3 #9, for an integrand `F` that has the value of the printed one, where it leaves out the points at which `y` is constant. -/
theorem rule16_subst {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) (E : RootEdge I) 
    {cs : List Cond} {F : Expr} (Q : (String → 𝕜) → Prop) (hd : ∀ ρ, DefinedF I P ρ F → Dom I P ρ rule16.body ∧ Q ρ)
    (hv : ∀ ρ, evalF I P ρ F = val I P ρ rule16.body)
    (h : ∀ env t, Conds I P env cs → (∀ᶠ v in 𝓝 t, Dom I P (Function.update env "x" v) rule16.body ∧ Q (Function.update env "x" v)) →
      (env "e" ^ 2 + -1 * env "c" * env "f" ^ 2 = 0 ∧ env "f" ≠ 0) ∧
      ∀ᶠ v in 𝓝 t, -2 * env "d" * env "e" + env "b" * env "f" ^ 2 + 2 * env "e" * (env "d" + env "e" * v + env "f" * I.root (env "a" + env "b" * v + env "c" * v ^ 2) 2) ≠ 0) :
    AntiderivSubstHoldsF I P "x" cs F rule16.result rule16.integrals rule16.substs := by
  refine L.subst_local Q (by decide) hd hv fun env hc t hF => ?_
  obtain ⟨hc, hW⟩ := h env t hc hF
  replace hF := hF.mono fun v h => h.1
  clear h hd hv
  simp only [rule16] at hF ⊢
  read_rule at hF ⊢
  generalize env "g" = g, env "h" = h, env "d" = d, env "e" = e, env "f" = f, env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p at hc hW hF ⊢
  obtain ⟨he, f0⟩ := hc
  refine ⟨2,
    fun v => (-2 * d * e + b * f ^ 2 + 2 * e * (d + e * v + f * I.root (a + b * v + c * v ^ 2) 2)) * (2 * f * I.root (a + b * v + c * v ^ 2) 2)⁻¹, ?_⟩
  filter_upwards [hF, L.euler_shift_varying E (d := d) he f0 (hF.and hW |>.mono fun v ⟨h, hw⟩ => ⟨h.1.1, hw⟩)] with v ⟨⟨h1, h2⟩, h3⟩ ⟨_, r0, W0, k, hd⟩
  rw [k]
  refine ⟨⟨h1, hd, mul_ne_zero W0 (inv_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero f0) r0))⟩, rfl, ⟨⟨h2, h3⟩, pow_ne_zero 2 W0⟩, ?_⟩
  generalize -2 * d * e + b * f ^ 2 + 2 * e * (d + e * v + f * I.root (a + b * v + c * v ^ 2) 2) = W at W0 ⊢
  generalize I.root (a + b * v + c * v ^ 2) 2 = R at r0 ⊢
  field_simp

theorem rule16_base {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) (E : RootEdge I) :
    AntiderivSubstHoldsF I P "x" rule16.conditions rule16.body rule16.result rule16.integrals rule16.substs := by
  refine rule16_subst L E (fun _ => True) (fun ρ h => ⟨(L.read _ _).2.1 h, trivial⟩) (fun ρ => (L.read _ _).1) fun env t hc hF => ?_
  simp only [rule16] at hc hF
  read_rule at hc hF
  generalize env "g" = g, env "h" = h, env "d" = d, env "e" = e, env "f" = f, env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p at hc hF ⊢
  obtain ⟨he, f0, D0⟩ := hc
  exact ⟨⟨he, f0⟩, (L.euler_shift E (d := d) D0 he f0 (hF.mono fun v h => h.1.1)).mono fun v h => h.2.2.1⟩

theorem rule16_fractional_real : rule16.HoldsF .real :=
  rule16_base Laws.real .real

theorem rule16_fractional_complex : rule16.HoldsF .complex :=
  rule16_base Laws.complex .complex

/-- RUBI 1.3.3 #10, for an integrand `F` that has the value of the printed one, where it leaves out the points at which `y` is constant. -/
theorem rule17_subst {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) (E : RootEdge I) 
    {cs : List Cond} {F : Expr} (Q : (String → 𝕜) → Prop) (hd : ∀ ρ, DefinedF I P ρ F → Dom I P ρ rule17.body ∧ Q ρ)
    (hv : ∀ ρ, evalF I P ρ F = val I P ρ rule17.body)
    (h : ∀ env t, Conds I P env cs → (∀ᶠ v in 𝓝 t, Dom I P (Function.update env "x" v) rule17.body ∧ Q (Function.update env "x" v)) →
      (env "e" ^ 2 + -1 * env "c" * env "f" ^ 2 = 0 ∧ env "f" ≠ 0 ∧ env "c" ≠ 0) ∧
      ∀ᶠ v in 𝓝 t, env "e" * v + env "f" * I.root (env "a" + env "c" * v ^ 2) 2 ≠ 0) :
    AntiderivSubstHoldsF I P "x" cs F rule17.result rule17.integrals rule17.substs := by
  refine L.subst_local Q (by decide) hd hv fun env hc t hF => ?_
  obtain ⟨hc, hW⟩ := h env t hc hF
  replace hF := hF.mono fun v h => h.1
  clear h hd hv
  simp only [rule17] at hF ⊢
  read_rule at hF ⊢
  generalize env "g" = g, env "h" = h, env "d" = d, env "e" = e, env "f" = f, env "a" = a, env "c" = c, env "n" = n, env "p" = p at hc hW hF ⊢
  obtain ⟨he, f0, c0⟩ := hc
  obtain ⟨e0, hE⟩ := L.euler_even_varying E c0 he f0 (hF.and hW |>.mono fun v ⟨h, hw⟩ => ⟨h.1.1, hw⟩)
  refine ⟨1 * (2 * e)⁻¹,
    fun v => e * (e * v + f * I.root (a + c * v ^ 2) 2) * (f * I.root (a + c * v ^ 2) 2)⁻¹, ?_⟩
  filter_upwards [hF, hE] with v ⟨⟨h1, h2⟩, h3⟩ ⟨_, r0, y0, k, _, hd⟩
  have k1 : d ^ 2 + a * f ^ 2 + -1 * 2 * d * (d + e * v + f * I.root (a + c * v ^ 2) 2) +
      (d + e * v + f * I.root (a + c * v ^ 2) 2) ^ 2 =
        2 * f * I.root (a + c * v ^ 2) 2 * (e * v + f * I.root (a + c * v ^ 2) 2) := by linear_combination k
  have k2 : d + -1 * (d + e * v + f * I.root (a + c * v ^ 2) 2) = -(e * v + f * I.root (a + c * v ^ 2) 2) := by ring
  rw [k1, k2]
  refine ⟨⟨h1, (hd.const_add d).congr_of_eventuallyEq (.of_forall fun w => by ring),
    mul_ne_zero (mul_ne_zero e0 y0) (inv_ne_zero (mul_ne_zero f0 r0))⟩,
    ⟨mul_ne_zero two_ne_zero e0, rfl⟩, ⟨⟨h2, h3⟩, pow_ne_zero 2 (neg_ne_zero.2 y0)⟩, ?_⟩
  generalize e * v + f * I.root (a + c * v ^ 2) 2 = Y at y0 ⊢
  generalize I.root (a + c * v ^ 2) 2 = R at r0 ⊢
  field_simp

theorem rule17_base {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) (E : RootEdge I) :
    AntiderivSubstHoldsF I P "x" rule17.conditions rule17.body rule17.result rule17.integrals rule17.substs := by
  refine rule17_subst L E (fun _ => True) (fun ρ h => ⟨(L.read _ _).2.1 h, trivial⟩) (fun ρ => (L.read _ _).1) fun env t hc hF => ?_
  simp only [rule17] at hc hF
  read_rule at hc hF
  generalize env "g" = g, env "h" = h, env "d" = d, env "e" = e, env "f" = f, env "a" = a, env "c" = c, env "n" = n, env "p" = p at hc hF ⊢
  obtain ⟨he, f0, a0, c0⟩ := hc
  exact ⟨⟨he, f0, c0⟩, ((L.euler_even E a0 c0 he f0 (hF.mono fun v h => h.1.1)).2).mono fun v h => h.2.2.1⟩

theorem rule17_fractional_real : rule17.HoldsF .real :=
  rule17_base Laws.real .real

theorem rule17_fractional_complex : rule17.HoldsF .complex :=
  rule17_base Laws.complex .complex

theorem rule19_subst {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) (E : RootEdge I) :
    AntiderivSubstHoldsF I P "x" rule19.conditions rule19.body rule19.result rule19.integrals rule19.substs := by
  refine L.subst_local (fun _ => True) (by decide) (fun ρ h => ⟨(L.read _ _).2.1 h, trivial⟩) (fun ρ => (L.read _ _).1)
    fun env hc t hF => ?_
  simp only [rule19] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "g" = g, env "h" = h, env "e" = e, env "f" = f, env "a" = a, env "c" = c, env "n" = n, env "m" = m at hc hF ⊢
  obtain ⟨he, ⟨k, hk⟩, f0, c0⟩ := hc
  obtain ⟨e0, hE⟩ := L.euler_even_varying E c0 he f0 (hF.mono fun v h => ⟨h.2.1, L.pow.ne_zero _ _ h.2.2⟩)
  have hz : ∀ {u r : 𝕜} (i : ℤ), r = i → u ≠ 0 → P.powDefined u r ∧ P.pow u r = u ^ i := fun i h u0 => by
    subst h; exact ⟨L.pow.int_defined _ _ u0, L.pow.pow_int _ _⟩
  have m1 : m + 1 = ((k + 1 : ℤ) : 𝕜) := by push_cast; rw [hk]
  obtain ⟨a1, a2⟩ := hz (u := 2) (k + 1) m1 two_ne_zero
  obtain ⟨b1, b2⟩ := hz (u := e) (k + 1) m1 e0
  rw [a2, b2]
  refine ⟨1 * (2 ^ (k + 1) * e ^ (k + 1))⁻¹,
    fun v => e * (e * v + f * I.root (a + c * v ^ 2) 2) * (f * I.root (a + c * v ^ 2) 2)⁻¹, ?_⟩
  filter_upwards [hF, hE] with v ⟨h1, h2, h3⟩ ⟨_, r0, y0, k1, k2, hd⟩
  have k3 : -1 * a * f ^ 2 * h + 2 * e * g * (e * v + f * I.root (a + c * v ^ 2) 2) +
      h * (e * v + f * I.root (a + c * v ^ 2) 2) ^ 2 =
        2 * e * (e * v + f * I.root (a + c * v ^ 2) 2) * (g + h * v) := by linear_combination h * k2
  have g0 := L.pow.ne_zero _ _ h1
  obtain ⟨c1, c2⟩ := hz (u := 2 * e * (e * v + f * I.root (a + c * v ^ 2) 2) * (g + h * v)) k hk
    (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero e0) y0) g0)
  have d1 := (hz (u := g + h * v) k hk g0).2
  have p1 := L.pow.defined_of_eq (q := n + -1 * m + -1 * 2) (-k - 2) h3 (by rw [hk]; push_cast; ring)
  have p2 := L.pow.pow_eq (p := n) (q := n + -1 * m + -1 * 2) (-k - 2) y0 (by rw [hk]; push_cast; ring)
  rw [k3, c2, d1, p2, k1]
  refine ⟨⟨h2, hd, mul_ne_zero (mul_ne_zero e0 y0) (inv_ne_zero (mul_ne_zero f0 r0))⟩,
    ⟨⟨⟨a1, b1⟩, mul_ne_zero (zpow_ne_zero _ two_ne_zero) (zpow_ne_zero _ e0)⟩, rfl⟩, ⟨.inr p1, c1⟩, ?_⟩
  generalize P.pow (e * v + f * I.root (a + c * v ^ 2) 2) n = Yn
  generalize e * v + f * I.root (a + c * v ^ 2) 2 = Y at y0 ⊢
  rw [mul_zpow, mul_zpow, mul_zpow, zpow_add_one₀ two_ne_zero, zpow_add_one₀ e0, zpow_sub₀ y0, zpow_neg]
  have q1 := zpow_ne_zero k (two_ne_zero (α := 𝕜))
  have q2 := zpow_ne_zero k e0
  have q3 := zpow_ne_zero k y0
  generalize (2 : 𝕜) ^ k = A at q1 ⊢; generalize e ^ k = B at q2 ⊢; generalize Y ^ k = C at q3 ⊢
  generalize I.root (_ + _ * _ ^ 2) 2 = R at r0 ⊢
  norm_cast
  field_simp

theorem rule19_fractional_real : rule19.HoldsF .real :=
  rule19_subst Laws.real .real

theorem rule19_fractional_complex : rule19.HoldsF .complex :=
  rule19_subst Laws.complex .complex

theorem rule20_subst {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) (O : NearLaws I P) (E : RootEdge I) (T : PowersOfRoots I P) :
    AntiderivSubstHoldsF I P "x" rule20.conditions rule20.body rule20.result rule20.integrals rule20.substs := by
  refine L.subst_local (fun _ => True) (by decide) (fun ρ h => ⟨(L.read _ _).2.1 h, trivial⟩) (fun ρ => (L.read _ _).1)
    fun env hc t hF => ?_
  simp only [rule20] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "g" = g, env "i" = i, env "e" = e, env "f" = f, env "a" = a, env "c" = c, env "n" = n, env "m" = m, env "p" = p at hc hF ⊢
  obtain ⟨he, hi, ⟨j, rfl⟩, ⟨k, hk⟩, hm, f0, c0⟩ := hc
  have i0 : i * c⁻¹ ≠ 0 := by
    have := L.pow.ne_zero _ _ hF.self_of_nhds.1.2
    refine mul_ne_zero (fun z => this ?_) (inv_ne_zero c0)
    rw [z] at hi
    have g0 : g = 0 := (mul_eq_zero.1 (by linear_combination hi : c * g = 0)).resolve_left c0
    rw [z, g0]; ring
  obtain ⟨e0, hE⟩ := L.euler_even_varying E c0 he f0 (hF.mono fun v h => ⟨h.2.1, L.pow.ne_zero _ _ h.2.2⟩)
  have hz : ∀ {u r : 𝕜} (i : ℤ), r = i → u ≠ 0 → P.powDefined u r ∧ P.pow u r = u ^ i := fun i h u0 => by
    subst h; exact ⟨L.pow.int_defined _ _ u0, L.pow.pow_int _ _⟩
  obtain ⟨a1, a2⟩ := hz (u := f) k hk f0
  obtain ⟨b1, b2⟩ := hz (u := 2) (r := 2 * m + j + 1) (k + j + 1) (by push_cast; rw [hk]) two_ne_zero
  obtain ⟨b3, b4⟩ := hz (u := e) (r := j + 1) (j + 1) (by push_cast; rfl) e0
  rw [a2, b2, b4]
  refine ⟨1 * (2 ^ (k + j + 1) * e ^ (j + 1) * f ^ k)⁻¹ * P.pow (i * c⁻¹) m,
    fun v => e * (e * v + f * I.root (a + c * v ^ 2) 2) * (f * I.root (a + c * v ^ 2) 2)⁻¹, ?_⟩
  filter_upwards [hF, hE] with v ⟨⟨h0, h1⟩, h2, h3⟩ ⟨sq, r0, y0, k1, k2, hd⟩
  have s1 : g + i * v ^ 2 = i * c⁻¹ * (a + c * v ^ 2) := by
    field_simp; linear_combination hi
  have hM : P.pow (g + i * v ^ 2) m = P.pow (i * c⁻¹) m * I.root (a + c * v ^ 2) 2 ^ k := by
    rw [s1] at h1 ⊢
    rw [(O.scale _ _ _ (hm.imp id fun h => h.2) h1).2.2, ← T.pow _ _ h2 (fun h => r0 (by rw [h] at sq ⊢; exact pow_eq_zero_iff two_ne_zero |>.1 sq)),
      hk, L.pow.pow_int]
  have M1 := (O.scale _ _ _ (hm.imp id fun h => h.2) (s1 ▸ h1)).1
  have v0 := L.pow.ne_zero _ _ h0
  obtain ⟨c1, c2⟩ := hz (u := 2 * f * I.root (a + c * v ^ 2) 2 * (e * v + f * I.root (a + c * v ^ 2) 2))
    (r := 2 * m + 1) (k + 1) (by push_cast; rw [hk]) (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero f0) r0) y0)
  obtain ⟨d1, d2⟩ := hz (u := 2 * e * v * (e * v + f * I.root (a + c * v ^ 2) 2)) (r := j) j rfl
    (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero e0) v0) y0)
  have p1 := L.pow.defined_of_eq (q := n + -1 * 2 * m + -1 * j + -1 * 2) (-k - j - 2) h3 (by push_cast; linear_combination -hk)
  have p2 := L.pow.pow_eq (p := n) (q := n + -1 * 2 * m + -1 * j + -1 * 2) (-k - j - 2) y0 (by push_cast; linear_combination -hk)
  rw [k1, k2, hM, c2, d2, p2, L.pow.pow_int]
  refine ⟨⟨h2, hd, mul_ne_zero (mul_ne_zero e0 y0) (inv_ne_zero (mul_ne_zero f0 r0))⟩,
    ⟨⟨⟨⟨⟨.inr b1, b3⟩, .inr a1⟩, mul_ne_zero (mul_ne_zero (zpow_ne_zero _ two_ne_zero) (zpow_ne_zero _ e0)) (zpow_ne_zero _ f0)⟩, c0, M1⟩, rfl⟩,
    ⟨⟨.inr p1, d1⟩, .inr c1⟩, ?_⟩
  generalize P.pow (e * v + f * I.root (a + c * v ^ 2) 2) n = Yn
  generalize e * v + f * I.root (a + c * v ^ 2) 2 = Y at y0 ⊢
  have t0 := two_ne_zero (α := 𝕜)
  rw [mul_zpow, mul_zpow, mul_zpow, mul_zpow, mul_zpow, mul_zpow, zpow_add_one₀ f0, zpow_add_one₀ r0, zpow_add_one₀ y0,
    zpow_add_one₀ e0, zpow_sub₀ y0, zpow_sub₀ y0, zpow_neg, zpow_add_one₀ t0, zpow_add_one₀ t0, zpow_add₀ t0]
  have q1 := zpow_ne_zero k f0
  have q2 := zpow_ne_zero k y0
  have q3 := zpow_ne_zero k t0
  have q4 := zpow_ne_zero j t0
  have q5 := zpow_ne_zero j e0
  have q6 := zpow_ne_zero j y0
  generalize f ^ k = A at q1 ⊢; generalize Y ^ k = B at q2 ⊢; generalize (2 : 𝕜) ^ k = C at q3 ⊢
  generalize (2 : 𝕜) ^ j = D at q4 ⊢; generalize e ^ j = F at q5 ⊢; generalize Y ^ j = G at q6 ⊢
  generalize I.root (_ + _ * _ ^ 2) 2 = R at r0 ⊢
  norm_cast
  field_simp

theorem rule20_fractional_real : rule20.HoldsF .real :=
  rule20_subst Laws.real NearLaws.real .real (.realWith Interp.real.ext)

theorem rule20_fractional_complex : rule20.HoldsF .complex :=
  rule20_subst Laws.complex NearLaws.complex .complex (.complexWith Interp.complex.ext)

/-- RUBI 1.3.3 #14, for an integrand `F` that has the value of the printed one, where it leaves out the points at which `y` is constant. -/
theorem rule21_subst {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) (O : NearLaws I P) (E : RootEdge I) (T : PowersOfRoots I P) 
    {cs : List Cond} {F : Expr} (Q : (String → 𝕜) → Prop) (hd : ∀ ρ, DefinedF I P ρ F → Dom I P ρ rule21.body ∧ Q ρ)
    (hv : ∀ ρ, evalF I P ρ F = val I P ρ rule21.body)
    (h : ∀ env t, Conds I P env cs → (∀ᶠ v in 𝓝 t, Dom I P (Function.update env "x" v) rule21.body ∧ Q (Function.update env "x" v)) →
      (env "e" ^ 2 + -1 * env "c" * env "f" ^ 2 = 0 ∧ env "c" * env "g" + -1 * env "a" * env "i" = 0 ∧ env "c" * env "h" + -1 * env "b" * env "i" = 0 ∧ (∃ k : ℤ, 2 * env "m" = k) ∧ ((∃ k : ℤ, env "m" = k) ∨ (env "c" ≠ 0 ∧ I.lt 0 (env "i" * (env "c")⁻¹))) ∧ env "f" ≠ 0 ∧ env "c" ≠ 0) ∧
      ∀ᶠ v in 𝓝 t, -2 * env "d" * env "e" + env "b" * env "f" ^ 2 + 2 * env "e" * (env "d" + env "e" * v + env "f" * I.root (env "a" + env "b" * v + env "c" * v ^ 2) 2) ≠ 0) :
    AntiderivSubstHoldsF I P "x" cs F rule21.result rule21.integrals rule21.substs := by
  refine L.subst_local Q (by decide) hd hv fun env hc t hF => ?_
  obtain ⟨hc, hW⟩ := h env t hc hF
  replace hF := hF.mono fun v h => h.1
  clear h hd hv
  simp only [rule21] at hF ⊢
  read_rule at hF ⊢
  generalize env "g" = g, env "h" = h, env "i" = i, env "d" = d, env "e" = e, env "f" = f, env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "m" = m at hc hW hF ⊢
  obtain ⟨he, hi, hh, ⟨k, hk⟩, hm, f0, c0⟩ := hc
  have i0 : i * c⁻¹ ≠ 0 := by
    have := L.pow.ne_zero _ _ hF.self_of_nhds.1
    refine mul_ne_zero (fun z => this ?_) (inv_ne_zero c0)
    rw [z] at hi hh
    have g0 : g = 0 := (mul_eq_zero.1 (by linear_combination hi : c * g = 0)).resolve_left c0
    have h0 : h = 0 := (mul_eq_zero.1 (by linear_combination hh : c * h = 0)).resolve_left c0
    rw [z, g0, h0]; ring
  have hz : ∀ {u r : 𝕜} (i : ℤ), r = i → u ≠ 0 → P.powDefined u r ∧ P.pow u r = u ^ i := fun i h u0 => by
    subst h; exact ⟨L.pow.int_defined _ _ u0, L.pow.pow_int _ _⟩
  obtain ⟨a1, a2⟩ := hz (u := f) k hk f0
  rw [a2]
  refine ⟨2 * (f ^ k)⁻¹ * P.pow (i * c⁻¹) m,
    fun v => (-2 * d * e + b * f ^ 2 + 2 * e * (d + e * v + f * I.root (a + b * v + c * v ^ 2) 2)) * (2 * f * I.root (a + b * v + c * v ^ 2) 2)⁻¹, ?_⟩
  filter_upwards [hF, L.euler_shift_varying E (d := d) he f0 (hF.and hW |>.mono fun v ⟨h, hw⟩ => ⟨h.2.1, hw⟩)] with v ⟨h1, h2, h3⟩ ⟨sq, r0, W0, k1, hd⟩
  have s1 : g + h * v + i * v ^ 2 = i * c⁻¹ * (a + b * v + c * v ^ 2) := by
    field_simp; linear_combination hi + v * hh
  have hM : P.pow (g + h * v + i * v ^ 2) m = P.pow (i * c⁻¹) m * I.root (a + b * v + c * v ^ 2) 2 ^ k := by
    rw [s1] at h1 ⊢
    rw [(O.scale _ _ _ (hm.imp id fun h => h.2) h1).2.2, ← T.pow _ _ h2 (fun h => r0 (by rw [h] at sq ⊢; exact pow_eq_zero_iff two_ne_zero |>.1 sq)),
      hk, L.pow.pow_int]
  have M1 := (O.scale _ _ _ (hm.imp id fun h => h.2) (s1 ▸ h1)).1
  obtain ⟨b1, b2⟩ := hz (u := f * I.root (a + b * v + c * v ^ 2) 2 *
      (-2 * d * e + b * f ^ 2 + 2 * e * (d + e * v + f * I.root (a + b * v + c * v ^ 2) 2))) (r := 2 * m + 1) (k + 1) (by push_cast; rw [hk])
    (mul_ne_zero (mul_ne_zero f0 r0) W0)
  obtain ⟨c1, c2⟩ := hz (u := -2 * d * e + b * f ^ 2 + 2 * e * (d + e * v + f * I.root (a + b * v + c * v ^ 2) 2))
    (r := 2 * (m + 1)) (k + 2) (by push_cast; linear_combination hk) W0
  rw [k1, hM, b2, c2]
  refine ⟨⟨h2, hd, mul_ne_zero W0 (inv_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero f0) r0))⟩,
    ⟨⟨⟨.inr a1, zpow_ne_zero _ f0⟩, c0, M1⟩, rfl⟩, ⟨⟨h3, .inr b1⟩, .inr c1, zpow_ne_zero _ W0⟩, ?_⟩
  generalize -2 * d * e + b * f ^ 2 + 2 * e * (d + e * v + f * I.root (a + b * v + c * v ^ 2) 2) = W at W0 ⊢
  rw [mul_zpow, mul_zpow, zpow_add_one₀ f0, zpow_add_one₀ r0, zpow_add_one₀ W0, zpow_add₀ W0]
  have q1 := zpow_ne_zero k f0
  have q2 := zpow_ne_zero k W0
  generalize f ^ k = A at q1 ⊢; generalize W ^ k = B at q2 ⊢
  generalize I.root (_ + _ * _ ^ 2) 2 = R at r0 ⊢
  norm_cast
  field_simp

theorem rule21_base {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) (O : NearLaws I P) (E : RootEdge I) (T : PowersOfRoots I P) :
    AntiderivSubstHoldsF I P "x" rule21.conditions rule21.body rule21.result rule21.integrals rule21.substs := by
  refine rule21_subst L O E T (fun _ => True) (fun ρ h => ⟨(L.read _ _).2.1 h, trivial⟩) (fun ρ => (L.read _ _).1) fun env t hc hF => ?_
  simp only [rule21] at hc hF
  read_rule at hc hF
  generalize env "g" = g, env "h" = h, env "i" = i, env "d" = d, env "e" = e, env "f" = f, env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "m" = m at hc hF ⊢
  obtain ⟨he, hi, hh, ⟨k, hk⟩, hm, f0, c0, D0⟩ := hc
  exact ⟨⟨he, hi, hh, ⟨k, hk⟩, hm, f0, c0⟩, (L.euler_shift E (d := d) D0 he f0 (hF.mono fun v h => h.2.1)).mono fun v h => h.2.2.1⟩

theorem rule21_fractional_real : rule21.HoldsF .real :=
  rule21_base Laws.real NearLaws.real .real (.realWith Interp.real.ext)

theorem rule21_fractional_complex : rule21.HoldsF .complex :=
  rule21_base Laws.complex NearLaws.complex .complex (.complexWith Interp.complex.ext)

/-- RUBI 1.3.3 #15, for an integrand `F` that has the value of the printed one, where it leaves out the points at which `y` is constant. -/
theorem rule22_subst {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) (O : NearLaws I P) (E : RootEdge I) (T : PowersOfRoots I P) 
    {cs : List Cond} {F : Expr} (Q : (String → 𝕜) → Prop) (hd : ∀ ρ, DefinedF I P ρ F → Dom I P ρ rule22.body ∧ Q ρ)
    (hv : ∀ ρ, evalF I P ρ F = val I P ρ rule22.body)
    (h : ∀ env t, Conds I P env cs → (∀ᶠ v in 𝓝 t, Dom I P (Function.update env "x" v) rule22.body ∧ Q (Function.update env "x" v)) →
      (env "e" ^ 2 + -1 * env "c" * env "f" ^ 2 = 0 ∧ env "c" * env "g" + -1 * env "a" * env "i" = 0 ∧ (∃ k : ℤ, 2 * env "m" = k) ∧ ((∃ k : ℤ, env "m" = k) ∨ (env "c" ≠ 0 ∧ I.lt 0 (env "i" * (env "c")⁻¹))) ∧ env "f" ≠ 0 ∧ env "c" ≠ 0) ∧
      ∀ᶠ v in 𝓝 t, env "e" * v + env "f" * I.root (env "a" + env "c" * v ^ 2) 2 ≠ 0) :
    AntiderivSubstHoldsF I P "x" cs F rule22.result rule22.integrals rule22.substs := by
  refine L.subst_local Q (by decide) hd hv fun env hc t hF => ?_
  obtain ⟨hc, hW⟩ := h env t hc hF
  replace hF := hF.mono fun v h => h.1
  clear h hd hv
  simp only [rule22] at hF ⊢
  read_rule at hF ⊢
  generalize env "g" = g, env "i" = i, env "d" = d, env "e" = e, env "f" = f, env "a" = a, env "c" = c, env "n" = n, env "m" = m at hc hW hF ⊢
  obtain ⟨he, hi, ⟨k, hk⟩, hm, f0, c0⟩ := hc
  have i0 : i * c⁻¹ ≠ 0 := by
    have := L.pow.ne_zero _ _ hF.self_of_nhds.1
    refine mul_ne_zero (fun z => this ?_) (inv_ne_zero c0)
    rw [z] at hi
    have g0 : g = 0 := (mul_eq_zero.1 (by linear_combination hi : c * g = 0)).resolve_left c0
    rw [z, g0]; ring
  obtain ⟨e0, hE⟩ := L.euler_even_varying E c0 he f0 (hF.and hW |>.mono fun v ⟨h, hw⟩ => ⟨h.2.1, hw⟩)
  have hz : ∀ {u r : 𝕜} (i : ℤ), r = i → u ≠ 0 → P.powDefined u r ∧ P.pow u r = u ^ i := fun i h u0 => by
    subst h; exact ⟨L.pow.int_defined _ _ u0, L.pow.pow_int _ _⟩
  obtain ⟨a1, a2⟩ := hz (u := f) k hk f0
  obtain ⟨b1, b2⟩ := hz (u := 2) (r := 2 * m + 1) (k + 1) (by push_cast; rw [hk]) two_ne_zero
  rw [a2, b2]
  refine ⟨1 * (2 ^ (k + 1) * e * f ^ k)⁻¹ * P.pow (i * c⁻¹) m,
    fun v => e * (e * v + f * I.root (a + c * v ^ 2) 2) * (f * I.root (a + c * v ^ 2) 2)⁻¹, ?_⟩
  filter_upwards [hF, hE] with v ⟨h1, h2, h3⟩ ⟨sq, r0, y0, k1, k2, hd⟩
  have s1 : g + i * v ^ 2 = i * c⁻¹ * (a + c * v ^ 2) := by
    field_simp; linear_combination hi
  have hM : P.pow (g + i * v ^ 2) m = P.pow (i * c⁻¹) m * I.root (a + c * v ^ 2) 2 ^ k := by
    rw [s1] at h1 ⊢
    rw [(O.scale _ _ _ (hm.imp id fun h => h.2) h1).2.2, ← T.pow _ _ h2 (fun h => r0 (by rw [h] at sq ⊢; exact pow_eq_zero_iff two_ne_zero |>.1 sq)),
      hk, L.pow.pow_int]
  have M1 := (O.scale _ _ _ (hm.imp id fun h => h.2) (s1 ▸ h1)).1
  have e1 : d ^ 2 + a * f ^ 2 + -1 * 2 * d * (d + e * v + f * I.root (a + c * v ^ 2) 2) +
      (d + e * v + f * I.root (a + c * v ^ 2) 2) ^ 2 =
        2 * f * I.root (a + c * v ^ 2) 2 * (e * v + f * I.root (a + c * v ^ 2) 2) := by linear_combination k1
  have e2 : -1 * d + (d + e * v + f * I.root (a + c * v ^ 2) 2) = e * v + f * I.root (a + c * v ^ 2) 2 := by ring
  obtain ⟨c1, c2⟩ := hz (u := 2 * f * I.root (a + c * v ^ 2) 2 * (e * v + f * I.root (a + c * v ^ 2) 2))
    (r := 2 * m + 1) (k + 1) (by push_cast; rw [hk]) (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero f0) r0) y0)
  obtain ⟨d1, d2⟩ := hz (u := e * v + f * I.root (a + c * v ^ 2) 2)
    (r := 2 * (m + 1)) (k + 2) (by push_cast; linear_combination hk) y0
  rw [e1, e2, hM, c2, d2]
  refine ⟨⟨h2, (hd.const_add d).congr_of_eventuallyEq (.of_forall fun w => by ring),
    mul_ne_zero (mul_ne_zero e0 y0) (inv_ne_zero (mul_ne_zero f0 r0))⟩,
    ⟨⟨⟨⟨.inr b1, .inr a1⟩, mul_ne_zero (mul_ne_zero (zpow_ne_zero _ two_ne_zero) e0) (zpow_ne_zero _ f0)⟩, c0, M1⟩, rfl⟩,
    ⟨⟨h3, .inr c1⟩, .inr d1, zpow_ne_zero _ y0⟩, ?_⟩
  generalize P.pow (d + e * v + f * I.root (a + c * v ^ 2) 2) n = Yn
  generalize e * v + f * I.root (a + c * v ^ 2) 2 = Y at y0 ⊢
  rw [mul_zpow, mul_zpow, mul_zpow, zpow_add_one₀ f0, zpow_add_one₀ r0, zpow_add_one₀ y0, zpow_add₀ y0]
  have q1 := zpow_ne_zero k f0
  have q2 := zpow_ne_zero k y0
  have q3 := zpow_ne_zero (k + 1) (two_ne_zero (α := 𝕜))
  generalize f ^ k = A at q1 ⊢; generalize Y ^ k = B at q2 ⊢; generalize (2 : 𝕜) ^ (k + 1) = C at q3 ⊢
  generalize I.root (_ + _ * _ ^ 2) 2 = R at r0 ⊢
  norm_cast
  field_simp

theorem rule22_base {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) (O : NearLaws I P) (E : RootEdge I) (T : PowersOfRoots I P) :
    AntiderivSubstHoldsF I P "x" rule22.conditions rule22.body rule22.result rule22.integrals rule22.substs := by
  refine rule22_subst L O E T (fun _ => True) (fun ρ h => ⟨(L.read _ _).2.1 h, trivial⟩) (fun ρ => (L.read _ _).1) fun env t hc hF => ?_
  simp only [rule22] at hc hF
  read_rule at hc hF
  generalize env "g" = g, env "i" = i, env "d" = d, env "e" = e, env "f" = f, env "a" = a, env "c" = c, env "n" = n, env "m" = m at hc hF ⊢
  obtain ⟨he, hi, ⟨k, hk⟩, hm, f0, a0, c0⟩ := hc
  exact ⟨⟨he, hi, ⟨k, hk⟩, hm, f0, c0⟩, ((L.euler_even E a0 c0 he f0 (hF.mono fun v h => h.2.1)).2).mono fun v h => h.2.2.1⟩

theorem rule22_fractional_real : rule22.HoldsF .real :=
  rule22_base Laws.real NearLaws.real .real (.realWith Interp.real.ext)

theorem rule22_fractional_complex : rule22.HoldsF .complex :=
  rule22_base Laws.complex NearLaws.complex .complex (.complexWith Interp.complex.ext)

end OSR.Rubi.S1_4_3
