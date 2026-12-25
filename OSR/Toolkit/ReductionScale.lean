module

public import OSR.Toolkit.ReductionFormula
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import OSR.FractionalPower.ComplexArccosh
import OSR.Toolkit.EllipticRoot

@[expose] public section

/-!
# Constant factors and endpoints in reduction formulas

Results with a constant power `c^p` or a root `√d` that is split off from `(c x)^p` or
`√(d + e x²)`, integrands with `arcsin` and `arccos`, which have no derivative at the endpoints of
their domain, and rules with the excluded point `x = 0`.
-/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The factor `c` of `(c x)^p` splits off when `p` is an integer or `0 < c`. -/
structure PositiveScaleLaws (I : FieldInterpretation 𝕜) (P : PowerExtension I) : Prop where
  scale : ∀ c x p : 𝕜, ((∃ k : ℤ, p = k) ∨ I.lt 0 c) → c ≠ 0 → P.powDefined x p →
    P.powDefined (c * x) p
  root : ∀ d u : 𝕜, I.lt 0 d → I.rootDefined u 2 → I.root (d * u) 2 = I.root d 2 * I.root u 2
  neg_mul_pos : ∀ a b : 𝕜, I.lt 0 a → I.lt b 0 → I.lt 0 (-b) ∧ I.lt 0 (-(a * b))

theorem PositiveScaleLaws.real : PositiveScaleLaws FieldInterpretation.real PowerExtension.real where
  scale c x p h hc := by
    rintro (hx | ⟨hx, k, hk⟩)
    · rcases h with ⟨k, hk⟩ | h
      · exact .inr ⟨mul_ne_zero hc hx.ne', k, hk⟩
      · exact .inl (mul_pos h hx)
    · exact .inr ⟨mul_ne_zero hc hx, k, hk⟩
  root d u hd _ := Real.sqrt_mul (le_of_lt hd) u
  neg_mul_pos _ _ ha hb := ⟨neg_pos.2 hb, neg_pos.2 (mul_neg_of_pos_of_neg ha hb)⟩

theorem PositiveScaleLaws.complex : PositiveScaleLaws FieldInterpretation.complex PowerExtension.complex where
  scale c x p h hc := by
    rintro (hx | ⟨hx, k, hk⟩)
    · rcases h with ⟨k, hk⟩ | h
      · exact .inr ⟨mul_ne_zero hc (Complex.slitPlane_ne_zero hx), k, hk⟩
      · refine .inl ?_
        obtain ⟨h0, h1, h2⟩ := h
        simp only [Complex.zero_im, Complex.zero_re] at h0 h1 h2
        have h1 : c.im = 0 := h1
        rw [Complex.mem_slitPlane_iff] at hx ⊢
        simp only [Complex.mul_re, Complex.mul_im, h1, zero_mul, sub_zero, add_zero]
        exact hx.imp (mul_pos h2) (mul_ne_zero h2.ne')
    · exact .inr ⟨mul_ne_zero hc hx, k, hk⟩
  root d u hd hu := by
    refine ((EllipticRadicandLaws.complex FieldInterpretation.complex.ext).mul d u hd ?_).2
    refine ⟨hu.1, ?_⟩
    rcases hu.2 with h | h
    · refine .inl ?_
      obtain ⟨-, h1, h2⟩ := hd
      have h1 : d.im = 0 := by simpa using h1
      have h2 : 0 < d.re := h2
      rw [Complex.mem_slitPlane_iff] at h ⊢
      simp only [Complex.mul_re, Complex.mul_im, h1, zero_mul, sub_zero, add_zero]
      exact h.imp (mul_pos h2) (mul_ne_zero h2.ne')
    · exact .inr (by rw [h, mul_zero])
  neg_mul_pos a b ha hb := by
    obtain ⟨-, a1, a2⟩ := ha
    obtain ⟨b1, -, b2⟩ := hb
    have a1 : a.im = 0 := by simpa using a1
    have b1 : b.im = 0 := by simpa using b1
    have a2 : 0 < a.re := a2
    have b2 : b.re < 0 := b2
    exact ⟨⟨rfl, by simp [b1], by simpa using b2⟩,
      ⟨rfl, by simp [a1, b1], by simpa [a1, b1] using mul_neg_of_pos_of_neg a2 b2⟩⟩

theorem PositiveScaleLaws.realWithHeads (E : HeadInterpretation ℝ) :
    PositiveScaleLaws (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) :=
  ⟨real.scale, real.root, real.neg_mul_pos⟩

theorem PositiveScaleLaws.complexWithHeads (E : HeadInterpretation ℂ) :
    PositiveScaleLaws (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) :=
  ⟨complex.scale, complex.root, complex.neg_mul_pos⟩

/-- The root of a multiple `v = d u` with `0 < d`. -/
theorem PositiveScaleLaws.root_eq_mul_root_of_pos (S : PositiveScaleLaws I P) {d u v : 𝕜} (hd : I.lt 0 d)
    (hu : I.rootDefined u 2) (e : v = d * u) : I.root v 2 = I.root d 2 * I.root u 2 :=
  e ▸ S.root d u hd hu

/-- `√(d₁ + d₁ u) √(d₂ - d₂ u) = √(-d₁ d₂) √(-1 + u) √(1 + u)` for `d₂ < 0 < d₁`, solved for the
constant root. -/
theorem root_eq_mul_roots_of_linear_radicands (S : PositiveScaleLaws I P) (L : InterpretationLaws I P) {d₁ d₂ u v₁ v₂ w u₁ u₂ : 𝕜} (h₁ : I.lt 0 d₁)
    (h₂ : I.lt d₂ 0) (hp : I.rootDefined (1 + u) 2) (hm : I.rootDefined (-1 + u) 2)
    (np : I.root u₁ 2 ≠ 0) (nm : I.root u₂ 2 ≠ 0) (e₁ : v₁ = d₁ * (1 + u))
    (e₂ : v₂ = -d₂ * (-1 + u)) (e : w = d₁ * -d₂) (f₁ : u₁ = 1 + u) (f₂ : u₂ = -1 + u) :
    I.root w 2 = I.root v₁ 2 * I.root v₂ 2 * (I.root u₂ 2)⁻¹ * (I.root u₁ 2)⁻¹ := by
  subst f₁ f₂
  have h := (S.neg_mul_pos _ _ h₁ h₂).1
  rw [S.root_eq_mul_root_of_pos h₁ hp e₁, S.root_eq_mul_root_of_pos h hm e₂, S.root_eq_mul_root_of_pos h₁ (L.root_of_pos _ h).1 e]
  field_simp

/-- `QuadraticRadicandNonzeroLaw.quadratic` for a radicand `a + b x² + c x⁴`. -/
theorem even_quartic_ne_zero_of_eventually_root_defined [CompleteSpace 𝕜] [CharZero 𝕜] (E : QuadraticRadicandNonzeroLaw I) {a b c t : 𝕜}
    (h : ∀ᶠ v in 𝓝 t, I.rootDefined (a + b * v ^ 2 + c * v ^ 4) 2) (ha : a ≠ 0)
    (hd : b ^ 2 - 4 * a * c ≠ 0) : a + b * t ^ 2 + c * t ^ 4 ≠ 0 := by
  rcases eq_or_ne t 0 with rfl | ht
  · simpa using ha
  have hm := (hasStrictDerivAt_pow 2 t).map_nhds_eq (by simpa using ht)
  have h2 : ∀ᶠ w in 𝓝 (t ^ 2), I.rootDefined (a + b * w + c * w ^ 2) 2 := by
    rw [← hm]
    exact h.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv
  exact fun h0 => E.quadratic a b c (t ^ 2) h2 hd (by linear_combination h0)

/-- The power `q` of `x^(k/q)` is the integer power `x^k`. -/
theorem pow_fraction_pow_denominator (L : InterpretationLaws I P) {x e : 𝕜} (h : P.powDefined x e) {q : ℕ} {k : ℤ}
    (hk : (k : 𝕜) = e * q) : P.pow x e ^ q = x ^ k := by
  have h2 := (L.alg.mul_int x e q h).2
  rw [← L.pow.pow_int, hk]
  simpa using h2.symm

/-- An `arcsin` that is defined around a point is not at an endpoint of its domain there. -/
theorem one_sub_sq_ne_zero_of_arcsin_linear (ic : InverseFunctionDerivativeLaws I) {a b x v : 𝕜}
    (h : ∀ᶠ w in 𝓝 x, I.fnDefined .arcsin (a + b * w)) (hb : b ≠ 0) (e : v = a + b * x) :
    1 - v ^ 2 ≠ 0 := by
  subst e
  exact ic.arcsin_ne (fun w => a + b * w) b x h
    (by simpa using ((hasDerivAt_id x).const_mul b).const_add a) hb

theorem sq_sub_one_ne_zero_of_eq_inv {u v : 𝕜} (h0 : v ≠ 0) (h : 1 - u ^ 2 ≠ 0) (e : u = v⁻¹) :
    v ^ 2 - 1 ≠ 0 := fun h1 => h (by subst e; field_simp; linear_combination h1)

theorem sq_add_one_ne_zero_of_eq_inv {u v : 𝕜} (h0 : v ≠ 0) (h : 1 + u ^ 2 ≠ 0) (e : u = v⁻¹) :
    v ^ 2 + 1 ≠ 0 := fun h1 => h (by subst e; field_simp; linear_combination h1)

theorem neg_one_add_ne_zero_of_arccosh_linear (hc : ArccoshDerivativeLaws I) {a b x v : 𝕜}
    (h : ∀ᶠ w in 𝓝 x, I.fnDefined .arccosh (a + b * w)) (hb : b ≠ 0) (e : v = a + b * x) :
    -1 + v ≠ 0 := by
  subst e
  exact hc.ne (fun w => a + b * w) b x h
    (by simpa using ((hasDerivAt_id x).const_mul b).const_add a) hb

theorem neg_one_add_ne_zero_of_arccosh_quadratic (hc : ArccoshDerivativeLaws I) [CharZero 𝕜] {a b x v : 𝕜}
    (h : ∀ᶠ w in 𝓝 x, I.fnDefined .arccosh (a + b * w ^ 2)) (hb : b ≠ 0) (h0 : x ≠ 0)
    (e : v = a + b * x ^ 2) : -1 + v ≠ 0 := by
  subst e
  exact hc.ne (fun w => a + b * w ^ 2) _ x h
    (((hasDerivAt_pow 2 x).const_mul b).const_add a) (by simpa using ⟨hb, h0⟩)

theorem one_sub_sq_ne_zero_of_arcsin_quadratic (ic : InverseFunctionDerivativeLaws I) [CharZero 𝕜] {a b x v : 𝕜}
    (h : ∀ᶠ w in 𝓝 x, I.fnDefined .arcsin (a + b * w ^ 2)) (hb : b ≠ 0) (h0 : x ≠ 0)
    (e : v = a + b * x ^ 2) : 1 - v ^ 2 ≠ 0 := by
  subst e
  exact ic.arcsin_ne (fun w => a + b * w ^ 2) _ x h
    (((hasDerivAt_pow 2 x).const_mul b).const_add a) (by simpa using ⟨hb, h0⟩)

theorem one_sub_sq_ne_zero_of_arccos_quadratic (ic : InverseFunctionDerivativeLaws I) [CharZero 𝕜] {a b x v : 𝕜}
    (h : ∀ᶠ w in 𝓝 x, I.fnDefined .arccos (a + b * w ^ 2)) (hb : b ≠ 0) (h0 : x ≠ 0)
    (e : v = a + b * x ^ 2) : 1 - v ^ 2 ≠ 0 :=
  one_sub_sq_ne_zero_of_arcsin_quadratic ic (h.mono fun _ hw => (ic.arccos_iff _).1 hw) hb h0 e

theorem one_sub_sq_ne_zero_of_arcsin_inv_linear (ic : InverseFunctionDerivativeLaws I) {a b x v : 𝕜}
    (h : ∀ᶠ w in 𝓝 x, I.fnDefined .arcsin (a + b * w)⁻¹) (hb : b ≠ 0) (h0 : a + b * x ≠ 0)
    (e : v = (a + b * x)⁻¹) : 1 - v ^ 2 ≠ 0 := by
  subst e
  have hd : HasDerivAt (fun w => a + b * w) b x := by
    simpa using ((hasDerivAt_id x).const_mul b).const_add a
  exact ic.arcsin_ne (fun w => (a + b * w)⁻¹) _ x h (hd.inv h0)
    (div_ne_zero (neg_ne_zero.2 hb) (pow_ne_zero 2 h0))

theorem one_sub_sq_ne_zero_of_arccos_inv_linear (ic : InverseFunctionDerivativeLaws I) {a b x v : 𝕜}
    (h : ∀ᶠ w in 𝓝 x, I.fnDefined .arccos (a + b * w)⁻¹) (hb : b ≠ 0) (h0 : a + b * x ≠ 0)
    (e : v = (a + b * x)⁻¹) : 1 - v ^ 2 ≠ 0 :=
  one_sub_sq_ne_zero_of_arcsin_inv_linear ic (h.mono fun _ hw => (ic.arccos_iff _).1 hw) hb h0 e

theorem one_sub_sq_ne_zero_of_arccos_linear (ic : InverseFunctionDerivativeLaws I) {a b x v : 𝕜}
    (h : ∀ᶠ w in 𝓝 x, I.fnDefined .arccos (a + b * w)) (hb : b ≠ 0) (e : v = a + b * x) :
    1 - v ^ 2 ≠ 0 :=
  one_sub_sq_ne_zero_of_arcsin_linear ic (h.mono fun _ hw => (ic.arccos_iff _).1 hw) hb e

/-- `tanh`, `cosh`, and `sinh²` in terms of `sech`, and the same for `csch`. -/
theorem tanh_eq_sinh_mul_sech (F : TrigAndExpLaws I) (u : 𝕜) : I.fn .tanh u = I.fn .sinh u * I.fn .sech u := by
  rw [F.tanh_eq, F.sech_eq]

theorem cos_sq_eq_one_sub_sin_sq (F : TrigAndExpLaws I) (u : 𝕜) : I.cos u ^ 2 = 1 - I.sin u ^ 2 := by
  linear_combination F.sq u

theorem coth_eq_cosh_mul_csch (F : TrigAndExpLaws I) (u : 𝕜) : I.fn .coth u = I.fn .cosh u * I.fn .csch u := by
  rw [F.coth_eq, F.csch_eq]

theorem cosh_eq_inv_sech (F : TrigAndExpLaws I) (u : 𝕜) : I.fn .cosh u = (I.fn .sech u)⁻¹ := by
  rw [F.sech_eq, inv_inv]

theorem sinh_eq_inv_csch (F : TrigAndExpLaws I) (u : 𝕜) : I.fn .sinh u = (I.fn .csch u)⁻¹ := by
  rw [F.csch_eq, inv_inv]

theorem sinh_sq_eq_inv_sech_sq_sub_one (F : TrigAndExpLaws I) (u : 𝕜) :
    I.fn .sinh u ^ 2 = (I.fn .sech u)⁻¹ ^ 2 - 1 := by
  rw [← cosh_eq_inv_sech F, F.hsq]; ring

theorem cosh_sq_eq_one_add_inv_csch_sq (F : TrigAndExpLaws I) (u : 𝕜) :
    I.fn .cosh u ^ 2 = 1 + (I.fn .csch u)⁻¹ ^ 2 := by
  rw [← sinh_eq_inv_csch F, F.hsq]

/-- The zeros of `x` are isolated. -/
theorem excludedPointsAreIsolated_x (cs : List Condition) (F : Expr) :
    ExcludedPointsAreIsolatedForAllExponents I P "x" cs F [.var "x"] := by
  intro env _ t _ e he
  obtain rfl : e = .var "x" := by simpa using he
  rcases eq_or_ne t 0 with rfl | ht
  · filter_upwards [self_mem_nhdsWithin] with v hv
    exact ⟨trivial, by simpa [evalWithPowers] using hv⟩
  · filter_upwards [nhdsWithin_le_nhds (eventually_ne_nhds ht)] with v hv
    exact ⟨trivial, by simpa [evalWithPowers] using hv⟩

theorem ArccoshDerivativeLaws.real_with_heads (E : HeadInterpretation ℝ) : ArccoshDerivativeLaws (FieldInterpretation.real.withHeadInterpretation E) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := ArccoshDerivativeLaws.real
  exact ⟨h1, h2, h3, h4, h5⟩

theorem ArccoshDerivativeLaws.complex_with_heads (E : HeadInterpretation ℂ) : ArccoshDerivativeLaws (FieldInterpretation.complex.withHeadInterpretation E) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := ArccoshDerivativeLaws.complex
  exact ⟨h1, h2, h3, h4, h5⟩

end OSR.Toolkit
