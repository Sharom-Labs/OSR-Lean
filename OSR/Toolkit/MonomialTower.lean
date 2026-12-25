module

public import OSR.Toolkit.CarriedIntegrand
public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.PowerSubstitution
public import OSR.Toolkit.RootSubstitution

@[expose] public section

/-!
# Powers of `c x^q`

`MonomialAt` and `TowerAt` say at which points `(c x^q)^p = c^p x^(q p)` and `(x^r)^s = x^(r s)` hold.
-/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- What a power of `c x^q` needs, at one point `x`: every power of it is `c^p x^(q p)`. -/
structure MonomialAt {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} (P : PowerExt I) (c x q : 𝕜) : Prop where
  base : ∀ p, P.powDefined x p
  coeff : ∀ p, P.powDefined c p
  dom : ∀ p, P.powDefined (c * P.pow x q) p
  pow : ∀ p, P.pow (c * P.pow x q) p = P.pow c p * P.pow x (q * p)

/-- `(x^r)^s = x^(r s)` for every `s`, at one point `x`. -/
def TowerAt {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} (P : PowerExt I) (x r : 𝕜) : Prop :=
  ∀ s, P.powDefined (P.pow x r) s ∧ P.pow (P.pow x r) s = P.pow x (r * s)

theorem TowerAt.real {x : ℝ} (hx : 0 < x) (r : ℝ) : TowerAt PowerExt.real x r := fun s =>
  ⟨.inl (Real.rpow_pos_of_pos hx _), (Real.rpow_mul hx.le _ _).symm⟩

theorem MonomialAt.real {c x : ℝ} (hc : 0 < c) (hx : 0 < x) (q : ℝ) : MonomialAt PowerExt.real c x q where
  base _ := .inl hx
  coeff _ := .inl hc
  dom _ := .inl (mul_pos hc (Real.rpow_pos_of_pos hx _))
  pow p := by
    change (c * x ^ q) ^ p = c ^ p * x ^ (q * p)
    rw [Real.mul_rpow hc.le (Real.rpow_pos_of_pos hx _).le, ← Real.rpow_mul hx.le]

/-- A real exponent `r` with `|r| ≤ 1` keeps `r arg x` in `(-π, π)`. -/
theorem TowerAt.complex {x : ℂ} (hx : x ∈ Complex.slitPlane) {r : ℝ} (hr : |r| ≤ 1) : TowerAt PowerExt.complex x (r : ℂ) := by
  intro s
  obtain ⟨r2, r1⟩ := abs_le.1 hr
  have x0 := Complex.slitPlane_ne_zero hx
  have a1 := Complex.neg_pi_lt_arg x
  have a2 := lt_of_le_of_ne (Complex.arg_le_pi x) (Complex.mem_slitPlane_iff_arg.1 hx).1
  have e : (Complex.log x * r).im = Complex.arg x * r := by rw [Complex.im_mul_ofReal, Complex.log_im]
  have k : |Complex.arg x * r| < Real.pi := by
    rw [abs_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (abs_nonneg _) hr) (abs_lt.2 ⟨a1, a2⟩)
  obtain ⟨b1, b2⟩ := abs_lt.1 k
  refine ⟨.inl (Complex.mem_slitPlane_iff_arg.2 ⟨?_, by change x ^ (r : ℂ) ≠ 0; simp [Complex.cpow_eq_zero_iff, x0]⟩), ?_⟩
  · change Complex.arg (x ^ (r : ℂ)) ≠ _
    rw [Complex.cpow_def_of_ne_zero x0, Complex.arg_exp, toIocMod_eq_self Real.two_pi_pos |>.2 (by rw [e]; constructor <;> linarith), e]
    exact b2.ne
  · change (x ^ (r : ℂ)) ^ s = x ^ ((r : ℂ) * s)
    rw [← Complex.cpow_mul _ (by rw [e]; exact b1) (by rw [e]; exact b2.le)]

theorem MonomialAt.complex {c : ℝ} (hc : 0 < c) {x : ℂ} (hx : x ∈ Complex.slitPlane) {r : ℝ} (hr : |r| ≤ 1) :
    MonomialAt PowerExt.complex (c : ℂ) x r := by
  have hT := TowerAt.complex hx hr
  have key := fun p => NearLaws.complex.scale_mul (c : ℂ) (PowerExt.complex.pow x r) p (.inr ⟨rfl, rfl, by simpa using hc⟩)
    (by exact_mod_cast hc.ne') (hT p).1
  refine ⟨fun _ => .inl hx, fun p => .inl (Complex.ofReal_mem_slitPlane.2 hc), key, fun p => ?_⟩
  rw [(NearLaws.complex.scale _ _ _ (.inr ⟨rfl, rfl, by simpa using hc⟩) (key p)).2.2, (hT p).2]

/-- `-1 ≤ q ≤ 1`, as the conditions of a rule over ℂ say it. -/
theorem abs_le_one_of_lt {q : ℂ} (h1 : Interp.complex.lt q 1 ∨ 1 = q) (h2 : Interp.complex.lt (-1) q ∨ q = -1) :
    ∃ r : ℝ, q = r ∧ |r| ≤ 1 := by
  rcases h1 with ⟨h3, -, h4⟩ | rfl
  · refine ⟨q.re, Complex.ext rfl h3, abs_le.2 ⟨?_, by simpa using h4.le⟩⟩
    rcases h2 with ⟨-, -, h5⟩ | rfl
    · simpa using h5.le
    · simp
  · exact ⟨1, by simp, by simp⟩
/-- Where `c x^r` is off the cut for `c > 0` and `0 < |r| ≤ 1`, so is `x`. -/
theorem slit_of_monomial {c : ℝ} (hc : 0 < c) {x : ℂ} {r : ℝ} (r0 : r ≠ 0) (hr : |r| ≤ 1)
    (h : PowerExt.complex.powDefined x (r : ℂ)) (hu : (c : ℂ) * PowerExt.complex.pow x r ∈ Complex.slitPlane) :
    x ∈ Complex.slitPlane := by
  refine h.elim id fun ⟨x0, j, hj⟩ => ?_
  have hj' : r = (j : ℝ) := by exact_mod_cast hj
  have hs : ∀ z : ℂ, (c : ℂ) * z ∈ Complex.slitPlane → z ∈ Complex.slitPlane := fun z hz => by
    rw [Complex.mem_slitPlane_iff] at hz ⊢
    simpa [hc, hc.ne'] using hz
  have h1 := hs _ hu
  rw [hj, Laws.complex.pow.pow_int] at h1
  obtain ⟨a1, a2⟩ := abs_le.1 hr
  rw [hj'] at a1 a2 r0
  have b1 : -1 ≤ j := by exact_mod_cast a1
  have b2 : j ≤ 1 := by exact_mod_cast a2
  have b3 : j ≠ 0 := by exact_mod_cast r0
  rcases (by omega : j = 1 ∨ j = -1) with rfl | rfl
  · simpa using h1
  · simpa using inv_mem_slitPlane h1

/-- An odd integer power of a negative number is negative: `x^q > 0` with a value makes `x` positive, unless `q` is an even
integer. -/
theorem pos_of_odd {x q : ℝ} (hq : (¬∃ k : ℤ, q = k) ∨ ∃ k : ℤ, (q + 1) * 2⁻¹ = k) (h : PowerExt.real.powDefined x q)
    (hu : 0 < PowerExt.real.pow x q) : 0 < x := by
  refine h.elim id fun ⟨x0, i, hi⟩ => ?_
  obtain ⟨k, hk⟩ := hq.resolve_left fun h => h ⟨i, hi⟩
  have e : i = 2 * k - 1 := by
    have : (i : ℝ) = 2 * k - 1 := by rw [← hk, ← hi]; ring
    exact_mod_cast this
  rw [hi, Laws.real.pow.pow_int] at hu
  have ho : Odd i := ⟨k - 1, by omega⟩
  exact ho.zpow_pos_iff.1 hu
theorem TowerAt.realWith (E : Ext ℝ) {x r : ℝ} (h : TowerAt PowerExt.real x r) : TowerAt (PowerExt.realWith E) x r := h
theorem TowerAt.complexWith (E : Ext ℂ) {x r : ℂ} (h : TowerAt PowerExt.complex x r) : TowerAt (PowerExt.complexWith E) x r := h
theorem MonomialAt.realWith (E : Ext ℝ) {c x q : ℝ} (h : MonomialAt PowerExt.real c x q) :
    MonomialAt (PowerExt.realWith E) c x q := ⟨h.base, h.coeff, h.dom, h.pow⟩
theorem MonomialAt.complexWith (E : Ext ℂ) {c x q : ℂ} (h : MonomialAt PowerExt.complex c x q) :
    MonomialAt (PowerExt.complexWith E) c x q := ⟨h.base, h.coeff, h.dom, h.pow⟩

end OSR.Toolkit
