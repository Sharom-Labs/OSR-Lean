module

public import OSR.HeadSemantics
import OSR.Toolkit.LinearCombinationNear
import OSR.Toolkit.PowerSubstitution

@[expose] public section

/-!
# Powers of `c x^q`

`PowersOfMonomialSplitAt` and `PowersOfPowerMultiplyAt` say at which points `(c x^q)^p = c^p x^(q p)` and `(x^r)^s = x^(r s)` hold.
-/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- What a power of `c x^q` needs, at one point `x`: every power of it is `c^p x^(q p)`. -/
structure PowersOfMonomialSplitAt {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} (P : PowerExtension I) (c x q : 𝕜) : Prop where
  base : ∀ p, P.powDefined x p
  coeff : ∀ p, P.powDefined c p
  dom : ∀ p, P.powDefined (c * P.pow x q) p
  pow : ∀ p, P.pow (c * P.pow x q) p = P.pow c p * P.pow x (q * p)

/-- `(x^r)^s = x^(r s)` for every `s`, at one point `x`. -/
def PowersOfPowerMultiplyAt {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} (P : PowerExtension I) (x r : 𝕜) : Prop :=
  ∀ s, P.powDefined (P.pow x r) s ∧ P.pow (P.pow x r) s = P.pow x (r * s)

theorem PowersOfPowerMultiplyAt.real {x : ℝ} (hx : 0 < x) (r : ℝ) : PowersOfPowerMultiplyAt PowerExtension.real x r := fun s =>
  ⟨.inl (Real.rpow_pos_of_pos hx _), (Real.rpow_mul hx.le _ _).symm⟩

theorem PowersOfMonomialSplitAt.real {c x : ℝ} (hc : 0 < c) (hx : 0 < x) (q : ℝ) : PowersOfMonomialSplitAt PowerExtension.real c x q where
  base _ := .inl hx
  coeff _ := .inl hc
  dom _ := .inl (mul_pos hc (Real.rpow_pos_of_pos hx _))
  pow p := by
    change (c * x ^ q) ^ p = c ^ p * x ^ (q * p)
    rw [Real.mul_rpow hc.le (Real.rpow_pos_of_pos hx _).le, ← Real.rpow_mul hx.le]

/-- A real exponent `r` with `|r| ≤ 1` keeps `r arg x` in `(-π, π)`. -/
theorem PowersOfPowerMultiplyAt.complex {x : ℂ} (hx : x ∈ Complex.slitPlane) {r : ℝ} (hr : |r| ≤ 1) : PowersOfPowerMultiplyAt PowerExtension.complex x (r : ℂ) := by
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

theorem PowersOfMonomialSplitAt.complex {c : ℝ} (hc : 0 < c) {x : ℂ} (hx : x ∈ Complex.slitPlane) {r : ℝ} (hr : |r| ≤ 1) :
    PowersOfMonomialSplitAt PowerExtension.complex (c : ℂ) x r := by
  have hT := PowersOfPowerMultiplyAt.complex hx hr
  have key := fun p => InterpretationLawsNearPoint.complex.scale_mul (c : ℂ) (PowerExtension.complex.pow x r) p (.inr ⟨rfl, rfl, by simpa using hc⟩)
    (by exact_mod_cast hc.ne') (hT p).1
  refine ⟨fun _ => .inl hx, fun p => .inl (Complex.ofReal_mem_slitPlane.2 hc), key, fun p => ?_⟩
  rw [(InterpretationLawsNearPoint.complex.scale _ _ _ (.inr ⟨rfl, rfl, by simpa using hc⟩) (key p)).2.2, (hT p).2]

/-- `-1 ≤ q ≤ 1`, as the conditions of a rule over ℂ say it. -/
theorem exists_real_eq_and_abs_le_one_of_complex_bounds {q : ℂ} (h1 : FieldInterpretation.complex.lt q 1 ∨ 1 = q) (h2 : FieldInterpretation.complex.lt (-1) q ∨ q = -1) :
    ∃ r : ℝ, q = r ∧ |r| ≤ 1 := by
  rcases h1 with ⟨h3, -, h4⟩ | rfl
  · refine ⟨q.re, Complex.ext rfl h3, abs_le.2 ⟨?_, by simpa using h4.le⟩⟩
    rcases h2 with ⟨-, -, h5⟩ | rfl
    · simpa using h5.le
    · simp
  · exact ⟨1, by simp, by simp⟩
/-- Where `c x^r` is off the cut for `c > 0` and `0 < |r| ≤ 1`, so is `x`. -/
theorem mem_slitPlane_of_mul_pow_mem_slitPlane {c : ℝ} (hc : 0 < c) {x : ℂ} {r : ℝ} (r0 : r ≠ 0) (hr : |r| ≤ 1)
    (h : PowerExtension.complex.powDefined x (r : ℂ)) (hu : (c : ℂ) * PowerExtension.complex.pow x r ∈ Complex.slitPlane) :
    x ∈ Complex.slitPlane := by
  refine h.elim id fun ⟨x0, j, hj⟩ => ?_
  have hj' : r = (j : ℝ) := by exact_mod_cast hj
  have hs : ∀ z : ℂ, (c : ℂ) * z ∈ Complex.slitPlane → z ∈ Complex.slitPlane := fun z hz => by
    rw [Complex.mem_slitPlane_iff] at hz ⊢
    simpa [hc, hc.ne'] using hz
  have h1 := hs _ hu
  rw [hj, InterpretationLaws.complex.pow.pow_int] at h1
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
theorem pos_of_pow_pos_of_not_even_exponent {x q : ℝ} (hq : (¬∃ k : ℤ, q = k) ∨ ∃ k : ℤ, (q + 1) * 2⁻¹ = k) (h : PowerExtension.real.powDefined x q)
    (hu : 0 < PowerExtension.real.pow x q) : 0 < x := by
  refine h.elim id fun ⟨x0, i, hi⟩ => ?_
  obtain ⟨k, hk⟩ := hq.resolve_left fun h => h ⟨i, hi⟩
  have e : i = 2 * k - 1 := by
    have : (i : ℝ) = 2 * k - 1 := by rw [← hk, ← hi]; ring
    exact_mod_cast this
  rw [hi, InterpretationLaws.real.pow.pow_int] at hu
  have ho : Odd i := ⟨k - 1, by omega⟩
  exact ho.zpow_pos_iff.1 hu
theorem PowersOfPowerMultiplyAt.realWithHeads (E : HeadInterpretation ℝ) {x r : ℝ} (h : PowersOfPowerMultiplyAt PowerExtension.real x r) : PowersOfPowerMultiplyAt (PowerExtension.realWithHeads E) x r := h
theorem PowersOfPowerMultiplyAt.complexWithHeads (E : HeadInterpretation ℂ) {x r : ℂ} (h : PowersOfPowerMultiplyAt PowerExtension.complex x r) : PowersOfPowerMultiplyAt (PowerExtension.complexWithHeads E) x r := h
theorem PowersOfMonomialSplitAt.realWithHeads (E : HeadInterpretation ℝ) {c x q : ℝ} (h : PowersOfMonomialSplitAt PowerExtension.real c x q) :
    PowersOfMonomialSplitAt (PowerExtension.realWithHeads E) c x q := ⟨h.base, h.coeff, h.dom, h.pow⟩
theorem PowersOfMonomialSplitAt.complexWithHeads (E : HeadInterpretation ℂ) {c x q : ℂ} (h : PowersOfMonomialSplitAt PowerExtension.complex c x q) :
    PowersOfMonomialSplitAt (PowerExtension.complexWithHeads E) c x q := ⟨h.base, h.coeff, h.dom, h.pow⟩

end OSR.Toolkit
