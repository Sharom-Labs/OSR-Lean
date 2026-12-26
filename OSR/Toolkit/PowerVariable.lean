module

public import OSR.HeadSemantics
import OSR.Toolkit.PowersOfXOutOfSums
import OSR.Toolkit.QuotientOfRoots

/-!
# The substitution `y = x^n` for every exponent

RUBI writes `∫ (e x)^m (b x^n)^p f(x^n) dx = e^m/(n b^r) ∫ (b y)^(p + r) f(y) dy` with `r = (m + 1)/n - 1`, for an integer `r`.

* `IsPowerVariableAt`: what `y` needs at a point for that. For an `r` that is no integer, every power has to split;
* `isPowerVariableAt_real`: over ℝ it has that for `x > 0` and `b > 0`;
* `isPowerVariableAt_real_of_small_exponent`: over ℝ it has that for every `x` if `-1 ≤ n ≤ 1`;
* `isPowerVariableAt_complex`: over ℂ it has that off the negative real axis for `b > 0` and a real `n` from -1 to 1;
* `not_powDefined_I_sq`: the reason why `n = 2` is not included.
-/

@[expose] public section
noncomputable section

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- What the variable `y = v^n` needs at `v` for the factor `(e v)^m (b v^n)^p`, with `r = (m + 1)/n - 1`: `(e v)^m = e^m v^m`, `v^m = (v^n)^r v^(n - 1)` and `(b v^n)^(p + r) = (b v^n)^p b^r (v^n)^r`. -/
structure IsPowerVariableAt (P : PowerExtension I) (e b m n p r v : 𝕜) : Prop where
  scale : P.powDefined e m ∧ P.pow (e * v) m = P.pow e m * P.pow v m
  split : P.pow v m = P.pow (P.pow v n) r * P.pow v (n - 1)
  coeff : P.powDefined b r
  shifted : P.powDefined (b * P.pow v n) (p + r) ∧ P.pow (b * P.pow v n) (p + r) = P.pow (b * P.pow v n) p * (P.pow b r * P.pow (P.pow v n) r)

/-- Over ℝ it has that for `v > 0`, `e > 0` or an integer `m`, and `b > 0` or an integer `r`. -/
theorem isPowerVariableAt_real {E : HeadInterpretation ℝ} {e b m n p v : ℝ} (n0 : n ≠ 0) (e0 : e ≠ 0) (hv : 0 < v) (he : (∃ k : ℤ, m = k) ∨ 0 < e)
    (hb : (∃ k : ℤ, (m + 1) * n⁻¹ + -1 * 1 = k) ∨ 0 < b) (hp : (PowerExtension.realWithHeads E).powDefined (b * v ^ n) p) :
    IsPowerVariableAt (PowerExtension.realWithHeads E) e b m n p ((m + 1) * n⁻¹ + -1 * 1) v := by
  have L := InterpretationLaws.realWithHeads E
  have hz : 0 < v ^ n := Real.rpow_pos_of_pos hv n
  have b0 : b ≠ 0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ hp)
  have hB : (PowerExtension.realWithHeads E).powDefined b ((m + 1) * n⁻¹ + -1 * 1) := hb.symm.imp id fun h => ⟨b0, h⟩
  have hs : v ^ m = (v ^ n) ^ ((m + 1) * n⁻¹ + -1 * 1) * v ^ (n - 1) := by
    rw [← Real.rpow_mul hv.le, ← Real.rpow_add hv]; congr 1; field_simp; ring
  have hU : (PowerExtension.realWithHeads E).powDefined (b * v ^ n) ((m + 1) * n⁻¹ + -1 * 1) := hB.imp (fun h => mul_pos h hz) fun h => ⟨mul_ne_zero h.1 hz.ne', h.2⟩
  have hM := powDefined_mul_real_of_pos hz hB
  have hA := L.alg.add _ _ _ hp hU
  refine ⟨⟨he.symm.imp id fun h => ⟨e0, h⟩, ?_⟩, hs, hB, hA.1, ?_⟩
  · have h := (powDefined_mul_real_of_pos (E := E) (D := e) (q := m) hv (he.symm.imp id fun h => ⟨e0, h⟩)).2
    rw [mul_comm e v, h, mul_comm]
  · refine hA.2.trans (congrArg (fun u => (PowerExtension.realWithHeads E).pow (b * v ^ n) p * u) ?_)
    rw [mul_comm b]; exact hM.2.trans (mul_comm _ _)

/-- Over ℝ it also has that for every `v ≠ 0` when `n` is from -1 to 1, `b > 0`, and `e > 0` or `m` is an integer: for `v < 0`, `n = ±1` and `m` is an integer. -/
theorem isPowerVariableAt_real_of_small_exponent {E : HeadInterpretation ℝ} {e b m n p v : ℝ} (n0 : n ≠ 0) (h1 : -1 ≤ n) (h2 : n ≤ 1) (he : (∃ k : ℤ, m = k) ∨ 0 < e) (hb : 0 < b)
    (hm : (PowerExtension.realWithHeads E).powDefined (e * v) m) (hn : (PowerExtension.realWithHeads E).powDefined v n) (hp : (PowerExtension.realWithHeads E).powDefined (b * v ^ n) p) :
    IsPowerVariableAt (PowerExtension.realWithHeads E) e b m n p ((m + 1) * n⁻¹ + -1 * 1) v := by
  have L := InterpretationLaws.realWithHeads E
  have e0 : e ≠ 0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ hm)
  rcases hn with hv | ⟨v0, k, rfl⟩
  · exact isPowerVariableAt_real n0 e0 hv he (.inr hb) hp
  rcases lt_or_gt_of_ne v0 with hv | hv
  swap
  · exact isPowerVariableAt_real n0 e0 hv he (.inr hb) hp
  have hm' : ∃ j : ℤ, m = j := he.elim id fun h => (hm.resolve_left (not_lt.2 (mul_neg_of_pos_of_neg h hv).le)).2
  obtain ⟨j, rfl⟩ := hm'
  have k1 : -1 ≤ k := by exact_mod_cast h1
  have k2 : k ≤ 1 := by exact_mod_cast h2
  have k0 : k ≠ 0 := by exact_mod_cast n0
  have hz : v ^ (k : ℝ) ≠ 0 := right_ne_zero_of_mul (L.pow.ne_zero _ _ hp)
  have hk : k = -1 ∨ k = 1 := by omega
  have hr : ((j : ℝ) + 1) * (k : ℝ)⁻¹ + -1 * 1 = (((j + 1) * k - 1 : ℤ) : ℝ) := by rcases hk with rfl | rfl <;> push_cast <;> ring
  rw [hr]
  have hU : (PowerExtension.realWithHeads E).powDefined (b * v ^ (k : ℝ)) (((j + 1) * k - 1 : ℤ) : ℝ) := .inr ⟨mul_ne_zero hb.ne' hz, _, rfl⟩
  have hA := L.alg.add _ _ _ hp hU
  refine ⟨⟨.inr ⟨e0, j, rfl⟩, ?_⟩, ?_, .inl hb, hA.1, ?_⟩
  · change (e * v) ^ (j : ℝ) = e ^ (j : ℝ) * v ^ (j : ℝ)
    simp only [Real.rpow_intCast, mul_zpow]
  · change v ^ (j : ℝ) = (v ^ (k : ℝ)) ^ (((j + 1) * k - 1 : ℤ) : ℝ) * v ^ ((k : ℝ) - 1)
    rw [show (k : ℝ) - 1 = ((k - 1 : ℤ) : ℝ) by push_cast; ring]
    simp only [Real.rpow_intCast]
    rw [← zpow_mul, ← zpow_add₀ v0]; congr 1
    rcases hk with rfl | rfl <;> ring
  · refine hA.2.trans (congrArg (fun u => (PowerExtension.realWithHeads E).pow (b * v ^ (k : ℝ)) p * u) ?_)
    change (b * v ^ (k : ℝ)) ^ (((j + 1) * k - 1 : ℤ) : ℝ) = b ^ (((j + 1) * k - 1 : ℤ) : ℝ) * (v ^ (k : ℝ)) ^ (((j + 1) * k - 1 : ℤ) : ℝ)
    simp only [Real.rpow_intCast, mul_zpow]

/-- Over ℂ it has that for `v` off the cut, a real `n` from -1 to 1, `e > 0` or an integer `m`, and `b > 0` or an integer `r`. -/
theorem isPowerVariableAt_complex {E : HeadInterpretation ℂ} {e b m n p v : ℂ} {ν : ℝ} (hn : n = ν) (h1 : -1 ≤ ν) (h2 : ν ≤ 1) (n0 : n ≠ 0) (e0 : e ≠ 0) (hv : v ∈ Complex.slitPlane)
    (he : (∃ k : ℤ, m = k) ∨ 0 < e.re ∧ e.im = 0) (hb : (∃ k : ℤ, (m + 1) * n⁻¹ + -1 * 1 = k) ∨ 0 < b.re ∧ b.im = 0)
    (hp : (PowerExtension.complexWithHeads E).powDefined (b * v ^ n) p) :
    IsPowerVariableAt (PowerExtension.complexWithHeads E) e b m n p ((m + 1) * n⁻¹ + -1 * 1) v := by
  have L := InterpretationLaws.complexWithHeads E
  have v0 := Complex.slitPlane_ne_zero hv
  subst hn
  obtain ⟨hz, hzarg⟩ := arg_cpow_ofReal hv h1 h2
  have z0 := Complex.slitPlane_ne_zero hz
  have hzlog : Complex.log (v ^ (ν : ℂ)) = ν * Complex.log v := by
    have hi : (Complex.log v * (ν : ℂ)).im = (v ^ (ν : ℂ)).arg := by rw [Complex.im_mul_ofReal, Complex.log_im, hzarg]; ring
    rw [Complex.cpow_def_of_ne_zero v0, Complex.log_exp (by rw [hi]; exact Complex.neg_pi_lt_arg _) (by rw [hi]; exact Complex.arg_le_pi _), mul_comm]
  have b0 : b ≠ 0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ hp)
  have mul : ∀ {c z s : ℂ}, c ≠ 0 → z ≠ 0 → ((∃ k : ℤ, s = k) ∨ 0 < c.re ∧ c.im = 0) → (c * z) ^ s = c ^ s * z ^ s := fun {c z s} c0 z0 h => by
    rcases h with ⟨k, rfl⟩ | h
    · simp only [Complex.cpow_intCast, mul_zpow]
    · refine Complex.mul_cpow ?_ s
      rw [Complex.arg_eq_zero_iff.2 ⟨h.1.le, h.2⟩, zero_add]
      exact ⟨Complex.neg_pi_lt_arg z, Complex.arg_le_pi z⟩
  have hs : v ^ m = (v ^ (ν : ℂ)) ^ ((m + 1) * (ν : ℂ)⁻¹ + -1 * 1) * v ^ ((ν : ℂ) - 1) := by
    rw [Complex.cpow_def_of_ne_zero z0, hzlog, Complex.cpow_def_of_ne_zero v0, Complex.cpow_def_of_ne_zero v0, ← Complex.exp_add]; congr 1; field_simp; ring
  have hB : (PowerExtension.complexWithHeads E).powDefined b ((m + 1) * (ν : ℂ)⁻¹ + -1 * 1) := hb.symm.imp (fun h => .inl h.1) fun h => ⟨b0, h⟩
  have hU : (PowerExtension.complexWithHeads E).powDefined (b * v ^ (ν : ℂ)) ((m + 1) * (ν : ℂ)⁻¹ + -1 * 1) := by
    rcases hb with h | h
    · exact .inr ⟨mul_ne_zero b0 z0, h⟩
    · have eb : b = ((b.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [h.2])
      refine .inl (Complex.mem_slitPlane_iff_arg.2 ⟨?_, mul_ne_zero b0 z0⟩)
      rw [eb, Complex.arg_real_mul _ h.1]; exact Complex.slitPlane_arg_ne_pi hz
  have hA := L.alg.add _ _ _ hp hU
  refine ⟨⟨he.symm.imp (fun h => .inl h.1) fun h => ⟨e0, h⟩, mul e0 v0 he⟩, hs, hB, hA.1, ?_⟩
  exact hA.2.trans (congrArg (_ * ·) (mul b0 z0 hb))

/-- The same with the conditions in the form in which a rule states them over ℂ. -/
theorem isPowerVariableAt_complex_of_conditions {E : HeadInterpretation ℂ} {e b m n p v : ℂ} (n0 : n ≠ 0) (e0 : e ≠ 0) (hv : v ∈ Complex.slitPlane)
    (he : (∃ k : ℤ, m = k) ∨ (FieldInterpretation.complex.withHeadInterpretation E).lt 0 e) (hb : (FieldInterpretation.complex.withHeadInterpretation E).lt 0 b)
    (h1 : (FieldInterpretation.complex.withHeadInterpretation E).lt (-1) n ∨ n = -1) (h2 : (FieldInterpretation.complex.withHeadInterpretation E).lt n 1 ∨ 1 = n)
    (hp : (PowerExtension.complexWithHeads E).powDefined (b * v ^ n) p) :
    IsPowerVariableAt (PowerExtension.complexWithHeads E) e b m n p ((m + 1) * n⁻¹ + -1 * 1) v := by
  obtain ⟨ν, hn, h3, h4⟩ := exists_real_of_mem_Icc h1 h2
  exact isPowerVariableAt_complex hn h3 h4 n0 e0 hv (he.imp id fun h => ⟨by simpa using h.2.2, h.2.1⟩) (.inr ⟨by simpa using hb.2.2, hb.2.1⟩) hp

/-- Over ℂ, `(i^2)^(1/2)` has no value, because `i^2 = -1` lies on the cut. -/
theorem not_powDefined_I_sq {E : HeadInterpretation ℂ} : ¬(PowerExtension.complexWithHeads E).powDefined ((PowerExtension.complexWithHeads E).pow Complex.I 2) 2⁻¹ := fun h => by
  have e : (PowerExtension.complexWithHeads E).pow Complex.I 2 = -1 := by
    change Complex.I ^ (2 : ℂ) = -1
    rw [show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast, Complex.I_sq]
  rw [e] at h
  rcases h with h | ⟨-, k, hk⟩
  · simp [Complex.mem_slitPlane_iff] at h
    exact absurd h (by norm_num)
  · have h1 : (1 : ℂ) = ((2 * k : ℤ) : ℂ) := by push_cast; rw [← hk]; norm_num
    have h2 : (1 : ℤ) = 2 * k := by exact_mod_cast h1
    omega

end OSR.Toolkit
