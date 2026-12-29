module

public import OSR.FractionalPower.Semantics

@[expose] public section

/-!
# Powers of products: a positive factor, and `1 - z ^ 2`

A power of a product is not always the product of the powers. Two cases where it is, over `ℝ` and
over `ℂ`:

* `powDefined_pos_mul_real`, `powDefined_pos_mul_complex`: a positive factor does not change where a power has a value
  (`inv_pos_real`, `inv_pos_complex`: nor does its inverse);
* `powDefined_and_pow_one_sub_mul_one_add_real`, `powDefined_and_pow_one_sub_mul_one_add_complex`: `(1 - z ^ 2) ^ p = (1 - z) ^ p (1 + z) ^ p`
  wherever the left side has a value;
* `root_defined_of_pow_defined_of_not_int_real`, `root_defined_of_pow_defined_of_not_int_complex`: where a power whose exponent is not an integer
  has a value, the square root of its base has one.
-/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower

/-- A power of a base times a positive factor. -/
theorem powDefined_pos_mul_real (u v p : ℝ) (hu : FieldInterpretation.real.lt 0 u) (hv : PowerExtension.real.powDefined v p) :
    PowerExtension.real.powDefined (u * v) p :=
  hv.imp (mul_pos hu) fun h => ⟨mul_ne_zero (ne_of_gt hu) h.1, h.2⟩

/-- A power of a base times a positive factor, over `ℂ`. -/
theorem powDefined_pos_mul_complex (u v p : ℂ) (hu : FieldInterpretation.complex.lt 0 u)
    (hv : PowerExtension.complex.powDefined v p) : PowerExtension.complex.powDefined (u * v) p := by
  obtain ⟨-, h1, h2⟩ := hu
  obtain ⟨r, rfl⟩ : ∃ r : ℝ, u = r := ⟨u.re, Complex.ext rfl (by simpa using h1)⟩
  have hr : 0 < r := by simpa using h2
  refine hv.imp (fun h => ?_) fun h => ⟨mul_ne_zero (by exact_mod_cast hr.ne') h.1, h.2⟩
  rcases h with h | h
  · exact Or.inl (by simpa using mul_pos hr h)
  · exact Or.inr (by simpa using ⟨hr.ne', h⟩)

/-- On the source chart of `u^q * (u*v)^p`, the real split is defined precisely
when `p` is integral or `u` is positive. In particular a nonintegral `q`
already forces the positive branch without a separate sign test. -/
theorem real_pow_split_iff {u v p q : ℝ}
    (hu : PowerExtension.real.powDefined u q) (hprod : PowerExtension.real.powDefined (u * v) p) :
    (PowerExtension.real.powDefined u (p + q) ∧ PowerExtension.real.powDefined v p ∧
      u ^ (p + q) * v ^ p = u ^ q * (u * v) ^ p) ↔ (∃ j : ℤ, p = j) ∨ 0 < u := by
  change (0 < u ∨ u ≠ 0 ∧ ∃ j : ℤ, q = j) at hu
  change (0 < u * v ∨ u * v ≠ 0 ∧ ∃ j : ℤ, p = j) at hprod
  have hu0 := hu.elim ne_of_gt And.left
  have huv0 := hprod.elim ne_of_gt And.left
  have hv0 := right_ne_zero_of_mul huv0
  constructor
  · intro h
    by_cases hp : ∃ j : ℤ, p = j
    · exact .inl hp
    · have hv : 0 < v := h.2.1.resolve_right (fun h => hp h.2)
      exact .inr (pos_of_mul_pos_left (hprod.resolve_right (fun h => hp h.2)) hv.le)
  · intro h
    by_cases hp : ∃ j : ℤ, p = j
    · obtain ⟨j, rfl⟩ := hp
      refine ⟨?_, .inr ⟨hv0, j, rfl⟩, ?_⟩
      · rcases hu with h | ⟨h, k, rfl⟩
        · exact .inl h
        · exact .inr ⟨h, j + k, by push_cast; ring⟩
      rw [add_comm (j : ℝ) q, Real.rpow_add_intCast hu0, Real.rpow_intCast, Real.rpow_intCast,
        mul_zpow, mul_assoc]
    · have hup := h.resolve_left hp
      have hv : 0 < v := pos_of_mul_pos_right (hprod.resolve_right (fun h => hp h.2)) hup.le
      exact ⟨.inl hup, .inl hv, by rw [Real.rpow_add hup, Real.mul_rpow hup.le hv.le]; ring⟩

/-- `1 - z ^ 2 = (1 - z) (1 + z)` under a power: over `ℝ`, both factors are positive where the
product is; over `ℂ`, their arguments have opposite signs. -/
theorem rpow_one_sub_mul_one_add_eq (z p : ℝ) (h : 0 < (1 - z) * (1 + z)) :
    0 < 1 - z ∧ 0 < 1 + z ∧ ((1 - z) * (1 + z)) ^ p = (1 - z) ^ p * (1 + z) ^ p := by
  have h1 : 0 < 1 - z := by nlinarith [sq_nonneg (1 - z)]
  have h2 : 0 < 1 + z := by nlinarith [sq_nonneg (1 + z)]
  exact ⟨h1, h2, Real.mul_rpow h1.le h2.le⟩

theorem cpow_one_sub_mul_one_add_eq (z p : ℂ) (h : (1 - z) * (1 + z) ∈ Complex.slitPlane) :
    1 - z ∈ Complex.slitPlane ∧ 1 + z ∈ Complex.slitPlane ∧
      ((1 - z) * (1 + z)) ^ p = (1 - z) ^ p * (1 + z) ^ p := by
  have hre : ((1 - z) * (1 + z)).re = 1 - z.re ^ 2 + z.im ^ 2 := by simp; ring
  have him : ((1 - z) * (1 + z)).im = -(2 * z.re * z.im) := by simp; ring
  rw [Complex.mem_slitPlane_iff, hre, him] at h
  have hs : 1 - z ∈ Complex.slitPlane ∧ 1 + z ∈ Complex.slitPlane := by
    simp only [Complex.mem_slitPlane_iff, Complex.sub_re, Complex.one_re, Complex.sub_im,
      Complex.one_im, Complex.add_re, Complex.add_im, zero_sub, zero_add, neg_ne_zero]
    by_cases hi : z.im = 0
    · simp only [hi] at h ⊢
      have h : 0 < 1 - z.re ^ 2 := by simpa using h
      constructor <;> left <;> nlinarith
    · exact ⟨.inr hi, .inr hi⟩
  refine ⟨hs.1, hs.2, Complex.mul_cpow ?_ p⟩
  have key : ∀ u v : ℂ, u ∈ Complex.slitPlane → v ∈ Complex.slitPlane → 0 ≤ u.im → v.im ≤ 0 →
      u.arg + v.arg ∈ Set.Ioc (-Real.pi) Real.pi := by
    intro u v hu hv h1 h2
    have a1 := Complex.arg_nonneg_iff.2 h1
    have a2 := Complex.neg_pi_lt_arg v
    have a3 := Complex.arg_le_pi u
    have a4 : v.arg ≤ 0 := by
      rcases h2.lt_or_eq with h2 | h2
      · exact (Complex.arg_neg_iff.2 h2).le
      · refine (Complex.arg_eq_zero_iff.2 ⟨?_, h2⟩).le
        exact (hv.resolve_right fun h => h h2).le
    constructor <;> linarith
  rcases le_total 0 z.im with hi | hi
  · rw [add_comm]
    exact key _ _ hs.2 hs.1 (by simpa using hi) (by simpa using hi)
  · exact key _ _ hs.1 hs.2 (by simpa using hi) (by simpa using hi)

theorem powDefined_and_pow_one_sub_mul_one_add_real (z p : ℝ) (h : PowerExtension.real.powDefined ((1 - z) * (1 + z)) p) :
    PowerExtension.real.powDefined (1 - z) p ∧ PowerExtension.real.powDefined (1 + z) p ∧
      PowerExtension.real.pow ((1 - z) * (1 + z)) p =
        PowerExtension.real.pow (1 - z) p * PowerExtension.real.pow (1 + z) p := by
  rcases h with h | ⟨h, k, rfl⟩
  · obtain ⟨h1, h2, h3⟩ := rpow_one_sub_mul_one_add_eq z p h
    exact ⟨.inl h1, .inl h2, h3⟩
  · obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 h
    refine ⟨.inr ⟨h1, k, rfl⟩, .inr ⟨h2, k, rfl⟩, ?_⟩
    change ((1 - z) * (1 + z)) ^ (k : ℝ) = (1 - z) ^ (k : ℝ) * (1 + z) ^ (k : ℝ)
    simp only [Real.rpow_intCast, mul_zpow]

theorem powDefined_and_pow_one_sub_mul_one_add_complex (z p : ℂ)
    (h : PowerExtension.complex.powDefined ((1 - z) * (1 + z)) p) :
    PowerExtension.complex.powDefined (1 - z) p ∧ PowerExtension.complex.powDefined (1 + z) p ∧
      PowerExtension.complex.pow ((1 - z) * (1 + z)) p =
        PowerExtension.complex.pow (1 - z) p * PowerExtension.complex.pow (1 + z) p := by
  rcases h with h | ⟨h, k, rfl⟩
  · obtain ⟨h1, h2, h3⟩ := cpow_one_sub_mul_one_add_eq z p h
    exact ⟨.inl h1, .inl h2, h3⟩
  · obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 h
    refine ⟨.inr ⟨h1, k, rfl⟩, .inr ⟨h2, k, rfl⟩, ?_⟩
    change ((1 - z) * (1 + z)) ^ (k : ℂ) = (1 - z) ^ (k : ℂ) * (1 + z) ^ (k : ℂ)
    simp only [Complex.cpow_intCast, mul_zpow]

theorem inv_pos_real (a : ℝ) (h : FieldInterpretation.real.lt 0 a) : FieldInterpretation.real.lt 0 a⁻¹ :=
  inv_pos.2 (show 0 < a from h)

theorem inv_pos_complex (a : ℂ) (h : FieldInterpretation.complex.lt 0 a) : FieldInterpretation.complex.lt 0 a⁻¹ := by
  obtain ⟨-, h1, h2⟩ := h
  obtain ⟨r, rfl⟩ : ∃ r : ℝ, a = r := ⟨a.re, Complex.ext rfl (by simpa using h1)⟩
  have hr : 0 < r := by simpa using h2
  rw [← Complex.ofReal_inv]
  exact ⟨by simp, by simp, by simpa using hr⟩

theorem root_defined_of_pow_defined_of_not_int_real (u p : ℝ) (h : PowerExtension.real.powDefined u p)
    (hp : ¬∃ k : ℤ, p = k) : FieldInterpretation.real.rootDefined u 2 :=
  ⟨(intValue?_eq_some_iff _ _).2 (by norm_num), le_of_lt (h.resolve_right fun ⟨_, k, hk⟩ => hp ⟨k, hk⟩)⟩

theorem root_defined_of_pow_defined_of_not_int_complex (u p : ℂ) (h : PowerExtension.complex.powDefined u p)
    (hp : ¬∃ k : ℤ, p = k) : FieldInterpretation.complex.rootDefined u 2 :=
  ⟨(intValue?_eq_some_iff _ _).2 (by norm_num), Or.inl (h.resolve_right fun ⟨_, k, hk⟩ => hp ⟨k, hk⟩)⟩

end OSR.Toolkit
