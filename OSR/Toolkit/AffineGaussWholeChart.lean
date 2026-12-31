module

public import OSR.Toolkit.Hypergeometric2F1
import OSR.Toolkit.Hypergeometric2F1Calc

@[expose] public section
noncomputable section

/-!
# The exact Gauss domain on the full two-affine-power source chart

Write `A = a + b*x`, `D = b*c - a*d`, and `s = d/D`. With `b` and
`D` nonzero, the source conditions for a noninteger first exponent
and an integer second exponent are the chart conditions on `A` and
`1+s*A`; the latter is nonzero exactly when `c+d*x` is nonzero.

Nonnegative integral `k` terminates the Gauss series. For negative
`k`, a nonzero slope that does not preserve the source chart takes
some regular source point to Gauss argument 2. These equivalences
concern the registered auxiliary domain, not a continuation on the cut.
-/

namespace OSR.Toolkit.AffineGaussWholeChart

open OSR.Toolkit

/-- The chart test on the second base is equivalent to the source test,
without any restrictions on the intercepts. -/
theorem second_base_ne_zero_iff {K : Type} [Field K] {a b c d x : K}
    (hb : b ≠ 0) (hD : b * c - a * d ≠ 0) :
    1 + (d / (b * c - a * d)) * (a + b * x) ≠ 0 ↔ c + d * x ≠ 0 := by
  have h : 1 + (d / (b * c - a * d)) * (a + b * x) = (b * (c + d * x)) / (b * c - a * d) := by
    rw [show (d / (b * c - a * d)) * (a + b * x) =
      (d * (a + b * x)) / (b * c - a * d) by rw [div_mul_eq_mul_div]]
    apply (eq_div_iff hD).2
    rw [add_mul, div_mul_cancel₀ _ hD]
    ring
  rw [h]
  constructor
  · intro hn hz
    exact hn (by simp [hz])
  · intro hn
    exact div_ne_zero (mul_ne_zero hb hn) hD

/-- Every proposed source base is realized when the first affine slope
is nonzero, so the chart implication tests all possible arguments. -/
theorem affine_base_surjective {K : Type} [Field K] {a b : K} (hb : b ≠ 0) :
    Function.Surjective (fun x : K => a + b * x) := by
  intro A
  refine ⟨(A - a) / b, ?_⟩
  field_simp [hb] <;> ring

private theorem terminates_of_nonneg {K : Type} [Field K] {k : ℤ} (hk : 0 ≤ k) :
    IsNonpositiveInteger (-(k : K)) := by
  refine ⟨k.toNat, ?_⟩
  rw [show (k.toNat : K) = ((k.toNat : ℤ) : K) by push_cast; rfl, Int.toNat_of_nonneg hk]

private theorem domain_iff_terminates_or_off {K : Type} [NontriviallyNormedField K] [CharZero K]
    {Off : K → Prop} {m z : K} {k : ℤ} (hm : ∀ j : ℤ, m ≠ j) :
    Hypergeometric2F1Domain Off (-(k : K)) (m + 1) (m + 2) z ↔
      Off z ∨ IsNonpositiveInteger (-(k : K)) := by
  have h0 : ¬ IsNonpositiveInteger (m + 1) :=
    Hypergeometric2F1DerivativeLaws.not_isNonpositiveInteger_of_ne_intCast
      (fun j hj => hm (j - 1) (by push_cast; linear_combination hj))
  have h1 : m + 2 ≠ -(k : K) + 1 := by
    intro h
    exact hm (-k - 1) (by push_cast; linear_combination h)
  constructor
  · rintro (⟨_, _, h⟩ | ⟨h, _, _⟩)
    · exact h
    · exact (h1 h).elim
  · intro h
    exact .inl ⟨by ring, h0, h⟩

private theorem nt_real {k : ℤ} (hk : k < 0) : ¬ IsNonpositiveInteger (-(k : ℝ)) := by
  rintro ⟨n, h⟩
  have hh : (k : ℝ) = n := neg_injective h
  have hcast : (k : ℝ) < 0 := by exact_mod_cast hk
  rw [hh] at hcast
  exact (not_lt_of_ge (Nat.cast_nonneg n)) hcast

private theorem nt_complex {k : ℤ} (hk : k < 0) : ¬ IsNonpositiveInteger (-(k : ℂ)) := by
  rintro ⟨n, h⟩
  exact nt_real hk ⟨n, by simpa using congrArg Complex.re h⟩

/-- With a noninteger first exponent, this is the weakest test ensuring the
registered Gauss head is defined at every regular real source point. -/
theorem real_domain_iff {m s : ℝ} {k : ℤ} (hm : ∀ j : ℤ, m ≠ j) :
    (∀ A : ℝ, 0 < A → 1 + s * A ≠ 0 →
      Hypergeometric2F1Domain (· < 1) (-(k : ℝ)) (m + 1) (m + 2) (-(s * A))) ↔
      0 ≤ k ∨ 0 ≤ s := by
  constructor
  · intro h
    by_cases hk : 0 ≤ k
    · exact .inl hk
    · right
      by_contra! hs
      have ha : 0 < -2 / s := div_pos_of_neg_of_neg (by norm_num) hs
      have he : s * (-2 / s) = -2 := by field_simp [hs.ne] <;> ring
      have hne : 1 + s * (-2 / s) ≠ 0 := by rw [he]; norm_num
      rcases (domain_iff_terminates_or_off hm).1 (h _ ha hne) with hoff | ht
      · rw [he] at hoff
        norm_num at hoff
      · exact nt_real (lt_of_not_ge hk) ht
  · rintro (hk | hs) A hA _
    · exact (domain_iff_terminates_or_off hm).2 (.inr (terminates_of_nonneg hk))
    · exact (domain_iff_terminates_or_off hm).2 (.inl (by
        have h := mul_nonneg hs hA.le
        linarith only [h]))

/-- Positive real complex multipliers preserve the slit plane. -/
private theorem one_add_mul_slit {s A : ℂ} (hs0 : s.im = 0) (hs : 0 < s.re)
    (hA : A ∈ Complex.slitPlane) : 1 + s * A ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff] at hA ⊢
  simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im,
    Complex.mul_re, Complex.mul_im, hs0, zero_mul, sub_zero, add_zero, zero_add]
  rcases hA with h | h
  · left
    exact add_pos one_pos (mul_pos hs h)
  · right
    exact mul_ne_zero hs.ne' h

/-- Unless `s` is positive real, the preimage of `s*A = -2` is on the
source slit-plane chart. The second source base is then also nonzero. -/
private theorem witness_on_chart {s : ℂ} (hs : s ≠ 0) (hp : ¬ (s.im = 0 ∧ 0 < s.re)) :
    ∃ A : ℂ, A ∈ Complex.slitPlane ∧ 1 + s * A ≠ 0 ∧ s * A = -2 := by
  let A : ℂ := -2 / s
  have he : s * A = -2 := by dsimp [A]; field_simp [hs] <;> ring
  refine ⟨A, ?_, by rw [he]; norm_num, he⟩
  by_contra hn
  rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_ne_iff] at hn
  obtain ⟨hr, hi⟩ := hn
  have hA0 : A ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at he
    norm_num at he
  have hr' : A.re < 0 := lt_of_le_of_ne hr fun hz => hA0 (Complex.ext hz hi)
  have him := congrArg Complex.im he
  have hre := congrArg Complex.re he
  simp [Complex.mul_im, hi] at him
  simp [Complex.mul_re, hi] at hre
  have hs0 : s.im = 0 := him.resolve_right hr'.ne
  have hsp : 0 < s.re := by
    by_contra! h
    have hh := mul_nonneg_of_nonpos_of_nonpos h hr'.le
    linarith only [hh, hre]
  exact hp ⟨hs0, hsp⟩

/-- With a noninteger first exponent, this is the weakest test ensuring the
registered Gauss head is defined at every regular complex source point. -/
theorem complex_domain_iff {m s : ℂ} {k : ℤ} (hm : ∀ j : ℤ, m ≠ j) :
    (∀ A : ℂ, A ∈ Complex.slitPlane → 1 + s * A ≠ 0 →
      Hypergeometric2F1Domain (fun z => 1 - z ∈ Complex.slitPlane)
        (-(k : ℂ)) (m + 1) (m + 2) (-(s * A))) ↔
      0 ≤ k ∨ s = 0 ∨ (s.im = 0 ∧ 0 < s.re) := by
  constructor
  · intro h
    by_cases hk : 0 ≤ k
    · exact .inl hk
    by_cases hs : s = 0
    · exact .inr (.inl hs)
    right; right
    by_contra hp
    obtain ⟨A, ha, hb, he⟩ := witness_on_chart hs hp
    rcases (domain_iff_terminates_or_off hm).1 (h A ha hb) with hoff | ht
    · rw [he] at hoff
      norm_num [Complex.mem_slitPlane_iff] at hoff
    · exact nt_complex (lt_of_not_ge hk) ht
  · rintro (hk | hs | ⟨hi, hr⟩) A ha _
    · exact (domain_iff_terminates_or_off hm).2 (.inr (terminates_of_nonneg hk))
    · exact (domain_iff_terminates_or_off hm).2 (.inl (by simp [hs]))
    · exact (domain_iff_terminates_or_off hm).2 (.inl (by
        simpa only [sub_neg_eq_add] using one_add_mul_slit hi hr ha))

end OSR.Toolkit.AffineGaussWholeChart
