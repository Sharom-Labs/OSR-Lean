module

public import OSR.Toolkit.AppellF1
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.TypeStar
import OSR.RubiExtension.Chapter01.Section01_02_02_03.SharedFactorTerminal

@[expose] public section

namespace OSR.RubiExtension.Trinomials.SymbolicBinomialOrder

open OSR.Toolkit OSR.RubiExtension.Trinomials.SharedFactor

private theorem split_two {K : Type*} [Field K] [CharZero K]
    {z : K} (hm : 1-z ≠ 0) (hp : 1+z ≠ 0) :
    (1-z^2)⁻¹^2 = ((1-z)⁻¹ + (1+z)⁻¹ + (1-z)⁻¹^2 + (1+z)⁻¹^2)/4 := by
  rw [show 1-z^2 = (1-z)*(1+z) by ring]
  field_simp
  ring

private theorem split_three {K : Type*} [Field K] [CharZero K]
    {z : K} (hm : 1-z ≠ 0) (hp : 1+z ≠ 0) :
    (1-z^2)⁻¹^3 = 3*((1-z)⁻¹ + (1+z)⁻¹ + (1-z)⁻¹^2 + (1+z)⁻¹^2)/16 +
      ((1-z)⁻¹^3 + (1+z)⁻¹^3)/8 := by
  rw [show 1-z^2 = (1-z)*(1+z) by ring]
  field_simp
  ring

/-- The same centered Appell expression as released §1.1.2.3 for a
binomial of symbolic order and a single quadratic pole of order `k`. -/
noncomputable def realTerm (b c q : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  x * realAppellF1 (1/2) (-q) k (b*x^2) (c*x^2)

/-- Principal complex version of the released single-pole expression. -/
noncomputable def complexTerm (b c q : ℂ) (k : ℕ) (x : ℂ) : ℂ :=
  x * appellF1 (1/2) (-q) k (b*x^2) (c*x^2)

theorem realTerm_deriv {b c q x : ℝ} (k : ℕ)
    (hb : b*x^2 < 1 ∨ IsNonpositiveInteger (-q)) (hc : c*x^2 < 1) :
    HasDerivAt (realTerm b c q k) ((1-b*x^2)^q * (1-c*x^2)⁻¹^k) x := by
  have h := released_even_terminal_real (p := q) (q := -(k : ℝ)) 0
    (.inr le_rfl) hb (.inl hc)
  rw [Real.rpow_neg (sub_pos.mpr hc).le, Real.rpow_natCast, ← inv_pow] at h
  unfold realTerm
  simpa only [realTerm, Int.cast_zero, mul_zero, zero_add, zpow_one, div_one, zpow_zero, one_mul, neg_neg] using h

theorem complexTerm_deriv {b c q x : ℂ} (k : ℕ)
    (hb : 1-b*x^2 ∈ Complex.slitPlane ∨ IsNonpositiveInteger (-q))
    (hc : 1-c*x^2 ∈ Complex.slitPlane) :
    HasDerivAt (complexTerm b c q k) ((1-b*x^2)^q * (1-c*x^2)⁻¹^k) x := by
  have h := released_even_terminal_complex (p := q) (q := -(k : ℂ)) 0
    (.inr le_rfl) hb (.inl hc)
  rw [Complex.cpow_neg, Complex.cpow_natCast, ← inv_pow] at h
  unfold complexTerm
  simpa only [complexTerm, Int.cast_zero, mul_zero, zero_add, zpow_one, div_one, zpow_zero, one_mul, neg_neg] using h

/-- Combine a pair of poles at each order. The signs are the signs in the
Appell arguments, not signs in front of the primitives. -/
private theorem pair {K : Type*} [NontriviallyNormedField K] [CharZero K]
    {A z : K} {F G : ℕ → K → K} {x : K}
    (hF : ∀ k, HasDerivAt (F k) (A*(1-z)⁻¹^k) x)
    (hG : ∀ k, HasDerivAt (G k) (A*(1+z)⁻¹^k) x)
    (hm : 1-z ≠ 0) (hp : 1+z ≠ 0) :
    HasDerivAt (fun y => (F 1 y + G 1 y + (F 2 y + G 2 y))/4)
      (A*(1-z^2)⁻¹^2) x ∧
    HasDerivAt (fun y => 3*((F 1 y + G 1 y + (F 2 y + G 2 y))/4)/4 +
      (F 3 y + G 3 y)/8) (A*(1-z^2)⁻¹^3) x := by
  have h1 := (hF 1).fun_add (hG 1)
  have h2 := (hF 2).fun_add (hG 2)
  have h3 := (hF 3).fun_add (hG 3)
  have h12 := HasDerivAt.div_const (h1.fun_add h2) (4 : K)
  have h123 := (HasDerivAt.div_const (h12.const_mul 3) 4).fun_add (HasDerivAt.div_const h3 8)
  refine ⟨h12.congr_deriv ?_, HasDerivAt.congr_deriv h123 ?_⟩
  · rw [split_two hm hp]
    simp only [pow_one]
    ring
  · rw [split_three hm hp]
    simp only [pow_one]
    ring

/-- Work problems 37918–37919 in normalized coefficients: the two real
poles are separated before applying the released terminal to each term.
The exponent `q` stays symbolic. -/
theorem real_work {b c q x : ℝ}
    (hb : b*x^2 < 1 ∨ IsNonpositiveInteger (-q)) (hm : c*x^2 < 1) (hp : (-c)*x^2 < 1) :
    let F := realTerm b c q
    let G := realTerm b (-c) q
    HasDerivAt (fun y => (F 1 y + G 1 y + (F 2 y + G 2 y))/4)
      ((1-b*x^2)^q*(1-(c*x^2)^2)⁻¹^2) x ∧
    HasDerivAt (fun y => 3*((F 1 y + G 1 y + (F 2 y + G 2 y))/4)/4 +
      (F 3 y + G 3 y)/8) ((1-b*x^2)^q*(1-(c*x^2)^2)⁻¹^3) x := by
  rw [neg_mul] at hp
  have hplus : 0 < 1+c*x^2 := by linarith
  exact pair (fun k => realTerm_deriv k hb hm)
    (fun k => by simpa only [neg_mul, sub_neg_eq_add] using
      (realTerm_deriv (c := -c) k hb (by simpa only [neg_mul] using hp)))
    (sub_pos.mpr hm).ne' hplus.ne'

/-- Principal complex counterpart. Either choice of the square root in
the normalization simply exchanges the two pole contributions. -/
theorem complex_work {b c q x : ℂ}
    (hb : 1-b*x^2 ∈ Complex.slitPlane ∨ IsNonpositiveInteger (-q))
    (hm : 1-c*x^2 ∈ Complex.slitPlane) (hp : 1+c*x^2 ∈ Complex.slitPlane) :
    let F := complexTerm b c q
    let G := complexTerm b (-c) q
    HasDerivAt (fun y => (F 1 y + G 1 y + (F 2 y + G 2 y))/4)
      ((1-b*x^2)^q*(1-(c*x^2)^2)⁻¹^2) x ∧
    HasDerivAt (fun y => 3*((F 1 y + G 1 y + (F 2 y + G 2 y))/4)/4 +
      (F 3 y + G 3 y)/8) ((1-b*x^2)^q*(1-(c*x^2)^2)⁻¹^3) x := by
  exact pair (fun k => complexTerm_deriv k hb hm)
    (fun k => by simpa only [neg_mul, sub_neg_eq_add] using
      (complexTerm_deriv (c := -c) k hb (by simpa only [neg_mul, sub_neg_eq_add] using hp)))
    (Complex.slitPlane_ne_zero hm) (Complex.slitPlane_ne_zero hp)

private theorem normalize_quartic {K : Type*} [Field K] {a c r x : K}
    (hr : a*r^2 = -c) : a*(1-(r*x^2)^2) = a+c*x^4 := by
  calc
    _ = a - (a*r^2)*x^4 := by ring
    _ = _ := by rw [hr]; ring

/-- The original symbolic-order work integrands, with unnormalized real
coefficients. A negative intercept is not used to split a symbolic real
power; `d > 0` is the centered positive-scale chart. -/
theorem real_work_original {a c d e r q x : ℝ} (hd : 0 < d)
    (hr : a*r^2 = -c) (hb : (-e/d)*x^2 < 1 ∨ IsNonpositiveInteger (-q))
    (hm : r*x^2 < 1) (hp : (-r)*x^2 < 1) :
    let F := realTerm (-e/d) r q
    let G := realTerm (-e/d) (-r) q
    HasDerivAt (fun y => (d^q/a^2)*((F 1 y + G 1 y + (F 2 y + G 2 y))/4))
      ((d+e*x^2)^q/(a+c*x^4)^2) x ∧
    HasDerivAt (fun y => (d^q/a^3)*(3*((F 1 y + G 1 y + (F 2 y + G 2 y))/4)/4 +
      (F 3 y + G 3 y)/8)) ((d+e*x^2)^q/(a+c*x^4)^3) x := by
  obtain ⟨h2, h3⟩ := real_work hb hm hp
  have hD : d*(1-(-e/d)*x^2) = d+e*x^2 := by field_simp [hd.ne']; ring
  have hQ := normalize_quartic (x := x) hr
  have scale : (d+e*x^2)^q = d^q*(1-(-e/d)*x^2)^q := by
    rw [← hD]
    rcases hb with hb | ⟨k, hk⟩
    · rw [Real.mul_rpow hd.le (sub_pos.mpr hb).le]
    · have hq : q = k := neg_injective (by simpa using hk)
      rw [hq, Real.rpow_natCast, Real.rpow_natCast, Real.rpow_natCast, mul_pow]
  refine ⟨(h2.const_mul (d^q/a^2)).congr_deriv ?_, (h3.const_mul (d^q/a^3)).congr_deriv ?_⟩ <;>
    rw [scale, ← hQ] <;> simp only [div_eq_mul_inv, mul_pow, mul_inv_rev, inv_pow] <;> ring

/-- The original symbolic-order work integrands on the principal complex
chart. The positive real scale preserves the branch of the symbolic power. -/
theorem complex_work_original {a c e r q x : ℂ} {d : ℝ} (hd : 0 < d)
    (hr : a*r^2 = -c) (hb : 1-(-e/(d:ℂ))*x^2 ∈ Complex.slitPlane ∨ IsNonpositiveInteger (-q))
    (hm : 1-r*x^2 ∈ Complex.slitPlane) (hp : 1+r*x^2 ∈ Complex.slitPlane) :
    let F := complexTerm (-e/(d:ℂ)) r q
    let G := complexTerm (-e/(d:ℂ)) (-r) q
    HasDerivAt (fun y => ((d:ℂ)^q/a^2)*((F 1 y + G 1 y + (F 2 y + G 2 y))/4))
      (((d:ℂ)+e*x^2)^q/(a+c*x^4)^2) x ∧
    HasDerivAt (fun y => ((d:ℂ)^q/a^3)*(3*((F 1 y + G 1 y + (F 2 y + G 2 y))/4)/4 +
      (F 3 y + G 3 y)/8)) (((d:ℂ)+e*x^2)^q/(a+c*x^4)^3) x := by
  obtain ⟨h2, h3⟩ := complex_work hb hm hp
  have hn : (d:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hD : (d:ℂ)*(1-(-e/(d:ℂ))*x^2) = (d:ℂ)+e*x^2 := by field_simp [hn]; ring
  have hQ := normalize_quartic (x := x) hr
  have scale : ((d:ℂ)+e*x^2)^q = (d:ℂ)^q*(1-(-e/(d:ℂ))*x^2)^q := by
    rw [← hD]
    refine Complex.mul_cpow ?_ q
    rw [Complex.arg_ofReal_of_nonneg hd.le, zero_add]
    exact Complex.arg_mem_Ioc _
  refine ⟨(h2.const_mul ((d:ℂ)^q/a^2)).congr_deriv ?_, (h3.const_mul ((d:ℂ)^q/a^3)).congr_deriv ?_⟩ <;>
    rw [scale, ← hQ] <;> simp only [div_eq_mul_inv, mul_pow, mul_inv_rev, inv_pow] <;> ring

end OSR.RubiExtension.Trinomials.SymbolicBinomialOrder
