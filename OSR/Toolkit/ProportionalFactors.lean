module

public import OSR.FractionalPower.Toolkit
import Mathlib.Tactic.TypeStar
import OSR.SymbolicDerivative.IntervalBounds

@[expose] public section
noncomputable section

/-! # Powers of factors that are proportional, conjugate, or scaled. -/

set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- `w^a w^b = w^(a+b)` when `w ≠ 0` or both exponents are nonnegative. -/
theorem zpow_mul_zpow_of_ne_zero_or_nonneg (w : 𝕜) (a b : ℤ) (h : w ≠ 0 ∨ (0 ≤ a ∧ 0 ≤ b)) :
    w ^ a * w ^ b = w ^ (a + b) := by
  rcases h with h | ⟨ha, hb⟩
  · exact (zpow_add₀ h a b).symm
  · lift a to ℕ using ha
    lift b to ℕ using hb
    rw [zpow_natCast, zpow_natCast, ← Int.natCast_add, zpow_natCast, _root_.pow_add]

/-- `(c + d x^(-n))^q = (d + c xⁿ)^q (x^(n q))⁻¹` for `x ≠ 0` or `n = 0`. -/
theorem add_mul_zpow_neg_zpow_flip (w c d : 𝕜) (n q : ℤ) (h : w ≠ 0 ∨ n = 0) :
    (c + d * w ^ (-n)) ^ q = (d + c * w ^ n) ^ q * (w ^ (n * q))⁻¹ := by
  rcases h with hw | rfl
  · have hn : w ^ n ≠ 0 := zpow_ne_zero n hw
    have h1 : c + d * w ^ (-n) = (d + c * w ^ n) * (w ^ n)⁻¹ := by
      rw [zpow_neg]; field_simp; ring
    rw [h1, mul_zpow, inv_zpow, ← zpow_mul]
  · simp [add_comm]

/-- `(a + b xⁿ)^p = x^(n p) (b + a x^(-n))^p` for `x ≠ 0` or `n = 0`. -/
theorem add_mul_zpow_zpow_flip (w a b : 𝕜) (n p : ℤ) (h : w ≠ 0 ∨ n = 0) :
    (a + b * w ^ n) ^ p = w ^ (n * p) * (b + a * w ^ (-n)) ^ p := by
  rcases h with hw | rfl
  · have hn : w ^ n ≠ 0 := zpow_ne_zero n hw
    have h1 : b + a * w ^ (-n) = (a + b * w ^ n) * (w ^ n)⁻¹ := by
      rw [zpow_neg]; field_simp; ring
    have hz : w ^ (n * p) ≠ 0 := zpow_ne_zero _ hw
    rw [h1, mul_zpow, inv_zpow, ← zpow_mul]
    field_simp
  · simp [add_comm]

end

end OSR.Toolkit

namespace OSR.Toolkit

section
open Filter Topology

/-- Transport a power when the two shifted powers are also defined at zero. -/
theorem zpow_eq_zpow_sub_mul_zpow {K : Type*} [NontriviallyNormedField K] (x : K) (m n : ℤ)
    (source : m < 0 ∨ n < 0 → x ≠ 0) (cases : m = n ∨ m = 2*n-1) :
    (m-n < 0 → x ≠ 0) ∧ x^m = x^(m-n)*x^n := by
  by_cases hx : x=0
  · have hm : 0 ≤ m := by by_contra! h; exact source (Or.inl h) hx
    have hn : 0 ≤ n := by by_contra! h; exact source (Or.inr h) hx
    have hmn : 0 ≤ m-n := by rcases cases with h|h <;> omega
    refine ⟨fun h=>by omega,?_⟩
    lift m-n to ℕ using hmn with u hu
    lift n to ℕ using hn with v hv
    have h : m = ((u+v:ℕ):ℤ) := by omega
    rw [h,zpow_natCast,zpow_natCast,zpow_natCast,pow_add]
  · exact ⟨fun _=>hx, by rw [←zpow_add₀ hx,sub_add_cancel]⟩

theorem mul_linear_conjugates_eq_quadratic_binomial {K : Type*} [Field K] {a b c d x : K}
    (relation:b*c^2+a*d^2=0) :
    a*((c+d*x)*(c-d*x))=c^2*(a+b*x^2) := by
  linear_combination -(x^2)*relation

end

end OSR.Toolkit

namespace OSR.Toolkit

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜}

theorem mul_zpow_of_proportional_linears (a b c d y : 𝕜) (p q : ℤ) (hb : b ≠ 0) (h : b*c = a*d)
    (ha : a+b*y ≠ 0) : (a+b*y)^p * (c+d*y)^q = (d*b⁻¹)^q * (a+b*y)^(p+q) := by
  have eq : c + d*y = d*b⁻¹*(a+b*y) := by
    field_simp
    linear_combination h
  rw [eq, mul_zpow, zpow_add₀ ha]
  ring

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

omit [CharZero 𝕜] in
theorem scaled_pow_add_eq_mul {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P) {e x m n : 𝕜} {k : ℤ}
    (he : e ≠ 0) (hn : n = k) (hx : P.powDefined x n) (hm : P.powDefined (e * x) m) :
    P.powDefined e n ∧ P.pow e n ≠ 0 ∧ P.powDefined (e * x) (m + n) ∧
      P.pow (e * x) (m + n) = P.pow (e * x) m * (P.pow e n * P.pow x n) := by
  subst hn
  rw [K.pow_add_int _ _ _ (mul_ne_zero he (K.ne_zero _ _ hx)), K.pow_int, K.pow_int, mul_zpow]
  exact ⟨K.int_defined _ _ he, zpow_ne_zero _ he, K.shift_defined _ _ _ hm, rfl⟩

omit [CharZero 𝕜] in
theorem scaled_pow_sub_int_eq_mul_inv {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P) {e x m n : 𝕜} {k : ℤ}
    (he : e ≠ 0) (hn : n = k) (hx : P.powDefined x n) (hm : P.powDefined (e * x) m) :
    P.powDefined e n ∧ P.pow e n ≠ 0 ∧ P.pow x n ≠ 0 ∧ P.powDefined (e * x) (m + -n) ∧
      P.pow (e * x) (m + -n) = P.pow (e * x) m * (P.pow e n * P.pow x n)⁻¹ := by
  subst hn
  have hx0 := K.ne_zero _ _ hx
  rw [← Int.cast_neg, K.pow_add_int _ _ _ (mul_ne_zero he hx0), K.pow_int, K.pow_int, zpow_neg,
    mul_zpow]
  exact ⟨K.int_defined _ _ he, zpow_ne_zero _ he, zpow_ne_zero _ hx0, K.shift_defined _ _ _ hm, rfl⟩

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- Where `x^n` is defined, `x^(-n) = (x^n)⁻¹` and `x^n ≠ 0`. -/
theorem rpow_neg_eq_inv_and_rpow_ne_zero {x n : ℝ} (h : 0 < x ∨ x ≠ 0 ∧ ∃ k : ℤ, n = k) :
    x ^ (-n) = (x ^ n)⁻¹ ∧ x ^ n ≠ 0 := by
  rcases h with h | ⟨h, k, rfl⟩
  · exact ⟨Real.rpow_neg h.le _, (Real.rpow_pos_of_pos h _).ne'⟩
  · rw [← Int.cast_neg, Real.rpow_intCast, Real.rpow_intCast, zpow_neg]
    exact ⟨rfl, zpow_ne_zero _ h⟩

/-- Where `x^n` is defined, `x^(n k) = (x^n)^k` for an integer `k`. -/
theorem real_rpow_mul_intCast {x n : ℝ} (k : ℤ) (h : 0 < x ∨ x ≠ 0 ∧ ∃ j : ℤ, n = j) :
    x ^ (n * k) = (x ^ n) ^ k := by
  rcases h with h | ⟨h, j, rfl⟩
  · rw [Real.rpow_mul h.le, Real.rpow_intCast]
  · rw [← Int.cast_mul, Real.rpow_intCast, Real.rpow_intCast, zpow_mul]

/-- `b + a x^(-n) = (x^n)⁻¹ (a + b x^n)` where `x^n` is defined. -/
theorem add_mul_rpow_neg_eq_inv_mul {x n : ℝ} (a b : ℝ) (h : 0 < x ∨ x ≠ 0 ∧ ∃ j : ℤ, n = j) :
    b + a * x ^ (-n) = (x ^ n)⁻¹ * (a + b * x ^ n) := by
  obtain ⟨e, hne⟩ := rpow_neg_eq_inv_and_rpow_ne_zero h
  rw [e]
  field_simp
  ring

end

end OSR.Toolkit

namespace OSR.Toolkit

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology
variable {K : Type*} [Field K]

theorem quadratic_binomial_eq_const_mul_conjugates (a b c d Y : K) (ha : a≠0) (rel : b^2*c+a^2*d=0) :
    c+d*Y^2=c*(a^2)⁻¹*((a+b*Y)*(a+ -(b*Y))) := by
  field_simp [ha]
  linear_combination Y^2*rel

theorem zpow_neg_mul_zpow_of_factorization (a c A B Q : K) (m : ℤ) (guard : a≠0 ∨ m=0)
    (eqQ : a≠0 → Q=c*(a^2)⁻¹*(A*B)) (dA : -m<0 → A≠0) (dQ : m<0 → Q≠0) :
    (2*m<0 → a≠0) ∧ a^(2*m)≠0 ∧ (m<0 → c≠0 ∧ B≠0) ∧
      A^(-m)*Q^m=c^m*(a^(2*m))⁻¹*B^m := by
  by_cases hm : m=0
  · simp [hm]
  have ha := guard.resolve_right hm
  have eqn := eqQ ha
  have hn (neg : m<0) : c≠0 ∧ A≠0 ∧ B≠0 := by
    have h := dQ neg
    rw [eqn] at h
    simp only [ne_eq,mul_eq_zero,not_or] at h
    tauto
  have hA : A≠0 := by
    rcases lt_or_gt_of_ne hm with h|h
    · exact (hn h).2.1
    · exact dA (by omega)
  refine ⟨fun _=>ha,zpow_ne_zero _ ha,fun h => ⟨(hn h).1,(hn h).2.2⟩,?_⟩
  rw [eqn,mul_zpow,mul_zpow,mul_zpow,inv_zpow,zpow_neg]
  have ee : (a^2)^m=a^(2*m) := by rw [←zpow_natCast,←zpow_mul]; norm_num
  rw [ee]
  have cancel := inv_mul_cancel₀ (zpow_ne_zero m hA)
  linear_combination c^m*(a^(2*m))⁻¹*B^m*cancel

end

end OSR.Toolkit

namespace OSR.Toolkit

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- Cancelling `a + b y` between opposite integer powers, where `c + d y²` is a multiple of
`a² - b² y²`. -/
theorem zpow_neg_mul_quadratic_zpow_of_conjugate {a b c d y : 𝕜} (k : ℤ) (ha : a ≠ 0)
    (h : b ^ 2 * c + a ^ 2 * d = 0) (hA : a + b * y ≠ 0) (hC : c + d * y ^ 2 ≠ 0) :
    c ≠ 0 ∧ a + -(b * y) ≠ 0 ∧
      (a + b * y) ^ (-k) * (c + d * y ^ 2) ^ k =
        c ^ k * ((a ^ (2 * k))⁻¹) * (a + -(b * y)) ^ k := by
  have e : c + d * y ^ 2 = c * (a ^ 2)⁻¹ * (a + -(b * y)) * (a + b * y) := by
    field_simp
    linear_combination y ^ 2 * h
  have hc : c ≠ 0 := by rintro rfl; exact hC (by rw [e]; simp)
  have hB : a + -(b * y) ≠ 0 := fun h0 => hC (by rw [e, h0]; simp)
  refine ⟨hc, hB, ?_⟩
  rw [e, mul_zpow, mul_zpow, mul_zpow, zpow_neg, inv_zpow, zpow_mul, zpow_ofNat]
  have := zpow_ne_zero k hA
  field_simp

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

theorem real_scaled_pow_add_eq_mul (e x m n : ℝ) (he : PowerExtension.real.powDefined e n)
    (hx : PowerExtension.real.powDefined x n) (hm : PowerExtension.real.powDefined (e * x) m) :
    PowerExtension.real.powDefined e n ∧ PowerExtension.real.pow e n ≠ 0 ∧
      PowerExtension.real.powDefined (e * x) (m + n) ∧ PowerExtension.real.pow (e * x) (m + n) =
        PowerExtension.real.pow (e * x) m * (PowerExtension.real.pow e n * PowerExtension.real.pow x n) := by
  have he0 := PowerDerivativeLaws.real.ne_zero _ _ he
  rcases he with he | ⟨-, k, hk⟩
  · rcases hx with hx | ⟨hx0, k, hk⟩
    · have h := mul_pos he hx
      exact ⟨Or.inl he, (Real.rpow_pos_of_pos he n).ne', Or.inl h,
        (Real.rpow_add h m n).trans (congrArg _ (Real.mul_rpow he.le hx.le))⟩
    · exact scaled_pow_add_eq_mul PowerDerivativeLaws.real he0 hk (Or.inr ⟨hx0, k, hk⟩) hm
  · exact scaled_pow_add_eq_mul PowerDerivativeLaws.real he0 hk hx hm

end

end OSR.Toolkit
