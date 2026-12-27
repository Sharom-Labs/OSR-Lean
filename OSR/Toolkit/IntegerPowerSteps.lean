module

public import Mathlib.Analysis.Normed.Field.Basic
public import OSR.Core.Expr
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import OSR.SymbolicDerivative.IntervalBounds
import OSR.Toolkit.IntegerPowers

@[expose] public section
noncomputable section

/-! # Integer powers with an exponent that is one higher or lower, and their products. -/

set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- `x^(n p) (b + a x^(-n))^p = (a + b x^n)^p` for `x ≠ 0`. -/
theorem zpow_mul_add_mul_zpow_neg_zpow (w a b : 𝕜) (n p : ℤ) (hw : w ≠ 0) :
    w ^ (n * p) * (b + a * w ^ (-n)) ^ p = (a + b * w ^ n) ^ p := by
  have hn : w ^ n ≠ 0 := zpow_ne_zero n hw
  have h1 : b + a * w ^ (-n) = (a + b * w ^ n) * (w ^ n)⁻¹ := by
    rw [zpow_neg]; field_simp; ring
  have hz : w ^ (n * p) ≠ 0 := zpow_ne_zero _ hw
  rw [h1, mul_zpow, inv_zpow, ← zpow_mul]
  field_simp

end

end OSR.Toolkit

namespace OSR.Toolkit

section
open OSR

/-- Successive integer powers at every base, including zero. The only
exception at zero occurs in the transition from exponent -1 to 0. -/
theorem zpow_succ_eq_zpow_mul_self {K : Type*} [Field K] (x : K) (k : ℤ)
    (ok : x ≠ 0 ∨ k + 1 ≠ 0) : x^(k+1) = x^k*x := by
  by_cases hx : x = 0
  · subst x
    simp [zero_zpow _ (ok.resolve_left (by simp))]
  · exact zpow_add_one₀ hx k

theorem cast_succ_mul_zpow_succ {K : Type*} [Field K] (x : K) (k : ℤ) :
    ((k+1:ℤ):K)*x^(k+1) = ((k+1:ℤ):K)*(x^k*x) := by
  by_cases hk : k+1 = 0
  · simp [hk]
  · rw [zpow_succ_eq_zpow_mul_self x k (Or.inr hk)]

end

end OSR.Toolkit

namespace OSR.Toolkit

section
open OSR OSR.Calculus OSR.SymbolicDerivative

theorem zpow_add_int {K : Type*} [Field K] (x : K) (k : ℤ) (j : ℕ)
    (h : x ≠ 0 ∨ 0 ≤ k) : x^(k+(j:ℤ)) = x^k*x^j := by
  rcases h with h | h
  · rw [zpow_add₀ h, zpow_natCast]
  · lift k to ℕ using h
    rw [← Nat.cast_add, zpow_natCast, zpow_natCast, pow_add]

end

end OSR.Toolkit

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology

/-- `n (x · x^(n-1)) = n xⁿ` for every integer `n` and every `x`. -/
theorem int_mul_zpow_pred (x : ℝ) (k : ℤ) : (k : ℝ) * (x * x ^ (k - 1)) = k * x ^ k := by
  rcases eq_or_ne k 0 with hk | hk
  · simp [hk]
  rcases eq_or_ne x 0 with hx | hx
  · simp [hx, zero_zpow k hk]
  · rw [mul_comm x, ← zpow_add_one₀ hx, sub_add_cancel]

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜}

lemma zpow_pred_mul_self (t : 𝕜) (k : ℤ) (hk : k ≠ 0) (ht : k < 0 → t ≠ 0) :
    t ^ (k + -1) * t = t ^ k := by
  by_cases h : t = 0
  · subst t; simp [zero_zpow _ hk]
  · simpa using (zpow_add_one₀ h (k + -1)).symm

lemma intCast_mul_zpow_pred_mul_self (t : 𝕜) (k : ℤ) (ht : k < 0 → t ≠ 0) :
    (k : 𝕜) * t ^ (k + -1) * t = k * t ^ k := by
  by_cases hk : k = 0
  · simp [hk]
  · rw [mul_assoc, zpow_pred_mul_self t k hk ht]

end

end OSR.Toolkit

namespace OSR.Toolkit

section
open OSR OSR.SymbolicDerivative Filter Topology

theorem zpow_eq_zpow_pred_mul_self {x : ℝ} {k : ℤ} (dom : k-1<0 → x≠0) : x^k=x^(k-1)*x := by
  simpa using real_zpow_add_one_of_neg_imp_ne_zero dom

end

end OSR.Toolkit

namespace OSR.Toolkit

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜}

theorem zpow_succ_of_ne_zero (u : 𝕜) (m : ℤ) (h : m < 0 → u ≠ 0) : u^(m+1) = u^m*u := by
  simpa using zpow_add_of_defined u m 1 h (by omega)

end

section
open OSR OSR.Calculus

theorem mul_int_mul_zpow_sub_one (t : ℝ) (n : ℤ) (defined_ : n < 0 → t ≠ 0) :
    t * (n * t^(n-1)) = n * t^n := by
  by_cases zero : t=0
  · subst t
    by_cases nn : n=0
    · simp [nn]
    · simp [zero_zpow _ nn]
  · rw [zpow_sub₀ zero]
    field_simp [zero]

end

section
open OSR OSR.Calculus Filter Topology

theorem zpow_mul_int_mul_zpow_sub_one (t : ℝ) (m n : ℤ)
    (dm : m < 0 → t ≠ 0) (dn : n < 0 → t ≠ 0) :
    t^(m+1)*((n:ℝ)*t^(n-1)) = (n:ℝ)*t^(m+n) := by
  by_cases z : t=0
  · subst t
    by_cases nn : n=0
    · simp [nn]
    · have h₁ : m+1 ≠ 0 := by by_contra h; exact dm (by omega) rfl
      have h₂ : m+n ≠ 0 := by by_contra h; by_cases q:m<0;exact dm q rfl;exact dn (by omega) rfl
      simp [zero_zpow _ h₁,zero_zpow _ h₂]
  · rw [show t^(m+n)=t^(m+1)*t^(n-1) by rw [← zpow_add₀ z];congr 1;ring]
    ring

end

end OSR.Toolkit

namespace OSR.Toolkit

section
open OSR OSR.Calculus OSR.Toolkit
variable {K : Type} [NontriviallyNormedField K] [CharZero K]

abbrev dPowerP := Expr.pow (.var "d") (.var "p")

omit [CharZero K] in
theorem zpow_eq_mul_zpow_mul_inv_zpow (A D U V : K) (j : ℤ) (e : A=D*U/V) (adm : j<0 → A≠0) :
    (j<0 → D≠0 ∧ U≠0) ∧ A^j=D^j*U^j*(V^j)⁻¹ := by
  constructor
  · intro hn
    constructor <;> intro eq <;> apply adm hn <;> simp [e,eq]
  · rw [e,div_zpow,mul_zpow,div_eq_mul_inv]

end

end OSR.Toolkit
