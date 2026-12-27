module

public import OSR.FractionalPower.Toolkit
import OSR.Toolkit.Algebraic

@[expose] public section
noncomputable section

/-! # Derivatives of powers of trinomials. -/

set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K] [CharZero K]

def halfOfMPlusOne := Expr.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1)))

theorem exists_odd_of_half_succ_isInteger (I : FieldInterpretation K) (env : String → K) (h : Condition.Holds I env (.int halfOfMPlusOne)) :
    ∃ j:ℤ, env "m" = (2*j+1:ℤ) ∧ I.toInt? ((env "m" + -1)*(2:K)⁻¹) = some j := by
  obtain ⟨j,hj⟩ := h.2
  have im : I.toInt? (-1:K)=some (-1) := (I.toInt?_eq _ _).2 (by simp)
  have half : I.toInt? ((env "m" + 1)*(2:K)⁻¹)=some j := by simpa [halfOfMPlusOne,eval,im] using hj
  have v := (I.toInt?_eq _ _).1 half
  field_simp at v
  refine ⟨j-1,?_,(I.toInt?_eq _ _).2 ?_⟩
  · push_cast;linear_combination v
  · push_cast;field_simp;linear_combination v

end

end OSR.Toolkit

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- `x^(2 n p) (c + b x^(-n) + a x^(-2n))^p = (a + b xⁿ + c x²ⁿ)^p` for `x ≠ 0`. -/
theorem zpow_mul_trinomial_neg_zpow_eq (w a b c : 𝕜) (n p : ℤ) (hw : w ≠ 0) :
    w ^ (2 * n * p) * (c + b * w ^ (-n) + a * w ^ (-(2 * n))) ^ p =
      (a + b * w ^ n + c * w ^ (2 * n)) ^ p := by
  have hn : w ^ n ≠ 0 := zpow_ne_zero n hw
  have h2 : w ^ (2 * n) = w ^ n * w ^ n := by rw [two_mul, zpow_add₀ hw]
  have h1 : c + b * w ^ (-n) + a * w ^ (-(2 * n)) =
      (a + b * w ^ n + c * w ^ (2 * n)) * (w ^ (2 * n))⁻¹ := by
    rw [zpow_neg, zpow_neg, h2]; field_simp; ring
  have hz : w ^ (2 * n * p) ≠ 0 := zpow_ne_zero _ hw
  rw [h1, mul_zpow, inv_zpow, ← zpow_mul]
  field_simp

end

end OSR.Toolkit

namespace OSR.Toolkit

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem pow_four {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P) (u : 𝕜) :
    P.pow u 4 = u ^ 4 := by
  exact_mod_cast K.pow_int u 4

theorem hasDerivAt_quartic_trinomial (a b c t : 𝕜) :
    HasDerivAt (fun v => a + b * v ^ 2 + c * v ^ 4) (2 * b * t + 4 * c * t ^ 3) t := by
  convert (((hasDerivAt_pow 2 t).const_mul b).const_add a).add
    ((hasDerivAt_pow 4 t).const_mul c) using 1
  simp; ring

theorem hasDerivAt_quartic_binomial (a c t : 𝕜) :
    HasDerivAt (fun v => a + c * v ^ 4) (4 * c * t ^ 3) t := by
  simpa using hasDerivAt_quartic_trinomial a 0 c t

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- A trinomial base `a + b v^n + c v^(2 n)`. -/
theorem hasDerivAt_pow_trinomial {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    {a b c n t p : 𝕜} (hn : P.powDefined t n) (h2 : P.powDefined t (2 * n))
    (h : P.powDefined (a + b * P.pow t n + c * P.pow t (2 * n)) p) :
    HasDerivAt (fun v => P.pow (a + b * P.pow v n + c * P.pow v (2 * n)) p)
      (p * P.pow (a + b * P.pow t n + c * P.pow t (2 * n)) p *
        (b * (n * P.pow t n / t) + c * (2 * n * P.pow t (2 * n) / t)) /
          (a + b * P.pow t n + c * P.pow t (2 * n))) t :=
  K.hasDerivAt_comp_div (f := fun v => a + b * P.pow v n + c * P.pow v (2 * n)) h
    ((((K.hasDerivAt_pow_div hn).const_mul b).const_add a).add ((K.hasDerivAt_pow_div h2).const_mul c))

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- The cube of `x^n`. -/
theorem pow_three_mul_eq_pow_cube {I : FieldInterpretation 𝕜} {P : PowerExtension I}
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k)
    {x n : 𝕜} (h : P.powDefined x n) : P.pow x (3 * n) = P.pow x n ^ 3 := by
  have := (combine x n n 2 h h).2
  rw [show n + n * ((2 : ℤ) : 𝕜) = 3 * n by push_cast; ring] at this
  rw [this]
  norm_cast
  ring

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]
open OSR.Toolkit (quadratic_eq_mul_linear_of_root zpow_add_with_base_ne_zero)
open OSR.Toolkit (linear_eq_ratio_mul_linear)

theorem mul_zpow_mul_inv_factor_eq (W Q L R : ℂ) (p : ℤ) (hp : 0 < p) (den : L ≠ 0)
    (fac : Q = L * R) : W * Q^p * L⁻¹ = W * R * Q^(p-1) := by
  obtain ⟨_, v⟩ := zpow_add_with_base_ne_zero Q (p-1) 1 (by omega) (by omega)
  rw [sub_add_cancel, zpow_one] at v
  calc W * Q^p * L⁻¹ = W * (Q^(p-1) * (L * R)) * L⁻¹ := by rw [← fac]; nth_rw 1 [v]
    _ = W * R * Q^(p-1) := by field_simp

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem hasDerivAt_zpow_trinomial (a b c : 𝕜) (N : ℤ) {t : 𝕜} (ht : t ≠ 0) :
    HasDerivAt (fun v => a + b * v ^ N + c * v ^ (2 * N))
      (b * (N * t ^ N / t) + c * (2 * N * (t ^ N) ^ 2 / t)) t := by
  convert (((hasDerivAt_zpow N t (Or.inl ht)).const_mul b).const_add a).add
    ((hasDerivAt_zpow (2 * N) t (Or.inl ht)).const_mul c) using 1
  rw [zpow_sub_one₀ ht, zpow_sub_one₀ ht, mul_comm 2 N, zpow_mul]
  push_cast
  simp only [zpow_ofNat, div_eq_mul_inv]
  ring

theorem hasDerivAt_const_add_mul_zpow (a b : 𝕜) (N : ℤ) {t : 𝕜} (ht : t ≠ 0) :
    HasDerivAt (fun v => a + b * v ^ N) (b * (N * t ^ N / t)) t := by
  simpa using hasDerivAt_zpow_trinomial a b 0 N ht

theorem hasDerivAt_add_mul_zpow_two_mul (a c : 𝕜) (N : ℤ) {t : 𝕜} (ht : t ≠ 0) :
    HasDerivAt (fun v => a + c * v ^ (2 * N)) (c * (2 * N * (t ^ N) ^ 2 / t)) t := by
  simpa using hasDerivAt_zpow_trinomial a 0 c N ht

end

end OSR.Toolkit
