module

public import OSR.RubiExtension.Chapter01.Section01_02_02_04.ConstantConicCubic
public import OSR.RubiExtension.Chapter01.Section01_02_02_04.CubicPolynomial
import Mathlib.Algebra.Polynomial.FieldDivision

@[expose] public section

namespace OSR.RubiExtension.Trinomials.CubicDenominator

open Polynomial CubicNormalization CubicPolynomial
open scoped BigOperators

noncomputable section

/-- The reciprocal chart has two branch factors and one possible nonbranch factor. -/
def factors (r α β : ℝ) : Fin 3 → Polynomial ℝ := ![X - C r, branch α β, X]

def orders (j k l : ℤ) : Fin 3 → ℤ := ![j, l, -(j + k + 2 * l)]

def polynomialNumerator (a b c d e f : ℝ) (j k l : ℤ) : Polynomial ℝ :=
  let τ := anchor d e
  C (-((f ^ 2 * τ) ^ j) * e ^ k * (quad a b c τ) ^ l / 2) *
    ∏ i, factors (e / d) (center a b c τ) (height a b c τ) i ^ (orders j k l i).toNat

private theorem zpow_parts (v : ℝ) (n : ℤ) : v ^ n = v ^ n.toNat / v ^ (-n).toNat := by
  cases n with
  | ofNat n => simp [zpow_natCast]
  | negSucc n => simp [zpow_negSucc, div_eq_mul_inv]

/-- The shared reducer can read the normalized Laurent numerator as a
polynomial fraction without splitting the quadratic branch factor. -/
theorem eval_reciprocal_fraction {a b c d e f u : ℝ} (j k l : ℤ) (hc : 0 < c)
    (hΔ : b ^ 2 < 4 * a * c) (hd : d ≠ 0) (he : e ≠ 0) (hu : u ≠ 0) :
    let τ := anchor d e
    numerator a b c d e f j k l u = (polynomialNumerator a b c d e f j k l).eval u /
      (∏ i, (factors (e / d) (center a b c τ) (height a b c τ) i).eval u ^ (-(orders j k l i)).toNat) := by
  dsimp only
  rw [← factored_numerator_eq hc hΔ hd he hu]
  simp only [factoredNumerator, polynomialNumerator, Fin.prod_univ_three, factors, orders,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, eval_mul, eval_pow, eval_C,
    eval_sub, eval_X, eval_branch]
  rw [zpow_parts (u - e / d) j, zpow_parts ((u - center a b c (anchor d e)) ^ 2 +
    height a b c (anchor d e) ^ 2) l, zpow_parts u (-(j + k + 2 * l))]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

private theorem linear_coprime_branch (u α : ℝ) {β : ℝ} (hβ : β ≠ 0) :
    IsCoprime (X - C u) (branch α β) := by
  rw [← isRelPrime_iff_isCoprime, (irreducible_X_sub_C u).isRelPrime_iff_not_dvd, dvd_iff_isRoot]
  unfold IsRoot
  rw [eval_branch]
  exact (show 0 < (u - α) ^ 2 + β ^ 2 by positivity).ne'

/-- Both branch factors are removed by reduction; only the factor at zero
can remain as a simple pole in the reciprocal chart. -/
theorem factor_data {c r α β : ℝ} (hc : c ≠ 0) (hr : r ≠ 0) (hβ : β ≠ 0) :
    Squarefree (curve c r α β) ∧
    (∀ i, (factors r α β i).Monic) ∧
    (Set.univ : Set (Fin 3)).Pairwise (fun i j => IsCoprime (factors r α β i) (factors r α β j)) ∧
    (∀ i, if i = 2 then Squarefree (factors r α β i) ∧ IsCoprime (curve c r α β) (factors r α β i)
      else factors r α β i ∣ curve c r α β) := by
  have hlq := linear_coprime_branch r α hβ
  have hxq : IsCoprime X (branch α β) := by simpa using linear_coprime_branch 0 α hβ
  have hlx : IsCoprime (X - C r) X := by
    simpa using isCoprime_X_sub_C_of_isUnit_sub (a := r) (b := 0) (by simpa using hr.isUnit)
  have hxCurve : IsCoprime X (curve c r α β) := by
    unfold curve
    rw [mul_assoc, isCoprime_mul_unit_left_right ((isUnit_iff_ne_zero.2 hc).map C)]
    exact hlx.symm.mul_right hxq
  refine ⟨curve_squarefree hc hβ, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact monic_X_sub_C r
    · exact branch_monic α β
    · exact monic_X
  · intro i _ j _ hij
    fin_cases i <;> fin_cases j
    all_goals
      first
      | exact (hij rfl).elim
      | exact hlq
      | exact hlq.symm
      | exact hxq
      | exact hxq.symm
      | exact hlx
      | exact hlx.symm
  · intro i
    fin_cases i
    · change (X - C r) ∣ curve c r α β
      exact dvd_trans (dvd_mul_left _ _) (dvd_mul_right _ _)
    · change branch α β ∣ curve c r α β
      exact dvd_mul_left _ _
    · change Squarefree X ∧ IsCoprime (curve c r α β) X
      exact ⟨irreducible_X.squarefree, hxCurve.symm⟩

/-- No finite factor vanishes at a reciprocal point with nonzero sheet.
The branch endpoint is handled separately in the signed chart. -/
theorem factors_eval_ne_zero {c r α β u y : ℝ} (hu : u ≠ 0) (hy : y ≠ 0)
    (hs : y ^ 2 = CubicChart.cubic c r α β u) (i : Fin 3) : (factors r α β i).eval u ≠ 0 := by
  have hn : CubicChart.cubic c r α β u ≠ 0 := hs ▸ pow_ne_zero 2 hy
  change c * (u - r) * ((u - α) ^ 2 + β ^ 2) ≠ 0 at hn
  have hp := mul_ne_zero_iff.mp hn
  fin_cases i
  · change (X - C r).eval u ≠ 0
    rw [eval_sub, eval_X, eval_C]
    exact (mul_ne_zero_iff.mp hp.1).2
  · change (branch α β).eval u ≠ 0
    rw [eval_branch]
    exact hp.2
  · simpa [show factors r α β 2 = X from rfl] using hu

/-- A nonnegative monomial order introduces no denominator at the real
branch center of the reciprocal chart. The other two factors are nonzero
there, even if their orders are negative. -/
theorem reciprocal_denominator_at_center {r α β : ℝ} (hr : r ≠ 0) (hβ : β ≠ 0)
    {j : ℤ} (hj : 0 ≤ j) (k l : ℤ) :
    (∏ i, (factors r α β i).eval r ^ (-(orders j k l i)).toNat) ≠ 0 := by
  have hj' : (-j).toNat = 0 := Int.toNat_eq_zero.mpr (neg_nonpos.mpr hj)
  have hB : (r - α) ^ 2 + β ^ 2 ≠ 0 := (show 0 < (r - α) ^ 2 + β ^ 2 by positivity).ne'
  simp only [Fin.prod_univ_three, factors, orders, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    eval_branch, eval_X, hj', pow_zero, one_mul]
  exact mul_ne_zero (pow_ne_zero _ hB) (pow_ne_zero _ hr)

/-- The cubic coefficients in the power basis expected by the shared reducer. -/
theorem curve_in_power_basis (c r α β : ℝ) :
    curve c r α β = C (-c * r * (α ^ 2 + β ^ 2)) +
      C (c * (α ^ 2 + β ^ 2 + 2 * r * α)) * X +
      C (-c * (2 * α + r)) * X ^ 2 + C c * X ^ 3 := by
  simp only [curve, branch, map_add, map_mul, map_neg, map_pow, map_ofNat]
  ring

/-- Every surviving proper numerator over `X` is constant, so the
residual is one simple pole, even if there were several input powers. -/
theorem collapse_reciprocal_poles {c r α β : ℝ} {n : Fin 3 → ℕ}
    (R : (i : Fin 3) → Fin (n i) → Polynomial ℝ)
    (h : ∀ i j, (R i j).degree < (factors r α β i).degree ∧
      (factors r α β i ∣ curve c r α β → R i j = 0)) :
    ∃ b : ℝ, ∀ u : ℝ,
      (∑ i, ∑ j, (R i j).eval u / (factors r α β i).eval u) = b / u := by
  have hz₀ (j : Fin (n 0)) : R 0 j = 0 := (h 0 j).2
    (show (X - C r) ∣ curve c r α β from dvd_trans (dvd_mul_left _ _) (dvd_mul_right _ _))
  have hz₁ (j : Fin (n 1)) : R 1 j = 0 := (h 1 j).2 (show branch α β ∣ curve c r α β from dvd_mul_left _ _)
  have h₂ (j : Fin (n 2)) : R 2 j = C ((R 2 j).coeff 0) := by
    apply eq_C_of_natDegree_le_zero
    apply natDegree_le_iff_degree_le.mpr
    have hd := (h 2 j).1
    change (R 2 j).degree < (X : Polynomial ℝ).degree at hd
    rw [degree_X] at hd
    exact Order.le_of_lt_succ (show (R 2 j).degree < Order.succ 0 from hd)
  refine ⟨∑ j, (R 2 j).coeff 0, fun u => ?_⟩
  simp only [Fin.sum_univ_three, hz₀, hz₁, eval_zero, zero_div, Finset.sum_const_zero, zero_add]
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show factors r α β 2 = X from rfl, eval_X]
  conv_lhs => rw [h₂ j, eval_C]

/-- The constant-binomial chart has only the two branch divisors. -/
def constantFactors (α β : ℝ) : Fin 2 → Polynomial ℝ := ![X, branch α β]

def constantOrders (j l : ℤ) : Fin 2 → ℤ := ![j, l]

def constantPolynomialNumerator (c f M α β : ℝ) (j l : ℤ) : Polynomial ℝ :=
  C ((f ^ 2) ^ j * M * c ^ l / 2) *
    ∏ i, constantFactors α β i ^ (constantOrders j l i).toNat

/-- Expose the polynomial fraction without introducing a nonbranch
pole or refactoring the positive quadratic. -/
theorem eval_constant_fraction {a b c f M u : ℝ} (j l : ℤ)
    (hc : c ≠ 0) (hΔ : b ^ 2 < 4 * a * c) :
    let α := -b / (2 * c)
    let β := Real.sqrt (4 * a * c - b ^ 2) / (2 * c)
    ConstantConicCubic.numerator a b c f M j l u =
      (constantPolynomialNumerator c f M α β j l).eval u /
        (∏ i, (constantFactors α β i).eval u ^ (-(constantOrders j l i)).toNat) := by
  intro α β
  have hquad : quad a b c u = c * ((u - α) ^ 2 + β ^ 2) := by
    dsimp only [α, β, quad]
    rw [div_pow (Real.sqrt _), Real.sq_sqrt (sub_nonneg.2 hΔ.le)]
    field_simp [hc]
    ring
  unfold ConstantConicCubic.numerator
  rw [hquad, mul_zpow]
  simp only [constantPolynomialNumerator, Fin.prod_univ_two, constantFactors, constantOrders,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    eval_mul, eval_pow, eval_C, eval_X, eval_branch]
  rw [zpow_parts u j, zpow_parts ((u - α) ^ 2 + β ^ 2) l]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- All denominators in this chart divide the squarefree cubic. Consequently
its shared reduction has no third-kind term. -/
theorem constant_factor_data {c α β : ℝ} (hc : c ≠ 0) (hβ : β ≠ 0) :
    Squarefree (curve c 0 α β) ∧
    (∀ i, (constantFactors α β i).Monic) ∧
    (Set.univ : Set (Fin 2)).Pairwise (fun i j => IsCoprime (constantFactors α β i) (constantFactors α β j)) ∧
    (∀ i, constantFactors α β i ∣ curve c 0 α β) := by
  have hX : IsCoprime X (branch α β) := by simpa using linear_coprime_branch 0 α hβ
  refine ⟨curve_squarefree hc hβ, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact monic_X
    · exact branch_monic α β
  · intro i _ j _ hij
    fin_cases i <;> fin_cases j
    all_goals first | exact (hij rfl).elim | exact hX | exact hX.symm
  · intro i
    fin_cases i
    · change X ∣ curve c 0 α β
      rw [curve, C_0, sub_zero]
      exact dvd_trans (dvd_mul_left _ _) (dvd_mul_right _ _)
    · change branch α β ∣ curve c 0 α β
      exact dvd_mul_left _ _

/-- At the branch center the denominator still has nonzero value whenever
the original monomial exponent is nonnegative. -/
theorem constant_denominator_at_center {α β : ℝ} (hβ : β ≠ 0) {j : ℤ} (hj : 0 ≤ j) (l : ℤ) :
    (∏ i, (constantFactors α β i).eval 0 ^ (-(constantOrders j l i)).toNat) ≠ 0 := by
  have hj' : (-j).toNat = 0 := Int.toNat_eq_zero.mpr (neg_nonpos.mpr hj)
  have hB : (0 - α) ^ 2 + β ^ 2 ≠ 0 := (show 0 < (0 - α) ^ 2 + β ^ 2 by positivity).ne'
  simp only [Fin.prod_univ_two, constantFactors, constantOrders, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, eval_branch, eval_X, hj', pow_zero, one_mul]
  exact pow_ne_zero _ hB

end

end OSR.RubiExtension.Trinomials.CubicDenominator
