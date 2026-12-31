module

public import Mathlib.Algebra.Polynomial.Derivative
public import OSR.RubiExtension.Chapter01.Section01_02_02_04.CubicNormalization
import Mathlib.Algebra.Polynomial.SpecificDegree

@[expose] public section

namespace OSR.RubiExtension.Trinomials.CubicPolynomial

open Polynomial CubicChart CubicNormalization

noncomputable section

/-- Keep the conjugate pair as a single, monic real factor. -/
def branch (α β : ℝ) : Polynomial ℝ := (X - C α) ^ 2 + C (β ^ 2)

def curve (c r α β : ℝ) : Polynomial ℝ := C c * (X - C r) * branch α β

theorem eval_branch (α β u : ℝ) : (branch α β).eval u = (u - α) ^ 2 + β ^ 2 := by
  simp [branch]

theorem eval_curve (c r α β u : ℝ) : (curve c r α β).eval u = cubic c r α β u := by
  simp [curve, cubic, eval_branch]

theorem eval_derivative (c r α β u : ℝ) :
    (curve c r α β).derivative.eval u = cubicSlope c r α β u := by
  simp [curve, branch, cubicSlope, derivative_X_sub_C_sq, -map_pow]
  ring

/-- Coefficients in the form accepted by the real quadratic branch reducer. -/
theorem branch_coefficients {α β : ℝ} (hβ : β ≠ 0) :
    branch α β = X ^ 2 + C (-2 * α) * X + C (α ^ 2 + β ^ 2) ∧
      (-2 * α) ^ 2 < 4 * (α ^ 2 + β ^ 2) := by
  constructor
  · unfold branch
    rw [map_add, map_mul, map_neg, map_pow (C : ℝ →+* Polynomial ℝ) α]
    rw [show C (2 : ℝ) = (2 : Polynomial ℝ) by exact map_ofNat C 2]
    ring
  · nlinarith [sq_pos_of_ne_zero hβ]

theorem branch_monic (α β : ℝ) : (branch α β).Monic := by
  unfold branch
  apply ((monic_X_sub_C α).pow 2).add_of_left
  exact lt_of_le_of_lt degree_C_le (by simp)

theorem branch_natDegree (α β : ℝ) : (branch α β).natDegree = 2 := by
  unfold branch
  rw [natDegree_add_eq_left_of_natDegree_lt (by simp)]
  simp

theorem branch_irreducible {α β : ℝ} (hβ : β ≠ 0) : Irreducible (branch α β) := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · simp [branch_natDegree]
  · intro u
    unfold IsRoot
    rw [eval_branch]
    exact (show 0 < (u - α) ^ 2 + β ^ 2 by positivity).ne'

/-- The two finite branch divisors are coprime; in particular the cubic is
squarefree without factoring the quadratic over the complexes. -/
theorem curve_squarefree {c r α β : ℝ} (hc : c ≠ 0) (hβ : β ≠ 0) : Squarefree (curve c r α β) := by
  have hL := irreducible_X_sub_C r
  have hQ := branch_irreducible (α := α) hβ
  have hcop : IsRelPrime (X - C r) (branch α β) := hL.isRelPrime_iff_not_dvd.mpr (by
    rw [dvd_iff_isRoot]
    unfold IsRoot
    rw [eval_branch]
    exact (show 0 < (r - α) ^ 2 + β ^ 2 by positivity).ne')
  rw [curve, mul_assoc]
  have hU : IsUnit (C c : Polynomial ℝ) := (isUnit_iff_ne_zero.2 hc).map C
  exact squarefree_mul_iff.mpr ⟨fun g hg _ => isUnit_of_dvd_unit hg hU, hU.squarefree,
    squarefree_mul_iff.mpr ⟨hcop, hL.squarefree, hQ.squarefree⟩⟩

/-- The exact polynomial data required by the shared branch and nonbranch
recurrences in the real reciprocal chart. -/
theorem reciprocal_data {a b c d e : ℝ} (hc : 0 < c) (hΔ : b ^ 2 < 4 * a * c)
    (hd : d ≠ 0) (he : e ≠ 0) :
    let τ := anchor d e
    let r := e / d
    let α := center a b c τ
    let β := height a b c τ
    let P := curve (-d * quad a b c τ) r α β
    Irreducible (branch α β) ∧ Squarefree P ∧ P.eval 0 ≠ 0 := by
  intro τ r α β P
  have hβ : β ≠ 0 := (height_pos hc hΔ).ne'
  have hC := mul_ne_zero (neg_ne_zero.2 hd) (quad_pos hc hΔ τ).ne'
  refine ⟨branch_irreducible hβ, curve_squarefree hC hβ, ?_⟩
  dsimp only [P]
  rw [eval_curve]
  exact (reciprocal_pole_separation hc hΔ hd he).2.2

end

end OSR.RubiExtension.Trinomials.CubicPolynomial
