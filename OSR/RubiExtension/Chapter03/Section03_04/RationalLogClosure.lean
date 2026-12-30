module

public import OSR.RubiExtension.Chapter03.Section03_04.RationalLogKernel
public import OSR.RubiExtension.Chapter03.Section03_04.AlignedQuadratic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.FieldSimp

@[expose] public noncomputable section

/-! # Assembling the rational logarithm kernel in the input variable

Each `B` is a local primitive of a letter of the logarithmic derivative;
each `G` integrates that same `B` against a simple pole of the weight.
The result keeps `L` as written and needs no reference value of `L`. -/

namespace OSR.RubiExtension.Logarithms

open scoped BigOperators

section Calculus

variable {K : Type} [NontriviallyNormedField K] {ι κ : Type}
variable {L : K → K} {x : K}

/-- A simple pole against a logarithm with a finite sum of simple-pole slopes.
All functions, including the pairwise primitives, already take `x`. -/
theorem simple_pole_with_letters (letters : Finset ι) (β : ι → K)
    (B G : ι → K → K) (E : K → K) {R : K} (l : ι → K)
    (hL : HasDerivAt L (∑ i ∈ letters, β i*l i) x)
    (hB : ∀ i ∈ letters, HasDerivAt (B i) (l i) x)
    (hG : ∀ i ∈ letters, HasDerivAt (G i) (B i x*R) x)
    (hE : HasDerivAt E R x) :
    HasDerivAt (fun t => (L t-∑ i ∈ letters, β i*B i t)*E t + ∑ i ∈ letters, β i*G i t)
      (L x*R) x := by
  have h1 := HasDerivAt.fun_sum (u := letters) (fun i hi => (hB i hi).const_mul (β i))
  have h2 := HasDerivAt.fun_sum (u := letters) (fun i hi => (hG i hi).const_mul (β i))
  apply (((hL.sub h1).mul hE).add h2).congr_deriv
  rw [sub_self, zero_mul, zero_add, Pi.sub_apply, sub_mul, Finset.sum_mul]
  simp only [mul_assoc, sub_add_cancel]

/-- The polynomial part and higher poles leave one bare rational integral;
the finite sum of the simple-pole pieces has no further log integral. -/
theorem rational_log_with_poles (poles : Finset κ) (A R : κ → K)
    (P : κ → K → K) (V U : K → K) {h l : K}
    (hL : HasDerivAt L l x) (hV : HasDerivAt V h x) (hU : HasDerivAt U (V x*l) x)
    (hP : ∀ j ∈ poles, HasDerivAt (P j) (R j*L x) x) :
    HasDerivAt (fun t => V t*L t-U t+∑ j ∈ poles, A j*P j t)
      ((h+∑ j ∈ poles, A j*R j)*L x) x := by
  have h1 := rational_parts V U hV hL hU
  have h2 := HasDerivAt.fun_sum (u := poles) (fun j hj => (hP j hj).const_mul (A j))
  apply (h1.add h2).congr_deriv
  simp only [add_mul, Finset.sum_mul, mul_assoc]

/-- The quadratic log slope is a sum of the two root letters, also when those
letters coincide. No factorization of the value of the logarithm is involved. -/
theorem quadratic_log_slope_at_roots [CharZero K]
    {f g a b β : K} (hg : g ≠ 0) (hs : f = g*a*b) (hab : a+b = 0)
    (ha : x ≠ a) (hb : x ≠ b) :
    2*β*g*x/quadratic f g x = β/(x-a)+β/(x-b) := by
  have e : quadratic f g x = g*(x-a)*(x-b) := by
    unfold quadratic; rw [hs]
    linear_combination g*x*hab
  rw [e]
  field_simp [hg, sub_ne_zero.2 ha, sub_ne_zero.2 hb]
  linear_combination β*hab

end Calculus

end OSR.RubiExtension.Logarithms
