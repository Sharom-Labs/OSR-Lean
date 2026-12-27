module

public import OSR.Interp
import Mathlib.Tactic.Lemma
import OSR.FractionalPower.RealCounterexample
import OSR.SymbolicDerivative.IntervalBounds

@[expose] public section
noncomputable section

/-! # Numbers that are integers, and their sums. -/

set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology

theorem eq_intCast_of_intValue_eq_some {v : ℝ} {k : ℤ} (h : intValue? v = some k) : v = (k : ℝ) :=
  (intValue?_eq_some_iff _ _).1 h

end

end OSR.Toolkit

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem toInt_one (I : FieldInterpretation ℝ) : I.toInt? (1 : ℝ) = some (1) :=
  (I.toInt?_eq _ _).2 (by simp)

theorem toInt_three (I : FieldInterpretation ℝ) : I.toInt? (3 : ℝ) = some (3) :=
  (I.toInt?_eq _ _).2 (by simp)

theorem toInt_four (I : FieldInterpretation ℝ) : I.toInt? (4 : ℝ) = some (4) :=
  (I.toInt?_eq _ _).2 (by simp)

theorem toInt_neg_two (I : FieldInterpretation ℝ) : I.toInt? (-2 : ℝ) = some (-2) :=
  (I.toInt?_eq _ _).2 (by simp)

theorem toInt_neg_three (I : FieldInterpretation ℝ) : I.toInt? (-3 : ℝ) = some (-3) :=
  (I.toInt?_eq _ _).2 (by simp)

theorem toInt_neg_four (I : FieldInterpretation ℝ) : I.toInt? (-4 : ℝ) = some (-4) :=
  (I.toInt?_eq _ _).2 (by simp)

end

section
open OSR OSR.Calculus Filter Topology

theorem intValue_neg_intCast (k : ℤ) : intValue? (-(k:ℝ)) = some (-k) :=
  (intValue?_eq_some_iff _ _).2 (by norm_num)

end

section
open OSR OSR.Calculus Filter Topology

/-- A positive integer with an integer reciprocal equals one. -/
theorem eq_one_of_int_of_inv_int {v : ℝ} {a b : ℤ} (ha : intValue? v = some a)
    (hb : intValue? v⁻¹ = some b) (pos : 0 < v⁻¹) : v=1 := by
  have ea := (intValue?_eq_some_iff _ _).1 ha
  have eb := (intValue?_eq_some_iff _ _).1 hb
  have nz : v ≠ 0 := ne_of_gt (inv_pos.mp pos)
  have one : a*b = 1 := by
    exact_mod_cast (show (a:ℝ)*(b:ℝ) = 1 by rw [←ea, ←eb, mul_inv_cancel₀ nz])
  have ap : 0 < a := by exact_mod_cast (show (0:ℝ)<a by rw [←ea];exact inv_pos.mp pos)
  have bp : 0 < b := by exact_mod_cast (show (0:ℝ)<b by rwa [←eb])
  have a1 : a = 1 := by nlinarith [Int.mul_nonneg (show 0≤a-1 by omega) (show 0≤b-1 by omega)]
  simpa [a1] using ea

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜}

lemma int_lt_of_interpretation_lt (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) {j k : ℤ}
    (h : I.lt (j : 𝕜) (k : 𝕜)) : j < k := by
  have hh := (hlt j k).mp (by simpa using h)
  exact_mod_cast hh

end

end OSR.Toolkit

namespace OSR.Toolkit

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜}

theorem toInt_add_one {v : 𝕜} {k : ℤ} (h : I.toInt? v = some k) : I.toInt? (v+1) = some (k+1) :=
  (I.toInt?_eq _ _).mpr (by rw [(I.toInt?_eq _ _).mp h]; simp)

theorem toInt_sub_one {v : 𝕜} {k : ℤ} (h : I.toInt? v = some k) : I.toInt? (v + -1) = some (k + -1) :=
  (I.toInt?_eq _ _).mpr (by rw [(I.toInt?_eq _ _).mp h]; simp)

end

section
open OSR OSR.Calculus Filter Topology

theorem false_of_int_and_half_shift_int {p:ℝ} {a b:ℤ} (ha:intValue? p=some a)
    (hb : intValue? (p+(1/2))=some b ∨ intValue? (p+ -(1/2))=some b) : False := by
  have P := (intValue?_eq_some_iff _ _).1 ha
  rcases hb with h | h
  · have H := (intValue?_eq_some_iff _ _).1 h
    have e : (2:ℤ)*(b-a)=1 := by exact_mod_cast (show (2:ℝ)*((b:ℝ)-(a:ℝ))=1 by linarith)
    omega
  · have H := (intValue?_eq_some_iff _ _).1 h
    have e : (2:ℤ)*(a-b)=1 := by exact_mod_cast (show (2:ℝ)*((a:ℝ)-(b:ℝ))=1 by linarith)
    omega

end

end OSR.Toolkit

namespace OSR.Toolkit

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

theorem exists_toInt_real_one : ∃ n, FieldInterpretation.real.toInt? 1 = some n :=
  ⟨1, (FieldInterpretation.real.toInt?_eq _ _).2 (by norm_num)⟩

end

end OSR.Toolkit

namespace OSR.Toolkit

section
open OSR.SymbolicDerivative OSR.Toolkit OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic

theorem intValue_neg_one_add_intCast (k : ℤ) : intValue? (-1 + (k : ℝ)) = some (k - 1) :=
  (intValue?_eq_some_iff _ _).2 (by push_cast; ring)

end

section
open OSR OSR.Calculus Filter Topology

theorem false_of_intValue_of_intValue_sub_half (x:ℝ) {j k:ℤ} (hj:intValue? x=some j)
    (hk:intValue? (x+ -(1/2))=some k) : False := by
  have P := (intValue?_eq_some_iff _ _).1 hj
  have H := (intValue?_eq_some_iff _ _).1 hk
  have e : (2:ℤ)*(j-k)=1 := by exact_mod_cast (show (2:ℝ)*((j:ℝ)-(k:ℝ))=1 by linarith)
  omega

end

end OSR.Toolkit
