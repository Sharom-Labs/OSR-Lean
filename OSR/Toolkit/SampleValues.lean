module

public import OSR.Core.Rule
public import OSR.Interp
import OSR.FractionalPower.RealCounterexample
import OSR.IntegrationFindings
import OSR.SymbolicDerivative.IntervalBounds

@[expose] public section
noncomputable section

/-! # Sample assignments, and values of functions at them. -/

set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology

theorem tanh_one_ne_zero : Real.tanh 1 ≠ 0 := by
  rw [Real.tanh_eq_sinh_div_cosh]
  positivity

theorem coth_one_ne_zero : RealFunctions.coth 1 ≠ 0 := by simp [RealFunctions.coth,tanh_one_ne_zero]

theorem sin_arctan_half_ne_zero : Real.sin (Real.arctan (1/2)) ≠ 0 := by
  rw [Real.sin_arctan]
  positivity

end

section
open OSR OSR.Calculus Filter Topology

theorem eq_zero_and_eq_zero_of_sq_add_sq {a b : ℝ} (h : a^2+b^2=0) : a=0 ∧ b=0 :=
  ⟨by nlinarith [sq_nonneg a, sq_nonneg b], by nlinarith [sq_nonneg a, sq_nonneg b]⟩

end

end OSR.Toolkit

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology

theorem complex_cosh_half_pi_mul_I : Complex.cosh ((2:ℂ)⁻¹ * ((Real.pi : ℂ)*Complex.I)) = 0 := by
  rw [show (2:ℂ)⁻¹ * ((Real.pi:ℂ)*Complex.I) = ((Real.pi:ℂ)/2)*Complex.I by ring,
    Complex.cosh_mul_I, Complex.cos_pi_div_two]

end

section
open OSR OSR.Calculus Filter Topology

noncomputable def sampleWithBZeroAndGivenAF (a f : ℝ) (s:String) : ℝ :=
  if s="a" then a else if s="f" then f else if s="b" then 0 else 1

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

def sampleWithCEZero (k:String) : ℝ := if k="c" ∨ k="e" then 0 else 1

end

section
open OSR OSR.Calculus Filter Topology

def sampleWithBCEZeroAndQNegative (k:String) : ℝ := if k="c" ∨ k="e" ∨ k="b" then 0 else if k="q" then -2 else 1

def sampleForInverseFunctionPowerBoundary (hyper raise : Bool) (k:String) : ℝ :=
  if k="a" then 2 else if k="e" then (if hyper then 1 else -1) else if k="p" && raise then -2 else 1

end

end OSR.Toolkit

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology

theorem complex_log_two_ne_zero : Complex.log 2 ≠ 0 := by
  rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_log (by norm_num)]
  exact_mod_cast (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

theorem power_bounds_near_one {v : ℝ} (h1 : 1 / 2 < v) (h2 : v < 2) :
    (0 < v ∧ 1 / 4 < v ^ 2 ∧ v ^ 2 < 4) ∧ 0 < v ^ 3 ∧ 1 / 16 < v ^ 4 ∧ v ^ 4 < 4 * v ^ 2 ∧
      0 < (v - 1 / 2) * (2 - v) := by
  have h0 : 0 < v := by linarith
  have h3 : 1 / 4 < v ^ 2 := by nlinarith
  have h4 : v ^ 2 < 4 := by nlinarith
  exact ⟨⟨h0, h3, h4⟩, by positivity, by nlinarith, by nlinarith,
    mul_pos (by linarith) (by linarith)⟩

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

theorem sample_exponents_are_rational : (∃ q : ℚ, (1 / 2 : ℝ) = q) ∧
    (∃ q : ℚ, (3 / 2 : ℝ) = q) ∧
    (∃ q : ℚ, (5 / 2 : ℝ) = q) ∧
    (∃ q : ℚ, (7 / 2 : ℝ) = q) ∧
    (∃ q : ℚ, (-(1 / 2) : ℝ) = q) ∧
    (∃ q : ℚ, (-(3 / 2) : ℝ) = q) ∧
    (∃ q : ℚ, (-(5 / 2) : ℝ) = q) ∧
    (∃ q : ℚ, (-(7 / 2) : ℝ) = q) ∧
    (∃ q : ℚ, (0 : ℝ) = q) ∧
    (∃ q : ℚ, (1 : ℝ) = q) ∧
    (∃ q : ℚ, (2 : ℝ) = q) ∧
    (∃ q : ℚ, (3 : ℝ) = q) ∧
    (∃ q : ℚ, (4 : ℝ) = q) ∧
    (∃ q : ℚ, (5 : ℝ) = q) ∧
    (∃ q : ℚ, (-1 : ℝ) = q) ∧
    (∃ q : ℚ, (-2 : ℝ) = q) ∧
    (∃ q : ℚ, (-3 : ℝ) = q) ∧
    (∃ q : ℚ, (-4 : ℝ) = q) :=
  ⟨⟨1 / 2, by norm_num⟩,
    ⟨3 / 2, by norm_num⟩,
    ⟨5 / 2, by norm_num⟩,
    ⟨7 / 2, by norm_num⟩,
    ⟨-1 / 2, by norm_num⟩,
    ⟨-3 / 2, by norm_num⟩,
    ⟨-5 / 2, by norm_num⟩,
    ⟨-7 / 2, by norm_num⟩,
    ⟨0, by norm_num⟩,
    ⟨1, by norm_num⟩,
    ⟨2, by norm_num⟩,
    ⟨3, by norm_num⟩,
    ⟨4, by norm_num⟩,
    ⟨5, by norm_num⟩,
    ⟨-1, by norm_num⟩,
    ⟨-2, by norm_num⟩,
    ⟨-3, by norm_num⟩,
    ⟨-4, by norm_num⟩⟩

theorem real_inverse_hyperbolic_defined_iff (x : ℝ) : FieldInterpretation.real.fnDefined .arcsinh x ∧
    (FieldInterpretation.real.fnDefined .arctanh x ↔ -1 < x ∧ x < 1) ∧
    (FieldInterpretation.real.fnDefined .arccosh x ↔ 1 ≤ x) :=
  ⟨trivial, Iff.rfl, Iff.rfl⟩

theorem real_inverse_hyperbolic_sample_values : 1 < RealFunctions.csc 1 ∧ FieldInterpretation.real.fn .arcsinh 0 = 0 ∧
    FieldInterpretation.real.fn .arctanh 0 = 0 ∧ -1 < (RealFunctions.coth 1)⁻¹ ∧ (RealFunctions.coth 1)⁻¹ < 1 := by
  have h : (RealFunctions.coth 1)⁻¹ = Real.tanh 1 := by rw [RealFunctions.coth, one_div, inv_inv]
  refine ⟨?_, Real.arsinh_zero, Real.artanh_zero, ?_, ?_⟩
  · rw [RealFunctions.csc, one_div]
    exact (one_lt_inv₀ RealCounterexample.sin_one_pos).2 (Real.sin_lt one_pos)
  · rw [h]
    exact Real.neg_one_lt_tanh 1
  · rw [h]
    exact Real.tanh_lt_one 1

theorem arccosh_one_defined_and_eq_zero : FieldInterpretation.real.fnDefined .arccosh 1 ∧
    FieldInterpretation.real.fn .arccosh 1 = 0 := ⟨show (1 : ℝ) ≤ 1 from le_rfl, show Real.arcosh 1 = 0 by simp
      [Real.arcosh]⟩

theorem arcsinh_one_defined_and_pos : FieldInterpretation.real.fnDefined .arcsinh 1 ∧
    0 < FieldInterpretation.real.fn .arcsinh 1 := ⟨trivial, Real.arsinh_pos_iff.2 one_pos⟩

theorem arccos_one_and_arcsin_one_values : FieldInterpretation.real.fnDefined .arccos 1 ∧ FieldInterpretation.real.fnDefined .arcsin 1 ∧
    FieldInterpretation.real.fn .arccos 1 = 0 ∧ 0 < FieldInterpretation.real.fn .arcsin 1 := by
  refine ⟨show (-1 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 1 by norm_num, show (-1 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 1 by norm_num,
    Real.arccos_one, ?_⟩
  change 0 < Real.arcsin 1
  rw [Real.arcsin_one]
  positivity

theorem arccos_arcsin_defined_of_half_lt {v : ℝ} (h : 1 / 2 < v) : FieldInterpretation.real.fnDefined .arccos (v⁻¹ * (1 / 2)) ∧
    FieldInterpretation.real.fnDefined .arcsin (v⁻¹ * (1 / 2)) := by
  have e : v⁻¹ * (1 / 2) = (2 * v)⁻¹ := by
    rw [mul_inv]
    ring
  rw [e]
  have h1 : 0 < (2 * v)⁻¹ := inv_pos.2 (by linarith)
  have h2 : (2 * v)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  exact ⟨⟨by linarith, h2⟩, ⟨by linarith, h2⟩⟩

theorem arcsinh_def (v : ℝ) : FieldInterpretation.real.fnDefined .arcsinh v := trivial

end

end OSR.Toolkit

namespace OSR.Toolkit

section
open OSR OSR.Calculus

def conditionFIsNonzero : Condition := .ne (.var "f") (.int 0)

end

section
open OSR OSR.Calculus Filter Topology

def sampleWithMNegativeTwo (hyper invcos : Bool) (k:String) : ℝ :=
  if k="m" then -2 else if k="d" then (if invcos then -1 else 1)
  else if k="e" then (if hyper then 1 else -1) else 1

end

section
open OSR OSR.Calculus OSR.Toolkit OSR.IntegrationFindings Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem string_c_ne_x : ("c" : String) ≠ "x" := by decide

theorem string_n_ne_x : ("n" : String) ≠ "x" := by decide

end

end OSR.Toolkit
