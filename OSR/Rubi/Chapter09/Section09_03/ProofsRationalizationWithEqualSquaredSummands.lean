module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter09.Section09_03.StatedRules010To066WithFunctionFactor
public import OSR.Toolkit.ConstantsToFunctions
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.TypeStar
import OSR.Toolkit.ArbitraryFactor
import OSR.Toolkit.ComplexSquareRoots
import OSR.Toolkit.WeightedDegreeReductions

@[expose] public noncomputable section

/-! Rationalization when the product of the sum and its conjugate vanishes identically. -/
namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

private theorem sum_eq_twice_of_sq_eq {K : Type*} [Field K] {U V : K}
    (h : U ^ 2 = V ^ 2) (hS : U + V ≠ 0) : U + V = 2*U := by
  have h0 : (U + V) * (U - V) = 0 := by linear_combination h
  have hv := sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hS)
  rw [← hv, two_mul]

private def matchingBinomialSample {K : Type*} [Field K] (v : String) : K :=
  if v = "m" then -1 else if v = "a" ∨ v = "c" then 0 else 1

private def matchingMonomialSample {K : Type*} [Field K] (v : String) : K :=
  if v = "n" then 2 else 1

private theorem sum_of_matching_complex_roots_ne_zero {x : ℂ} (hx : x ∈ Complex.slitPlane) :
    ComplexFunctions.sqrt x + ComplexFunctions.sqrt x ≠ 0 := by
  rw [← two_mul]; exact mul_ne_zero two_ne_zero (fun h => (Complex.slitPlane_ne_zero hx) ((complex_sqrt_eq_zero x).1 h))

/-- Replace conjugate rationalization by doubling the first summand when the squared summands coincide. -/
def doublingReduction (r : CalculusRule) (cs : List Condition) (T m : Expr) : CalculusRule :=
  { r with
    id := r.id ++ "WithEqualSquaredSummands"
    conditions := cs
    excluded := []
    result := .var "I1"
    integrals := [("I1", .app2 .mul (.var "u") (.pow (.app2 .mul (.int 2) T) m))] }

section
variable {K : Type} [NontriviallyNormedField K] [CharZero K] {I : FieldInterpretation K} {P : PowerExtension I}

def rubi09_03Rule010FunctionTimesPowerOfSqrtBinomialRewritingAsPrinted : CalculusRule :=
  { rubi09_03Rule010FunctionTimesPowerOfSqrtBinomialRewriting with
    id := rubi09_03Rule010FunctionTimesPowerOfSqrtBinomialRewriting.id ++ "AsPrinted"
    conditions := rubi09_03Rule010FunctionTimesPowerOfSqrtBinomialRewriting.conditions.take 3 }

/-- A regular point at `x=1` has equal summands and an identically zero conjugate divisor. -/
theorem rubi09_03Rule010FunctionTimesPowerOfSqrtBinomialRewritingAsPrinted_not_holds_real : ¬ rubi09_03Rule010FunctionTimesPowerOfSqrtBinomialRewritingAsPrinted.HoldsForAllExponents .real := by
  refine not_holdsOnDomain_of_reduction_result_undefined (r := rubi09_03Rule010FunctionTimesPowerOfSqrtBinomialRewritingAsPrinted) rfl (by decide) matchingBinomialSample (1 : ℝ) ?_ ?_ ?_
  · intro cond hcond
    simp only [rubi09_03Rule010FunctionTimesPowerOfSqrtBinomialRewritingAsPrinted, rubi09_03Rule010FunctionTimesPowerOfSqrtBinomialRewriting, List.take_succ_cons, List.take_zero, List.mem_cons, List.not_mem_nil, or_false] at hcond
    rcases hcond with rfl | rfl | rfl <;> real_defined [matchingBinomialSample, show ∃ k : ℤ, (-1 : ℝ) = k from ⟨-1, by norm_num⟩, Complex.mem_slitPlane_iff]
  · filter_upwards [Ioi_mem_nhds (show (0:ℝ) < 1 by norm_num)] with x h
    have hx : 0 < x := h
    real_defined [rubi09_03Rule010FunctionTimesPowerOfSqrtBinomialRewritingAsPrinted, rubi09_03Rule010FunctionTimesPowerOfSqrtBinomialRewriting, matchingBinomialSample, hx, hx.le, FieldInterpretation.real, intValue?_eq_some_iff, (Real.sqrt_pos.2 hx).ne', Real.rpow_one, Real.rpow_two, show ∃ k : ℤ, (-1 : ℝ) = k from ⟨-1, by norm_num⟩]
  · intro Φ
    real_defined [rubi09_03Rule010FunctionTimesPowerOfSqrtBinomialRewritingAsPrinted, rubi09_03Rule010FunctionTimesPowerOfSqrtBinomialRewriting, matchingBinomialSample, Real.sqrt_one, Complex.mem_slitPlane_iff]

/-- A regular point at `x=1` has equal summands and an identically zero conjugate divisor. -/
theorem rubi09_03Rule010FunctionTimesPowerOfSqrtBinomialRewritingAsPrinted_not_holds_complex : ¬ rubi09_03Rule010FunctionTimesPowerOfSqrtBinomialRewritingAsPrinted.HoldsForAllExponents .complex := by
  refine not_holdsOnDomain_of_reduction_result_undefined (r := rubi09_03Rule010FunctionTimesPowerOfSqrtBinomialRewritingAsPrinted) rfl (by decide) matchingBinomialSample (1 : ℂ) ?_ ?_ ?_
  · intro cond hcond
    simp only [rubi09_03Rule010FunctionTimesPowerOfSqrtBinomialRewritingAsPrinted, rubi09_03Rule010FunctionTimesPowerOfSqrtBinomialRewriting, List.take_succ_cons, List.take_zero, List.mem_cons, List.not_mem_nil, or_false] at hcond
    rcases hcond with rfl | rfl | rfl <;> complex_defined [matchingBinomialSample, show ∃ k : ℤ, (-1 : ℂ) = k from ⟨-1, by norm_num⟩, Complex.mem_slitPlane_iff]
  · filter_upwards [Complex.isOpen_slitPlane.mem_nhds (show (1:ℂ) ∈ Complex.slitPlane by simp)] with x hx
    complex_defined [rubi09_03Rule010FunctionTimesPowerOfSqrtBinomialRewritingAsPrinted, rubi09_03Rule010FunctionTimesPowerOfSqrtBinomialRewriting, matchingBinomialSample, hx, sum_of_matching_complex_roots_ne_zero hx, Complex.cpow_one, Complex.cpow_two, show ∃ k : ℤ, (-1 : ℂ) = k from ⟨-1, by norm_num⟩]
  · intro Φ
    complex_defined [rubi09_03Rule010FunctionTimesPowerOfSqrtBinomialRewritingAsPrinted, rubi09_03Rule010FunctionTimesPowerOfSqrtBinomialRewriting, matchingBinomialSample, complex_sqrt_one, Complex.mem_slitPlane_iff]

def rubi09_03Rule010FunctionTimesPowerOfSqrtBinomialRewritingWithEqualSquaredSummands : CalculusRule :=
  doublingReduction rubi09_03Rule010FunctionTimesPowerOfSqrtBinomialRewriting [rubi09_03Rule010FunctionTimesPowerOfSqrtBinomialRewriting.conditions[2]!,  .eq (.app2 .add (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.var "f") (.int 2)))) (.int 0)]
    (.app2 .mul (.var "e") (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.int 2))) (.var "m")

private theorem rubi09_03Rule010FunctionTimesPowerOfSqrtBinomialRewritingWithEqualSquaredSummands_of_laws (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi09_03Rule010FunctionTimesPowerOfSqrtBinomialRewritingWithEqualSquaredSummands.conditions rubi09_03Rule010FunctionTimesPowerOfSqrtBinomialRewritingWithEqualSquaredSummands.body rubi09_03Rule010FunctionTimesPowerOfSqrtBinomialRewritingWithEqualSquaredSummands.result rubi09_03Rule010FunctionTimesPowerOfSqrtBinomialRewritingWithEqualSquaredSummands.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hb x hF => ?_
  simp [doublingReduction, rubi09_03Rule010FunctionTimesPowerOfSqrtBinomialRewritingWithEqualSquaredSummands, rubi09_03Rule010FunctionTimesPowerOfSqrtBinomialRewriting, AllConditionsHold, ConditionHolds,
    AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals] at hb x hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
    env "f" = f, env "m" = m, env "n" = n at *
  obtain ⟨⟨⟨hx, hU⟩, -, hV⟩, hS⟩ := hF
  have hU2 := L.root_sq _ hU
  have hV2 := L.root_sq _ hV
  let U := e * I.root (a + b * P.pow x n) 2
  let V := f * I.root (c + d * P.pow x n) 2
  have hsq : U ^ 2 = V ^ 2 := by
    dsimp [U, V]
    linear_combination e^2*hU2 - f^2*hV2 + hb.2 + P.pow x n * hb.1
  have he := sum_eq_twice_of_sq_eq hsq (L.pow.ne_zero _ _ hS)
  change _ ∧ (P.pow (2*U) m = P.pow (U+V) m ∨ env "u" = 0)
  rw [he] at hS ⊢
  exact ⟨⟨⟨hx, hU⟩, hS⟩, .inl rfl⟩

theorem rubi09_03Rule010FunctionTimesPowerOfSqrtBinomialRewritingWithEqualSquaredSummands_holds_real : rubi09_03Rule010FunctionTimesPowerOfSqrtBinomialRewritingWithEqualSquaredSummands.HoldsForAllExponents .real :=
  rubi09_03Rule010FunctionTimesPowerOfSqrtBinomialRewritingWithEqualSquaredSummands_of_laws InterpretationLaws.real

theorem rubi09_03Rule010FunctionTimesPowerOfSqrtBinomialRewritingWithEqualSquaredSummands_holds_complex : rubi09_03Rule010FunctionTimesPowerOfSqrtBinomialRewritingWithEqualSquaredSummands.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) (rubi09_03Rule010FunctionTimesPowerOfSqrtBinomialRewritingWithEqualSquaredSummands_of_laws InterpretationLaws.complex)

def rubi09_03Rule011FunctionTimesPowerOfSqrtBinomialRewritingAsPrinted : CalculusRule :=
  { rubi09_03Rule011FunctionTimesPowerOfSqrtBinomialRewriting with
    id := rubi09_03Rule011FunctionTimesPowerOfSqrtBinomialRewriting.id ++ "AsPrinted"
    conditions := rubi09_03Rule011FunctionTimesPowerOfSqrtBinomialRewriting.conditions.take 3 }

/-- A regular point at `x=1` has equal summands and an identically zero conjugate divisor. -/
theorem rubi09_03Rule011FunctionTimesPowerOfSqrtBinomialRewritingAsPrinted_not_holds_real : ¬ rubi09_03Rule011FunctionTimesPowerOfSqrtBinomialRewritingAsPrinted.HoldsForAllExponents .real := by
  refine not_holdsOnDomain_of_reduction_result_undefined (r := rubi09_03Rule011FunctionTimesPowerOfSqrtBinomialRewritingAsPrinted) rfl (by decide) matchingBinomialSample (1 : ℝ) ?_ ?_ ?_
  · intro cond hcond
    simp only [rubi09_03Rule011FunctionTimesPowerOfSqrtBinomialRewritingAsPrinted, rubi09_03Rule011FunctionTimesPowerOfSqrtBinomialRewriting, List.take_succ_cons, List.take_zero, List.mem_cons, List.not_mem_nil, or_false] at hcond
    rcases hcond with rfl | rfl | rfl <;> real_defined [matchingBinomialSample, show ∃ k : ℤ, (-1 : ℝ) = k from ⟨-1, by norm_num⟩, Complex.mem_slitPlane_iff]
  · filter_upwards [Ioi_mem_nhds (show (0:ℝ) < 1 by norm_num)] with x h
    have hx : 0 < x := h
    real_defined [rubi09_03Rule011FunctionTimesPowerOfSqrtBinomialRewritingAsPrinted, rubi09_03Rule011FunctionTimesPowerOfSqrtBinomialRewriting, matchingBinomialSample, hx, hx.le, FieldInterpretation.real, intValue?_eq_some_iff, (Real.sqrt_pos.2 hx).ne', Real.rpow_one, Real.rpow_two, show ∃ k : ℤ, (-1 : ℝ) = k from ⟨-1, by norm_num⟩]
  · intro Φ
    real_defined [rubi09_03Rule011FunctionTimesPowerOfSqrtBinomialRewritingAsPrinted, rubi09_03Rule011FunctionTimesPowerOfSqrtBinomialRewriting, matchingBinomialSample, Real.sqrt_one, Complex.mem_slitPlane_iff]

/-- A regular point at `x=1` has equal summands and an identically zero conjugate divisor. -/
theorem rubi09_03Rule011FunctionTimesPowerOfSqrtBinomialRewritingAsPrinted_not_holds_complex : ¬ rubi09_03Rule011FunctionTimesPowerOfSqrtBinomialRewritingAsPrinted.HoldsForAllExponents .complex := by
  refine not_holdsOnDomain_of_reduction_result_undefined (r := rubi09_03Rule011FunctionTimesPowerOfSqrtBinomialRewritingAsPrinted) rfl (by decide) matchingBinomialSample (1 : ℂ) ?_ ?_ ?_
  · intro cond hcond
    simp only [rubi09_03Rule011FunctionTimesPowerOfSqrtBinomialRewritingAsPrinted, rubi09_03Rule011FunctionTimesPowerOfSqrtBinomialRewriting, List.take_succ_cons, List.take_zero, List.mem_cons, List.not_mem_nil, or_false] at hcond
    rcases hcond with rfl | rfl | rfl <;> complex_defined [matchingBinomialSample, show ∃ k : ℤ, (-1 : ℂ) = k from ⟨-1, by norm_num⟩, Complex.mem_slitPlane_iff]
  · filter_upwards [Complex.isOpen_slitPlane.mem_nhds (show (1:ℂ) ∈ Complex.slitPlane by simp)] with x hx
    complex_defined [rubi09_03Rule011FunctionTimesPowerOfSqrtBinomialRewritingAsPrinted, rubi09_03Rule011FunctionTimesPowerOfSqrtBinomialRewriting, matchingBinomialSample, hx, sum_of_matching_complex_roots_ne_zero hx, Complex.cpow_one, Complex.cpow_two, show ∃ k : ℤ, (-1 : ℂ) = k from ⟨-1, by norm_num⟩]
  · intro Φ
    complex_defined [rubi09_03Rule011FunctionTimesPowerOfSqrtBinomialRewritingAsPrinted, rubi09_03Rule011FunctionTimesPowerOfSqrtBinomialRewriting, matchingBinomialSample, complex_sqrt_one, Complex.mem_slitPlane_iff]

def rubi09_03Rule011FunctionTimesPowerOfSqrtBinomialRewritingWithEqualSquaredSummands : CalculusRule :=
  doublingReduction rubi09_03Rule011FunctionTimesPowerOfSqrtBinomialRewriting [rubi09_03Rule011FunctionTimesPowerOfSqrtBinomialRewriting.conditions[2]!,  .eq (.app2 .add (.app2 .mul (.var "b") (.pow (.var "e") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "f") (.int 2)))) (.int 0)]
    (.app2 .mul (.var "e") (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.int 2))) (.var "m")

private theorem rubi09_03Rule011FunctionTimesPowerOfSqrtBinomialRewritingWithEqualSquaredSummands_of_laws (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi09_03Rule011FunctionTimesPowerOfSqrtBinomialRewritingWithEqualSquaredSummands.conditions rubi09_03Rule011FunctionTimesPowerOfSqrtBinomialRewritingWithEqualSquaredSummands.body rubi09_03Rule011FunctionTimesPowerOfSqrtBinomialRewritingWithEqualSquaredSummands.result rubi09_03Rule011FunctionTimesPowerOfSqrtBinomialRewritingWithEqualSquaredSummands.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hb x hF => ?_
  simp [doublingReduction, rubi09_03Rule011FunctionTimesPowerOfSqrtBinomialRewritingWithEqualSquaredSummands, rubi09_03Rule011FunctionTimesPowerOfSqrtBinomialRewriting, AllConditionsHold, ConditionHolds,
    AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals] at hb x hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
    env "f" = f, env "m" = m, env "n" = n at *
  obtain ⟨⟨⟨hx, hU⟩, -, hV⟩, hS⟩ := hF
  have hU2 := L.root_sq _ hU
  have hV2 := L.root_sq _ hV
  let U := e * I.root (a + b * P.pow x n) 2
  let V := f * I.root (c + d * P.pow x n) 2
  have hsq : U ^ 2 = V ^ 2 := by
    dsimp [U, V]
    linear_combination e^2*hU2 - f^2*hV2 + hb.1 + P.pow x n * hb.2
  have he := sum_eq_twice_of_sq_eq hsq (L.pow.ne_zero _ _ hS)
  change _ ∧ (P.pow (2*U) m = P.pow (U+V) m ∨ env "u" = 0)
  rw [he] at hS ⊢
  exact ⟨⟨⟨hx, hU⟩, hS⟩, .inl rfl⟩

theorem rubi09_03Rule011FunctionTimesPowerOfSqrtBinomialRewritingWithEqualSquaredSummands_holds_real : rubi09_03Rule011FunctionTimesPowerOfSqrtBinomialRewritingWithEqualSquaredSummands.HoldsForAllExponents .real :=
  rubi09_03Rule011FunctionTimesPowerOfSqrtBinomialRewritingWithEqualSquaredSummands_of_laws InterpretationLaws.real

theorem rubi09_03Rule011FunctionTimesPowerOfSqrtBinomialRewritingWithEqualSquaredSummands_holds_complex : rubi09_03Rule011FunctionTimesPowerOfSqrtBinomialRewritingWithEqualSquaredSummands.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) (rubi09_03Rule011FunctionTimesPowerOfSqrtBinomialRewritingWithEqualSquaredSummands_of_laws InterpretationLaws.complex)

def rubi09_03Rule051FunctionOverSumOfXPowerAndSqrtOfXPowerRewritingAsPrinted : CalculusRule :=
  { rubi09_03Rule051FunctionOverSumOfXPowerAndSqrtOfXPowerRewriting with
    id := rubi09_03Rule051FunctionOverSumOfXPowerAndSqrtOfXPowerRewriting.id ++ "AsPrinted"
    conditions := [] }

/-- A regular point at `x=1` has equal summands and an identically zero conjugate divisor. -/
theorem rubi09_03Rule051FunctionOverSumOfXPowerAndSqrtOfXPowerRewritingAsPrinted_not_holds_real : ¬ rubi09_03Rule051FunctionOverSumOfXPowerAndSqrtOfXPowerRewritingAsPrinted.HoldsForAllExponents .real := by
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := rubi09_03Rule051FunctionOverSumOfXPowerAndSqrtOfXPowerRewritingAsPrinted) rfl matchingMonomialSample (1 : ℝ) ?_ ?_ _ List.mem_cons_self ?_
  · intro cond hcond
    simp only [rubi09_03Rule051FunctionOverSumOfXPowerAndSqrtOfXPowerRewritingAsPrinted, rubi09_03Rule051FunctionOverSumOfXPowerAndSqrtOfXPowerRewriting, List.take_succ_cons, List.take_zero, List.not_mem_nil] at hcond

  · filter_upwards [Ioi_mem_nhds (show (0:ℝ) < 1 by norm_num)] with x h
    have hx : 0 < x := h
    real_defined [rubi09_03Rule051FunctionOverSumOfXPowerAndSqrtOfXPowerRewritingAsPrinted, rubi09_03Rule051FunctionOverSumOfXPowerAndSqrtOfXPowerRewriting, matchingMonomialSample, hx, hx.le, FieldInterpretation.real, intValue?_eq_some_iff, (Real.sqrt_pos.2 hx).ne', Real.rpow_one, Real.rpow_two, Real.sqrt_sq_eq_abs, abs_of_pos hx, (by positivity : 0 < x + x), (by positivity : (0:ℝ) ≤ x^2), show ∃ k : ℤ, (-1 : ℝ) = k from ⟨-1, by norm_num⟩]
  · real_defined [rubi09_03Rule051FunctionOverSumOfXPowerAndSqrtOfXPowerRewritingAsPrinted, rubi09_03Rule051FunctionOverSumOfXPowerAndSqrtOfXPowerRewriting, matchingMonomialSample, Real.sqrt_one, Complex.mem_slitPlane_iff]

/-- A regular point at `x=1` has equal summands and an identically zero conjugate divisor. -/
theorem rubi09_03Rule051FunctionOverSumOfXPowerAndSqrtOfXPowerRewritingAsPrinted_not_holds_complex : ¬ rubi09_03Rule051FunctionOverSumOfXPowerAndSqrtOfXPowerRewritingAsPrinted.HoldsForAllExponents .complex := by
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := rubi09_03Rule051FunctionOverSumOfXPowerAndSqrtOfXPowerRewritingAsPrinted) rfl matchingMonomialSample (1 : ℂ) ?_ ?_ _ List.mem_cons_self ?_
  · intro cond hcond
    simp only [rubi09_03Rule051FunctionOverSumOfXPowerAndSqrtOfXPowerRewritingAsPrinted, rubi09_03Rule051FunctionOverSumOfXPowerAndSqrtOfXPowerRewriting, List.take_succ_cons, List.take_zero, List.not_mem_nil] at hcond

  · have h1 : ∀ᶠ x : ℂ in 𝓝 1, x ∈ Complex.slitPlane :=
      Complex.isOpen_slitPlane.mem_nhds (by simp)
    have h2 : ∀ᶠ x : ℂ in 𝓝 1, x ^ 2 ∈ Complex.slitPlane :=
      (show ContinuousAt (fun x : ℂ => x ^ 2) 1 by fun_prop).eventually_mem
        (Complex.isOpen_slitPlane.mem_nhds (by simp))
    have h3 : ContinuousAt (fun x : ℂ => x + ComplexFunctions.sqrt (x ^ 2)) 1 := by
      apply continuousAt_id.add
      exact (((hasDerivAt_id' (1 : ℂ)).fun_pow 2).cpow_const (by simp)).continuousAt
    filter_upwards [h1, h2, h3.eventually_ne (show (1:ℂ) + ComplexFunctions.sqrt (1^2) ≠ 0 by norm_num [complex_sqrt_one])] with x hx hxx hn
    complex_defined [rubi09_03Rule051FunctionOverSumOfXPowerAndSqrtOfXPowerRewritingAsPrinted,
      rubi09_03Rule051FunctionOverSumOfXPowerAndSqrtOfXPowerRewriting, matchingMonomialSample,
      hx, hxx, hn, Complex.cpow_one, Complex.cpow_two]
  · complex_defined [rubi09_03Rule051FunctionOverSumOfXPowerAndSqrtOfXPowerRewritingAsPrinted, rubi09_03Rule051FunctionOverSumOfXPowerAndSqrtOfXPowerRewriting, matchingMonomialSample, complex_sqrt_one, Complex.mem_slitPlane_iff]

def rubi09_03Rule051FunctionOverSumOfXPowerAndSqrtOfXPowerRewritingWithEqualSquaredSummands : CalculusRule :=
  doublingReduction rubi09_03Rule051FunctionOverSumOfXPowerAndSqrtOfXPowerRewriting [.eq (.pow (.var "a") (.int 2)) (.app2 .mul (.pow (.var "b") (.int 2)) (.var "c")), .eq (.app2 .mul (.int 2) (.var "m")) (.var "n")]
    (.app2 .mul (.var "a") (.pow (.var "x") (.var "m"))) (.int (-1))

private theorem rubi09_03Rule051FunctionOverSumOfXPowerAndSqrtOfXPowerRewritingWithEqualSquaredSummands_of_laws (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi09_03Rule051FunctionOverSumOfXPowerAndSqrtOfXPowerRewritingWithEqualSquaredSummands.conditions rubi09_03Rule051FunctionOverSumOfXPowerAndSqrtOfXPowerRewritingWithEqualSquaredSummands.body rubi09_03Rule051FunctionOverSumOfXPowerAndSqrtOfXPowerRewritingWithEqualSquaredSummands.result rubi09_03Rule051FunctionOverSumOfXPowerAndSqrtOfXPowerRewritingWithEqualSquaredSummands.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hb x hF => ?_
  simp [doublingReduction, rubi09_03Rule051FunctionOverSumOfXPowerAndSqrtOfXPowerRewritingWithEqualSquaredSummands, rubi09_03Rule051FunctionOverSumOfXPowerAndSqrtOfXPowerRewriting, AllConditionsHold, ConditionHolds,
    AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals] at hb x hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "m" = m, env "n" = n at *
  obtain ⟨⟨hm, hn, hR⟩, hS⟩ := hF
  have hR2 := L.root_sq _ hR
  let U := a * P.pow x m
  let V := b * I.root (c * P.pow x n) 2
  have hnval : P.pow x n = P.pow x m ^ 2 := by
    exact (L.shift 2 0 hm rfl (by rw [← hb.2]; push_cast; ring) (by simp)).2
  have hsq : U^2 = V^2 := by
    dsimp [U, V]
    linear_combination P.pow x m ^ 2 * hb.1 - b^2 * hR2 - b^2 * c * hnval
  have he := sum_eq_twice_of_sq_eq hsq hS
  have Hu := right_ne_zero_of_mul (he ▸ hS)
  refine ⟨⟨hm, left_ne_zero_of_mul Hu, right_ne_zero_of_mul Hu⟩, .inl ?_⟩
  change _ = (U+V)⁻¹
  rw [he, mul_inv_rev, mul_inv_rev]

theorem rubi09_03Rule051FunctionOverSumOfXPowerAndSqrtOfXPowerRewritingWithEqualSquaredSummands_holds_real : rubi09_03Rule051FunctionOverSumOfXPowerAndSqrtOfXPowerRewritingWithEqualSquaredSummands.HoldsForAllExponents .real :=
  rubi09_03Rule051FunctionOverSumOfXPowerAndSqrtOfXPowerRewritingWithEqualSquaredSummands_of_laws InterpretationLaws.real

theorem rubi09_03Rule051FunctionOverSumOfXPowerAndSqrtOfXPowerRewritingWithEqualSquaredSummands_holds_complex : rubi09_03Rule051FunctionOverSumOfXPowerAndSqrtOfXPowerRewritingWithEqualSquaredSummands.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) (rubi09_03Rule051FunctionOverSumOfXPowerAndSqrtOfXPowerRewritingWithEqualSquaredSummands_of_laws InterpretationLaws.complex)

end

/-- Double the surviving summand while retaining an arbitrary function factor. -/
def rubi09_03Rule010FunctionTimesPowerOfSqrtBinomialRewritingWithEqualSquaredSummandsFunctionFactor : CalculusRule :=
  { rubi09_03Rule010FunctionTimesPowerOfSqrtBinomialRewritingNondegenerateFunctionFactor with
    id := rubi09_03Rule010FunctionTimesPowerOfSqrtBinomialRewritingWithEqualSquaredSummands.id ++ "FunctionFactor"
    conditions := rubi09_03Rule010FunctionTimesPowerOfSqrtBinomialRewritingWithEqualSquaredSummands.conditions
    excluded := []
    result := .var "I1"
    integrals := rubi09_03Rule010FunctionTimesPowerOfSqrtBinomialRewritingWithEqualSquaredSummands.integrals.map fun (i, v) => (i, v.withFunctions ["u"] "x") }

def rubi09_03Rule010FunctionTimesPowerOfSqrtBinomialRewritingWithEqualSquaredSummandsFunctionFactor.heads : List HeadSemantics := []

theorem rubi09_03Rule010FunctionTimesPowerOfSqrtBinomialRewritingWithEqualSquaredSummandsFunctionFactor_holds_real : rubi09_03Rule010FunctionTimesPowerOfSqrtBinomialRewritingWithEqualSquaredSummandsFunctionFactor.HoldsForAllExponentsWithHeads rubi09_03Rule010FunctionTimesPowerOfSqrtBinomialRewritingWithEqualSquaredSummandsFunctionFactor.heads .real :=
  .of_off_all_cuts_real <| holdsOffAllCutsWithHeads_real_of_constant_factor (u := "u") (by decide) {}
    (holdsOffAllCutsWithHeads_real_of_holds_f (by decide) rubi09_03Rule010FunctionTimesPowerOfSqrtBinomialRewritingWithEqualSquaredSummands_holds_real.off_all_cuts_real)

theorem rubi09_03Rule010FunctionTimesPowerOfSqrtBinomialRewritingWithEqualSquaredSummandsFunctionFactor_holds_complex : rubi09_03Rule010FunctionTimesPowerOfSqrtBinomialRewritingWithEqualSquaredSummandsFunctionFactor.HoldsForAllExponentsWithHeads rubi09_03Rule010FunctionTimesPowerOfSqrtBinomialRewritingWithEqualSquaredSummandsFunctionFactor.heads .complex :=
  .of_off_all_cuts (by decide) <| holdsOffAllCutsWithHeads_complex_of_constant_factor (u := "u") (by decide) {}
    (holdsOffAllCutsWithHeads_complex_of_holds_f (by decide) (show rubi09_03Rule010FunctionTimesPowerOfSqrtBinomialRewritingWithEqualSquaredSummands.HoldsOffAllCuts .complex from rubi09_03Rule010FunctionTimesPowerOfSqrtBinomialRewritingWithEqualSquaredSummands_of_laws InterpretationLaws.complex))

/-- Double the surviving summand while retaining an arbitrary function factor. -/
def rubi09_03Rule011FunctionTimesPowerOfSqrtBinomialRewritingWithEqualSquaredSummandsFunctionFactor : CalculusRule :=
  { rubi09_03Rule011FunctionTimesPowerOfSqrtBinomialRewritingNondegenerateFunctionFactor with
    id := rubi09_03Rule011FunctionTimesPowerOfSqrtBinomialRewritingWithEqualSquaredSummands.id ++ "FunctionFactor"
    conditions := rubi09_03Rule011FunctionTimesPowerOfSqrtBinomialRewritingWithEqualSquaredSummands.conditions
    excluded := []
    result := .var "I1"
    integrals := rubi09_03Rule011FunctionTimesPowerOfSqrtBinomialRewritingWithEqualSquaredSummands.integrals.map fun (i, v) => (i, v.withFunctions ["u"] "x") }

def rubi09_03Rule011FunctionTimesPowerOfSqrtBinomialRewritingWithEqualSquaredSummandsFunctionFactor.heads : List HeadSemantics := []

theorem rubi09_03Rule011FunctionTimesPowerOfSqrtBinomialRewritingWithEqualSquaredSummandsFunctionFactor_holds_real : rubi09_03Rule011FunctionTimesPowerOfSqrtBinomialRewritingWithEqualSquaredSummandsFunctionFactor.HoldsForAllExponentsWithHeads rubi09_03Rule011FunctionTimesPowerOfSqrtBinomialRewritingWithEqualSquaredSummandsFunctionFactor.heads .real :=
  .of_off_all_cuts_real <| holdsOffAllCutsWithHeads_real_of_constant_factor (u := "u") (by decide) {}
    (holdsOffAllCutsWithHeads_real_of_holds_f (by decide) rubi09_03Rule011FunctionTimesPowerOfSqrtBinomialRewritingWithEqualSquaredSummands_holds_real.off_all_cuts_real)

theorem rubi09_03Rule011FunctionTimesPowerOfSqrtBinomialRewritingWithEqualSquaredSummandsFunctionFactor_holds_complex : rubi09_03Rule011FunctionTimesPowerOfSqrtBinomialRewritingWithEqualSquaredSummandsFunctionFactor.HoldsForAllExponentsWithHeads rubi09_03Rule011FunctionTimesPowerOfSqrtBinomialRewritingWithEqualSquaredSummandsFunctionFactor.heads .complex :=
  .of_off_all_cuts (by decide) <| holdsOffAllCutsWithHeads_complex_of_constant_factor (u := "u") (by decide) {}
    (holdsOffAllCutsWithHeads_complex_of_holds_f (by decide) (show rubi09_03Rule011FunctionTimesPowerOfSqrtBinomialRewritingWithEqualSquaredSummands.HoldsOffAllCuts .complex from rubi09_03Rule011FunctionTimesPowerOfSqrtBinomialRewritingWithEqualSquaredSummands_of_laws InterpretationLaws.complex))

/-- Double the surviving summand while retaining an arbitrary function factor. -/
def rubi09_03Rule051FunctionOverSumOfXPowerAndSqrtOfXPowerRewritingWithEqualSquaredSummandsFunctionFactor : CalculusRule :=
  { rubi09_03Rule051FunctionOverSumOfXPowerAndSqrtOfXPowerRewritingNondegenerateFunctionFactor with
    id := rubi09_03Rule051FunctionOverSumOfXPowerAndSqrtOfXPowerRewritingWithEqualSquaredSummands.id ++ "FunctionFactor"
    conditions := rubi09_03Rule051FunctionOverSumOfXPowerAndSqrtOfXPowerRewritingWithEqualSquaredSummands.conditions
    excluded := []
    result := .var "I1"
    integrals := rubi09_03Rule051FunctionOverSumOfXPowerAndSqrtOfXPowerRewritingWithEqualSquaredSummands.integrals.map fun (i, v) => (i, v.withFunctions ["u"] "x") }

def rubi09_03Rule051FunctionOverSumOfXPowerAndSqrtOfXPowerRewritingWithEqualSquaredSummandsFunctionFactor.heads : List HeadSemantics := []

theorem rubi09_03Rule051FunctionOverSumOfXPowerAndSqrtOfXPowerRewritingWithEqualSquaredSummandsFunctionFactor_holds_real : rubi09_03Rule051FunctionOverSumOfXPowerAndSqrtOfXPowerRewritingWithEqualSquaredSummandsFunctionFactor.HoldsForAllExponentsWithHeads rubi09_03Rule051FunctionOverSumOfXPowerAndSqrtOfXPowerRewritingWithEqualSquaredSummandsFunctionFactor.heads .real :=
  .of_off_all_cuts_real <| holdsOffAllCutsWithHeads_real_of_constant_factor (u := "u") (by decide) {}
    (holdsOffAllCutsWithHeads_real_of_holds_f (by decide) rubi09_03Rule051FunctionOverSumOfXPowerAndSqrtOfXPowerRewritingWithEqualSquaredSummands_holds_real.off_all_cuts_real)

theorem rubi09_03Rule051FunctionOverSumOfXPowerAndSqrtOfXPowerRewritingWithEqualSquaredSummandsFunctionFactor_holds_complex : rubi09_03Rule051FunctionOverSumOfXPowerAndSqrtOfXPowerRewritingWithEqualSquaredSummandsFunctionFactor.HoldsForAllExponentsWithHeads rubi09_03Rule051FunctionOverSumOfXPowerAndSqrtOfXPowerRewritingWithEqualSquaredSummandsFunctionFactor.heads .complex :=
  .of_off_all_cuts (by decide) <| holdsOffAllCutsWithHeads_complex_of_constant_factor (u := "u") (by decide) {}
    (holdsOffAllCutsWithHeads_complex_of_holds_f (by decide) (show rubi09_03Rule051FunctionOverSumOfXPowerAndSqrtOfXPowerRewritingWithEqualSquaredSummands.HoldsOffAllCuts .complex from rubi09_03Rule051FunctionOverSumOfXPowerAndSqrtOfXPowerRewritingWithEqualSquaredSummands_of_laws InterpretationLaws.complex))

end OSR.Rubi
