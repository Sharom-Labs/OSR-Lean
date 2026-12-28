module

public import OSR.Rubi.Chapter05.Section05_03_07.ProofsRules022To025OfPowersOfArctanOrArccotOfXOverSqrtQuadraticBinomial -- shake: keep (proof discovery)
public import OSR.Rubi.Chapter05.Section05_03_07.ProofsRules025To026ByExpansion -- shake: keep (proof discovery)
public import OSR.Rubi.Chapter05.Section05_03_07.ProofsRules026To050OfLinearPowerByReduction -- shake: keep (proof discovery)
import OSR.ComplexArctan
import OSR.Toolkit.ArctanHalf
import OSR.Toolkit.SqrtRatio

@[expose] public section

/-!
# `arctan (v ± √(v² + 1))` and `arctan (1/(v ± √(v² + 1)))` for every constant `v` over ℂ

For `v = i y` with `|y| > 1` the root and `arctan v` are on their branch cuts.  With the principal values, for which `arctan`
is odd, both formulas hold there too, so they hold for every `v` other than `i` and `-i`.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

private theorem arctan_mul_I (a : ℝ) : ComplexFunctions.arctan (a * Complex.I) =
    -Complex.I / 2 * (Complex.log ((1 - a : ℝ) : ℂ) - Complex.log ((1 + a : ℝ) : ℂ)) := by
  rw [ComplexFunctions.arctan_eq_logs, show 1 + Complex.I * (a * Complex.I) = ((1 - a : ℝ) : ℂ) by
      push_cast; linear_combination (a : ℂ) * Complex.I_sq,
    show 1 - Complex.I * (a * Complex.I) = ((1 + a : ℝ) : ℂ) by push_cast; linear_combination (-a : ℂ) * Complex.I_sq]

private theorem log_of_neg {r : ℝ} (h : r < 0) : Complex.log (r : ℂ) = (Real.log (-r) : ℂ) + Real.pi * Complex.I := by
  rw [Complex.log, Complex.arg_ofReal_of_neg h, Complex.norm_real, Real.norm_eq_abs, abs_of_neg h]

private theorem log_of_pos {r : ℝ} (h : 0 < r) : Complex.log (r : ℂ) = (Real.log r : ℂ) := (Complex.ofReal_log h.le).symm

private theorem two_mul_log_ratio {a y : ℝ} (h1 : 0 < |a - 1|) (h2 : 0 < 1 + a) (h3 : 1 < y) (h : a ^ 2 - 2 * a * y + 1 = 0) :
    2 * (Real.log |a - 1| - Real.log (1 + a)) = Real.log (y - 1) - Real.log (1 + y) := by
  have e : |a - 1| ^ 2 * (1 + y) = (y - 1) * (1 + a) ^ 2 := by rw [sq_abs]; linear_combination 2 * h
  have e := congrArg Real.log e
  rw [Real.log_mul (pow_pos h1 2).ne' (by linarith), Real.log_mul (by linarith) (pow_pos h2 2).ne', Real.log_pow, Real.log_pow] at e
  push_cast at e
  linarith

private theorem sqrt_neg_sq {q : ℝ} (h : 0 < q) : ComplexFunctions.sqrt (-((q : ℂ) ^ 2)) = q * Complex.I := by
  have e : (-((q : ℂ) ^ 2)) = ((-(q ^ 2) : ℝ) : ℂ) := by push_cast; ring
  have hq : -(q ^ 2) < 0 := by have := pow_pos h 2; linarith
  rw [ComplexFunctions.sqrt, Complex.cpow_def_of_ne_zero (by rw [e]; exact_mod_cast hq.ne), e, log_of_neg hq, neg_neg, Real.log_pow,
    show ((((2 : ℕ) : ℝ) * Real.log q : ℝ) + Real.pi * Complex.I : ℂ) * 2⁻¹ = (Real.log q : ℂ) + Real.pi / 2 * Complex.I by push_cast; ring,
    Complex.exp_add, Complex.exp_pi_div_two_mul_I, ← Complex.ofReal_exp, Real.exp_log h]

/-- The first formula on the upper cut. -/
private theorem arctan_add_on_upper_cut {y : ℝ} (hy : 1 < y) {s : ℂ} (hs : s = 1 ∨ s = -1) :
    ComplexFunctions.arctan (y * Complex.I + s * ComplexFunctions.sqrt ((y * Complex.I) ^ 2 + 1)) =
      Real.pi * s * 4⁻¹ + 2⁻¹ * ComplexFunctions.arctan (y * Complex.I) := by
  obtain ⟨q, hq, hq2⟩ : ∃ q : ℝ, 0 < q ∧ q ^ 2 = y ^ 2 - 1 :=
    ⟨√(y ^ 2 - 1), Real.sqrt_pos.2 (by nlinarith), Real.sq_sqrt (by nlinarith)⟩
  have hr : ComplexFunctions.sqrt ((y * Complex.I) ^ 2 + 1) = q * Complex.I := by
    rw [← sqrt_neg_sq hq]
    congr 1
    have : (q : ℂ) ^ 2 = y ^ 2 - 1 := by exact_mod_cast hq2
    linear_combination (y : ℂ) ^ 2 * Complex.I_sq + this
  have hv := arctan_mul_I y
  rw [log_of_neg (r := 1 - y) (by linarith), log_of_pos (r := 1 + y) (by linarith), neg_sub] at hv
  rw [hr, hv]
  rcases hs with rfl | rfl
  · rw [show (y : ℂ) * Complex.I + 1 * (q * Complex.I) = ((y + q : ℝ) : ℂ) * Complex.I by push_cast; ring, arctan_mul_I,
      log_of_neg (r := 1 - (y + q)) (by linarith), log_of_pos (r := 1 + (y + q)) (by linarith), neg_sub]
    have l := two_mul_log_ratio (a := y + q) (abs_pos.2 (by linarith)) (by linarith) hy (by linear_combination hq2)
    rw [abs_of_pos (by linarith)] at l
    have l := congrArg (fun r : ℝ => (r : ℂ)) l
    push_cast [-Complex.ofReal_log] at l ⊢
    linear_combination (-Complex.I / 4) * l - (Real.pi / 4 : ℂ) * Complex.I_sq
  · have h1 : y - q < 1 := by nlinarith
    have h2 : 0 < y - q := by nlinarith
    rw [show (y : ℂ) * Complex.I + -1 * (q * Complex.I) = ((y - q : ℝ) : ℂ) * Complex.I by push_cast; ring, arctan_mul_I,
      log_of_pos (r := 1 - (y - q)) (by linarith), log_of_pos (r := 1 + (y - q)) (by linarith)]
    have l := two_mul_log_ratio (a := y - q) (abs_pos.2 (by linarith)) (by linarith) hy (by linear_combination hq2)
    rw [abs_of_neg (by linarith), neg_sub] at l
    have l := congrArg (fun r : ℝ => (r : ℂ)) l
    push_cast [-Complex.ofReal_log] at l ⊢
    linear_combination (-Complex.I / 4) * l + (Real.pi / 4 : ℂ) * Complex.I_sq

private theorem arctan_add_of_ne {v s : ℂ} (hs : s ^ 2 = 1) (h : v ^ 2 + 1 ≠ 0) :
    ComplexFunctions.arctan (v + s * ComplexFunctions.sqrt (v ^ 2 + 1)) = Real.pi * s * 4⁻¹ + 2⁻¹ * ComplexFunctions.arctan v := by
  by_cases hc : v ^ 2 + 1 ∈ Complex.slitPlane
  · exact (arctan_add_sqrt_sq_add_one hs hc).2.2.1
  rw [add_comm, one_add_sq_mem_slitPlane_iff] at hc
  simp only [ne_eq, not_or, not_not, not_and, not_lt] at hc
  obtain ⟨hr, hi⟩ := hc
  have hv : v = v.im * Complex.I := by apply Complex.ext <;> simp [hr]
  have s1 : s = 1 ∨ s = -1 := by
    rcases mul_self_eq_one_iff.1 ((sq s).symm.trans hs) with h | h
    exacts [.inl h, .inr h]
  rcases lt_or_ge (-1) v.im with h3 | h3
  · have h4 : 1 < v.im := lt_of_le_of_ne (hi h3) fun h4 => h (by rw [hv, ← h4]; simp)
    have k := arctan_add_on_upper_cut h4 s1
    rwa [← hv] at k
  · have h4 : 1 < -v.im := by
      have h5 : v.im ≠ -1 := fun h5 => h (by rw [hv, h5]; simp)
      linarith [lt_of_le_of_ne h3 h5]
    have k := arctan_add_on_upper_cut h4 (s := -s) (by rcases s1 with rfl | rfl <;> simp)
    have hm : ((-v.im : ℝ) : ℂ) * Complex.I = -v := by
      conv_rhs => rw [hv]
      push_cast; ring
    rw [hm, neg_sq, show -v + -s * ComplexFunctions.sqrt (v ^ 2 + 1) = -(v + s * ComplexFunctions.sqrt (v ^ 2 + 1)) by ring,
      ComplexFunctions.arctan_neg, ComplexFunctions.arctan_neg] at k
    linear_combination -k

/-- **For every `v` other than `i` and `-i`.** -/
theorem Section05_03_07.arctan_add_sign_mul_sqrt_of_ne {v s : ℂ} (hs : s ^ 2 = 1) (h : v ^ 2 + 1 ≠ 0) :
    ComplexFunctions.arctan (v + s * ComplexFunctions.sqrt (v ^ 2 + 1)) = Real.pi * s * 4⁻¹ + 2⁻¹ * ComplexFunctions.arctan v ∧
      ComplexFunctions.arctan (v + s * ComplexFunctions.sqrt (v ^ 2 + 1))⁻¹ = Real.pi * s * 4⁻¹ - 2⁻¹ * ComplexFunctions.arctan v := by
  refine ⟨arctan_add_of_ne hs h, ?_⟩
  have hq : ComplexFunctions.sqrt (v ^ 2 + 1) ^ 2 = v ^ 2 + 1 := complex_sqrt_sq _
  have hi : (v + s * ComplexFunctions.sqrt (v ^ 2 + 1))⁻¹ = -(v + -s * ComplexFunctions.sqrt (v ^ 2 + 1)) :=
    inv_eq_of_mul_eq_one_right (by linear_combination ComplexFunctions.sqrt (v ^ 2 + 1) ^ 2 * hs + hq)
  rw [hi, ComplexFunctions.arctan_neg, arctan_add_of_ne (by rw [neg_sq, hs]) h]
  ring

/-- RUBI 5.3.7 #25 over ℂ, with the principal values of the root and of `arctan v`. -/
theorem rubi05_03_07Rule025FunctionTimesArctanOfLinearInFunctionAndSqrtFunctionExpansion_holds_complex : rubi05_03_07Rule025FunctionTimesArctanOfLinearInFunctionAndSqrtFunctionExpansion.HoldsForAllExponents .complex := by
  intro env hc x hF
  have h1 := (hc (.eq (.pow (.var "s") (.int 2)) (.int 1)) (by simp [rubi05_03_07Rule025FunctionTimesArctanOfLinearInFunctionAndSqrtFunctionExpansion])).2.2
  have h2 := (hc (.eq (.var "w") (.app2 .add (.pow (.var "v") (.int 2)) (.int 1))) (by simp [rubi05_03_07Rule025FunctionTimesArctanOfLinearInFunctionAndSqrtFunctionExpansion])).2.2
  simp only [evalWithPowers, PowerExtension.complex, Complex.cpow_ofNat, Int.cast_one, Int.cast_ofNat] at h1 h2
  have hF := hF.self_of_nhds
  simp [rubi05_03_07Rule025FunctionTimesArctanOfLinearInFunctionAndSqrtFunctionExpansion, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, HasValueOffCuts, evalWithPowers,
    Expr.variesWith, Expr.varList, PrincipalDomain.complex, PowerExtension.complex, Complex.cpow_neg_one, assignmentWithIntegralValues] at hF ⊢
  have h0 : env "v" ^ 2 + 1 ≠ 0 := fun h0 => hF.2 (by
    rw [h2, h0, show FieldInterpretation.complex.root 0 2 = 0 from by simp [FieldInterpretation.complex, ComplexFunctions.sqrt], mul_zero, add_zero]
    linear_combination h0)
  refine ⟨by rwa [add_comm], fun Φ d1 d2 => ?_⟩
  have e : FieldInterpretation.complex.arctan (env "v" + env "s" * FieldInterpretation.complex.root (env "w") 2) =
      Real.pi * env "s" * 4⁻¹ + 2⁻¹ * FieldInterpretation.complex.arctan (env "v") := by
    rw [h2]
    exact (Section05_03_07.arctan_add_sign_mul_sqrt_of_ne h1 h0).1
  rw [e]
  refine ((d1.const_mul (Real.pi * env "s" * 4⁻¹)).add (d2.const_mul 2⁻¹)).congr_deriv (by ring) |>.congr_of_eventuallyEq
    (.of_forall fun v => ?_)
  simp [FieldInterpretation.complex]

/-- RUBI 5.3.7 #26 over ℂ, with the principal values of the root and of `arctan v`. -/
theorem rubi05_03_07Rule026FunctionTimesArccotOfLinearInFunctionAndSqrtFunctionExpansion_holds_complex : rubi05_03_07Rule026FunctionTimesArccotOfLinearInFunctionAndSqrtFunctionExpansion.HoldsForAllExponents .complex := by
  intro env hc x hF
  have h1 := (hc (.eq (.pow (.var "s") (.int 2)) (.int 1)) (by simp [rubi05_03_07Rule026FunctionTimesArccotOfLinearInFunctionAndSqrtFunctionExpansion])).2.2
  have h2 := (hc (.eq (.var "w") (.app2 .add (.pow (.var "v") (.int 2)) (.int 1))) (by simp [rubi05_03_07Rule026FunctionTimesArccotOfLinearInFunctionAndSqrtFunctionExpansion])).2.2
  simp only [evalWithPowers, PowerExtension.complex, Complex.cpow_ofNat, Int.cast_one, Int.cast_ofNat] at h1 h2
  have hF := hF.self_of_nhds
  simp [rubi05_03_07Rule026FunctionTimesArccotOfLinearInFunctionAndSqrtFunctionExpansion, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, HasValueOffCuts, evalWithPowers,
    Expr.variesWith, Expr.varList, PrincipalDomain.complex, PowerExtension.complex, Complex.cpow_neg_one, assignmentWithIntegralValues] at hF ⊢
  have h0 : env "v" ^ 2 + 1 ≠ 0 := fun h0 => hF.2 (by
    rw [h2, h0, show FieldInterpretation.complex.root 0 2 = 0 from by simp [FieldInterpretation.complex, ComplexFunctions.sqrt], mul_zero, add_zero]
    rw [show env "v" ^ 2 = -1 by linear_combination h0]; norm_num)
  refine ⟨by rwa [add_comm], fun Φ d1 d2 => ?_⟩
  have e : FieldInterpretation.complex.arctan (env "v" + env "s" * FieldInterpretation.complex.root (env "w") 2)⁻¹ =
      Real.pi * env "s" * 4⁻¹ - 2⁻¹ * FieldInterpretation.complex.arctan (env "v") := by
    rw [h2]
    exact (Section05_03_07.arctan_add_sign_mul_sqrt_of_ne h1 h0).2
  rw [e]
  refine ((d1.const_mul (Real.pi * env "s" * 4⁻¹)).sub (d2.const_mul 2⁻¹)).congr_deriv (by ring) |>.congr_of_eventuallyEq
    (.of_forall fun v => ?_)
  simp [FieldInterpretation.complex, sub_eq_add_neg]

end OSR.Rubi
