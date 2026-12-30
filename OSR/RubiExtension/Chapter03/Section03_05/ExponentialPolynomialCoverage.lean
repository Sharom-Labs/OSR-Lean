module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import OSR.Heads.PolyLog
import Mathlib.Analysis.Calculus.Deriv.Add
import OSR.RubiExtension.Chapter03.Section03_05.CothLogComplement
import OSR.RubiExtension.Chapter03.Section03_05.ExponentialHyperbolicLog
import OSR.RubiExtension.Chapter03.Section03_05.ExponentialMobiusLog

@[expose] public noncomputable section

/-! # Polynomial weights and constant arguments for exponential logarithms

Expand a polynomial into monomials, use linearity, and apply the previously
proved degree ladder to each child. For a constant argument use the bare
polynomial primitive and keep the actual value of the written logarithm. -/

namespace OSR.RubiExtension.Logarithms

private theorem polynomial_log_from_monomials {K : Type} [NontriviallyNormedField K]
    (P : Polynomial K) {v x : K} (h : ∀ m : ℕ, ∃ F : K → K, HasDerivAt F (x^m*v) x) :
    ∃ F : K → K, HasDerivAt F (P.eval x*v) x := by
  choose F dF using h
  have dP := HasDerivAt.fun_sum (u := P.support) (fun m _ => (dF m).const_mul (P.coeff m))
  refine ⟨_, dP.congr_deriv ?_⟩
  simp only [Polynomial.eval_eq_sum, Polynomial.sum_def, Finset.sum_mul, mul_assoc]

private theorem polynomial_log_of_constant_argument {K : Type} [NontriviallyNormedField K] [CharZero K]
    (P : Polynomial K) (v x : K) : ∃ F : K → K, HasDerivAt F (P.eval x*v) x := by
  apply polynomial_log_from_monomials
  intro m
  have d := (((hasDerivAt_id' x).pow (m+1)).div_const ((m : K)+1)).const_mul v
  have hn : (m : K)+1 ≠ 0 := by exact_mod_cast m.succ_ne_zero
  refine ⟨_, d.congr_deriv ?_⟩
  simp only [Pi.pow_apply, Nat.add_sub_cancel, Int.cast_ofNat, Nat.cast_add, Nat.cast_one, mul_one]
  field_simp

/-- Polynomially weighted tan logs over ℂ, without differentiating stationary logs. -/
theorem polynomial_tan_log_cover_complex (a b c d x : ℂ) (P : Polynomial ℂ)
    (hp : Complex.cos (c+d*x) ≠ 0)
    (hU : if b = 0 ∨ d = 0 then a+b*Complex.tan (c+d*x) ≠ 0
      else a+b*Complex.tan (c+d*x) ∈ Complex.slitPlane) :
    ∃ F : ℂ → ℂ, HasDerivAt F (P.eval x*Complex.log (a+b*Complex.tan (c+d*x))) x := by
  by_cases hb : b = 0
  · simpa only [hb, zero_mul, add_zero] using polynomial_log_of_constant_argument P (Complex.log a) x
  by_cases hd : d = 0
  · simpa only [hd, zero_mul, add_zero] using polynomial_log_of_constant_argument P (Complex.log (a+b*Complex.tan c)) x
  apply polynomial_log_from_monomials
  intro m
  simpa only [one_mul, zero_add] using weighted_tan_log_cover_complex a b c d 0 1 x m
    hd one_ne_zero hp (by simpa only [hb, hd, false_or, ite_false] using hU)

/-- Polynomially weighted cot logs over ℂ, without differentiating stationary logs. -/
theorem polynomial_cot_log_cover_complex (a b c d x : ℂ) (P : Polynomial ℂ)
    (hp : Complex.sin (c+d*x) ≠ 0)
    (hU : if b = 0 ∨ d = 0 then a+b*Complex.cot (c+d*x) ≠ 0
      else a+b*Complex.cot (c+d*x) ∈ Complex.slitPlane) :
    ∃ F : ℂ → ℂ, HasDerivAt F (P.eval x*Complex.log (a+b*Complex.cot (c+d*x))) x := by
  by_cases hb : b = 0
  · simpa only [hb, zero_mul, add_zero] using polynomial_log_of_constant_argument P (Complex.log a) x
  by_cases hd : d = 0
  · simpa only [hd, zero_mul, add_zero] using polynomial_log_of_constant_argument P (Complex.log (a+b*Complex.cot c)) x
  apply polynomial_log_from_monomials
  intro m
  simpa only [one_mul, zero_add] using weighted_cot_log_cover_complex a b c d 0 1 x m
    hd one_ne_zero hp (by simpa only [hb, hd, false_or, ite_false] using hU)

/-- Polynomially weighted tanh logs over ℂ, without differentiating stationary logs. -/
theorem polynomial_tanh_log_cover_complex (a b c d x : ℂ) (P : Polynomial ℂ)
    (hp : Complex.cosh (c+d*x) ≠ 0)
    (hU : if b = 0 ∨ d = 0 then a+b*Complex.tanh (c+d*x) ≠ 0
      else a+b*Complex.tanh (c+d*x) ∈ Complex.slitPlane) :
    ∃ F : ℂ → ℂ, HasDerivAt F (P.eval x*Complex.log (a+b*Complex.tanh (c+d*x))) x := by
  by_cases hb : b = 0
  · simpa only [hb, zero_mul, add_zero] using polynomial_log_of_constant_argument P (Complex.log a) x
  by_cases hd : d = 0
  · simpa only [hd, zero_mul, add_zero] using polynomial_log_of_constant_argument P (Complex.log (a+b*Complex.tanh c)) x
  apply polynomial_log_from_monomials
  intro m
  simpa only [one_mul, zero_add] using weighted_tanh_log_cover_complex a b c d 0 1 x m
    hd one_ne_zero hp (by simpa only [hb, hd, false_or, ite_false] using hU)

/-- Polynomially weighted coth logs over ℂ, without differentiating stationary logs. -/
theorem polynomial_coth_log_cover_complex (a b c d x : ℂ) (P : Polynomial ℂ)
    (hp : 1-Complex.exp (2*c+2*d*x) ≠ 0)
    (hU : if b = 0 ∨ d = 0 then a+b*OSR.ComplexFunctions.coth (c+d*x) ≠ 0
      else a+b*OSR.ComplexFunctions.coth (c+d*x) ∈ Complex.slitPlane) :
    ∃ F : ℂ → ℂ, HasDerivAt F (P.eval x*Complex.log (a+b*OSR.ComplexFunctions.coth (c+d*x))) x := by
  by_cases hb : b = 0
  · simpa only [hb, zero_mul, add_zero] using polynomial_log_of_constant_argument P (Complex.log a) x
  by_cases hd : d = 0
  · simpa only [hd, zero_mul, add_zero] using polynomial_log_of_constant_argument P (Complex.log (a+b*OSR.ComplexFunctions.coth c)) x
  apply polynomial_log_from_monomials
  intro m
  simpa only [one_mul, zero_add] using weighted_coth_log_cover_complex a b c d 0 1 x m
    hd one_ne_zero hp (by simpa only [hb, hd, false_or, ite_false] using hU)

/-- Polynomially weighted tanh logs over ℝ, without differentiating stationary logs. -/
theorem polynomial_tanh_log_cover_real (a b c d x : ℝ) (P : Polynomial ℝ)
    (hU : 0 < a+b*Real.tanh (c+d*x)) :
    ∃ F : ℝ → ℝ, HasDerivAt F (P.eval x*Real.log (a+b*Real.tanh (c+d*x))) x := by
  by_cases hb : b = 0
  · simpa only [hb, zero_mul, add_zero] using polynomial_log_of_constant_argument P (Real.log a) x
  by_cases hd : d = 0
  · simpa only [hd, zero_mul, add_zero] using polynomial_log_of_constant_argument P (Real.log (a+b*Real.tanh c)) x
  apply polynomial_log_from_monomials
  intro m
  simpa only [one_mul, zero_add] using weighted_tanh_log_cover_real a b c d 0 1 x m
    hd one_ne_zero hU

/-- Polynomially weighted coth logs over ℝ, without differentiating stationary logs. -/
theorem polynomial_coth_log_cover_real (a b c d x : ℝ) (P : Polynomial ℝ)
    (hp : 1-Real.exp (2*c+2*d*x) ≠ 0) (hU : 0 < a+b*OSR.RealFunctions.coth (c+d*x)) :
    ∃ F : ℝ → ℝ, HasDerivAt F (P.eval x*Real.log (a+b*OSR.RealFunctions.coth (c+d*x))) x := by
  by_cases hb : b = 0
  · simpa only [hb, zero_mul, add_zero] using polynomial_log_of_constant_argument P (Real.log a) x
  by_cases hd : d = 0
  · simpa only [hd, zero_mul, add_zero] using polynomial_log_of_constant_argument P (Real.log (a+b*OSR.RealFunctions.coth c)) x
  apply polynomial_log_from_monomials
  intro m
  simpa only [one_mul, zero_add] using weighted_coth_log_cover_real a b c d 0 1 x m
    hd one_ne_zero hp hU

/-- A written stationary Tan logarithm can be on the principal cut even
though the original tangent is regular and the polynomial weight varies. -/
theorem stationary_tan_polynomial_on_cut_example :
    ∃ F : ℂ → ℂ, HasDerivAt F
      ((1+(0 : ℂ)^2)*Complex.log (-1+0*Complex.tan (0+1*0))) 0 := by
  have h := polynomial_tan_log_cover_complex (-1) 0 0 1 0 (1+Polynomial.X^2)
    (by simp) (by simp)
  simpa only [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_X] using h

end OSR.RubiExtension.Logarithms
