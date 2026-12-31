module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Tactic.TypeStar
import OSR.RubiExtension.Toolkit.BinomialLowDegree
import OSR.RubiExtension.Toolkit.ComplexThreeBinomials
import OSR.RubiExtension.Toolkit.HalfMonomial
import OSR.RubiExtension.Toolkit.RealBinomialCubic

@[expose] public section

/-! # Cubic and conic residuals of the zero-intercept substitution

With odd integral monomial weight, collecting one half-order factor at
zero gives an even monomial and the two remaining quadratic half-orders.
The phase is determined before passing to the cubic. No complex
third-kind chart is needed, since all remaining poles are branch poles.
With even weight, the collected monomial is odd and the square substitution
leaves a conic instead.
-/
namespace OSR.RubiExtension.Toolkit

open Filter
open scoped Topology

private theorem collect_odd_weight {K : Type*} [Field K] {x c G H W : K} {j r : ℤ}
    (hx : x ≠ 0) (hW : W = c*x^(2*r+1)) :
    c*(x^(2*(j+r+1))*G*H) = x^(2*j+1)*G*H*W := by
  rw [hW, show 2*(j+r+1) = (2*j+1)+(2*r+1) by ring, zpow_add₀ hx]
  ring

/-- Real cubic case after the zero-intercept factor has been collected.
The multiplier uses the sign of the original radical on the component
of the evaluation point. -/
theorem real_zero_intercept_odd_binomial_primitive {x : ℝ}
    (a b c d f : ℝ) (j p q r : ℤ) (hb : b ≠ 0) (hd : d ≠ 0)
    (hU : 0 < a+b*x^2) (hV : 0 < c+d*x^2) (hW : 0 < f*x^2)
    (hρ : Function.Injective ![(0 : ℝ),-a/b,-c/d]) :
    ∃ F : ℝ → ℝ, HasDerivAt F
      (x^(2*j+1)*(a+b*x^2)^((1/2 : ℝ)+(p : ℝ))*(c+d*x^2)^((1/2 : ℝ)+(q : ℝ))*
        (f*x^2)^((1/2 : ℝ)+(r : ℝ))) x := by
  have hx : x ≠ 0 := by rintro rfl; simp at hW
  obtain ⟨l,m,s,_,_,_,D,A,B,C,_,hF⟩ := real_two_radical_even_primitive hx a b c d 0 1
    (j+r+1) p q 0 hb hd one_ne_zero hU hV (fun h => (lt_irrefl _ h).elim) hρ
  let k := f^(r+1 : ℤ)/(Real.sqrt (f*x^2)/x)
  have hw := (real_collect_half_monomial hW r).2.2.self_of_nhds
  refine ⟨_, (hF.const_mul k).congr_deriv ?_⟩
  rw [zpow_zero,mul_one]
  exact collect_odd_weight (j := j) hx (show (f*x^2)^((1/2 : ℝ)+(r : ℝ)) = k*x^(2*r+1) by
    simpa only [one_div] using hw)

/-- Complex cubic case after extracting a zero-intercept radical. The
phase multiplier does not replace the original root by a root of `f`
and the chart may be chosen among all three branch permutations. -/
theorem complex_zero_intercept_odd_binomial_primitive {x : ℂ}
    (a b c d f : ℂ) (j p q r : ℤ) (hb : b ≠ 0) (hd : d ≠ 0)
    (hU : a+b*x^2 ∈ Complex.slitPlane) (hV : c+d*x^2 ∈ Complex.slitPlane)
    (hW : f*x^2 ∈ Complex.slitPlane) (hρ : Function.Injective ![(0 : ℂ),-a/b,-c/d]) :
    ∃ F : ℂ → ℂ, HasDerivAt F
      (x^(2*j+1)*(a+b*x^2)^((1/2 : ℂ)+(p : ℂ))*(c+d*x^2)^((1/2 : ℂ)+(q : ℂ))*
        (f*x^2)^((1/2 : ℂ)+(r : ℂ))) x := by
  have hx : x ≠ 0 := by rintro rfl; exact Complex.slitPlane_ne_zero hW (by simp)
  obtain ⟨A,B,C,_,D,F,E,_,hF⟩ := complex_two_radical_even_branch_poles hx a b c d
    (j+r+1) p q hb hd hU hV hρ
  let k := f^(r+1 : ℤ)/(OSR.ComplexFunctions.sqrt (f*x^2)/x)
  have hw := (complex_collect_half_monomial hW r).2.2.self_of_nhds
  refine ⟨_, (hF.const_mul k).congr_deriv ?_⟩
  exact collect_odd_weight (j := j) hx (show (f*x^2)^((1/2 : ℂ)+(r : ℂ)) = k*x^(2*r+1) by
    simpa only [one_div] using hw)


private theorem collect_even_weight {K : Type*} [Field K] {x c G H W : K} {j r : ℤ}
    (hx : x ≠ 0) (hW : W = c*x^(2*r+1)) :
    c*(x^(2*(j+r)+1)*(G*H)) = x^(2*j)*G*H*W := by
  rw [hW, show 2*(j+r)+1 = 2*j+(2*r+1) by ring, zpow_add₀ hx]
  ring

private theorem two_half_orders_affine_degree {K : Type} [RCLike K]
    (a b c d : K) (p q : ℤ) :
    (∏ i : Fin 2, (QuadraticOrder.half (![p,q] i)).binomialRadicand
      (![a,c] i) (![b,d] i) 1).natDegree ≤ 2 := by
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    QuadraticOrder.binomialRadicand, pow_one]
  exact (Polynomial.natDegree_mul_le ..).trans (add_le_add
    Polynomial.natDegree_linear_le Polynomial.natDegree_linear_le)

/-- Real conic terminal after a zero-intercept half-order changes even
weight to odd weight. No distinct-root or nonzero-slope test is required. -/
theorem real_zero_intercept_even_binomial_primitive {x : ℝ}
    (a b c d f : ℝ) (j p q r : ℤ) (hU : 0 < a+b*x^2) (hV : 0 < c+d*x^2)
    (hW : 0 < f*x^2) :
    ∃ F : ℝ → ℝ, HasDerivAt F
      (x^(2*j)*(a+b*x^2)^((1/2 : ℝ)+(p : ℝ))*(c+d*x^2)^((1/2 : ℝ)+(q : ℝ))*
        (f*x^2)^((1/2 : ℝ)+(r : ℝ))) x := by
  have hx : x ≠ 0 := by rintro rfl; simp at hW
  obtain ⟨F,hF⟩ := real_low_degree_odd_binomial_product (x := x) Finset.univ
    ![a,c] ![b,d] (fun i : Fin 2 => .half (![p,q] i)) (j+r) (fun _ => hx)
    (by intro i _; fin_cases i; exacts [hU,hV]) (Or.inl (two_half_orders_affine_degree a b c d p q))
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    QuadraticOrder.value, ← one_div] at hF
  let k := f^(r+1 : ℤ)/(Real.sqrt (f*x^2)/x)
  have hw := (real_collect_half_monomial hW r).2.2.self_of_nhds
  refine ⟨_, (hF.const_mul k).congr_deriv ?_⟩
  exact collect_even_weight (j := j) hx (show (f*x^2)^((1/2 : ℝ)+(r : ℝ)) = k*x^(2*r+1) by
    simpa only [one_div] using hw)

/-- Complex conic terminal after a zero-intercept half-order changes even
weight to odd weight. No distinct-root or nonzero-slope test is required. -/
theorem complex_zero_intercept_even_binomial_primitive {x : ℂ}
    (a b c d f : ℂ) (j p q r : ℤ) (hU : a+b*x^2 ∈ Complex.slitPlane) (hV : c+d*x^2 ∈ Complex.slitPlane)
    (hW : f*x^2 ∈ Complex.slitPlane) :
    ∃ F : ℂ → ℂ, HasDerivAt F
      (x^(2*j)*(a+b*x^2)^((1/2 : ℂ)+(p : ℂ))*(c+d*x^2)^((1/2 : ℂ)+(q : ℂ))*
        (f*x^2)^((1/2 : ℂ)+(r : ℂ))) x := by
  have hx : x ≠ 0 := by rintro rfl; exact Complex.slitPlane_ne_zero hW (by simp)
  obtain ⟨F,hF⟩ := complex_low_degree_odd_binomial_product (x := x) Finset.univ
    ![a,c] ![b,d] (fun i : Fin 2 => .half (![p,q] i)) (j+r) (fun _ => hx)
    (by intro i _; fin_cases i; exacts [hU,hV]) (Or.inl (two_half_orders_affine_degree a b c d p q))
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    QuadraticOrder.value, ← one_div] at hF
  let k := f^(r+1 : ℤ)/(OSR.ComplexFunctions.sqrt (f*x^2)/x)
  have hw := (complex_collect_half_monomial hW r).2.2.self_of_nhds
  refine ⟨_, (hF.const_mul k).congr_deriv ?_⟩
  exact collect_even_weight (j := j) hx (show (f*x^2)^((1/2 : ℂ)+(r : ℂ)) = k*x^(2*r+1) by
    simpa only [one_div] using hw)

end OSR.RubiExtension.Toolkit
