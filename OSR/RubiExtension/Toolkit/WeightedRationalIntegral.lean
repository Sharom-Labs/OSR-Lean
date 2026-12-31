module

public import OSR.RubiExtension.Toolkit.WeightedPole
public import OSR.RubiExtension.Toolkit.CubicHermiteReduction
public import OSR.RubiExtension.Toolkit.RealBinomialNormalization
import OSR.FractionalPower.WithExt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

/-! # Composition of the symbolic-weight rational terminal

The rational factor is split in `t=x²`, but the power `(g*x)^m`
stays in the original variable. Integral orders at coinciding quadratic
roots are collected before partial fractions.
-/
namespace OSR.RubiExtension.Toolkit

open OSR OSR.FractionalPower OSR.Toolkit Polynomial Filter
open scoped BigOperators Topology

variable {K : Type} [RCLike K] {I : FieldInterpretation K} {P : PowerExtension I}
  {F : K → K → K → K → K} {Off : K → Prop}

private theorem weighted_zpow_primitive (L : PowerDerivativeLaws I P)
    {x g m : K} (h : P.powDefined (g*x) m) (hm : ∀ j : ℤ, m ≠ j) (j : ℤ) :
    HasDerivAt (fun t => t^(j+1) * P.pow (g*t) m / (m+((j+1 : ℤ) : K)))
      (x^j * P.pow (g*x) m) x := by
  have hx := right_ne_zero_of_mul (L.ne_zero _ _ h)
  have hd : m+((j+1 : ℤ) : K) ≠ 0 := by
    intro hz
    apply hm (-(j+1))
    push_cast
    exact eq_neg_of_add_eq_zero_left (by simpa only [Int.cast_add,Int.cast_one] using hz)
  refine ((weighted_power_deriv L (j+1) h).div_const _).congr_deriv ?_
  rw [zpow_add_one₀ hx]
  field_simp [hx,hd]

private theorem weighted_linear_fraction (L : PowerDerivativeLaws I P)
    (H : Hypergeometric2F1DerivativeLaws I P F Off)
    (covers : ∀ z : K, z ≠ 1 → Off z ∨ Off z⁻¹)
    {x g m v : K} (h : P.powDefined (g*x) m) (hm : ∀ j : ℤ, m ≠ j)
    (hv : x^2 ≠ v) (n : ℕ) :
    ∃ A : K → K, HasDerivAt A (P.pow (g*x) m / (x^2-v)^n) x := by
  by_cases hv₀ : v = 0
  · subst v
    refine ⟨_, (weighted_zpow_primitive L h hm (-(2*(n : ℤ)))).congr_deriv ?_⟩
    rw [sub_zero, zpow_neg, zpow_mul, zpow_ofNat, zpow_natCast, div_eq_mul_inv, mul_comm]
  · have hD (y : K) : P.pow (g*x) m * y^(-(n : ℤ)) = P.pow (g*x) m / y^n := by
      rw [zpow_neg, zpow_natCast, div_eq_mul_inv]
    rcases weighted_pole_two_chart L H covers (n : ℤ) hv₀ hv h hm with hp | hp
    · exact ⟨_,hp.2.congr_deriv (hD _)⟩
    · exact ⟨_,hp.2.congr_deriv (hD _)⟩

/-- On the direct chart the released weighted quadratic terminal has
exactly the required negative-integral-pole form. Its shifted source
power is converted with the add-one law, not by a product-power split. -/
theorem weighted_quadratic_released_direct (L : PowerDerivativeLaws I P)
    (H : Hypergeometric2F1DerivativeLaws I P F Off) {x g m a b : K}
    (k : ℤ) (ha : a ≠ 0) (hb : b ≠ 0) (h : P.powDefined (g*x) m)
    (hm : ∀ j : ℤ, m ≠ j) (hz : Off (-(b/a)*x^2)) :
    HasDerivAt (fun t => a^(-k)*P.pow (g*t) (m+1)/(g*(m+1)) *
      F k ((m+1)/2) (((m+1)/2)+1) (-(b/a)*t^2))
      (P.pow (g*x) m*(a+b*x^2)^(-k)) x := by
  let r := -a/b
  have hr : r ≠ 0 := div_ne_zero (neg_ne_zero.mpr ha) hb
  have harg : r⁻¹ = -(b/a) := by simp [r,inv_div,div_neg]
  have hB := (weighted_pole_nonresonance k hm).1
  have hD := (weighted_pole_direct L H k hr h hB (by rw [harg]; exact hz)).const_mul (b^(-k))
  have hfac : b*(x^2-r) = a+b*x^2 := by dsimp [r]; field_simp [hb]; ring
  have hscale : b*(-r) = a := by dsimp [r]; field_simp [hb]
  have hgx := L.ne_zero _ _ h
  have hg : g ≠ 0 := left_ne_zero_of_mul hgx
  have hm₀ : m+1 ≠ 0 := by
    intro he
    apply hm (-1)
    push_cast
    exact eq_neg_of_add_eq_zero_left he
  refine (hD.congr_deriv ?_).congr_of_eventuallyEq ?_
  · rw [← hfac,mul_zpow]
    ring
  · have hc : ContinuousAt (fun t => g*t) x := continuousAt_const.mul continuousAt_id
    filter_upwards [hc.eventually_ne hgx] with t ht
    rw [L.pow_add_one m ht, ← hscale, mul_zpow,harg]
    field_simp [hg,hm₀]
    have he : t^2/r = -(t^2*b/a) := by dsimp [r]; field_simp [ha,hb]
    rw [he]

/-- B5 for a polynomial divided by powers of distinct linear factors in
`x²`. Uniform algebraic partial fractions give only monomials, a pole at
zero that is again a monomial, and nonzero poles handled by the two
registered hypergeometric formulas. -/
theorem weighted_split_rational_primitive (L : PowerDerivativeLaws I P)
    (H : Hypergeometric2F1DerivativeLaws I P F Off)
    (covers : ∀ z : K, z ≠ 1 → Off z ∨ Off z⁻¹)
    {x g m : K} (h : P.powDefined (g*x) m) (hm : ∀ j : ℤ, m ≠ j)
    (S : Finset K) (n : K → ℕ) (N : Polynomial K) (hS : ∀ v ∈ S, x^2 ≠ v) :
    ∃ A : K → K, HasDerivAt A
      (P.pow (g*x) m * (N.eval (x^2) / ∏ v ∈ S, (x^2-v)^n v)) x := by
  classical
  let G (v : K) := X-C v
  have hG (v : K) (hv : v ∈ S) : (G v).eval (x^2) ≠ 0 := by
    simpa only [G,eval_sub,eval_X,eval_C] using sub_ne_zero.mpr (hS v hv)
  obtain ⟨Q,R,hR,hEq⟩ := evaluated_partial_fractions (s := S) (G := G)
    (fun _ _ => monic_X_sub_C _) (fun _ _ _ _ h => isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr h).isUnit) hG n N
  simp only [G,eval_sub,eval_X,eval_C] at hEq
  have hconst (v : K) (hv : v ∈ S) (j : Fin (n v)) : R v j = C ((R v j).coeff 0) := by
    apply eq_C_of_natDegree_eq_zero
    have he := hR v hv j
    rw [show (G v).degree = 1 by simp [G]] at he
    exact natDegree_eq_zero_iff_degree_le_zero.mpr (Order.le_of_lt_succ he)
  let A (j : ℕ) (t : K) := t^(2*(j : ℤ)+1) * P.pow (g*t) m / (m+((2*(j : ℤ)+1 : ℤ) : K))
  have hA (j : ℕ) : HasDerivAt (A j) (P.pow (g*x) m * (x^2)^j) x := by
    refine (weighted_zpow_primitive L h hm (2*(j : ℤ))).congr_deriv ?_
    rw [zpow_mul,zpow_ofNat,zpow_natCast,mul_comm]
  have hb (v : K) (hv : v ∈ S) (j : Fin (n v)) := weighted_linear_fraction L H covers h hm (hS v hv) (j.val+1)
  let B (v : K) (hv : v ∈ S) (j : Fin (n v)) := (hb v hv j).choose
  have hB (v : K) (hv : v ∈ S) (j : Fin (n v)) := (hb v hv j).choose_spec.const_mul ((R v j).coeff 0)
  have hsum := (HasDerivAt.fun_sum (u := Finset.range (Q.natDegree+1)) fun j _ => (hA j).const_mul (Q.coeff j)).fun_add
    (HasDerivAt.fun_sum (u := S.attach) fun v _ => HasDerivAt.fun_sum (u := Finset.univ) fun j _ => hB v v.2 j)
  refine ⟨_,hsum.congr_deriv ?_⟩
  rw [hEq, mul_add, Q.eval_eq_sum_range, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_attach S]
  congr 1
  · apply Finset.sum_congr rfl
    intro j _
    ring
  · apply Finset.sum_congr rfl
    intro v _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    have he := congrArg (Polynomial.eval (x^2)) (hconst v v.2 j)
    rw [eval_C] at he
    rw [he]
    ring

/-- B5 directly on a table of signed orders. Repeated roots and numerator
zeros need no extra restrictions; a negative source order still excludes
its own zero. The monomial scale never leaves its original power. -/
theorem weighted_collected_rational_primitive {ι : Type*} (L : PowerDerivativeLaws I P)
    (H : Hypergeometric2F1DerivativeLaws I P F Off)
    (covers : ∀ z : K, z ≠ 1 → Off z ∨ Off z⁻¹)
    {x g m : K} (h : P.powDefined (g*x) m) (hm : ∀ j : ℤ, m ≠ j)
    (S : Finset ι) (ρ : ι → K) (e : ι → ℤ) (c : K)
    (hreg : ∀ i ∈ S, e i < 0 → x^2 ≠ ρ i) :
    ∃ A : K → K, HasDerivAt A (P.pow (g*x) m * (c * ∏ i ∈ S, (x^2-ρ i)^e i)) x := by
  classical
  let E (v : K) := ∑ i ∈ S with ρ i = v, e i
  let T := S.image ρ
  let D := T.filter fun v => E v < 0
  let N := C c * ∏ v ∈ T, (X-C v)^(E v).toNat
  obtain ⟨hD,he⟩ := split_collected_zpow_polynomial S ρ e c (x^2) hreg
  obtain ⟨A,hA⟩ := weighted_split_rational_primitive L H covers h hm D (fun v => (-(E v)).toNat) N hD
  exact ⟨A,hA.congr_deriv (congrArg (P.pow (g*x) m * ·) he)⟩

/-- Symbolic monomial order and arbitrary integral quadratic orders.
Constant binomials go into the scalar; a zero intercept simply contributes
a labeled pole at zero. Multiple labels at that root are collected. -/
theorem weighted_binomial_product_primitive {ι : Type*} (L : PowerDerivativeLaws I P)
    (H : Hypergeometric2F1DerivativeLaws I P F Off)
    (covers : ∀ z : K, z ≠ 1 → Off z ∨ Off z⁻¹)
    {x g m : K} (h : P.powDefined (g*x) m) (hm : ∀ j : ℤ, m ≠ j)
    (S : Finset ι) (a b : ι → K) (e : ι → ℤ)
    (hreg : ∀ i ∈ S, e i < 0 → a i+b i*x^2 ≠ 0) :
    ∃ A : K → K, HasDerivAt A (P.pow (g*x) m * ∏ i ∈ S, (a i+b i*x^2)^e i) x := by
  classical
  let T := S.filter fun i => b i ≠ 0
  let ρ (i : ι) := -(a i)/(b i)
  let k (i : ι) := if b i = 0 then a i^e i else b i^e i
  let c := ∏ i ∈ S, k i
  have hf (i : ι) (hb : b i ≠ 0) : a i+b i*x^2 = b i*(x^2-ρ i) := by
    dsimp [ρ]
    field_simp [hb]
    ring
  have hT : ∀ i ∈ T, e i < 0 → x^2 ≠ ρ i := by
    intro i hi he hz
    obtain ⟨hi,hb⟩ := Finset.mem_filter.mp hi
    exact hreg i hi he (by rw [hf i hb,hz,sub_self,mul_zero])
  obtain ⟨A,hA⟩ := weighted_collected_rational_primitive L H covers h hm T ρ e c hT
  refine ⟨A,hA.congr_deriv ?_⟩
  congr 1
  unfold c T
  rw [Finset.prod_filter, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hb : b i = 0
  · simp [k,hb]
  · simp [k,hb,hf i hb,mul_zpow]

/-- B5 on the real source domain, using only the registered real
hypergeometric head when the rational coefficient leaves a nonzero pole. -/
theorem real_weighted_binomial_product_primitive {ι : Type*} (E : HeadInterpretation ℝ)
    (hE : E.Admits HeadSemantics.real [Heads.hypergeometric2F1])
    {x g m : ℝ} (h : (PowerExtension.realWithHeads E).powDefined (g*x) m)
    (hm : ∀ j : ℤ, m ≠ j) (S : Finset ι) (a b : ι → ℝ) (e : ι → ℤ)
    (hreg : ∀ i ∈ S, e i < 0 → a i+b i*x^2 ≠ 0) :
    ∃ A : ℝ → ℝ, HasDerivAt A
      ((PowerExtension.realWithHeads E).pow (g*x) m * ∏ i ∈ S, (a i+b i*x^2)^e i) x :=
  weighted_binomial_product_primitive (PowerDerivativeLaws.realWithHeads E)
    (Hypergeometric2F1DerivativeLaws.real (by simp) hE)
    (fun _ hz => weighted_pole_real_charts hz) h hm S a b e hreg

/-- B5 for a complex source on its principal domain. Each residual
pole uses whichever of its two arguments avoids the cut. -/
theorem complex_weighted_binomial_product_primitive {ι : Type*} (E : HeadInterpretation ℂ)
    (hE : E.Admits HeadSemantics.complex [Heads.hypergeometric2F1])
    {x g m : ℂ} (h : (PowerExtension.complexWithHeads E).powDefined (g*x) m)
    (hm : ∀ j : ℤ, m ≠ j) (S : Finset ι) (a b : ι → ℂ) (e : ι → ℤ)
    (hreg : ∀ i ∈ S, e i < 0 → a i+b i*x^2 ≠ 0) :
    ∃ A : ℂ → ℂ, HasDerivAt A
      ((PowerExtension.complexWithHeads E).pow (g*x) m * ∏ i ∈ S, (a i+b i*x^2)^e i) x :=
  weighted_binomial_product_primitive (PowerDerivativeLaws.complexWithHeads E)
    (Hypergeometric2F1DerivativeLaws.complex (by simp) hE)
    (fun _ hz => weighted_pole_complex_charts hz) h hm S a b e hreg

end OSR.RubiExtension.Toolkit
