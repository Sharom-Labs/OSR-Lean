module

public import OSR.RubiExtension.Toolkit.RealSplitCubicIntegral
import OSR.RubiExtension.Toolkit.RealBinomialNormalization
import OSR.RubiExtension.Toolkit.SquareNormalization
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

import Mathlib.Tactic.Ring

@[expose] public section

/-! # Cubic cases of the real square substitution -/
namespace OSR.RubiExtension.Toolkit

open Filter Topology
open scoped BigOperators Classical

/-- Order the three branch roots and the keep the rational factors in their
original indexing. Only their nonbranch locations pass to the terminal. In
particular a zero of a numerator is not a pole. -/
theorem real_binomial_ordered_cubic {ι : Type*} [Fintype ι]
    (σ : Fin 3 → ℝ) (ρ : ι → ℝ) (hσ : Function.Injective σ) (hρ : Function.Injective ρ)
    {q x : ℝ} {Y : ℝ → ℝ} (hY : Y x ≠ 0) (hy : DifferentiableAt ℝ Y x)
    (hSq : (fun t => Y t^2) =ᶠ[𝓝 x] fun t => q*∏ i, (t-σ i))
    (n : ι → ℕ) (N : Polynomial ℝ) (hreg : ∀ i, n i ≠ 0 → x ≠ ρ i) :
    ∃ a b c : ℝ, a < b ∧ b < c ∧ (∀ t, (∏ i, (t-σ i)) = (t-a)*(t-b)*(t-c)) ∧
      let poles := Finset.univ.filter fun i => n i ≠ 0 ∧ ρ i ≠ a ∧ ρ i ≠ b ∧ ρ i ≠ c
      ∃ (D : ℝ → ℝ) (A B : ℝ) (C : ι → ℝ), RationalGerm x D ∧
        HasDerivAt (fun t => D t*Y t + realSplitCubicPrimitive poles ρ C a b c q x (Y x) A B t)
          ((N.eval x / ∏ i, (x-ρ i)^n i) / Y x) x := by
  obtain ⟨a,b,c,hab,hbc,hsort⟩ := sorted_three_factors σ hσ
  have hSq' : (fun t => Y t^2) =ᶠ[𝓝 x] fun t => q*((t-a)*(t-b)*(t-c)) :=
    hSq.mono fun t ht => by simpa only [hsort] using ht
  have hQ : HasDerivAt (fun t => q*((t-a)*(t-b)*(t-c)))
      (q*((x-b)*(x-c)+(x-a)*(x-c)+(x-a)*(x-b))) x := by
    have h := ((((hasDerivAt_id x).sub_const a).fun_mul ((hasDerivAt_id x).sub_const b)).fun_mul
      ((hasDerivAt_id x).sub_const c)).const_mul q
    refine h.congr_deriv ?_
    simp only [id_eq]
    ring
  let S := Finset.univ.filter fun i => n i ≠ 0
  have hD : (∏ i ∈ S, (x-ρ i)^n i) = ∏ i, (x-ρ i)^n i := by
    rw [Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro i _
    by_cases hn : n i = 0 <;> simp [hn]
  obtain ⟨D,A,B,C,hR,hF⟩ := real_split_cubic_hermite_primitive (s := S) (ρ := ρ) hab hbc hY
    hSq'.self_of_nhds (hasDerivAt_of_sheet_square hy.hasDerivAt hQ hY hSq')
    (fun i _ k _ hik => hρ.ne hik) (fun i hi => hreg i (Finset.mem_filter.mp hi).2) n N
  rw [hD] at hF
  refine ⟨a,b,c,hab,hbc,hsort,D,A,B,C,hR,?_⟩
  simpa only [S,Finset.filter_filter,and_assoc] using hF

/-- Two half-order factors, one integral factor, and even integral weight.
The integral factor merely contributes a rational coefficient. At its
zero the theorem needs no nonvanishing assumption if the order is
nonnegative. The chart retains the original sign of `x`. -/
theorem real_two_radical_even_primitive {x : ℝ} (hx : x ≠ 0)
    (a b c d e f : ℝ) (j p q r : ℤ) (hb : b ≠ 0) (hd : d ≠ 0) (hf : f ≠ 0)
    (hU : 0 < a+b*x^2) (hV : 0 < c+d*x^2) (hW : r < 0 → e+f*x^2 ≠ 0)
    (hinj : Function.Injective ![0, -a/b, -c/d, -e/f]) :
    let ρ : Fin 4 → ℝ := ![0, -a/b, -c/d, -e/f]
    let σ (i : Fin 3) := ρ i.castSucc
    let n (i : Fin 4) := (-(![j,p+1,q+1,r] i : ℤ)).toNat
    let Y (t : ℝ) := (x/Real.sqrt (x^2))*Real.sqrt t*(Real.sqrt (a+b*t)*Real.sqrt (c+d*t))
    ∃ l m s : ℝ, l < m ∧ m < s ∧ (∀ t, (∏ i, (t-σ i)) = (t-l)*(t-m)*(t-s)) ∧
      let poles := Finset.univ.filter fun i => n i ≠ 0 ∧ ρ i ≠ l ∧ ρ i ≠ m ∧ ρ i ≠ s
      ∃ (D : ℝ → ℝ) (A B : ℝ) (C : Fin 4 → ℝ), RationalGerm (x^2) D ∧
        HasDerivAt (fun t => (2 : ℝ)⁻¹ * (D (t^2)*Y (t^2) +
          realSplitCubicPrimitive poles ρ C l m s (b*d) (x^2) (Y (x^2)) A B (t^2)))
          (x^(2*j)*(a+b*x^2)^((1/2 : ℝ)+(p : ℝ))*(c+d*x^2)^((1/2 : ℝ)+(q : ℝ))*(e+f*x^2)^r) x := by
  intro ρ σ n Y
  let U (t : ℝ) := a+b*t
  let V (t : ℝ) := c+d*t
  let W (t : ℝ) := e+f*t
  have hUf (t : ℝ) : U t = b*(t-ρ 1) := by
    change a+b*t = b*(t-(-a/b))
    field_simp [hb]
    ring
  have hVf (t : ℝ) : V t = d*(t-ρ 2) := by
    change c+d*t = d*(t-(-c/d))
    field_simp [hd]
    ring
  have hWf (t : ℝ) : W t = f*(t-ρ 3) := by
    change e+f*t = f*(t-(-e/f))
    field_simp [hf]
    ring
  have hx₂ : 0 < x^2 := sq_pos_of_ne_zero hx
  have hY : Y (x^2) = x*(Real.sqrt (U (x^2))*Real.sqrt (V (x^2))) := by
    dsimp only [Y,U,V]
    rw [div_mul_cancel₀ _ (Real.sqrt_pos.mpr hx₂).ne']
  have hy : Real.sqrt (U (x^2))*Real.sqrt (V (x^2)) ≠ 0 :=
    mul_ne_zero (Real.sqrt_pos.mpr hU).ne' (Real.sqrt_pos.mpr hV).ne'
  have hY₀ : Y (x^2) ≠ 0 := hY ▸ mul_ne_zero hx hy
  have hUd : DifferentiableAt ℝ U (x^2) := by dsimp [U]; fun_prop
  have hVd : DifferentiableAt ℝ V (x^2) := by dsimp [V]; fun_prop
  have hpU : 0 < U (x^2) := hU
  have hpV : 0 < V (x^2) := hV
  have hYd : DifferentiableAt ℝ Y (x^2) :=
    (((Real.hasDerivAt_sqrt hx₂.ne').differentiableAt.const_mul (x/Real.sqrt (x^2))).mul
      (((Real.hasDerivAt_sqrt hpU.ne').differentiableAt.comp (x^2) hUd).mul
        ((Real.hasDerivAt_sqrt hpV.ne').differentiableAt.comp (x^2) hVd)))
  have hSq : (fun t => Y t^2) =ᶠ[𝓝 (x^2)] fun t => (b*d)*∏ i, (t-σ i) := by
    filter_upwards [continuousAt_const.eventually_lt continuousAt_id hx₂,
      continuousAt_const.eventually_lt hUd.continuousAt hU,
      continuousAt_const.eventually_lt hVd.continuousAt hV] with t ht hUt hVt
    have ht₀ : 0 < t := ht
    have hS : (x/Real.sqrt (x^2))^2 = 1 := by
      rw [div_pow,Real.sq_sqrt hx₂.le,div_self hx₂.ne']
    change ((x/Real.sqrt (x^2))*Real.sqrt t*(Real.sqrt (U t)*Real.sqrt (V t)))^2 = _
    simp only [mul_pow,hS,one_mul,Real.sq_sqrt ht₀.le, Real.sq_sqrt hUt.le, Real.sq_sqrt hVt.le]
    rw [hUf,hVf,Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_one]
    change t*(b*(t-ρ 1)*(d*(t-ρ 2))) = b*d*((t-0)*((t-ρ 1)*(t-ρ 2)))
    ring
  have hreg : ∀ i, n i ≠ 0 → x^2 ≠ ρ i := by
    intro i
    fin_cases i
    · exact fun _ => hx₂.ne'
    · intro _ he
      change x^2 = ρ 1 at he
      have h := hU
      change 0 < U (x^2) at h
      rw [hUf,he,sub_self,mul_zero] at h
      exact (lt_irrefl 0) h
    · intro _ he
      change x^2 = ρ 2 at he
      have h := hV
      change 0 < V (x^2) at h
      rw [hVf,he,sub_self,mul_zero] at h
      exact (lt_irrefl 0) h
    · intro hn he
      change x^2 = ρ 3 at he
      have hr : r < 0 := by change (-r).toNat ≠ 0 at hn; omega
      have h := hW hr
      change W (x^2) ≠ 0 at h
      rw [hWf,he,sub_self,mul_zero] at h
      exact h rfl
  let E : Fin 4 → ℤ := ![j,p+1,q+1,r]
  let k := b^(p+1)*d^(q+1)*f^r
  let N : Polynomial ℝ := Polynomial.C k * ∏ i : Fin 4, (Polynomial.X-Polynomial.C (ρ i))^(E i).toNat
  obtain ⟨l,m,s,hlm,hms,hsort,D,A,B,C,hD,hF⟩ :=
    real_binomial_ordered_cubic σ ρ (hinj.comp (Fin.castSucc_injective 3)) hinj hY₀ hYd hSq n N hreg
  have hR : N.eval (x^2)/(∏ i, (x^2-ρ i)^n i) = (x^2)^j*(U (x^2)^(p+1)*V (x^2)^(q+1)*W (x^2)^r) := by
    change _ / (∏ i, (x^2-ρ i)^(-(E i)).toNat) = _
    rw [split_zpow_polynomial ρ E k (x^2),Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_one]
    change k*((x^2-0)^j*((x^2-ρ 1)^(p+1)*((x^2-ρ 2)^(q+1)*(x^2-ρ 3)^r))) = _
    rw [hUf,hVf,hWf]
    simp only [mul_zpow,sub_zero,k]
    ring
  rw [hR] at hF
  have hF' := hF.congr_deriv (show _ = _/(x*(Real.sqrt (U (x^2))*Real.sqrt (V (x^2)))) by rw [hY])
  refine ⟨l,m,s,hlm,hms,hsort,D,A,B,C,hD,(square_pullback_even j hx hy hF').congr_deriv ?_⟩
  rw [real_half_order hU p,real_half_order hV q]
  change x^(2*j)*(U (x^2)^(p+1)*V (x^2)^(q+1)*W (x^2)^r)/(Real.sqrt (U (x^2))*Real.sqrt (V (x^2))) = _
  simp only [div_eq_mul_inv,mul_inv]
  ring

/-- Three half-order factors and odd integral weight. No signed square
root of `t` is introduced in this case. The monomial can leave a pole
at zero in the cubic coordinate. At `x=0` a nonnegative odd weight is
allowed whenever the original radicals are regular. -/
theorem real_three_radical_odd_primitive {x : ℝ} (a b : Fin 3 → ℝ) (j : ℤ) (p : Fin 3 → ℤ)
    (hb : ∀ i, b i ≠ 0) (hpos : ∀ i, 0 < a i+b i*x^2) (hj : j < 0 → x ≠ 0)
    (hρ : Function.Injective (Fin.cases (0 : ℝ) fun i : Fin 3 => -(a i)/(b i))) :
    let ρ (i : Fin 4) := Fin.cases (0 : ℝ) (fun k : Fin 3 => -(a k)/(b k)) i
    let σ (i : Fin 3) := ρ i.succ
    let n (i : Fin 4) := (-(Fin.cases j (fun k : Fin 3 => p k+1) i : ℤ)).toNat
    let Y (t : ℝ) := ∏ i, Real.sqrt (a i+b i*t)
    ∃ l m s : ℝ, l < m ∧ m < s ∧ (∀ t, (∏ i, (t-σ i)) = (t-l)*(t-m)*(t-s)) ∧
      let poles := Finset.univ.filter fun i => n i ≠ 0 ∧ ρ i ≠ l ∧ ρ i ≠ m ∧ ρ i ≠ s
      ∃ (D : ℝ → ℝ) (A B : ℝ) (C : Fin 4 → ℝ), RationalGerm (x^2) D ∧
        HasDerivAt (fun t => (2 : ℝ)⁻¹ * (D (t^2)*Y (t^2) +
          realSplitCubicPrimitive poles ρ C l m s (∏ i, b i) (x^2) (Y (x^2)) A B (t^2)))
          (x^(2*j+1)* ∏ i, (a i+b i*x^2)^((1/2 : ℝ)+(p i : ℝ))) x := by
  intro ρ σ n Y
  let f (i : Fin 3) (t : ℝ) := a i+b i*t
  have hfac (i : Fin 3) (t : ℝ) : f i t = b i*(t-ρ i.succ) := by
    change a i+b i*t = b i*(t- (-(a i)/(b i)))
    field_simp [hb i]
    ring
  have hp (i : Fin 3) : 0 < f i (x^2) := hpos i
  have hY : Y (x^2) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => (Real.sqrt_pos.mpr (hp i)).ne'
  have hdF (i : Fin 3) : DifferentiableAt ℝ (f i) (x^2) := by dsimp [f]; fun_prop
  have hdY : DifferentiableAt ℝ Y (x^2) := by
    have hdR (i : Fin 3) : DifferentiableAt ℝ (fun t => Real.sqrt (f i t)) (x^2) :=
      ((Real.hasDerivAt_sqrt (hp i).ne').differentiableAt).comp (x^2) (hdF i)
    have hf : Y = fun t => Real.sqrt (f 0 t)*(Real.sqrt (f 1 t)*Real.sqrt (f 2 t)) := by
      funext t
      dsimp only [Y,f]
      rw [Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_one]
      rfl
    rw [hf]
    exact (hdR 0).mul ((hdR 1).mul (hdR 2))
  have hSq : (fun t => Y t^2) =ᶠ[𝓝 (x^2)] fun t => (∏ i, b i)*∏ i, (t-σ i) := by
    have hP : ∀ᶠ t in 𝓝 (x^2), ∀ i, 0 < f i t := by
      rw [Filter.eventually_all]
      exact fun i => continuousAt_const.eventually_lt (hdF i).continuousAt (hp i)
    filter_upwards [hP] with t ht
    change (∏ i, Real.sqrt (f i t))^2 = _
    rw [← Finset.prod_pow]
    have hr : (∏ i, (Real.sqrt (f i t))^2) = ∏ i, f i t :=
      Finset.prod_congr rfl fun i _ => Real.sq_sqrt (ht i).le
    rw [hr]
    simp_rw [hfac,Finset.prod_mul_distrib]
    rfl
  have hreg : ∀ i, n i ≠ 0 → x^2 ≠ ρ i := by
    intro i
    refine Fin.cases (motive := fun i => n i ≠ 0 → x^2 ≠ ρ i) ?_ (fun i => ?_) i
    · intro hn
      have h : j < 0 := by change (-j).toNat ≠ 0 at hn; omega
      exact pow_ne_zero 2 (hj h)
    · intro _ he
      have h := hp i
      rw [hfac,he,sub_self,mul_zero] at h
      exact (lt_irrefl 0) h
  let E (i : Fin 4) : ℤ := Fin.cases j (fun k : Fin 3 => p k+1) i
  let k := ∏ i, b i^(p i+1)
  let N : Polynomial ℝ := Polynomial.C k * ∏ i : Fin 4, (Polynomial.X-Polynomial.C (ρ i))^(E i).toNat
  obtain ⟨l,m,s,hlm,hms,hsort,D,A,B,C,hD,hF⟩ := real_binomial_ordered_cubic σ ρ
    (hρ.comp (Fin.succ_injective 3)) hρ hY hdY hSq n N hreg
  have hR : N.eval (x^2)/(∏ i, (x^2-ρ i)^n i) = (x^2)^j*(∏ i, (f i (x^2))^(p i+1)) := by
    change _ / (∏ i, (x^2-ρ i)^(-(E i)).toNat) = _
    rw [split_zpow_polynomial ρ E k (x^2),Fin.prod_univ_succ]
    simp only [E,Fin.cases_zero,Fin.cases_succ,show ρ 0 = 0 from rfl,sub_zero]
    simp_rw [hfac,mul_zpow,Finset.prod_mul_distrib]
    dsimp [k]
    ring
  rw [hR, mul_div_assoc] at hF
  refine ⟨l,m,s,hlm,hms,hsort,D,A,B,C,hD,(square_pullback_odd j hF).congr_deriv ?_⟩
  have hh (i : Fin 3) := real_half_order (hpos i) (p i)
  simp_rw [hh,Finset.prod_div_distrib]
  rfl

end OSR.RubiExtension.Toolkit
