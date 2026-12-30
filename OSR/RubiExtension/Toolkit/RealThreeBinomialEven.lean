module

public import OSR.RubiExtension.Toolkit.RealSplitQuarticIntegral
import OSR.RubiExtension.Toolkit.SquareNormalization
import Mathlib.Algebra.BigOperators.Fin
import OSR.RubiExtension.Toolkit.RealBinomialNormalization
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

/-! # Three distinct half-order binomials with even integral weight

For a nonzero regular real point use the square substitution with a signed
sheet. Each quadratic retains its own real square root. The four distinct
branch locations determine the ordered split-quartic formulas.
-/
namespace OSR.RubiExtension.Toolkit

open Filter Topology
open scoped BigOperators Classical

/-- A direct B1–B3 pullback in the original `x` for the even-weight case
with three nonintegral half-orders and distinct, nonzero binomial roots.
The four roots are sorted before choosing the ordinary real amplitudes.
`ρ` includes the branch from `x²`, and no principal root of the product
is used. The primitive displayed below is in the original variable. -/
theorem real_three_binomial_even_primitive {x : ℝ} (hx : x ≠ 0)
    (a b : Fin 3 → ℝ) (j : ℤ) (p : Fin 3 → ℤ)
    (hb : ∀ i, b i ≠ 0)
    (hpos : ∀ i, 0 < a i+b i*x^2)
    (hρ : Function.Injective (Fin.cases (0 : ℝ) fun i : Fin 3 => -(a i)/(b i))) :
    let ρ (i : Fin 4) := Fin.cases (0 : ℝ) (fun k : Fin 3 => -(a k)/(b k)) i
    let q := ∏ i, b i
    let Y (t : ℝ) := (x/Real.sqrt (x^2))*Real.sqrt t * ∏ i, Real.sqrt (a i+b i*t)
    ∃ s l m r : ℝ, s < l ∧ l < m ∧ m < r ∧
      (∀ t : ℝ, (∏ i : Fin 4, (t-ρ i)) = (t-s)*(t-l)*(t-m)*(t-r)) ∧
      let u (t : ℝ) := (t-s)⁻¹
      let Z (v : ℝ) := v^2*Y (s+v⁻¹)
      let a' := (r-s)⁻¹
      let b' := (m-s)⁻¹
      let c' := (l-s)⁻¹
      let q' := q*(s-l)*(s-m)*(s-r)
      let T := (Finset.univ.filter fun i : Fin 4 => ρ i ≠ s).insertNone
      let τ (i : Option (Fin 4)) := i.elim 0 fun k => (ρ k-s)⁻¹
      let poles := T.filter fun i => τ i ≠ a' ∧ τ i ≠ b' ∧ τ i ≠ c'
      ∃ (D : ℝ → ℝ) (A B : ℝ) (C : Option (Fin 4) → ℝ), RationalGerm (u (x^2)) D ∧
        HasDerivAt (fun t => -(2 : ℝ)⁻¹*(D (u (t^2))*Z (u (t^2)) +
          realSplitCubicPrimitive poles τ C a' b' c' q' (u (x^2)) (Z (u (x^2))) A B (u (t^2))))
          (x^(2*j) * ∏ i, (a i+b i*x^2)^((1/2 : ℝ)+(p i : ℝ))) x := by
  intro ρ q Y
  obtain ⟨s,l,m,r,hsl,hlm,hmr,hsort⟩ := sorted_four_factors ρ hρ
  refine ⟨s,l,m,r,hsl,hlm,hmr,hsort,?_⟩
  let f (i : Fin 3) (t : ℝ) := a i+b i*t
  let y (t : ℝ) := ∏ i, Real.sqrt (f i t)
  have hfac (i : Fin 3) (t : ℝ) : f i t = b i*(t-ρ i.succ) := by
    change a i+b i*t = b i*(t- (-(a i)/(b i)))
    field_simp [hb i]
    ring
  have hp (i : Fin 3) : 0 < f i (x^2) := hpos i
  have hx₂ : 0 < x^2 := sq_pos_of_ne_zero hx
  have hsqrt : Real.sqrt (x^2) ≠ 0 := (Real.sqrt_pos.mpr hx₂).ne'
  have hy : y (x^2) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => (Real.sqrt_pos.mpr (hp i)).ne'
  have hY : Y (x^2) = x*y (x^2) := by
    change (x/Real.sqrt (x^2))*Real.sqrt (x^2)*y (x^2) = _
    rw [div_mul_cancel₀ _ hsqrt]
  have hY₀ : Y (x^2) ≠ 0 := hY ▸ mul_ne_zero hx hy
  have hdF (i : Fin 3) : DifferentiableAt ℝ (f i) (x^2) := by dsimp [f]; fun_prop
  have hdY : DifferentiableAt ℝ Y (x^2) := by
    have hdR (i : Fin 3) : DifferentiableAt ℝ (fun t => Real.sqrt (f i t)) (x^2) :=
      ((Real.hasDerivAt_sqrt (hp i).ne').hasFDerivAt.differentiableAt).comp _ (hdF i)
    have hdS := (Real.hasDerivAt_sqrt hx₂.ne').differentiableAt.const_mul (x/Real.sqrt (x^2))
    have hf : Y = fun t => (x/Real.sqrt (x^2))*Real.sqrt t *
        (Real.sqrt (f 0 t)*(Real.sqrt (f 1 t)*Real.sqrt (f 2 t))) := by
      funext t
      dsimp only [Y,f]
      rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_one]
      rfl
    rw [hf]
    exact hdS.mul ((hdR 0).mul ((hdR 1).mul (hdR 2)))
  have hSq : (fun t => Y t^2) =ᶠ[𝓝 (x^2)] fun t => q*((t-s)*(t-l)*(t-m)*(t-r)) := by
    have hP : ∀ᶠ t in 𝓝 (x^2), ∀ i, 0 < f i t := by
      rw [Filter.eventually_all]
      exact fun i => (continuousAt_const.eventually_lt (hdF i).continuousAt (hp i))
    filter_upwards [hP,continuousAt_const.eventually_lt continuousAt_id hx₂] with t ht ht₀
    have ht₀' : 0 < t := ht₀
    have hc : (x/Real.sqrt (x^2))^2 = 1 := by
      rw [div_pow, Real.sq_sqrt hx₂.le, div_self hx₂.ne']
    change ((x/Real.sqrt (x^2))*Real.sqrt t * y t)^2 = _
    simp only [mul_pow,hc,one_mul,Real.sq_sqrt ht₀'.le,y, ← Finset.prod_pow]
    have hr : (∏ i, (Real.sqrt (f i t))^2) = ∏ i, f i t :=
      Finset.prod_congr rfl fun i _ => Real.sq_sqrt (ht i).le
    rw [hr]
    simp_rw [hfac,Finset.prod_mul_distrib]
    rw [← hsort, Fin.prod_univ_succ (fun i : Fin 4 => t-ρ i)]
    simp only [show ρ 0 = 0 from rfl, sub_zero]
    ring
  let e (i : Fin 4) : ℤ := Fin.cases j (fun k : Fin 3 => p k+1) i
  let k := ∏ i, b i^(p i+1)
  let N : Polynomial ℝ := Polynomial.C k * ∏ i : Fin 4, (Polynomial.X-Polynomial.C (ρ i))^(e i).toNat
  have hreg (i : Fin 4) (_ : i ∈ Finset.univ) : x^2 ≠ ρ i := by
    refine Fin.cases (motive := fun i => x^2 ≠ ρ i) ?_ (fun i => ?_) i
    · exact hx₂.ne'
    · intro he
      have h := hp i
      rw [hfac,he,sub_self,mul_zero] at h
      exact (lt_irrefl 0) h
  obtain ⟨D,A,B,C,hD,hF⟩ := real_split_quartic_hermite_primitive (S := Finset.univ)
    hsl hlm hmr hY₀ hdY hSq (fun i _ k _ hik => hρ.ne hik) hreg (fun i => (-(e i)).toNat) N
  have hr : N.eval (x^2)/(∏ i, (x^2-ρ i)^(-(e i)).toNat) =
      (x^2)^j * (∏ i, (f i (x^2))^(p i+1)) := by
    rw [split_zpow_polynomial ρ e k (x^2), Fin.prod_univ_succ]
    simp only [e,Fin.cases_zero,Fin.cases_succ,show ρ 0 = 0 from rfl,sub_zero]
    simp_rw [hfac, mul_zpow, Finset.prod_mul_distrib]
    dsimp [k]
    ring
  rw [hr,hY] at hF
  refine ⟨D,A,B,C,hD,(square_pullback_even j hx hy hF).congr_of_eventuallyEq (.of_forall fun t => ?_) |>.congr_deriv ?_⟩
  · ring
  · have hh (i : Fin 3) := real_half_order (hpos i) (p i)
    simp_rw [hh, Finset.prod_div_distrib, mul_div_assoc]
    rfl

end OSR.RubiExtension.Toolkit
