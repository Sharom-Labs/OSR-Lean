module

public import OSR.RubiExtension.Toolkit.RealSplitQuarticIntegral
import OSR.RubiExtension.Toolkit.SquareNormalization
import OSR.RubiExtension.Toolkit.RealSquareEndpoint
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

/-- The real three-radical even-weight primitive is valid on a neighborhood
of a regular zero of the original coordinate. The reciprocal quartic chart
may put the branch at zero at infinity; its primitive is pulled back from a
fixed anchor before the two sides are matched. -/
theorem real_three_binomial_even_at_zero (a b : Fin 3 → ℝ) (j : ℤ) (p : Fin 3 → ℤ)
    (hb : ∀ i, b i ≠ 0) (ha : ∀ i, 0 < a i) (hj : 0 ≤ j)
    (hρ : Function.Injective (Fin.cases (0 : ℝ) fun i : Fin 3 => -(a i)/(b i))) :
    let ρ (i : Fin 4) := Fin.cases (0 : ℝ) (fun k : Fin 3 => -(a k)/(b k)) i
    let q := ∏ i, b i
    let Y (t : ℝ) := Real.sqrt t * ∏ i, Real.sqrt (a i+b i*t)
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
      ∃ (w : ℝ) (D : ℝ → ℝ) (A B : ℝ) (C : Option (Fin 4) → ℝ) (L R : ℝ), 0 < w ∧
        let G (x : ℝ) := -(2 : ℝ)⁻¹*(D (u (x^2))*Z (u (x^2)) +
          realSplitCubicPrimitive poles τ C a' b' c' q' (u w) (Z (u w)) A B (u (x^2)))
        ∀ᶠ x in 𝓝 (0 : ℝ),
          HasDerivAt (fun t => if t < 0 then -G t - L else if 0 < t then G t - R else 0)
            (x^(2*j) * ∏ i, (a i+b i*x^2)^((1/2 : ℝ)+(p i : ℝ))) x := by
  intro ρ q Y
  obtain ⟨s,l,m,r,hsl,hlm,hmr,hsort⟩ := sorted_four_factors ρ hρ
  have hq : q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hb i
  have hs₀ : s ≤ 0 := by
    by_contra! hs
    have hz : (∏ i : Fin 4, ((0 : ℝ)-ρ i)) = 0 := by
      rw [Fin.prod_univ_succ]; simp [ρ]
    rw [hsort] at hz
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hs.ne)
      (sub_ne_zero.mpr (hs.trans hsl).ne)) (sub_ne_zero.mpr ((hs.trans hsl).trans hlm).ne))
      (sub_ne_zero.mpr (((hs.trans hsl).trans hlm).trans hmr).ne)) hz
  let f (i : Fin 3) (t : ℝ) := a i+b i*t
  let y (t : ℝ) := ∏ i, Real.sqrt (f i t)
  have hfac (i : Fin 3) (t : ℝ) : f i t = b i*(t-ρ i.succ) := by
    change a i+b i*t = b i*(t- (-(a i)/(b i)))
    field_simp [hb i]
    ring
  have hdF (i : Fin 3) (t : ℝ) : DifferentiableAt ℝ (f i) t := by dsimp [f]; fun_prop
  have hf₀ (i : Fin 3) : 0 < f i 0 := by simpa [f] using ha i
  have hp : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i, 0 < f i t := by
    rw [Filter.eventually_all]
    exact fun i => continuousAt_const.eventually_lt (hdF i 0).continuousAt (hf₀ i)
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  have hreg : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i : Fin 4, t ≠ ρ i := by
    rw [Filter.eventually_all]
    intro i
    by_cases hi : i = 0
    · subst i
      exact hpos.mono fun _ h => h.ne'
    · have hne : (0 : ℝ) ≠ ρ i := fun h => hi (hρ h.symm)
      exact (continuousAt_id.eventually_ne hne).filter_mono nhdsWithin_le_nhds
  have hY : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < Y t ∧ DifferentiableAt ℝ Y t ∧
      ((fun v => Y v^2) =ᶠ[𝓝 t] fun v => q*((v-s)*(v-l)*(v-m)*(v-r))) ∧
      ∀ i ∈ (Finset.univ : Finset (Fin 4)), t ≠ ρ i := by
    filter_upwards [hp.filter_mono nhdsWithin_le_nhds,hpos,hreg] with t ht ht₀ htρ
    have hyt : 0 < y t := Finset.prod_pos fun i _ => Real.sqrt_pos.mpr (ht i)
    have hdR (i : Fin 3) : DifferentiableAt ℝ (fun v => Real.sqrt (f i v)) t :=
      (Real.hasDerivAt_sqrt (ht i).ne').differentiableAt.comp _ (hdF i t)
    have hdy : DifferentiableAt ℝ y t := by
      simp only [y,Fin.prod_univ_three]
      exact ((hdR 0).mul (hdR 1)).mul (hdR 2)
    refine ⟨mul_pos (Real.sqrt_pos.mpr ht₀) hyt,(Real.hasDerivAt_sqrt ht₀.ne').differentiableAt.mul hdy,?_,fun i _ => htρ i⟩
    have hp' : ∀ᶠ v in 𝓝 t, ∀ i, 0 < f i v := by
      rw [Filter.eventually_all]
      exact fun i => continuousAt_const.eventually_lt (hdF i t).continuousAt (ht i)
    filter_upwards [hp',continuousAt_const.eventually_lt continuousAt_id ht₀] with v hv hv₀
    change 0 < v at hv₀
    change (Real.sqrt v * y v)^2 = _
    simp only [mul_pow, Real.sq_sqrt hv₀.le,y, ← Finset.prod_pow]
    have he : (∏ i, (Real.sqrt (f i v))^2) = ∏ i, f i v :=
      Finset.prod_congr rfl fun i _ => Real.sq_sqrt (hv i).le
    rw [he]
    simp_rw [hfac,Finset.prod_mul_distrib]
    rw [← hsort, Fin.prod_univ_succ (fun i : Fin 4 => v-ρ i)]
    simp only [show ρ 0 = 0 from rfl, sub_zero]
    ring
  let E (i : Fin 4) : ℤ := Fin.cases j (fun k : Fin 3 => p k+1) i
  let k := ∏ i, b i^(p i+1)
  let N : Polynomial ℝ := Polynomial.C k * ∏ i : Fin 4, (Polynomial.X-Polynomial.C (ρ i))^(E i).toNat
  let n (i : Fin 4) := (-(E i)).toNat
  let B₀ (t : ℝ) := ∏ i, (f i t)^(p i+1)
  have hnum (t : ℝ) : N.eval t/(∏ i : Fin 4, (t-ρ i)^n i) = t^j*B₀ t := by
    rw [split_zpow_polynomial ρ E k t, Fin.prod_univ_succ]
    simp only [E,Fin.cases_zero,Fin.cases_succ,show ρ 0 = 0 from rfl,sub_zero]
    simp_rw [B₀, hfac, mul_zpow, Finset.prod_mul_distrib]
    dsimp [k]
    ring
  obtain ⟨w,D,A,B,C,hw,hF⟩ := real_split_quartic_hermite_right_zero hsl hlm hmr hs₀ hq
    (fun i _ v _ hiv => hρ.ne hiv) hY n N
  let u (t : ℝ) := (t-s)⁻¹
  let Z (v : ℝ) := v^2*Y (s+v⁻¹)
  let T := (Finset.univ.filter fun i : Fin 4 => ρ i ≠ s).insertNone
  let τ (i : Option (Fin 4)) := i.elim 0 fun k => (ρ k-s)⁻¹
  let poles := T.filter fun i => τ i ≠ (r-s)⁻¹ ∧ τ i ≠ (m-s)⁻¹ ∧ τ i ≠ (l-s)⁻¹
  let F (v : ℝ) := -(D (u v)*Z (u v) + realSplitCubicPrimitive poles τ C (r-s)⁻¹ (m-s)⁻¹ (l-s)⁻¹
    (q*(s-l)*(s-m)*(s-r)) (u w) (Z (u w)) A B (u v))
  have hF' : ∀ᶠ t in 𝓝[>] (0 : ℝ), HasDerivAt F (t^j*B₀ t/(Real.sqrt t*y t)) t := by
    filter_upwards [hF] with t ht
    change HasDerivAt F ((N.eval t / ∏ i : Fin 4, (t-ρ i)^n i) / Y t) t at ht
    rw [hnum] at ht
    exact ht
  have hy₀ : y 0 ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => (Real.sqrt_pos.mpr (hf₀ i)).ne'
  have hyc : ContinuousAt y 0 := by
    simp only [y,Fin.prod_univ_three]
    exact ((hdF 0 0).continuousAt.sqrt.mul (hdF 1 0).continuousAt.sqrt).mul (hdF 2 0).continuousAt.sqrt
  have hy : ∀ᶠ t in 𝓝[>] (0 : ℝ), y t ≠ 0 := (hyc.eventually_ne hy₀).filter_mono nhdsWithin_le_nhds
  have hBc : ContinuousAt B₀ 0 := by
    have h (i : Fin 3) : ContinuousAt (fun t => (f i t)^(p i+1)) 0 :=
      (hdF i 0).continuousAt.zpow₀ _ (Or.inl (hf₀ i).ne')
    simp only [B₀,Fin.prod_univ_three]
    exact ((h 0).mul (h 1)).mul (h 2)
  have hx : ContinuousAt (fun x : ℝ => x^2) 0 := continuousAt_id.pow 2
  have hcont : ContinuousAt (fun x : ℝ => x^(2*j)*B₀ (x^2)/y (x^2)) 0 := by
    have hBc' : ContinuousAt B₀ ((0 : ℝ)^2) := by simpa using hBc
    have hyc' : ContinuousAt y ((0 : ℝ)^2) := by simpa using hyc
    exact (((continuousAt_id.zpow₀ _ (Or.inr (by omega : 0 ≤ 2*j))).mul
      (hBc'.comp (f := fun x : ℝ => x^2) hx)).div (hyc'.comp (f := fun x : ℝ => x^2) hx) (by simpa using hy₀))
  obtain ⟨L,R,h⟩ := real_square_endpoint j hF' hy hcont
  let G (x : ℝ) := (2 : ℝ)⁻¹ * F (x^2)
  have hG (x : ℝ) : G x = -(2 : ℝ)⁻¹*(D (u (x^2))*Z (u (x^2)) +
      realSplitCubicPrimitive poles τ C (r-s)⁻¹ (m-s)⁻¹ (l-s)⁻¹
        (q*(s-l)*(s-m)*(s-r)) (u w) (Z (u w)) A B (u (x^2))) := by dsimp only [G,F]; ring
  refine ⟨s,l,m,r,hsl,hlm,hmr,hsort,w,D,A,B,C,L,R,hw,?_⟩
  have ht : Tendsto (fun x : ℝ => x^2) (𝓝 0) (𝓝 0) := by simpa only [zero_pow two_ne_zero] using hx.tendsto
  filter_upwards [h,ht.eventually hp] with x hx hxP
  change HasDerivAt (fun t => if t < 0 then -G t - L else if 0 < t then G t - R else 0) _ x at hx
  simp only [hG] at hx
  refine hx.congr_deriv ?_
  have hh (i : Fin 3) := real_half_order (hxP i) (p i)
  change x^(2*j)*B₀ (x^2)/y (x^2) = x^(2*j)*∏ i, (f i (x^2))^((1/2 : ℝ)+(p i : ℝ))
  simp_rw [hh, Finset.prod_div_distrib, mul_div_assoc]
  rfl

end OSR.RubiExtension.Toolkit
