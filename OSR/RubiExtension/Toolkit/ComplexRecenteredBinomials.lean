module

public import OSR.RubiExtension.Toolkit.ComplexRecenteredQuartic
public import OSR.RubiExtension.Toolkit.ComplexThreeBinomials
import OSR.RubiExtension.Toolkit.SquareNormalization
import OSR.SymbolicDerivative.ComplexInverseFunctions
import OSR.Toolkit.ComplexSquareRoots

@[expose] public section

/-! # Original-variable coverage from a single complex re-centering -/
namespace OSR.RubiExtension.Toolkit

open Filter Topology Polynomial OSR.FractionalPower
open scoped BigOperators

private theorem rational_affine (a b t : ℂ) : RationalGerm t (fun u => a+b*u) := by
  exact (RationalGerm.constant a).add (by
    simpa only [pow_one] using (RationalGerm.pow (x := t) 1).const_mul b)

private theorem rational_product {ι : Type*} (S : Finset ι) {t : ℂ} {F : ι → ℂ → ℂ}
    (h : ∀ i ∈ S, RationalGerm t (F i)) : RationalGerm t (fun u => ∏ i ∈ S, F i u) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using RationalGerm.constant (x := t) (1 : ℂ)
  | insert i S hi ih =>
    simpa only [Finset.prod_insert hi] using
      (h i (Finset.mem_insert_self i S)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- Original-variable odd weight. The monomial pole, if present, does
not restrict which regular points admit a local primitive. -/
theorem complex_three_binomial_odd_recentered {x : ℂ} (a b : Fin 3 → ℂ) (j : ℤ) (p : Fin 3 → ℤ)
    (hb : ∀ i, b i ≠ 0) (hsl : ∀ i, a i+b i*x^2 ∈ Complex.slitPlane)
    (hj : j < 0 → x ≠ 0) (hρ : Function.Injective (fun i : Fin 3 => -(a i)/(b i))) :
    ∃ F : ℂ → ℂ, HasDerivAt F
      (x^(2*j+1)*∏ i, (a i+b i*x^2)^((1/2 : ℂ)+(p i : ℂ))) x := by
  let R (t : ℂ) := ∏ i, (a i+b i*t)^(p i+1)
  have ht : RationalGerm (x^2) (fun t : ℂ => t^j) := by
    simpa only [pow_one] using (RationalGerm.pow 1).zpow (x := x^2) j (fun h => by simpa using pow_ne_zero 2 (hj h))
  have hR : RationalGerm (x^2) (fun t => t^j*R t) := ht.mul
    (rational_product Finset.univ fun i _ => (rational_affine (a i) (b i) _).zpow _
      (fun _ => Complex.slitPlane_ne_zero (hsl i)))
  obtain ⟨hY,hYd,hSq⟩ := complex_three_radical_affine_sheet a b hb hsl
  obtain ⟨F,hF⟩ := complex_split_cubic_recentered_near (t := x^2)
    (hρ.ne (show (0 : Fin 3) ≠ 1 by decide)) (hρ.ne (show (0 : Fin 3) ≠ 2 by decide))
    (hρ.ne (show (1 : Fin 3) ≠ 2 by decide)) (Finset.prod_ne_zero_iff.mpr fun i _ => hb i)
    hY hYd.continuousAt hSq hR
  have hd := hF.self_of_nhds
  rw [mul_div_assoc] at hd
  refine ⟨_,(square_pullback_odd j hd).congr_deriv ?_⟩
  have hs (i : Fin 3) := complex_binomial_half_order (Complex.slitPlane_ne_zero (hsl i)) (p i)
  simp only [R, Finset.prod_div_distrib, hs]

/-- Two half-orders with even weight. The integral factor may be a
constant, may vanish at a regular point, or may supply a nonbranch pole.
The signed origin is handled separately by the endpoint theorem. -/
theorem complex_two_radical_even_recentered {x : ℂ} (hx : x ≠ 0) (a b c d e f : ℂ) (j p q r : ℤ)
    (hb : b ≠ 0) (hd : d ≠ 0)
    (hU : a+b*x^2 ∈ Complex.slitPlane) (hV : c+d*x^2 ∈ Complex.slitPlane)
    (hW : r < 0 → e+f*x^2 ≠ 0) (hinj : Function.Injective ![(0 : ℂ), -a/b, -c/d]) :
    ∃ F : ℂ → ℂ, HasDerivAt F
      (x^(2*j)*(a+b*x^2)^((1/2 : ℂ)+(p : ℂ))*(c+d*x^2)^((1/2 : ℂ)+(q : ℂ))*(e+f*x^2)^r) x := by
  let R (t : ℂ) := (a+b*t)^(p+1)*(c+d*t)^(q+1)*(e+f*t)^r
  have ht : RationalGerm (x^2) (fun t : ℂ => t^j) := by
    simpa only [pow_one] using (RationalGerm.pow 1).zpow (x := x^2) j (fun _ => by simpa using pow_ne_zero 2 hx)
  have hR : RationalGerm (x^2) (fun t => t^j*R t) := ht.mul
    ((((rational_affine a b _).zpow _ fun _ => Complex.slitPlane_ne_zero hU).mul
      ((rational_affine c d _).zpow _ fun _ => Complex.slitPlane_ne_zero hV)).mul
        ((rational_affine e f _).zpow _ hW))
  let y (t : ℂ) := ComplexFunctions.sqrt (a+b*t)*ComplexFunctions.sqrt (c+d*t)
  let Y (t : ℂ) := x*ComplexFunctions.sqrt (t/x^2)*y t
  obtain ⟨hY,hy,hYd,hSq⟩ := complex_two_radical_even_sheet hx a b c d hb hd hU hV
  change Y (x^2) = x*y (x^2) at hY
  have hY₀ : Y (x^2) ≠ 0 := by rw [hY]; exact mul_ne_zero hx hy
  obtain ⟨F,hF⟩ := complex_split_cubic_recentered_near (h := -c/d) (s := -a/b) (r := 0)
    (hinj.ne (show (0 : Fin 3) ≠ 1 by decide)) (hinj.ne (show (0 : Fin 3) ≠ 2 by decide))
    (hinj.ne (show (1 : Fin 3) ≠ 2 by decide)) (mul_ne_zero hb hd)
    hY₀ hYd.continuousAt hSq hR
  have hh := hF.self_of_nhds
  change HasDerivAt F ((x^2)^j*R (x^2)/Y (x^2)) (x^2) at hh
  rw [hY] at hh
  refine ⟨_,(square_pullback_even j hx hy hh).congr_deriv ?_⟩
  rw [complex_binomial_half_order (Complex.slitPlane_ne_zero hU),
    complex_binomial_half_order (Complex.slitPlane_ne_zero hV)]
  simp only [R,y,div_eq_mul_inv,mul_inv]
  ring

/-- Even weight and three half-orders: the fixed reciprocal substitution
is followed by one cubic re-centering. Neither the old-infinity pole nor
any of the finite branch poles needs a principal-cut test. -/
theorem complex_three_binomial_even_recentered {x : ℂ} (hx : x ≠ 0)
    (a b : Fin 3 → ℂ) (j : ℤ) (p : Fin 3 → ℤ) (hb : ∀ i, b i ≠ 0)
    (hsl : ∀ i, a i+b i*x^2 ∈ Complex.slitPlane)
    (hρ : Function.Injective (Fin.cases (0 : ℂ) fun i : Fin 3 => -(a i)/(b i))) :
    ∃ F : ℂ → ℂ, HasDerivAt F
      (x^(2*j)*∏ i, (a i+b i*x^2)^((1/2 : ℂ)+(p i : ℂ))) x := by
  let ρ (i : Fin 3) := -(a i)/(b i)
  let R (t : ℂ) := ∏ i, (a i+b i*t)^(p i+1)
  let y (t : ℂ) := ∏ i, ComplexFunctions.sqrt (a i+b i*t)
  let Y (t : ℂ) := x*ComplexFunctions.sqrt (t/x^2)*y t
  obtain ⟨hy,hyd,hys⟩ := complex_three_radical_affine_sheet a b hb hsl
  have hx₂ : x^2 ≠ 0 := pow_ne_zero 2 hx
  have hY : Y (x^2) = x*y (x^2) := by
    change x*ComplexFunctions.sqrt (x^2/x^2)*y (x^2) = _
    rw [div_self hx₂,OSR.Toolkit.complex_sqrt_one,mul_one]
  have hYd : DifferentiableAt ℂ Y (x^2) := by
    have hd : HasStrictDerivAt (fun t : ℂ => t/x^2) (x^2)⁻¹ (x^2) := by
      simpa [div_eq_mul_inv,mul_comm] using (hasStrictDerivAt_id (x^2)).const_mul (x^2)⁻¹
    have hs : x^2/x^2 ∈ Complex.slitPlane := by simp [hx₂,Complex.mem_slitPlane_iff]
    exact ((OSR.SymbolicDerivative.FnC.hasStrictDerivAt_sqrt_comp hd hs).hasDerivAt.differentiableAt.const_mul x).mul hyd
  have hSq : (fun t => Y t^2) =ᶠ[𝓝 (x^2)] fun t => (∏ i, b i)*((t-0)*(t-ρ 0)*(t-ρ 1)*(t-ρ 2)) := by
    filter_upwards [hys] with t ht
    change (x*ComplexFunctions.sqrt (t/x^2)*y t)^2 = _
    have he : x^2*(t/x^2) = t := by field_simp [hx₂]
    rw [mul_pow,mul_pow,OSR.SymbolicDerivative.FnC.sqrt_sq,he,show y t^2 = _ from ht]
    simp only [sub_zero]
    ring
  have ht : RationalGerm (x^2) (fun t : ℂ => t^j) := by
    simpa only [pow_one] using (RationalGerm.pow 1).zpow (x := x^2) j (fun _ => by simpa using hx₂)
  have hR : RationalGerm (x^2) (fun t => t^j*R t) := ht.mul
    (rational_product Finset.univ fun i _ => (rational_affine (a i) (b i) _).zpow _
      (fun _ => Complex.slitPlane_ne_zero (hsl i)))
  obtain ⟨F,hF⟩ := complex_split_quartic_recentered_near (s := 0) (a := ρ 0) (b := ρ 1) (c := ρ 2)
    (hρ.ne (show (1 : Fin 4) ≠ 0 by decide)) (hρ.ne (show (2 : Fin 4) ≠ 0 by decide))
    (hρ.ne (show (3 : Fin 4) ≠ 0 by decide)) (hρ.ne (show (1 : Fin 4) ≠ 2 by decide))
    (hρ.ne (show (1 : Fin 4) ≠ 3 by decide)) (hρ.ne (show (2 : Fin 4) ≠ 3 by decide))
    (Finset.prod_ne_zero_iff.mpr fun i _ => hb i) (hY ▸ mul_ne_zero hx hy) hYd hSq hR
  have hh := hF.self_of_nhds
  rw [hY] at hh
  refine ⟨_,(square_pullback_even j hx hy hh).congr_deriv ?_⟩
  have hs (i : Fin 3) := complex_binomial_half_order (Complex.slitPlane_ne_zero (hsl i)) (p i)
  simp only [R, ← mul_div_assoc, y, Finset.prod_div_distrib, hs]

end OSR.RubiExtension.Toolkit
