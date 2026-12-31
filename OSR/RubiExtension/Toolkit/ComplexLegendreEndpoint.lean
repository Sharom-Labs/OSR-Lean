module

public import OSR.RubiExtension.Toolkit.LegendreSplitHermite
public import OSR.RubiExtension.Toolkit.LegendreComplex
import OSR.Toolkit.ComplexSquareRoots
import OSR.SymbolicDerivative.ComplexInverseFunctions
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Topology.Algebra.Polynomial

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

/-! # Hermite reduction at the signed complex endpoint

The branch locations stay fixed. In `u=w²` the algebraic boundary
has a factor `w`; its derivative at zero is obtained from the regular
rational Hermite coefficient, rather than by differentiating a square
root in `u` at a branch point. -/
namespace OSR.RubiExtension.Toolkit

open Filter Polynomial OSR.Heads OSR.FractionalPower
open scoped Topology BigOperators

/-- The difference between the input coefficient and its elliptic
residual at the branch `u=0` is half the regular Hermite coefficient.
The pointwise proof away from zero uses only the value and slope of a
sheet, which can be tested with an affine function. -/
private theorem complex_hermite_endpoint_boundary {ι : Type*} {s : Finset ι} {ρ r : ι → ℂ}
    {B : ℂ → ℂ} {a b k : ℂ} {n : ι → ℕ} {N : Polynomial ℂ}
    (hρ : ∀ i ∈ s, ρ i ≠ 0) (hB : RationalGerm 0 B)
    (hd : ∀ {u : ℂ}, (∀ i ∈ s, u ≠ ρ i) → ∀ {Y : ℂ → ℂ},
      Y u ≠ 0 → Y u^2 = u*(1-u)*(1-k*u) →
      HasDerivAt Y ((1-2*(1+k)*u+3*k*u^2)/(2*Y u)) u →
      HasDerivAt (fun t => B t*Y t)
        ((N.eval u/(∏ i ∈ s, (u-ρ i)^n i) - (a+b*u+∑ i ∈ s, r i/(u-ρ i)))/Y u) u) :
    B 0/2 = N.eval 0/(∏ i ∈ s, (0-ρ i)^n i) - (a+b*0+∑ i ∈ s, r i/(0-ρ i)) := by
  let P (u : ℂ) := u*(1-u)*(1-k*u)
  let P' (u : ℂ) := 1-2*(1+k)*u+3*k*u^2
  let R (u : ℂ) := N.eval u/(∏ i ∈ s, (u-ρ i)^n i) - (a+b*u+∑ i ∈ s, r i/(u-ρ i))
  obtain ⟨M,D,hD,he⟩ := hB
  let J (u : ℂ) := (M.derivative.eval u*D.eval u-M.eval u*D.derivative.eval u)/D.eval u^2
  let L (u : ℂ) := J u*P u+(M.eval u/D.eval u)*P' u/2
  have hR : ContinuousAt R 0 := by
    have hn (i : ι) (hi : i ∈ s) : (0 : ℂ)-ρ i ≠ 0 := sub_ne_zero.mpr (Ne.symm (hρ i hi))
    have hf (i : ι) : HasDerivAt (fun u : ℂ => u-ρ i) 1 0 := (hasDerivAt_id 0).sub_const _
    refine ((Polynomial.continuousAt N).div ((continuous_finsetProd _ fun i _ => (continuous_id.sub continuous_const).pow (n i)).continuousAt)
      (Finset.prod_ne_zero_iff.mpr fun i hi => pow_ne_zero _ (hn i hi))).sub ?_
    exact (continuousAt_const.add (continuousAt_const.mul continuousAt_id)).add
      ((HasDerivAt.fun_sum (u := s) fun i hi => (hasDerivAt_const 0 (r i)).div (hf i) (hn i hi)).continuousAt)
  have hL : ContinuousAt L 0 := by
    have hJ : ContinuousAt J 0 := by
      exact (((Polynomial.continuousAt M.derivative).mul (Polynomial.continuousAt D)).sub
        ((Polynomial.continuousAt M).mul (Polynomial.continuousAt D.derivative))).div
        ((Polynomial.continuousAt D).pow 2) (pow_ne_zero _ hD)
    have hPc : ContinuousAt P 0 := by dsimp [P]; fun_prop
    have hP'c : ContinuousAt P' 0 := by dsimp [P']; fun_prop
    exact (hJ.mul hPc).add (((Polynomial.continuousAt M).div (Polynomial.continuousAt D) hD).mul hP'c |>.div_const 2)
  have hn : ∀ᶠ u in 𝓝 (0 : ℂ), ∀ i ∈ s, u ≠ ρ i :=
    (Finset.eventually_all s).mpr fun i hi => continuousAt_id.eventually_ne (Ne.symm (hρ i hi))
  have h₁ : ∀ᶠ u in 𝓝 (0 : ℂ), 1-u ≠ 0 :=
    (continuousAt_const.sub (continuousAt_id : ContinuousAt (fun u : ℂ => u) 0)).eventually_ne (by simp)
  have hk : ∀ᶠ u in 𝓝 (0 : ℂ), 1-k*u ≠ 0 :=
    (continuousAt_const.sub (continuousAt_const.mul (continuousAt_id : ContinuousAt (fun u : ℂ => u) 0))).eventually_ne (by simp)
  have heq : L =ᶠ[𝓝[≠] (0 : ℂ)] R := by
    filter_upwards [hn.filter_mono nhdsWithin_le_nhds, h₁.filter_mono nhdsWithin_le_nhds,
      hk.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin,
      ((Polynomial.continuousAt D).eventually_ne hD).filter_mono nhdsWithin_le_nhds,
      (eventually_eventually_nhds.mpr he).filter_mono nhdsWithin_le_nhds] with u hu h1 hku h0 hDu hEu
    have hP : P u ≠ 0 := mul_ne_zero (mul_ne_zero h0 h1) hku
    let y := ComplexFunctions.sqrt (P u)
    have hsq : y^2 = P u := OSR.SymbolicDerivative.FnC.sqrt_sq _
    have hy : y ≠ 0 := pow_ne_zero_iff two_ne_zero |>.mp (hsq ▸ hP)
    let Y (t : ℂ) := y+(t-u)*(P' u/(2*y))
    have hYu : Y u = y := by simp [Y]
    have hYd : HasDerivAt Y (P' u/(2*y)) u := by
      simpa [Y,add_comm] using (((hasDerivAt_id u).sub_const u).mul_const (P' u/(2*y))).add_const y
    have hBd : HasDerivAt B (J u) u := by
      exact ((M.hasDerivAt u).div (D.hasDerivAt u) hDu).congr_of_eventuallyEq hEu
    have htest := hd hu (hYu ▸ hy) (hYu ▸ hsq) (show HasDerivAt Y (P' u/(2*Y u)) u by rwa [hYu])
    have h := (hBd.fun_mul hYd).unique htest
    change J u*Y u+B u*(P' u/(2*y)) = R u/Y u at h
    rw [hYu,hEu.self_of_nhds] at h
    dsimp only [L]
    rw [← hsq]
    field_simp [hy]
    field_simp [hy] at h
    linear_combination h
  have h := tendsto_nhds_unique_of_eventuallyEq
    (hL.tendsto.mono_left nhdsWithin_le_nhds) (hR.tendsto.mono_left nhdsWithin_le_nhds) heq
  change B 0/2 = R 0
  rw [he.self_of_nhds]
  simpa [L,P,P'] using h

/-- The complete Hermite primitive differentiates at the regular endpoint
of the signed square pullback. No input denominator factor may vanish at
zero; canceled factors are to be removed before supplying the coefficient. -/
theorem complex_legendre_hermite_at_zero {ι : Type*} (s : Finset ι) (ρ : ι → ℂ)
    {k : ℂ} (hk₀ : k ≠ 0) (hk₁ : k ≠ 1) (hinj : Set.InjOn ρ ↑s)
    (hρ : ∀ i ∈ s, ρ i ≠ 0) (n : ι → ℕ) (N : Polynomial ℂ) :
    ∃ (B : ℂ → ℂ) (a b : ℂ) (r : ι → ℂ), RationalGerm 0 B ∧
      (∀ i ∈ s, r i ≠ 0 → ρ i*(1-ρ i)*(1-k*ρ i) ≠ 0) ∧
      HasDerivAt (fun w => B (w^2)*w*ComplexFunctions.sqrt (1-w^2)*ComplexFunctions.sqrt (1-k*w^2)/2 +
        a*complexEllipticF (ComplexFunctions.arcsin w) k +
        b*((complexEllipticF (ComplexFunctions.arcsin w) k -
          complexEllipticE (ComplexFunctions.arcsin w) k)/k) +
        ∑ i ∈ s, if r i = 0 then 0 else
          (-r i/ρ i)*complexEllipticPi (ρ i)⁻¹ (ComplexFunctions.arcsin w) k)
        (N.eval 0/(∏ i ∈ s, (0-ρ i)^n i)) 0 := by
  obtain ⟨B,a,b,r,hr,hd⟩ := legendre_split_hermite_uniform hk₀ hk₁ hinj n N
  obtain ⟨hB,h⟩ := hd (fun i hi => Ne.symm (hρ i hi))
  have hcoef := complex_hermite_endpoint_boundary hρ hB (fun hx => (hd hx).2)
  refine ⟨B,a,b,r,hB,hr,?_⟩
  obtain ⟨M,D,hD,he⟩ := hB
  have hBdiff : DifferentiableAt ℂ B 0 :=
    (((M.hasDerivAt 0).div (D.hasDerivAt 0) hD).congr_of_eventuallyEq he).differentiableAt
  have hsq := (hasStrictDerivAt_id (0 : ℂ)).fun_pow 2
  have hb : DifferentiableAt ℂ (fun w : ℂ => B (w^2)) 0 := by
    exact (show DifferentiableAt ℂ B ((0 : ℂ)^2) by simpa using hBdiff).comp 0 (f := fun w : ℂ => w^2)
      hsq.hasDerivAt.differentiableAt
  have hS₁ := OSR.SymbolicDerivative.FnC.hasStrictDerivAt_sqrt_comp (hsq.const_sub 1)
    (show 1-(0 : ℂ)^2 ∈ Complex.slitPlane by simp)
  have hS₂ := OSR.SymbolicDerivative.FnC.hasStrictDerivAt_sqrt_comp ((hsq.const_mul k).const_sub 1)
    (show 1-k*(0 : ℂ)^2 ∈ Complex.slitPlane by simp)
  have hboundary := (((hb.hasDerivAt.fun_mul (hasDerivAt_id 0)).fun_mul hS₁.hasDerivAt).fun_mul
    hS₂.hasDerivAt).div_const 2
  have hRes := complex_legendre_signed_residual (a := a) (b := b) (w := (0 : ℂ)) s ρ r
    (by simp) (by simp) hk₀ (fun i hi _ => ⟨hρ i hi,by simp⟩)
  convert hboundary.fun_add hRes using 1
  · funext w
    simp only [id_eq]
    ring
  · simp [id_eq, OSR.Toolkit.complex_sqrt_one] at hcoef ⊢
    linear_combination -hcoef

end OSR.RubiExtension.Toolkit
