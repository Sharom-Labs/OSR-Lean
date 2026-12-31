module

public import OSR.RubiExtension.Chapter01.Section01_02_02_03.SymbolicBinomialOrder
public import OSR.RubiExtension.Chapter01.Section01_02_02_07.SymbolicTerminal
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section

/-! # Explicit four-term Appell answer for a quadratic polynomial weight

The quartic denominator is squared. The simple and double pole at each
root are the exact Taylor coefficients of the other factor, not fitted
from evaluations of the original integrand.
-/
namespace OSR.RubiExtension.QuarticQuotients

open OSR.Toolkit OSR.RubiExtension.Trinomials.SymbolicBinomialOrder

noncomputable section

variable {K : Type} [Field K]

def poleWeight (A B C r : K) : K := A+B*r+C*r^2

def simplePole (A B C r s : K) : K :=
  ((B+2*C*r)*(r-s)-2*poleWeight A B C r)/(r-s)^3/(-r)

def doublePole (A B C r s : K) : K := poleWeight A B C r/((r-s)^2*r^2)

/-- Partial fractions in `t` with both pole bases scaled to have intercept one. -/
theorem square_quartic_partial_fractions {A B C r s t : K}
    (hr : r ≠ 0) (hs : s ≠ 0) (hrs : r ≠ s) (htr : t ≠ r) (hts : t ≠ s) :
    poleWeight A B C t / ((t-r)*(t-s))^2 =
      simplePole A B C r s / (1-t/r) + doublePole A B C r s / (1-t/r)^2 +
      simplePole A B C s r / (1-t/s) + doublePole A B C s r / (1-t/s)^2 := by
  unfold simplePole doublePole poleWeight
  have h₀ : 1-t/r ≠ 0 := by rw [← div_self hr, ← sub_div]; exact div_ne_zero (sub_ne_zero.2 (Ne.symm htr)) hr
  have h₁ : 1-t/s ≠ 0 := by rw [← div_self hs, ← sub_div]; exact div_ne_zero (sub_ne_zero.2 (Ne.symm hts)) hs
  field_simp [sub_ne_zero.2 hrs, sub_ne_zero.2 hrs.symm, sub_ne_zero.2 htr, sub_ne_zero.2 hts]
  ring

/-- The quadratic formula, stated independently of how the chosen square
root is obtained. Either root order gives the same partial fractions. -/
theorem quadratic_factor_witness {a b c s u : K} (hc : c ≠ 0) (h2 : (2 : K) ≠ 0)
    (hS : s^2 = b^2-4*a*c) :
    poleWeight a b c u = c*((u-(-b+s)/(2*c))*(u-(-b-s)/(2*c))) := by
  unfold poleWeight
  field_simp [hc,h2]
  linear_combination hS

variable {F : Type} [NontriviallyNormedField F]

/-- Combine the two coefficients at each pole, retaining the common scale
from the actual symbolic power and the leading coefficient. -/
def symbolicQuarticPrimitive (A B C r s scale : K) (term : K → ℕ → K → K) (x : K) : K :=
  scale * (simplePole A B C r s * term r 1 x + doublePole A B C r s * term r 2 x +
    simplePole A B C s r * term s 1 x + doublePole A B C s r * term s 2 x)

def DormantPole (A B C r s : K) : Prop :=
  simplePole A B C r s = 0 ∧ doublePole A B C r s = 0

private theorem scaled_term {c d x : F} {f : F → F}
    (h : c ≠ 0 → HasDerivAt f d x) : HasDerivAt (fun v => c * f v) (c*d) x := by
  by_cases hc : c = 0
  · simpa only [hc, zero_mul] using hasDerivAt_const x (0 : F)
  · exact (h hc).const_mul c

private theorem symbolic_quartic_pullback {A B C r s scale W x : F} {term : F → ℕ → F → F}
    (hr : r ≠ 0) (hs : s ≠ 0) (hrs : r ≠ s) (hxr : x^2 ≠ r) (hxs : x^2 ≠ s)
    (hR : ¬ DormantPole A B C r s → ∀ n, HasDerivAt (term r n) (W*(1-x^2/r)⁻¹^n) x)
    (hS : ¬ DormantPole A B C s r → ∀ n, HasDerivAt (term s n) (W*(1-x^2/s)⁻¹^n) x) :
    HasDerivAt (symbolicQuarticPrimitive A B C r s scale term)
      (scale*W*(poleWeight A B C (x^2) / ((x^2-r)*(x^2-s))^2)) x := by
  have hd := (((scaled_term fun h => hR (fun h0 => h h0.1) 1).fun_add
    (scaled_term fun h => hR (fun h0 => h h0.2) 2)).fun_add
    (scaled_term fun h => hS (fun h0 => h h0.1) 1)).fun_add
    (scaled_term fun h => hS (fun h0 => h h0.2) 2)
  refine (hd.const_mul scale).congr_deriv ?_
  rw [square_quartic_partial_fractions hr hs hrs hxr hxs]
  simp only [div_eq_mul_inv, pow_one, inv_pow]
  ring

/-- General weighted symbolic order on a real centered chart for the two
separated roots. This does not impose any cut from a product of roots. -/
theorem real_symbolic_quartic {A B C a b c d e q r s x : ℝ} (hd : 0 < d)
    (hr : r ≠ 0) (hs : s ≠ 0) (hrs : r ≠ s) (hQ : ∀ u, poleWeight a b c u = c*((u-r)*(u-s)))
    (hD : (-e/d)*x^2 < 1) (hxr : x^2 ≠ r) (hxs : x^2 ≠ s)
    (hR : ¬ DormantPole A B C r s → r⁻¹*x^2 < 1)
    (hS : ¬ DormantPole A B C s r → s⁻¹*x^2 < 1) :
    HasDerivAt (symbolicQuarticPrimitive A B C r s (d^q/c^2)
      (fun z n => realTerm (-e/d) z⁻¹ q n))
      (poleWeight A B C (x^2) * (d+e*x^2)^q / (poleWeight a b c (x^2))^2) x := by
  have h := symbolic_quartic_pullback (A := A) (B := B) (C := C) (scale := d^q/c^2)
    (term := fun z n => realTerm (-e/d) z⁻¹ q n) (W := (1-(-e/d)*x^2)^q) hr hs hrs hxr hxs
    (fun ha n => by simpa only [div_eq_mul_inv, mul_comm (x^2)] using realTerm_deriv n (Or.inl hD) (hR ha))
    (fun ha n => by simpa only [div_eq_mul_inv, mul_comm (x^2)] using realTerm_deriv n (Or.inl hD) (hS ha))
  have hD' : d+e*x^2 = d*(1-(-e/d)*x^2) := by field_simp [hd.ne']; ring
  refine h.congr_deriv ?_
  rw [hQ, hD', Real.mul_rpow hd.le (sub_pos.2 hD).le]
  simp only [mul_pow, div_eq_mul_inv, mul_inv_rev]
  ring

/-- Complex version with no component selectors. The argument-sum
constraint is independent of the two cut tests at the separated poles. -/
theorem complex_symbolic_quartic {A B C a b c d e q r s x : ℂ} (hd : d ≠ 0)
    (hr : r ≠ 0) (hs : s ≠ 0) (hrs : r ≠ s) (hQ : ∀ u, poleWeight a b c u = c*((u-r)*(u-s)))
    (hD : 1-(-e/d)*x^2 ∈ Complex.slitPlane)
    (hphase : d.arg+(1-(-e/d)*x^2).arg ∈ Set.Ioc (-Real.pi) Real.pi)
    (hxr : x^2 ≠ r) (hxs : x^2 ≠ s)
    (hR : ¬ DormantPole A B C r s → 1-r⁻¹*x^2 ∈ Complex.slitPlane)
    (hS : ¬ DormantPole A B C s r → 1-s⁻¹*x^2 ∈ Complex.slitPlane) :
    HasDerivAt (symbolicQuarticPrimitive A B C r s (d^q/c^2)
      (fun z n => complexTerm (-e/d) z⁻¹ q n))
      (poleWeight A B C (x^2) * (d+e*x^2)^q / (poleWeight a b c (x^2))^2) x := by
  have h := symbolic_quartic_pullback (A := A) (B := B) (C := C) (scale := d^q/c^2)
    (term := fun z n => complexTerm (-e/d) z⁻¹ q n) (W := (1-(-e/d)*x^2)^q) hr hs hrs hxr hxs
    (fun ha n => by simpa only [div_eq_mul_inv, mul_comm (x^2)] using complexTerm_deriv n (Or.inl hD) (hR ha))
    (fun ha n => by simpa only [div_eq_mul_inv, mul_comm (x^2)] using complexTerm_deriv n (Or.inl hD) (hS ha))
  have hD' : d+e*x^2 = d*(1-(-e/d)*x^2) := by field_simp; ring
  refine h.congr_deriv ?_
  rw [hQ,hD',Complex.mul_cpow hphase]
  simp only [mul_pow, div_eq_mul_inv, mul_inv_rev]
  ring

end
end OSR.RubiExtension.QuarticQuotients
