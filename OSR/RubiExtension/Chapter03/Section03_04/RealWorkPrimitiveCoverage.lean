module

public import OSR.RubiExtension.Chapter03.Section03_04.AlignedQuadratic
public import OSR.RubiExtension.Chapter03.Section03_04.WorkOrderCoverage
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import OSR.RubiExtension.Chapter03.Section03_04.QuadraticBaseVariants
import OSR.RubiExtension.Chapter03.Section03_04.WorkPrimitiveCoverage

@[expose] public noncomputable section

/-! # Real closure of the half-power lattice on the available charts -/

namespace OSR.RubiExtension.Logarithms

open OSR.FractionalPower

private theorem half_weight_eq (f g x : ℝ) (hQ : 0 < quadratic f g x) (n : ℤ) :
    weight PowerExtension.real f g (-1/2) n x = x^n / Real.sqrt (quadratic f g x) := by
  change x^n * (quadratic f g x)^(-1/2 : ℝ) = _
  rw [show (-1/2 : ℝ) = -(1/2) by ring, Real.rpow_neg hQ.le, Real.sqrt_eq_rpow]
  ring

/-- The released circular bare base is an `ArcSin`, with no logarithmic
or dilogarithmic branch to select. -/
theorem circular_bare_base_real (f g x : ℝ) (hf : 0 < f) (hg : g < 0)
    (hQ : 0 < quadratic f g x) :
    HasDerivAt (fun t => Real.arcsin (Real.sqrt (-g)/Real.sqrt f*t)/Real.sqrt (-g))
      (weight PowerExtension.real f g (-1/2) 0 x) x := by
  let r := Real.sqrt f
  let v := Real.sqrt (-g)
  let w := v/r*x
  have hr : r ≠ 0 := (Real.sqrt_pos.2 hf).ne'
  have hv : v ≠ 0 := (Real.sqrt_pos.2 (neg_pos.2 hg)).ne'
  have hrr : r^2 = f := Real.sq_sqrt hf.le
  have hvv : v^2 = -g := Real.sq_sqrt (neg_nonneg.2 hg.le)
  have hw : 1-w^2 = quadratic f g x/f := by
    dsimp [w]; rw [mul_pow, div_pow, hrr, hvv]; unfold quadratic; field_simp; ring
  have h : 0 < 1-w^2 := by rw [hw]; positivity
  have h' := abs_lt.1 ((sq_lt_one_iff_abs_lt_one w).1 (by linarith))
  have hs : Real.sqrt (1-w^2) = Real.sqrt (quadratic f g x)/r := by
    rw [hw, Real.sqrt_div hQ.le]
  have hd := (((Real.hasDerivAt_arcsin h'.1.ne' h'.2.ne).comp x
    ((hasDerivAt_id' x).const_mul (v/r))).div_const v)
  apply hd.congr_deriv
  simp only [mul_one]
  change (1/Real.sqrt (1-w^2) * (v/r))/v = _
  rw [hs, half_weight_eq f g x hQ, zpow_zero]
  have hs0 := (Real.sqrt_pos.2 hQ).ne'
  field_simp

/-- The released exterior bare reciprocal uses `ArcTan` of the square-root
coordinate. This statement keeps that coordinate in the original variable. -/
theorem exterior_bare_pole_real (f g x : ℝ) (hf : f < 0)
    (hQ : 0 < quadratic f g x) (hx : x ≠ 0) :
    HasDerivAt (fun t => Real.arctan (Real.sqrt (quadratic f g t)/Real.sqrt (-f))/Real.sqrt (-f))
      (weight PowerExtension.real f g (-1/2) (-1) x) x := by
  let r := Real.sqrt (-f)
  let S := fun t => Real.sqrt (quadratic f g t)
  have hr : r ≠ 0 := (Real.sqrt_pos.2 (neg_pos.2 hf)).ne'
  have hs : S x ≠ 0 := (Real.sqrt_pos.2 hQ).ne'
  have hrr : r^2 = -f := Real.sq_sqrt (neg_nonneg.2 hf.le)
  have hss : S x ^ 2 = quadratic f g x := Real.sq_sqrt hQ.le
  have hq : HasDerivAt (quadratic f g) (2*g*x) x := by
    change HasDerivAt (fun t => f+g*t^2) _ x
    exact ((((hasDerivAt_id' x).pow 2).const_mul g).const_add f).congr_deriv (by ring)
  have dS : HasDerivAt S (g*x/S x) x :=
    ((Real.hasDerivAt_sqrt hQ.ne').comp x hq).congr_deriv (by change 1/(2*S x)*(2*g*x) = _; ring)
  apply (((Real.hasDerivAt_arctan (S x/r)).comp x (dS.div_const r)).div_const r).congr_deriv
  change (1/(1+(S x/r)^2) * (g*x/S x/r))/r = _
  have hgx : g*x^2 ≠ 0 := by
    intro he
    unfold quadratic at hQ
    rw [he, add_zero] at hQ
    exact hf.not_gt hQ
  have he : 1+(S x/r)^2 = g*x^2/r^2 := by
    rw [div_pow, hss]
    apply (eq_div_iff (pow_ne_zero 2 hr)).2
    rw [add_mul, one_mul, div_mul_cancel₀ _ (pow_ne_zero 2 hr), hrr]
    unfold quadratic; ring
  rw [he, half_weight_eq f g x hQ, zpow_neg, zpow_one]
  change (1/(g*x^2/r^2) * (g*x/S x/r))/r = x⁻¹ / S x
  field_simp [show g ≠ 0 from left_ne_zero_of_mul hgx]

/-- Real even base on either of the two hyperbolic charts. -/
theorem real_even_log_base (a b c d f g p x : ℝ) (hf : f ≠ 0) (hg : 0 < g)
    (hQ : 0 < quadratic f g x)
      (hD : PowerExtension.real.powDefined (d*quadratic f g x) p)
      (hW : 0 < logArgument PowerExtension.real c d f g p x) :
      ∃ U, HasDerivAt U (weight PowerExtension.real f g (-1/2) 0 x * logFactor PowerExtension.real Real.log a b c d f g p x) x := by
  have hex : ∃ U, HasDerivAt U (logFactor PowerExtension.real Real.log a b c d f g p x /
        Real.sqrt (quadratic f g x)) x := by
      rcases hf.lt_or_gt with h | h
      · exact ⟨_, rubi_extension_03_04_exterior_arcsinh_quadratic_holds_real a b c d f g p x h hg hQ hD hW⟩
      · exact ⟨_, rubi_extension_03_04_arcsinh_base_holds_real a b c d f g p x h hg hD hW⟩
  obtain ⟨U, he⟩ := hex
  refine ⟨U, he.congr_deriv ?_⟩
  rw [half_weight_eq f g x hQ, zpow_zero]
  ring

/-- Real reciprocal base using the inward or outward `ArcTanh`. -/
theorem real_pole_log_base (a b c d f g p x : ℝ) (hf : 0 < f) (hg : g ≠ 0)
    (hQ : 0 < quadratic f g x) (hx : x ≠ 0)
      (hD : PowerExtension.real.powDefined (d*quadratic f g x) p)
      (hW : 0 < logArgument PowerExtension.real c d f g p x) :
      ∃ U, HasDerivAt U (weight PowerExtension.real f g (-1/2) (-1) x * logFactor PowerExtension.real Real.log a b c d f g p x) x := by
  have he := rubi_extension_03_04_arctanh_base_holds_real a b c d f g p x hf hg hx hQ hD hW
  refine ⟨_, he.congr_deriv ?_⟩
  rw [half_weight_eq f g x hQ, zpow_neg, zpow_one]
  ring

/-- Both real bare half-power bases on the full nondegenerate domain. -/
theorem real_bare_half_power_bases (f g x : ℝ) (hf : f ≠ 0) (hg : g ≠ 0)
    (hQ : 0 < quadratic f g x) :
    let B := weight PowerExtension.real f g (-1/2)
    (∃ U, HasDerivAt U (B 0 x) x) ∧ (x ≠ 0 → ∃ U, HasDerivAt U (B (-1) x) x) := by
  let B := weight PowerExtension.real f g (-1/2)
  have hd : PowerExtension.real.powDefined (1*quadratic f g x) 0 := .inl (by rwa [one_mul])
  have hw : 0 < logArgument PowerExtension.real 1 1 f g 0 x := by
    simp [logArgument, PowerExtension.real]
  have eL : ∀ t, logFactor PowerExtension.real Real.log 1 0 1 1 f g 0 t = 1 := by
    intro t
    simp [logFactor]
  have h₀ : ∃ U, HasDerivAt U (B 0 x) x := by
    rcases hg.lt_or_gt with hn | hp
    · have hfPos : 0 < f := by
        unfold quadratic at hQ
        linarith [mul_nonpos_of_nonpos_of_nonneg hn.le (sq_nonneg x)]
      exact ⟨_, circular_bare_base_real f g x hfPos hn hQ⟩
    · simpa only [eL, mul_one] using real_even_log_base 1 0 1 1 f g 0 x hf hp hQ hd hw
  have hp (hx : x ≠ 0) : ∃ U, HasDerivAt U (B (-1) x) x := by
    rcases hf.lt_or_gt with hn | hp
    · exact ⟨_, exterior_bare_pole_real f g x hn hQ hx⟩
    · simpa only [eL, mul_one] using real_pole_log_base 1 0 1 1 f g 0 x hp hg hQ hx hd hw
  exact ⟨h₀, hp⟩

/-- Real half-power closure on the orders with a real logarithmic base.
Only even orders with a circular radical and negative odd orders with an
exterior radical are excluded by these hypotheses. Bare children do not
inherit either exclusion. -/
theorem work_half_power_covers_real (a b c d f g p x : ℝ)
    (hf : f ≠ 0) (hg : g ≠ 0) (hQ : 0 < quadratic f g x)
    (hD : PowerExtension.real.powDefined (d*quadratic f g x) p)
    (hW : 0 < logArgument PowerExtension.real c d f g p x)
    (m : ℤ) (hx : x ≠ 0 ∨ 0 ≤ m)
    (hEven : workOrderBase m = 0 → 0 < g) (hPole : workOrderBase m = -1 → 0 < f) :
    ∃ U, HasDerivAt U (x^m * logFactor PowerExtension.real Real.log a b c d f g p x /
      Real.sqrt (quadratic f g x)) x := by
  let B := weight PowerExtension.real f g (-1/2)
  have weight_eq (n : ℤ) : B n x = x^n / Real.sqrt (quadratic f g x) := half_weight_eq f g x hQ n
  obtain ⟨h₀, hp⟩ := real_bare_half_power_bases f g x hf hg hQ
  have hd : PowerExtension.real.powDefined (1*quadratic f g x) 0 := .inl (by rwa [one_mul])
  have hw : 0 < logArgument PowerExtension.real 1 1 f g 0 x := by
    simp [logArgument, PowerExtension.real]
  have eL : ∀ t, logFactor PowerExtension.real Real.log 1 0 1 1 f g 0 t = 1 := by
    intro t
    simp [logFactor]
  have h₁ : ∃ U, HasDerivAt U (B 1 x) x := by
    have h := rubiExtension03_04FirstXOrder_holds_real 1 0 1 1 f g 0 (-1/2) x
      (mul_ne_zero hg (by norm_num)) (.inl hQ) hd hw
    exact ⟨_, h.congr_deriv (by simp [eL,B])⟩
  have bare := bare_work_monomial_covers PowerDerivativeLaws.real hf hg (.inl hQ) h₀ hp h₁
  obtain ⟨U, hU⟩ := work_monomial_covers_at_base_real a b c d f g p x hf hg (.inl hQ) hD hW
    bare m hx (fun he => real_even_log_base a b c d f g p x hf (hEven he) hQ hD hW)
    (fun he hx => real_pole_log_base a b c d f g p x (hPole he) hg hQ hx hD hW)
  refine ⟨U, hU.congr_deriv ?_⟩
  change B m x * _ = _
  rw [weight_eq]
  ring

private theorem negative_even_half_log_aux {L : ℝ → ℝ} {f g x β : ℝ}
    (hf : f ≠ 0) (hx : x ≠ 0)
    (hQ : PowerExtension.real.powDefined (quadratic f g x) (-1/2))
    (hL : HasDerivAt L (2*β*g*x/quadratic f g x) x)
    (bare : ∀ n : ℤ, n % 2 = 0 → ∃ V, HasDerivAt V (weight PowerExtension.real f g (-1/2) n x) x)
    (m : ℤ) (hm : m < 0) (he : m % 2 = 0) :
    ∃ U, HasDerivAt U (weight PowerExtension.real f g (-1/2) m x * L x) x := by
  by_cases hz : m = -2
  · subst m
    obtain ⟨V,dV⟩ := bare 0 (by decide)
    exact ⟨_, half_power_order_up_at_neg_two PowerDerivativeLaws.real hQ hx hf hL dV⟩
  obtain ⟨U,dU⟩ := negative_even_half_log_aux hf hx hQ hL bare (m+2) (by omega) (by omega)
  obtain ⟨V,dV⟩ := bare (m+2) (by omega)
  have e₁ : m+1+1 = m+2 := by omega
  have e₂ : m+1-1 = m := by omega
  have hJ : (((m+1 : ℤ) : ℝ))*f ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr (by omega)) hf
  have h := order_up (j := m+1) PowerDerivativeLaws.real hQ hx hJ hL
    (by rwa [e₁]) (by rwa [e₁])
  exact ⟨_, by simpa only [e₂] using h⟩
termination_by m.natAbs
decreasing_by omega

/-- Negative even half-power work orders use a bare terminal at `m=-2`,
so they close over the reals also for the circular radical. -/
theorem negative_even_half_log_weight_covers_real (a b c d f g p x : ℝ) (m : ℤ)
    (hf : f ≠ 0) (hg : g ≠ 0) (hx : x ≠ 0) (hQ : 0 < quadratic f g x)
    (hD : PowerExtension.real.powDefined (d*quadratic f g x) p)
    (hW : 0 < logArgument PowerExtension.real c d f g p x) (hm : m < 0) (he : m % 2 = 0) :
    ∃ U, HasDerivAt U (weight PowerExtension.real f g (-1/2) m x *
      logFactor PowerExtension.real Real.log a b c d f g p x) x := by
  obtain ⟨h₀,_⟩ := real_bare_half_power_bases f g x hf hg hQ
  have bare (n : ℤ) (hn : n % 2 = 0) :
      ∃ V, HasDerivAt V (weight PowerExtension.real f g (-1/2) n x) x := by
    apply bare_work_monomial_covers_at_base PowerDerivativeLaws.real hf hg (.inl hQ) n (.inl hx)
    intro _
    simpa only [workOrderBase, hn, ite_true] using h₀
  have dL := hasDerivAt_logFactor_real (a := a) (b := b) hD hW
  exact negative_even_half_log_aux (β := b*p) hf hx (.inl hQ) (dL.congr_deriv (by ring)) bare m hm he

/-- The negative even half-power work chain written with the original
square-root denominator. -/
theorem negative_even_half_log_covers_real (a b c d f g p x : ℝ) (m : ℤ)
    (hf : f ≠ 0) (hg : g ≠ 0) (hx : x ≠ 0) (hQ : 0 < quadratic f g x)
    (hD : PowerExtension.real.powDefined (d*quadratic f g x) p)
    (hW : 0 < logArgument PowerExtension.real c d f g p x) (hm : m < 0) (he : m % 2 = 0) :
    ∃ U, HasDerivAt U (x^m * logFactor PowerExtension.real Real.log a b c d f g p x /
      Real.sqrt (quadratic f g x)) x := by
  obtain ⟨U,dU⟩ := negative_even_half_log_weight_covers_real a b c d f g p x m hf hg hx hQ hD hW hm he
  refine ⟨U, dU.congr_deriv ?_⟩
  rw [half_weight_eq f g x hQ m]
  ring

/-- Input 52482 closes on the regular real source without a weighted
even-log terminal. The only residual of Q1 is the released bare `ArcSin`. -/
theorem worked52482_real (x : ℝ) (hx : x ≠ 0) (hQ : 0 < quadratic 1 (-1) x) :
    HasDerivAt (fun t => -(Real.sqrt (quadratic 1 (-1) t) * Real.log (quadratic 1 (-1) t))/t -
      2*Real.arcsin t) (x^(-2 : ℤ)*Real.log (quadratic 1 (-1) x)/Real.sqrt (quadratic 1 (-1) x)) x := by
  let L := fun t : ℝ => Real.log (quadratic 1 (-1) t)
  have dq : HasDerivAt (quadratic (1 : ℝ) (-1)) (2*(-1)*x) x := by
    unfold quadratic
    exact ((((hasDerivAt_id' x).pow 2).const_mul (-1)).const_add 1).congr_deriv (by ring)
  have dL : HasDerivAt L (2*1*(-1)*x/quadratic 1 (-1) x) x :=
    ((Real.hasDerivAt_log hQ.ne').comp x dq).congr_deriv (by ring)
  have dV : HasDerivAt Real.arcsin (weight PowerExtension.real 1 (-1) (-1/2) 0 x) x := by
    simpa using circular_bare_base_real 1 (-1) x (by norm_num) (by norm_num) hQ
  have d := half_power_order_up_at_neg_two PowerDerivativeLaws.real (.inl hQ) hx one_ne_zero dL dV
  convert d using 1
  · funext t
    simp only [weight, PowerExtension.real, zpow_neg_one, L]
    rw [show ((-1/2)+1 : ℝ) = 1/2 by ring, ← Real.sqrt_eq_rpow]
    ring
  · rw [half_weight_eq 1 (-1) x hQ (-2)]
    change _ = x^(-2 : ℤ)/Real.sqrt (quadratic 1 (-1) x) * Real.log (quadratic 1 (-1) x)
    ring

end OSR.RubiExtension.Logarithms
