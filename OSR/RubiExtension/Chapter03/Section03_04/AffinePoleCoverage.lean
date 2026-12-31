module

public import OSR.RubiExtension.Chapter03.Section03_04.AlignedQuadratic
import OSR.RubiExtension.Chapter03.Section03_04.AffineRationalChildren
import OSR.RubiExtension.Chapter03.Section03_04.ComplexPoleCoverage
import OSR.RubiExtension.Chapter03.Section03_04.QuadraticLogAtZero
import OSR.RubiExtension.Chapter03.Section03_04.RationalIntegerBases
import OSR.RubiExtension.Chapter03.Section03_04.RealPoleCoverage
import OSR.RubiExtension.Chapter03.Section03_04.RealRationalIntegerBases

@[expose] public noncomputable section

/-! # Affine simple-pole coverage for K

The pole may coincide with a logarithmic root, including a double root.
The complex proof freezes the chart choices at the evaluation point. The
real proof needs no complex letters when the slope vanishes or when the
pole is at the origin (the square coordinate combines both letters). -/

namespace OSR.RubiExtension.Logarithms

open OSR.FractionalPower

private theorem affine_pole_factor {K : Type} [Field K] {e h x : K} (hh : h ≠ 0) :
    e+h*x = h*(x-(-e/h)) := by field_simp; ring

private theorem quadratic_double_root_slope {K : Type} [Field K] {g β x : K}
    (hg : g ≠ 0) (hx : x ≠ 0) :
    2*β*g*x/quadratic 0 g x = (2*β)*(1/(id x-0)) := by
  simp only [id_eq, sub_zero, quadratic, zero_add]
  field_simp

/-- The complex affine simple pole uses two root letters or the single
letter of a double root. No cut on the affine denominator or the
auxiliary dilogarithm is imposed on the source. -/
theorem affine_power_log_simple_covers_complex (a b c f g p e h x : ℂ)
    (hh : h ≠ 0) (hx : e+h*x ≠ 0)
    (hD : PowerExtension.complex.powDefined (quadratic f g x) p)
    (hW : logArgument PowerExtension.complex c 1 f g p x ∈ Complex.slitPlane) :
    ∃ F, HasDerivAt F (logFactor PowerExtension.complex Complex.log a b c 1 f g p x/(e+h*x)) x := by
  let q := -e/h
  have he : e+h*x = h*(x-q) := affine_pole_factor hh
  have hp : x ≠ q := fun p => hx (by rw [he,p,sub_self,mul_zero])
  let L := logFactor PowerExtension.complex Complex.log a b c 1 f g p
  have hL : HasDerivAt L (2*(b*p)*g*x/quadratic f g x) x :=
    (hasDerivAt_logFactor_complex (by simpa using hD) hW).congr_deriv (by ring)
  have hQ := PowerDerivativeLaws.complex.ne_zero _ _ hD
  have aux : ∃ F, HasDerivAt F (L x/(x-q)) x := by
    by_cases hg : g = 0
    · have d := complex_pole_log_chart (a := q) (hasDerivAt_id x) hp
      have dL : HasDerivAt L 0 x := by simpa [hg] using hL
      exact ⟨_, (dL.mul d).congr_deriv (by simp [div_eq_mul_inv])⟩
    by_cases hf : f = 0
    · subst f
      have h0 : x ≠ 0 := by intro h; simp [h,quadratic] at hQ
      have dL : HasDerivAt L (∑ j ∈ ({()} : Finset Unit), (2*(b*p))*(1/(id x-(0:ℂ)))) x := by
        simpa only [Finset.sum_singleton, quadratic_double_root_slope hg h0] using hL
      obtain ⟨F,dF⟩ := complex_finite_letters_cover ({()} : Finset Unit)
        (fun _ => 2*(b*p)) (fun _ => (0 : ℂ)) (hasDerivAt_id x) hp (fun _ _ => h0) dL
      exact ⟨F, dF.congr_deriv (by simp; ring)⟩
    · exact complex_quadratic_log_pole_covers hf hg hQ hp hL
  obtain ⟨F,dF⟩ := aux
  exact ⟨_, (dF.div_const h).congr_deriv (by change _ = L x/_; rw [div_div, mul_comm (x-q) h, ← he])⟩

/-- Real affine simple poles are covered with real log roots, a double
root, zero slope, or a pole at the origin. The nonzero pole against a
varying log with conjugate letters is not asserted here. -/
theorem affine_power_log_simple_covers_real (a b c f g p e h x : ℝ)
    (hh : h ≠ 0) (hx : e+h*x ≠ 0)
    (hD : PowerExtension.real.powDefined (quadratic f g x) p)
    (hW : 0 < logArgument PowerExtension.real c 1 f g p x)
    (hr : f ≠ 0 → g ≠ 0 → e ≠ 0 → b*p ≠ 0 → 0 < -f/g) :
    ∃ F, HasDerivAt F (logFactor PowerExtension.real Real.log a b c 1 f g p x/(e+h*x)) x := by
  let q := -e/h
  have he : e+h*x = h*(x-q) := affine_pole_factor hh
  have hp : x ≠ q := fun p => hx (by rw [he,p,sub_self,mul_zero])
  let L := logFactor PowerExtension.real Real.log a b c 1 f g p
  have hL : HasDerivAt L (2*(b*p)*g*x/quadratic f g x) x :=
    (hasDerivAt_logFactor_real (by simpa using hD) hW).congr_deriv (by ring)
  have hQ := PowerDerivativeLaws.real.ne_zero _ _ hD
  have bare (dL : HasDerivAt L 0 x) : ∃ F, HasDerivAt F (L x/(x-q)) x := by
    have d := (Real.hasDerivAt_log (sub_ne_zero.mpr hp)).comp x ((hasDerivAt_id' x).sub_const q)
    exact ⟨_, (dL.mul d).congr_deriv (by simp [div_eq_mul_inv])⟩
  have aux : ∃ F, HasDerivAt F (L x/(x-q)) x := by
    by_cases hg : g = 0
    · exact bare (by simpa [hg] using hL)
    by_cases hb : b*p = 0
    · exact bare (by simpa [hb] using hL)
    by_cases hf : f = 0
    · subst f
      have h0 : x ≠ 0 := by intro h; simp [h,quadratic] at hQ
      have dL : HasDerivAt L (∑ j ∈ ({()} : Finset Unit), (2*(b*p))*(1/(id x-(0:ℝ)))) x := by
        simpa only [Finset.sum_singleton, quadratic_double_root_slope hg h0] using hL
      obtain ⟨F,dF⟩ := real_finite_letters_cover ({()} : Finset Unit)
        (fun _ => 2*(b*p)) (fun _ => (0 : ℝ)) (hasDerivAt_id x) hp (fun _ _ => h0) dL
      exact ⟨F, dF.congr_deriv (by simp; ring)⟩
    by_cases h0 : e = 0
    · have hq : q = 0 := by simp [q,h0]
      rw [hq] at hp
      rw [hq,sub_zero]
      simpa only [L, logFactor, logArgument, one_mul] using
        quadratic_log_at_zero_covers_real a b c f g p x hf hg hp hD
          (by simpa only [logArgument, one_mul] using hW)
    · exact real_quadratic_log_pole_covers (hr hf hg h0 hb) hg hQ hp hL
  obtain ⟨F,dF⟩ := aux
  exact ⟨_, (dF.div_const h).congr_deriv (by change _ = L x/_; rw [div_div, mul_comm (x-q) h, ← he])⟩

/-- Assemble the real K dispatch on the regular source domain without
entering a weighted-log reduction for a constant coefficient. -/
theorem affine_power_log_covers_real (a b c f g p e h x : ℝ) (m : ℤ)
    (hx : e+h*x ≠ 0 ∨ 0 ≤ m)
    (hD : PowerExtension.real.powDefined (quadratic f g x) p)
    (hW : 0 < logArgument PowerExtension.real c 1 f g p x)
    (hr : m = -1 → f ≠ 0 → g ≠ 0 → e ≠ 0 → b*p ≠ 0 → 0 < -f/g) :
    ∃ F, HasDerivAt F ((e+h*x)^m*logFactor PowerExtension.real Real.log a b c 1 f g p x) x := by
  let L := logFactor PowerExtension.real Real.log a b c 1 f g p
  by_cases hh : h = 0
  · subst h
    by_cases hg : g = 0
    · subst g
      refine ⟨_, ((hasDerivAt_id' x).const_mul (e^m*L x)).congr_deriv ?_⟩
      simp [L]
    · obtain ⟨J,dJ⟩ := affine_power_log_non_simple_covers_real a b c f g p 0 1 x 0
        hg one_ne_zero (by decide) (.inr le_rfl) hD hW
      exact ⟨_, (dJ.const_mul (e^m)).congr_deriv (by simp)⟩
  by_cases hm : m = -1
  · subst m
    obtain ⟨J,dJ⟩ := affine_power_log_simple_covers_real a b c f g p e h x hh
      (hx.resolve_right (by decide)) hD hW (hr rfl)
    exact ⟨_, dJ.congr_deriv (by rw [zpow_neg_one,div_eq_mul_inv,mul_comm])⟩
  by_cases hg : g = 0
  · have hn : (m : ℝ)+1 ≠ 0 := by exact_mod_cast (show m+1 ≠ 0 by omega)
    have d := affine_integer_primitive e h x m hx (mul_ne_zero hh hn)
    have dL : HasDerivAt L (2*b*p*g*x/quadratic f g x) x :=
      hasDerivAt_logFactor_real (by simpa using hD) hW
    rw [hg, mul_zero, zero_mul, zero_div] at dL
    exact ⟨_, (d.mul dL).congr_deriv (by simp [L])⟩
  · exact affine_power_log_non_simple_covers_real a b c f g p e h x m hg hh hm hx hD hW

/-- Assemble the complex K dispatch on the regular source domain without
entering a weighted-log reduction for a constant coefficient. -/
theorem affine_power_log_covers_complex (a b c f g p e h x : ℂ) (m : ℤ)
    (hx : e+h*x ≠ 0 ∨ 0 ≤ m)
    (hD : PowerExtension.complex.powDefined (quadratic f g x) p)
    (hW : logArgument PowerExtension.complex c 1 f g p x ∈ Complex.slitPlane) :
    ∃ F, HasDerivAt F ((e+h*x)^m*logFactor PowerExtension.complex Complex.log a b c 1 f g p x) x := by
  let L := logFactor PowerExtension.complex Complex.log a b c 1 f g p
  by_cases hh : h = 0
  · subst h
    by_cases hg : g = 0
    · subst g
      refine ⟨_, ((hasDerivAt_id' x).const_mul (e^m*L x)).congr_deriv ?_⟩
      simp [L]
    · obtain ⟨J,dJ⟩ := affine_power_log_non_simple_covers_complex a b c f g p 0 1 x 0
        hg one_ne_zero (by decide) (.inr le_rfl) hD hW
      exact ⟨_, (dJ.const_mul (e^m)).congr_deriv (by simp)⟩
  by_cases hm : m = -1
  · subst m
    obtain ⟨J,dJ⟩ := affine_power_log_simple_covers_complex a b c f g p e h x hh
      (hx.resolve_right (by decide)) hD hW
    exact ⟨_, dJ.congr_deriv (by rw [zpow_neg_one,div_eq_mul_inv,mul_comm])⟩
  by_cases hg : g = 0
  · have hn : (m : ℂ)+1 ≠ 0 := by exact_mod_cast (show m+1 ≠ 0 by omega)
    have d := affine_integer_primitive e h x m hx (mul_ne_zero hh hn)
    have dL : HasDerivAt L (2*b*p*g*x/quadratic f g x) x :=
      hasDerivAt_logFactor_complex (by simpa using hD) hW
    rw [hg, mul_zero, zero_mul, zero_div] at dL
    exact ⟨_, (d.mul dL).congr_deriv (by simp [L])⟩
  · exact affine_power_log_non_simple_covers_complex a b c f g p e h x m hg hh hm hx hD hW

/-- Here the usual pole square is `-1`, on the result-only cut of the
written square-root chart. The source quadratic is `-1` as well, but the
inner power is integral and the outer log argument is `1`. -/
theorem affine_pole_complex_on_written_result_cut :
    ((Complex.I)^2 ∉ Complex.slitPlane) ∧
      (∃ F : ℂ → ℂ, HasDerivAt F
        (logFactor PowerExtension.complex Complex.log 1 1 (-1) 1 1 2 1 Complex.I/Complex.I) Complex.I) := by
  have hQ : quadratic (1 : ℂ) 2 Complex.I = -1 := by
    rw [quadratic, Complex.I_sq]; norm_num
  have hD : PowerExtension.complex.powDefined (quadratic 1 2 Complex.I) 1 := by
    rw [hQ]
    exact Or.inr ⟨by norm_num, 1, by norm_num⟩
  have hW : logArgument PowerExtension.complex (-1) 1 1 2 1 Complex.I ∈ Complex.slitPlane := by
    simp [logArgument, PowerExtension.complex, hQ]
  refine ⟨?_, ?_⟩
  · rw [Complex.I_sq]
    simp [Complex.slitPlane]
  · simpa only [zero_add, one_mul] using affine_power_log_simple_covers_complex 1 1 (-1) 1 2 1
      0 1 Complex.I one_ne_zero (by simpa only [zero_add,one_mul] using Complex.I_ne_zero) hD hW

end OSR.RubiExtension.Logarithms
