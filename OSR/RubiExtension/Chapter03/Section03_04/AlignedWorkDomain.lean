module

public import OSR.RubiExtension.Chapter03.Section03_04.AlignedQuadratic
import OSR.RubiExtension.Chapter03.Section03_04.AlignedCoverage

@[expose] public noncomputable section

/-! # The written square-root source domain of the aligned work inputs -/

namespace OSR.RubiExtension.Logarithms

open OSR.FractionalPower

/-- At the work order `-1/2`, complex coverage needs only the original
root, power, log and monomial domains, not a restriction on the signs of
the coefficients or a result-only cut. -/
theorem aligned_work_shape_covers_complex (a b c u v f g p x : ℂ) (m : ℤ)
    (halign : u*g-v*f = 0) (hx : x ≠ 0 ∨ 0 ≤ m)
    (hQ : quadratic f g x ∈ Complex.slitPlane)
    (hD : PowerExtension.complex.powDefined (quadratic u v x) p)
    (hW : c * PowerExtension.complex.pow (quadratic u v x) p ∈ Complex.slitPlane) :
    ∃ U, HasDerivAt U (x^m * (a+b*Complex.log (c * PowerExtension.complex.pow (quadratic u v x) p)) /
      ComplexFunctions.sqrt (quadratic f g x)) x := by
  obtain ⟨U, dU⟩ := aligned_pattern_covers_complex a b c u v f g p x m (-1) halign hx
    (Complex.slitPlane_ne_zero hQ) (fun _ => hQ) hD hW
  refine ⟨U, dU.congr_deriv ?_⟩
  simp only [Int.cast_neg, Int.cast_one, weight, PowerExtension.complex, ComplexFunctions.sqrt]
  rw [show (-1/2 : ℂ) = -(2⁻¹) by ring, Complex.cpow_neg]
  ring

/-- At this work order the real terminal selectors reduce to two cases.
Nonnegative even orders need the hyperbolic even base; negative odd orders
need the positive-constant reciprocal base. Negative even orders do not
require the weighted even base, because the logarithmic child vanishes
at the Q1 resonance. Constant coefficients and stationary logs do not
need either terminal selector. -/
theorem aligned_work_shape_covers_real (a b c u v f g p x : ℝ) (m : ℤ)
    (halign : u*g-v*f = 0) (hx : x ≠ 0 ∨ 0 ≤ m)
    (hQ : 0 < quadratic f g x)
    (hD : PowerExtension.real.powDefined (quadratic u v x) p)
    (hW : 0 < c * PowerExtension.real.pow (quadratic u v x) p)
    (hEven : f ≠ 0 → g ≠ 0 → b*p ≠ 0 → 0 ≤ m → m % 2 = 0 → 0 < g)
    (hPole : f ≠ 0 → g ≠ 0 → b*p ≠ 0 → m < 0 → m % 2 ≠ 0 → 0 < f) :
    ∃ U, HasDerivAt U (x^m * (a+b*Real.log (c * PowerExtension.real.pow (quadratic u v x) p)) /
      Real.sqrt (quadratic f g x)) x := by
  have hEven' : f ≠ 0 → g ≠ 0 → (-1 : ℤ) % 2 ≠ 0 → b*p ≠ 0 →
      ¬ ((-1 : ℤ) = -1 ∧ m < 0 ∧ m % 2 = 0) → workOrderBase m = 0 → 0 < g := by
    intro hf hg _ hb hn hbase
    have he : m % 2 = 0 := by
      by_contra h
      by_cases hm : m < 0 <;> simp [workOrderBase, h, hm] at hbase
    exact hEven hf hg hb (le_of_not_gt (fun h => hn ⟨rfl,h,he⟩)) he
  have hPole' : f ≠ 0 → g ≠ 0 → (-1 : ℤ) % 2 ≠ 0 → b*p ≠ 0 →
      workOrderBase m = -1 → 0 < f := by
    intro hf hg _ hb hbase
    have he : m % 2 ≠ 0 := by
      intro h
      simp [workOrderBase, h] at hbase
    have hm : m < 0 := by
      by_contra h
      simp [workOrderBase, he, h] at hbase
    exact hPole hf hg hb hm he
  obtain ⟨U, dU⟩ := aligned_pattern_covers_real a b c u v f g p x m (-1) halign hx hQ.ne'
    (fun _ => hQ) hD hW (by intro _ _ h; omega) hEven' hPole'
  refine ⟨U, dU.congr_deriv ?_⟩
  simp only [Int.cast_neg, Int.cast_one, weight, PowerExtension.real]
  rw [show (-1/2 : ℝ) = -(1/2) by ring, Real.rpow_neg hQ.le, ← Real.sqrt_eq_rpow]
  ring

end OSR.RubiExtension.Logarithms
