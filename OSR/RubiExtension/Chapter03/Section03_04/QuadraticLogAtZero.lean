module

public import OSR.RubiExtension.Chapter03.Section03_04.AlignedQuadratic
import OSR.RubiExtension.Chapter03.Section03_04.LogAffineAtZero

@[expose] public noncomputable section

/-! # The origin pole for a quadratic logarithm

Release §3.4 substitutes the square. These statements expose the resulting
primitive in the source variable, including the direct chart of the affine
child when the released complementary chart would put its log on the cut.
-/

namespace OSR.RubiExtension.Logarithms

open OSR.FractionalPower

/-- The direct affine pole formula pulled back along the square, over ℝ. -/
theorem quadratic_log_at_zero_direct_real (a b c f g p x : ℝ)
    (hf : f ≠ 0) (hg : g ≠ 0) (hx : x ≠ 0) (hz : -g*x^2/f < 1)
    (hQ : PowerExtension.real.powDefined (quadratic f g x) p)
    (hW : 0 < c * PowerExtension.real.pow (quadratic f g x) p) :
    let L := fun t => a+b*Real.log (c * PowerExtension.real.pow (quadratic f g t) p)
    let z := fun t => -g*t^2/f
    HasDerivAt (fun t => ((L t-b*p*Real.log (1-z t))*Real.log (t^2)-
      b*p*Heads.realPolyLog 2 (z t))/2) (L x/x) x := by
  dsimp only
  have hp : x^2 ≠ 0 := pow_ne_zero _ hx
  have d := rubiExtension03_04AffineLogAtZero_holds_real a b c f g p (x^2) hf hg hp hz hQ hW
  dsimp only at d
  have dx : HasDerivAt (fun t => t^2) (2*x) x := by
    exact ((hasDerivAt_id' x).pow 2).congr_deriv (by ring)
  have h := (d.comp (h := fun t => t^2) x dx).div_const 2
  refine h.congr_deriv ?_
  simp only [affineLog, affineLogArg, quadratic, id_eq, pow_one]
  field_simp [hx]

/-- The effective complementary chart of the released residual, over ℝ. -/
theorem quadratic_log_at_zero_released_real (a b c f g p x : ℝ)
    (hf : f ≠ 0) (hg : g ≠ 0) (hx : x ≠ 0) (hz : 0 < -g*x^2/f)
    (hQ : PowerExtension.real.powDefined (quadratic f g x) p)
    (hW : 0 < c * PowerExtension.real.pow (quadratic f g x) p) :
    let L := fun t => a+b*Real.log (c * PowerExtension.real.pow (quadratic f g t) p)
    let z := fun t => -g*t^2/f
    HasDerivAt (fun t => (L t*Real.log (z t)+b*p*Heads.realPolyLog 2 (1-z t))/2) (L x/x) x := by
  dsimp only
  have hp : x^2 ≠ 0 := pow_ne_zero _ hx
  have d := released_affine_log_at_zero_real a b c f g p (x^2) hf hg hp hz hQ hW
  dsimp only at d
  have dx : HasDerivAt (fun t => t^2) (2*x) x := by
    exact ((hasDerivAt_id' x).pow 2).congr_deriv (by ring)
  have h := (d.comp (h := fun t => t^2) x dx).div_const 2
  refine h.congr_deriv ?_
  simp only [affineLog, affineLogArg, quadratic, id_eq, pow_one]
  field_simp [hx]

/-- Use the released result when its log is regular; all other ordinary
real points use the direct chart. No sign condition is imposed on `x`. -/
theorem quadratic_log_at_zero_covers_real (a b c f g p x : ℝ)
    (hf : f ≠ 0) (hg : g ≠ 0) (hx : x ≠ 0)
    (hQ : PowerExtension.real.powDefined (quadratic f g x) p)
    (hW : 0 < c * PowerExtension.real.pow (quadratic f g x) p) :
    ∃ U, HasDerivAt U ((a+b*Real.log (c * PowerExtension.real.pow (quadratic f g x) p))/x) x := by
  by_cases hz : 0 < -g*x^2/f
  · exact ⟨_, quadratic_log_at_zero_released_real a b c f g p x hf hg hx hz hQ hW⟩
  · exact ⟨_, quadratic_log_at_zero_direct_real a b c f g p x hf hg hx
      ((le_of_not_gt hz).trans_lt zero_lt_one) hQ hW⟩

/-- The square remains inside the original-variable logarithm. Its slit
condition is separate from the slit of the written source logarithm. -/
theorem quadratic_log_at_zero_direct_complex (a b c f g p x : ℂ)
    (hf : f ≠ 0) (hg : g ≠ 0) (hx : x^2 ∈ Complex.slitPlane) (hz : -g*x^2/f ∈ Heads.polyLogPlane)
    (hQ : PowerExtension.complex.powDefined (quadratic f g x) p)
    (hW : c * PowerExtension.complex.pow (quadratic f g x) p ∈ Complex.slitPlane) :
    let L := fun t => a+b*Complex.log (c * PowerExtension.complex.pow (quadratic f g t) p)
    let z := fun t => -g*t^2/f
    HasDerivAt (fun t => ((L t-b*p*Complex.log (1-z t))*Complex.log (t^2)-
      b*p*Heads.complexPolyLog 2 (z t))/2) (L x/x) x := by
  dsimp only
  have hn : x ≠ 0 := by
    intro he
    exact Complex.slitPlane_ne_zero hx (by simp [he])
  have d := rubiExtension03_04AffineLogAtZero_holds_complex a b c f g p (x^2) hf hg hx hz hQ hW
  dsimp only at d
  have dx : HasDerivAt (fun t => t^2) (2*x) x := by
    exact ((hasDerivAt_id' x).pow 2).congr_deriv (by ring)
  have h := (d.comp (h := fun t => t^2) x dx).div_const 2
  refine h.congr_deriv ?_
  simp only [affineLog, affineLogArg, quadratic, id_eq, pow_one]
  field_simp [hn]

/-- The complex pullback of the released complementary formula does not
require `x^2` to be off the slit unless the released log argument demands it. -/
theorem quadratic_log_at_zero_released_complex (a b c f g p x : ℂ)
    (hf : f ≠ 0) (hg : g ≠ 0) (hx : x ≠ 0) (hz : -g*x^2/f ∈ Complex.slitPlane)
    (hQ : PowerExtension.complex.powDefined (quadratic f g x) p)
    (hW : c * PowerExtension.complex.pow (quadratic f g x) p ∈ Complex.slitPlane) :
    let L := fun t => a+b*Complex.log (c * PowerExtension.complex.pow (quadratic f g t) p)
    let z := fun t => -g*t^2/f
    HasDerivAt (fun t => (L t*Complex.log (z t)+b*p*Heads.complexPolyLog 2 (1-z t))/2) (L x/x) x := by
  dsimp only
  have d := released_affine_log_at_zero_complex a b c f g p (x^2) hf hg (pow_ne_zero _ hx) hz hQ hW
  dsimp only at d
  have dx : HasDerivAt (fun t => t^2) (2*x) x := by
    exact ((hasDerivAt_id' x).pow 2).congr_deriv (by ring)
  have h := (d.comp (h := fun t => t^2) x dx).div_const 2
  refine h.congr_deriv ?_
  simp only [affineLog, affineLogArg, quadratic, id_eq, pow_one]
  field_simp [hx]

end OSR.RubiExtension.Logarithms
