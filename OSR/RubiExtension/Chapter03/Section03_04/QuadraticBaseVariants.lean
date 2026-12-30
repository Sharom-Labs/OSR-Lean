module

public import OSR.RubiExtension.Chapter03.Section03_04.AlignedQuadratic
import OSR.RubiExtension.Chapter03.Section03_04.ExteriorQuadratic
import OSR.RubiExtension.Chapter03.Section03_04.QuadraticArcsinh
import OSR.Toolkit.ComplexSquareRoots
import OSR.Toolkit.UniqueSquareRoots

@[expose] public noncomputable section

/-! # Inverse-hyperbolic base rules in the original variable

These specializations fix the principal constant square roots, as the
written rules do, instead of quantifying over a chart rotation. -/

namespace OSR.RubiExtension.Logarithms

open OSR.FractionalPower

theorem rubiExtension03_04ArcsinhBasePositiveQuadratic_holds_complex
    (a b c d p x : ℂ) (f g : ℝ) (hf : 0 < f) (hg : 0 < g)
    (hQ : quadratic (f : ℂ) (g : ℂ) x ∈ Complex.slitPlane)
    (hD : PowerExtension.complex.powDefined (d*quadratic (f : ℂ) (g : ℂ) x) p)
    (hW : logArgument PowerExtension.complex c d (f : ℂ) (g : ℂ) p x ∈ Complex.slitPlane) :
  let A := fun t => ComplexFunctions.arcsinh (ComplexFunctions.sqrt g / ComplexFunctions.sqrt f*t)
  let Z := fun t => -Complex.exp (-2*A t)
  let L := logFactor PowerExtension.complex Complex.log a b c d f g p
  HasDerivAt (fun t => (A t*(L t-2*(b*p)*Complex.log (1-Z t))-(b*p)*(A t)^2 +
    b*p*Heads.complexPolyLog 2 (Z t))/ComplexFunctions.sqrt g)
    (L x/ComplexFunctions.sqrt (quadratic (f : ℂ) (g : ℂ) x)) x := by
  dsimp only
  rw [OSR.Toolkit.complex_sqrt_ofReal hf.le, OSR.Toolkit.complex_sqrt_ofReal hg.le]
  let r := Real.sqrt f
  let v := Real.sqrt g
  have ef : (r : ℂ)^2 = (f : ℂ) := by exact_mod_cast Real.sq_sqrt hf.le
  have eg : (v : ℂ)^2 = (g : ℂ) := by exact_mod_cast Real.sq_sqrt hg.le
  have h := rubi_extension_03_04_arcsinh_base_positive_holds_complex a b c d p x r v
    (Real.sqrt_pos.2 hf) (Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hg).ne')
    (by rwa [ef,eg]) (by rwa [ef,eg]) (by rwa [ef,eg])
  rwa [ef,eg] at h

/-- Both reciprocal-base rules with positive real constant term. The chart
selector is fixed; on the complexes its written inverse tangent must be off
its cut, unlike the real specialization where the sign of `g` suffices. -/
theorem rubi_extension_03_04_arctanh_base_positive_quadratic_holds_complex
    (a b c d g p x : ℂ) (f : ℝ) (recip : Bool) (hf : 0 < f) (hg : g ≠ 0) (hx : x ≠ 0)
    (hQ : quadratic (f : ℂ) g x ∈ Complex.slitPlane)
    (hD : PowerExtension.complex.powDefined (d*quadratic (f : ℂ) g x) p)
    (hW : logArgument PowerExtension.complex c d (f : ℂ) g p x ∈ Complex.slitPlane) :
  let Y := fun t => ComplexFunctions.sqrt (quadratic (f : ℂ) g t)/ComplexFunctions.sqrt f
  let w := fun t => if recip then (Y t)⁻¹ else Y t
  let A := fun t => ComplexFunctions.arctanh (w t)
  let L := logFactor PowerExtension.complex Complex.log a b c d f g p
  FieldInterpretation.complex.fnDefined .arctanh (w x) →
  HasDerivAt (fun t => (-(L t-2*b*p*Complex.log (Y t))*A t - b*p*(
    Heads.complexPolyLog 2 (1-Y t) + Complex.log (Y t)*Complex.log (1+Y t) +
      Heads.complexPolyLog 2 (-Y t)))/ComplexFunctions.sqrt f)
    (L x/(x*ComplexFunctions.sqrt (quadratic (f : ℂ) g x))) x := by
  dsimp only
  rw [OSR.Toolkit.complex_sqrt_ofReal hf.le]
  intro hA
  let r := Real.sqrt f
  have hr := Real.sqrt_pos.2 hf
  have ef : (r : ℂ)^2 = (f : ℂ) := by exact_mod_cast Real.sq_sqrt hf.le
  have h := rubi_extension_03_04_arctanh_base_holds_complex a b c d r g p x recip
    (Complex.ofReal_ne_zero.2 hr.ne') hg hx (by rwa [ef]) (by rwa [ef]) (by rwa [ef])
  dsimp only at h
  rw [ef] at h
  refine h (.inl ?_) hA
  rw [Complex.div_ofReal_re]
  exact div_pos (OSR.Toolkit.complex_sqrt_re_pos hQ) hr

/-- The coefficient under `Sqrt[g]` need not be positive on the complex
branch. In particular this gives the complex rule for the inner intervals. -/
theorem rubi_extension_03_04_arcsinh_base_complex_quadratic_holds_complex
    (a b c d g p x : ℂ) (f : ℝ) (hf : 0 < f) (hg : g ≠ 0)
    (hQ : quadratic (f : ℂ) g x ∈ Complex.slitPlane)
    (hD : PowerExtension.complex.powDefined (d*quadratic (f : ℂ) g x) p)
    (hW : logArgument PowerExtension.complex c d (f : ℂ) g p x ∈ Complex.slitPlane) :
  let A := fun t => ComplexFunctions.arcsinh (ComplexFunctions.sqrt g / ComplexFunctions.sqrt f*t)
  let Z := fun t => -Complex.exp (-2*A t)
  let L := logFactor PowerExtension.complex Complex.log a b c d f g p
  HasDerivAt (fun t => (A t*(L t-2*(b*p)*Complex.log (1-Z t))-(b*p)*(A t)^2 +
    b*p*Heads.complexPolyLog 2 (Z t))/ComplexFunctions.sqrt g)
    (L x/ComplexFunctions.sqrt (quadratic (f : ℂ) g x)) x := by
  dsimp only
  rw [OSR.Toolkit.complex_sqrt_ofReal hf.le]
  let r := Real.sqrt f
  let v := ComplexFunctions.sqrt g
  have ef : (r : ℂ)^2 = (f : ℂ) := by exact_mod_cast Real.sq_sqrt hf.le
  have eg : v^2 = g := Complex.cpow_nat_inv_pow g (n := 2) (by decide)
  have hv : v ≠ 0 := by intro e; exact hg (by simpa [e] using eg.symm)
  have h := rubi_extension_03_04_arcsinh_base_positive_holds_complex a b c d p x r v
    (Real.sqrt_pos.2 hf) hv (by rwa [ef,eg]) (by rwa [ef,eg]) (by rwa [ef,eg])
  rwa [ef,eg] at h

open Filter Topology in
/-- One real exterior rule, with the written prefactor selecting the sign on
both components. The sign is not differentiated across the excluded gap. -/
theorem rubi_extension_03_04_exterior_arcsinh_quadratic_holds_real
    (a b c d f g p x : ℝ) (hf : f < 0) (hg : 0 < g)
    (hQ : 0 < quadratic f g x)
    (hD : PowerExtension.real.powDefined (d*quadratic f g x) p)
    (hW : 0 < logArgument PowerExtension.real c d f g p x) :
  let A := fun t => Real.arsinh (Real.sqrt (quadratic f g t)/Real.sqrt (-f))
  let Z := fun t => Real.exp (-2*A t)
  let L := logFactor PowerExtension.real Real.log a b c d f g p
  HasDerivAt (fun t => t/Real.sqrt (g*t^2) * (A t*(L t-2*(b*p)*Real.log (1-Z t))-
    (b*p)*(A t)^2+b*p*Heads.realPolyLog 2 (Z t))) (L x/Real.sqrt (quadratic f g x)) x := by
  dsimp only
  let r := Real.sqrt (-f)
  have hr : 0 < r := Real.sqrt_pos.2 (neg_pos.2 hf)
  have ef : -(r^2) = f := by dsimp [r]; rw [Real.sq_sqrt (by linarith), neg_neg]
  have hx : x ≠ 0 := by intro e; simp [quadratic, e] at hQ; linarith
  let v := if 0 < x then Real.sqrt g else -Real.sqrt g
  have hvg : v^2 = g := by dsimp [v]; split <;> simp [Real.sq_sqrt hg.le]
  have hvx : 0 < v*x := by
    by_cases h : 0 < x
    · simpa [v,h] using mul_pos (Real.sqrt_pos.2 hg) h
    · simpa [v,h] using mul_pos_of_neg_of_neg (neg_neg_of_pos (Real.sqrt_pos.2 hg))
        (lt_of_le_of_ne (le_of_not_gt h) hx)
  have h := rubiExtension03_04ExteriorArcsinhBase_holds_real a b c d r v p x hr hvx
    (by rwa [ef,hvg]) (by rwa [ef,hvg]) (by rwa [ef,hvg])
  dsimp only at h
  rw [ef,hvg] at h
  refine h.congr_of_eventuallyEq ?_
  have hn : ∀ᶠ t in 𝓝 x, 0 < v*t :=
    (continuous_const.mul continuous_id).continuousAt (Ioi_mem_nhds hvx)
  filter_upwards [hn] with t ht
  have he : Real.sqrt (g*t^2) = v*t := by rw [← hvg, ← mul_pow, Real.sqrt_sq ht.le]
  rw [he, show t / (v*t) = v⁻¹ by field_simp [right_ne_zero_of_mul ht.ne']]
  rw [div_eq_mul_inv, mul_comm]
  rfl

end OSR.RubiExtension.Logarithms
