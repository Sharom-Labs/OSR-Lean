module

public import OSR.RubiExtension.Chapter03.Section03_04.QuadraticChartDomains
public import OSR.RubiExtension.Chapter03.Section03_04.ExteriorQuadraticComplex
import OSR.Toolkit.ComplexSquareRoots
import Mathlib.Tactic.FieldSimp

@[expose] public noncomputable section

/-! # Complex coverage at the two nondegenerate half-power bases -/

namespace OSR.RubiExtension.Logarithms

open OSR.FractionalPower

private theorem sqrt_sq (z : ℂ) : (ComplexFunctions.sqrt z)^2 = z :=
  Complex.cpow_nat_inv_pow z (n := 2) (by decide)

/-- The sign choices in the even base are available at every regular source
point. Both constants stay fixed on the neighborhood in the conclusion. -/
theorem even_complex_chart_covers
    (a b c d f g p x : ℂ) (hf : f ≠ 0) (hg : g ≠ 0)
    (hQ : quadratic f g x ∈ Complex.slitPlane)
    (hD : PowerExtension.complex.powDefined (d*quadratic f g x) p)
    (hW : logArgument PowerExtension.complex c d f g p x ∈ Complex.slitPlane) :
    ∃ r v : ℂ, r^2 = f ∧ v^2 = g ∧
      let S := fun t => ComplexFunctions.sqrt (quadratic f g t)
      let A := fun t => Complex.log ((S t+v*t)/r)
      let Z := fun t => -((S t-v*t)/r)^2
      let L := logFactor PowerExtension.complex Complex.log a b c d f g p
      HasDerivAt (fun t => (A t*(L t-2*(b*p)*Complex.log (1-Z t))-(b*p)*(A t)^2+
        b*p*Heads.complexPolyLog 2 (Z t))/v) (L x/S x) x := by
  let r₀ := ComplexFunctions.sqrt f
  let v₀ := ComplexFunctions.sqrt g
  let s := ComplexFunctions.sqrt (quadratic f g x)
  have hR : r₀^2 = f := sqrt_sq f
  have hV : v₀^2 = g := sqrt_sq g
  have hS : s^2 = r₀^2+v₀^2*x^2 := by rw [hR,hV,sqrt_sq]; rfl
  have hr₀ := (OSR.Toolkit.complex_sqrt_eq_zero f).not.2 hf
  have hs := (OSR.Toolkit.complex_sqrt_eq_zero _).not.2 (Complex.slitPlane_ne_zero hQ)
  obtain ⟨r,v,hr,hv,ht,hz⟩ := euler_chart_signs hs hr₀ hS
  rw [hR] at hr
  rw [hV] at hv
  have hr0 : r ≠ 0 := by intro he; exact hf (by simpa [he] using hr.symm)
  have hv0 : v ≠ 0 := by intro he; exact hg (by simpa [he] using hv.symm)
  have h := rubiExtension03_04EulerBase_holds_complex a b c d r v p x hr0 hv0
    (by rwa [hr,hv]) (by rwa [hr,hv]) (by rwa [hr,hv])
  dsimp only at h
  rw [hr,hv] at h
  exact ⟨r,v,hr,hv,h ht hz⟩

/-- The reciprocal base chooses a root sign and then an inverse-tangent chart.
The only zero removed in addition to the square-root/log domains is the
written monomial pole. -/
theorem reciprocal_complex_chart_covers
    (a b c d f g p x : ℂ) (hf : f ≠ 0) (hg : g ≠ 0) (hx : x ≠ 0)
    (hQ : quadratic f g x ∈ Complex.slitPlane)
    (hD : PowerExtension.complex.powDefined (d*quadratic f g x) p)
    (hW : logArgument PowerExtension.complex c d f g p x ∈ Complex.slitPlane) :
    ∃ (r : ℂ) (recip : Bool), r^2 = f ∧
      let S := fun t => ComplexFunctions.sqrt (quadratic f g t)
      let Y := fun t => S t/r
      let A := fun t => ComplexFunctions.arctanh (if recip then (Y t)⁻¹ else Y t)
      let L := logFactor PowerExtension.complex Complex.log a b c d f g p
      HasDerivAt (fun t => (-(L t-2*b*p*Complex.log (Y t))*A t-b*p*(
        Heads.complexPolyLog 2 (1-Y t)+Complex.log (Y t)*Complex.log (1+Y t)+
          Heads.complexPolyLog 2 (-Y t)))/r) (L x/(x*S x)) x := by
  let r₀ := ComplexFunctions.sqrt f
  let s := ComplexFunctions.sqrt (quadratic f g x)
  have hR : r₀^2 = f := sqrt_sq f
  have hs := (OSR.Toolkit.complex_sqrt_eq_zero _).not.2 (Complex.slitPlane_ne_zero hQ)
  have hr₀ := (OSR.Toolkit.complex_sqrt_eq_zero f).not.2 hf
  have exists_r : ∃ r : ℂ, r^2 = f ∧ s/r ∈ Complex.slitPlane := by
    rcases slit_or_neg (div_ne_zero hs hr₀) with hh | hh
    · exact ⟨r₀,hR,hh⟩
    · exact ⟨-r₀, (neg_sq r₀).trans hR, by rwa [div_neg]⟩
  obtain ⟨r,hr,hy⟩ := exists_r
  have hr0 : r ≠ 0 := by intro he; exact hf (by simpa [he] using hr.symm)
  have hy0 := Complex.slitPlane_ne_zero hy
  have hy₂ : (s/r)^2 ≠ 1 := by
    intro he
    rw [div_pow, hr, sqrt_sq] at he
    have hh := (div_eq_iff hf).1 he
    unfold quadratic at hh
    rw [one_mul, add_eq_left] at hh
    exact mul_ne_zero hg (pow_ne_zero 2 hx) hh
  have hyp : s/r ≠ 1 := fun he => hy₂ (by rw [he,one_pow])
  have hym : s/r ≠ -1 := fun he => hy₂ (by rw [he,neg_sq,one_pow])
  obtain ⟨recip,ha⟩ := arctanh_chart_exists hy0 hyp hym
  have h := rubiExtension03_04ArctanhBase_holds_complex a b c d r g p x recip hr0 hg hx
    (by rwa [hr]) (by rwa [hr]) (by rwa [hr])
  dsimp only at h
  rw [hr] at h
  exact ⟨r,recip,hr,h hy ha⟩

end OSR.RubiExtension.Logarithms
