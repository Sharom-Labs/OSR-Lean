module

public import OSR.RubiExtension.Chapter03.Section03_04.AlignedQuadratic
import OSR.RubiExtension.Chapter03.Section03_04.QuadraticArcsinh
import OSR.Toolkit.ComplexSquareRoots

@[expose] public noncomputable section

/-! # The two opposite inverse-sine phases written with `ArcSinh` -/

namespace OSR.RubiExtension.Logarithms

open OSR.FractionalPower

/-- Opposite imaginary roots give conjugate summands for real source data.
Their half-sum also differentiates on the complex source domain; neither
summand introduces a new cut there. -/
theorem rubiExtension03_04CircularArcsinhPair_holds_complex
    (a b c d p x : ℂ) (f g : ℝ) (hf : 0 < f) (hg : g < 0)
    (hQ : quadratic (f : ℂ) (g : ℂ) x ∈ Complex.slitPlane)
    (hD : PowerExtension.complex.powDefined (d*quadratic (f : ℂ) (g : ℂ) x) p)
    (hW : logArgument PowerExtension.complex c d f g p x ∈ Complex.slitPlane) :
    let r := ComplexFunctions.sqrt (f : ℂ)
    let v := Complex.I*ComplexFunctions.sqrt (-(g : ℂ))
    let L := logFactor PowerExtension.complex Complex.log a b c d f g p
    let A := fun k t => ComplexFunctions.arcsinh (k/r*t)
    let Z := fun k t => -Complex.exp (-2*A k t)
    let F := fun k t => (A k t*(L t-2*(b*p)*Complex.log (1-Z k t))-(b*p)*(A k t)^2+
      b*p*Heads.complexPolyLog 2 (Z k t))/k
    HasDerivAt (fun t => (F v t+F (-v) t)/2)
      (L x/ComplexFunctions.sqrt (quadratic (f : ℂ) (g : ℂ) x)) x := by
  dsimp only
  rw [OSR.Toolkit.complex_sqrt_ofReal hf.le]
  let r := Real.sqrt f
  let v := Complex.I*ComplexFunctions.sqrt (-(g : ℂ))
  have hr : (r : ℂ)^2 = (f : ℂ) := by exact_mod_cast Real.sq_sqrt hf.le
  have hv : v^2 = (g : ℂ) := by
    unfold v
    have hs : (ComplexFunctions.sqrt (-(g : ℂ)))^2 = -(g : ℂ) :=
      Complex.cpow_nat_inv_pow _ (n := 2) (by decide)
    rw [mul_pow, Complex.I_sq, hs]
    ring
  have hg0 : (g : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hg.ne
  have hv0 : v ≠ 0 := by intro he; apply hg0; rw [← hv, he, zero_pow (by decide)]
  have chart (k : ℂ) (hk : k^2 = (g : ℂ)) (hk0 : k ≠ 0) :=
    rubi_extension_03_04_arcsinh_base_positive_holds_complex a b c d p x r k
      (Real.sqrt_pos.2 hf) hk0 (by rwa [hr,hk]) (by rwa [hr,hk]) (by rwa [hr,hk])
  have h₁ := chart v hv hv0
  have h₂ := chart (-v) ((neg_sq v).trans hv) (neg_ne_zero.2 hv0)
  dsimp only at h₁ h₂
  rw [hr,hv] at h₁
  rw [hr,neg_sq,hv] at h₂
  exact ((h₁.add h₂).div_const 2).congr_deriv (by ring)

/-- The written pair for the identical integrands in rows 52467 and 52481. -/
theorem worked_circular_pair_complex (x : ℂ) (hQ : 1-x^2 ∈ Complex.slitPlane) :
    let L := fun t : ℂ => Complex.log (1-t^2)
    let A := fun k t : ℂ => ComplexFunctions.arcsinh (k*t)
    let Z := fun k t => -Complex.exp (-2*A k t)
    let F := fun k t => (A k t*(L t-2*Complex.log (1-Z k t))-(A k t)^2+
      Heads.complexPolyLog 2 (Z k t))/k
    HasDerivAt (fun t => (F Complex.I t+F (-Complex.I) t)/2)
      (L x/ComplexFunctions.sqrt (1-x^2)) x := by
  have hQ' : quadratic (1 : ℂ) (-1) x ∈ Complex.slitPlane := by
    simpa [quadratic, sub_eq_add_neg] using hQ
  have hD : PowerExtension.complex.powDefined (1*quadratic (1 : ℂ) (-1) x) 1 :=
    .inl (by simpa using hQ')
  have hW : logArgument PowerExtension.complex 1 1 1 (-1) 1 x ∈ Complex.slitPlane := by
    simpa [logArgument, PowerExtension.complex] using hQ'
  have h := rubiExtension03_04CircularArcsinhPair_holds_complex 0 1 1 1 1 x 1 (-1)
    zero_lt_one (by norm_num) (by simpa using hQ') (by simpa using hD) (by simpa using hW)
  dsimp only at h ⊢
  simpa [logFactor, logArgument, PowerExtension.complex, quadratic,
    OSR.Toolkit.complex_sqrt_one, sub_eq_add_neg] using h

end OSR.RubiExtension.Logarithms
