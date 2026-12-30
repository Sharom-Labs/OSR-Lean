module

public import OSR.RubiExtension.Chapter03.Section03_04.AlignedQuadratic
import OSR.Toolkit.UniqueSquareRoots
import OSR.FractionalPower.InverseFunctions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

@[expose] public noncomputable section

/-! # The inverse hyperbolic sine form of the even quadratic base -/

namespace OSR.RubiExtension.Logarithms

open OSR.Calculus OSR.FractionalPower Filter Topology

/-- The Euler base written with `ArcSinh` once its normalized square root is
on the same branch as the root of the integrand. -/
theorem rubiExtension03_04ArcsinhBase_holds_complex
    (a b c d r v p x : ℂ) (hr : r ≠ 0) (hv : v ≠ 0)
    (hQ : quadratic (r^2) (v^2) x ∈ Complex.slitPlane)
    (hD : PowerExtension.complex.powDefined (d * quadratic (r^2) (v^2) x) p)
    (hW : logArgument PowerExtension.complex c d (r^2) (v^2) p x ∈ Complex.slitPlane) :
  let S := fun t => ComplexFunctions.sqrt (quadratic (r^2) (v^2) t)
  let A := fun t => ComplexFunctions.arcsinh (v/r*t)
  let Z := fun t => -Complex.exp (-2*A t)
  let L := logFactor PowerExtension.complex Complex.log a b c d (r^2) (v^2) p
  0 < (S x/r).re → (S x+v*x)/r ∈ Complex.slitPlane → Z x ∈ Heads.polyLogPlane →
  HasDerivAt (fun t => (A t*(L t-2*(b*p)*Complex.log (1-Z t)) - (b*p)*(A t)^2 +
    b*p*Heads.complexPolyLog 2 (Z t))/v) (L x/S x) x := by
  dsimp only
  intro hpos ht hz
  let Q := quadratic (r^2) (v^2)
  let S := fun t => ComplexFunctions.sqrt (Q t)
  let T := fun t => (S t+v*t)/r
  let U := fun t => (S t-v*t)/r
  let A := fun t => ComplexFunctions.arcsinh (v/r*t)
  let Z := fun t => -Complex.exp (-2*A t)
  let L := logFactor PowerExtension.complex Complex.log a b c d (r^2) (v^2) p
  have dQ : Continuous Q := by unfold Q quadratic; fun_prop
  have nQ : ∀ᶠ t in 𝓝 x, Q t ∈ Complex.slitPlane :=
    dQ.continuousAt (Complex.isOpen_slitPlane.mem_nhds hQ)
  have hd (t : ℂ) (h : Q t ∈ Complex.slitPlane) : FieldInterpretation.complex.rootDefined (Q t) 2 :=
    ⟨(intValue?_eq_some_iff _ _).2 (by norm_num), .inl h⟩
  have dS : ContinuousAt S x :=
    (InverseFunctionDerivativeLaws.complex.root _ (hd x hQ) (Complex.slitPlane_ne_zero hQ)).continuousAt.comp dQ.continuousAt
  have dn : ContinuousAt (fun t => (S t/r).re) x := Complex.continuous_re.continuousAt.comp (dS.div_const r)
  have hn : ∀ᶠ t in 𝓝 x, 0 < (S t/r).re := dn (Ioi_mem_nhds hpos)
  have e : ∀ᶠ t in 𝓝 x, A t = Complex.log (T t) ∧ Z t = -(U t)^2 := by
    filter_upwards [nQ,hn] with t hqt hnt
    have hs : (S t)^2 = r^2+v^2*t^2 := InverseFunctionDerivativeLaws.complex.root_sq _ (hd t hqt)
    have es : ComplexFunctions.sqrt ((v/r*t)^2+1) = S t/r := by
      apply OSR.Toolkit.complex_sqrt_unique hnt
      rw [div_pow, hs]; field_simp; ring
    have ea : A t = Complex.log (T t) := by
      dsimp [A, ComplexFunctions.arcsinh]; rw [es]; congr 1; dsimp [T]; ring
    have hcheck : T t*U t = 1 := by dsimp [T,U]; field_simp; linear_combination hs
    have ht0 : T t ≠ 0 := by intro he; simp [he] at hcheck
    have heq : (T t)⁻¹ = U t := by field_simp; linear_combination -hcheck
    refine ⟨ea, ?_⟩
    change -Complex.exp (-2*A t) = _
    rw [show -2*A t = -A t + -A t by ring, ea, Complex.exp_add, Complex.exp_neg, Complex.exp_log ht0, heq]
    ring
  have hz' : -(U x)^2 ∈ Heads.polyLogPlane := (e.self_of_nhds.2 : Z x = -(U x)^2) ▸ hz
  have h := rubiExtension03_04EulerBase_holds_complex a b c d r v p x hr hv hQ hD hW ht hz'
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [e] with t he
  change (A t*(L t-2*(b*p)*Complex.log (1-Z t)) - (b*p)*(A t)^2 +
    b*p*Heads.complexPolyLog 2 (Z t))/v = _
  rw [he.1, he.2]

/-- A positive constant term makes the normalized square root agree with the
principal root everywhere the source square root is holomorphic. It also keeps
both the Euler logarithm and the dilogarithm off their cuts. -/
theorem arcsinh_arguments_positive_constant {r : ℝ} (hr : 0 < r) {v x : ℂ}
    (hQ : quadratic (r^2 : ℂ) (v^2) x ∈ Complex.slitPlane) :
    let S := ComplexFunctions.sqrt (quadratic (r^2 : ℂ) (v^2) x)
    let T := (S+v*x)/(r : ℂ)
    let U := (S-v*x)/(r : ℂ)
    0 < (S/(r : ℂ)).re ∧ T ∈ Complex.slitPlane ∧ -(U^2) ∈ Heads.polyLogPlane := by
  dsimp only
  let Q := quadratic (r^2 : ℂ) (v^2) x
  let S := ComplexFunctions.sqrt Q
  let T := (S+v*x)/(r : ℂ)
  let U := (S-v*x)/(r : ℂ)
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  have hs : S^2 = Q := InverseFunctionDerivativeLaws.complex.root_sq _
    ⟨(intValue?_eq_some_iff _ _).2 (by norm_num), .inl hQ⟩
  have hsr : 0 < (S/(r : ℂ)).re := by
    rw [Complex.div_ofReal_re]; exact div_pos (OSR.Toolkit.complex_sqrt_re_pos hQ) hr
  have htu : T*U = 1 := by
    dsimp [T,U]; field_simp
    have hs' : S^2 = (r : ℂ)^2 + v^2*x^2 := hs
    linear_combination hs'
  have ht : T ≠ 0 := by intro he; simp [he] at htu
  have he : T⁻¹ = U := by field_simp; linear_combination -htu
  have hre : 0 < T.re + U.re := by
    rw [← Complex.add_re, show T+U = 2*(S/(r : ℂ)) by dsimp [T,U]; ring,
      Complex.mul_re]
    change 0 < (2:ℝ)*(S/(r : ℂ)).re - 0*(S/(r : ℂ)).im
    linarith
  have htr : 0 < T.re := by
    by_contra! h
    rw [← he, Complex.inv_re] at hre
    linarith [div_nonpos_of_nonpos_of_nonneg h (Complex.normSq_nonneg T)]
  have hur : 0 < U.re := by
    rw [← he, Complex.inv_re]; exact div_pos htr (Complex.normSq_pos.2 ht)
  refine ⟨hsr, .inl htr, ?_⟩
  rcases eq_or_ne U.im 0 with h | h
  · exact .inr (by rw [Complex.neg_re, pow_two, Complex.mul_re, h]; nlinarith)
  · refine .inl ?_
    change (-(U^2)).im ≠ 0
    rw [Complex.neg_im, pow_two, Complex.mul_im]
    have h1 := mul_ne_zero hur.ne' h
    rw [mul_comm U.im U.re, ← two_mul]
    exact neg_ne_zero.2 (mul_ne_zero (by norm_num) h1)

/-- Over a positive constant term the ArcSinh form has no extra result-only cut. -/
theorem rubiExtension03_04ArcsinhBasePositive_holds_complex
    (a b c d p x : ℂ) (r : ℝ) (v : ℂ) (hr : 0 < r) (hv : v ≠ 0)
    (hQ : quadratic (r^2 : ℂ) (v^2) x ∈ Complex.slitPlane)
    (hD : PowerExtension.complex.powDefined (d * quadratic (r^2 : ℂ) (v^2) x) p)
    (hW : logArgument PowerExtension.complex c d (r^2 : ℂ) (v^2) p x ∈ Complex.slitPlane) :
  let S := fun t => ComplexFunctions.sqrt (quadratic (r^2 : ℂ) (v^2) t)
  let A := fun t => ComplexFunctions.arcsinh (v/(r : ℂ)*t)
  let Z := fun t => -Complex.exp (-2*A t)
  let L := logFactor PowerExtension.complex Complex.log a b c d (r^2 : ℂ) (v^2) p
  HasDerivAt (fun t => (A t*(L t-2*(b*p)*Complex.log (1-Z t)) - (b*p)*(A t)^2 +
    b*p*Heads.complexPolyLog 2 (Z t))/v) (L x/S x) x := by
  dsimp only
  let S := ComplexFunctions.sqrt (quadratic (r^2 : ℂ) (v^2) x)
  let T := (S+v*x)/(r : ℂ)
  let U := (S-v*x)/(r : ℂ)
  let A := ComplexFunctions.arcsinh (v/(r : ℂ)*x)
  obtain ⟨hp,ht,hz⟩ := arcsinh_arguments_positive_constant hr hQ
  change 0 < (S/(r : ℂ)).re at hp
  change T ∈ Complex.slitPlane at ht
  change -(U^2) ∈ Heads.polyLogPlane at hz
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  have hs : S^2 = (r : ℂ)^2+v^2*x^2 := InverseFunctionDerivativeLaws.complex.root_sq _
    ⟨(intValue?_eq_some_iff _ _).2 (by norm_num), .inl hQ⟩
  have es : ComplexFunctions.sqrt ((v/(r : ℂ)*x)^2+1) = S/(r : ℂ) := by
    apply OSR.Toolkit.complex_sqrt_unique hp
    rw [div_pow, hs]; field_simp; ring
  have ea : A = Complex.log T := by
    dsimp [A, ComplexFunctions.arcsinh]; rw [es]; congr 1; dsimp [T]; ring
  have htu : T*U = 1 := by dsimp [T,U]; field_simp; linear_combination hs
  have ht0 := Complex.slitPlane_ne_zero ht
  have he : T⁻¹ = U := by field_simp; linear_combination -htu
  have ez : -Complex.exp (-2*A) = -(U^2) := by
    rw [show -2*A = -A + -A by ring, ea, Complex.exp_add, Complex.exp_neg, Complex.exp_log ht0, he]
    ring
  exact rubiExtension03_04ArcsinhBase_holds_complex a b c d r v p x hrc hv hQ hD hW hp ht (by change -Complex.exp (-2*A) ∈ Heads.polyLogPlane; rwa [ez])

end OSR.RubiExtension.Logarithms
