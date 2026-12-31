module

public import OSR.RubiExtension.Chapter03.Section03_04.AlignedQuadratic
public import OSR.RubiExtension.Chapter03.Section03_04.QuadraticBaseVariants
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import OSR.FractionalPower.InverseFunctions
import OSR.Toolkit.ComplexSquareRoots
import OSR.Toolkit.UniqueSquareRoots

@[expose] public noncomputable section

/-! # The complex exterior chart

For negative real constant term, both `Sqrt[Q]` and `Sqrt[Q-f]` have
positive real part everywhere off the source root cut. This lets the
written coefficient `x/Sqrt[g x²]` select a locally constant root sign. -/

namespace OSR.RubiExtension.Logarithms

open OSR.Calculus OSR.FractionalPower Filter Topology

private theorem slit_add_pos {q : ℂ} {a : ℝ} (hq : q ∈ Complex.slitPlane) (ha : 0 < a) :
    q+(a : ℂ) ∈ Complex.slitPlane := by
  rcases hq with h | h
  · exact .inl (by simpa using add_pos h ha)
  · exact .inr (by simpa using h)

/-- Q4, `f<0`, on the whole complex source domain, with no extra cut on the
written `ArcSinh` or `PolyLog`. -/
theorem rubi_extension_03_04_exterior_arcsinh_quadratic_holds_complex
    (a b c d g p x : ℂ) (f : ℝ) (hf : f < 0)
    (hQ : quadratic (f : ℂ) g x ∈ Complex.slitPlane)
    (hD : PowerExtension.complex.powDefined (d*quadratic (f : ℂ) g x) p)
    (hW : logArgument PowerExtension.complex c d (f : ℂ) g p x ∈ Complex.slitPlane) :
  let A := fun t => ComplexFunctions.arcsinh (ComplexFunctions.sqrt (quadratic (f : ℂ) g t)/
    ComplexFunctions.sqrt (-(f : ℂ)))
  let Z := fun t => Complex.exp (-2*A t)
  let L := logFactor PowerExtension.complex Complex.log a b c d f g p
  HasDerivAt (fun t => t/ComplexFunctions.sqrt (g*t^2) *
    (A t*(L t-2*(b*p)*Complex.log (1-Z t))-(b*p)*(A t)^2+b*p*Heads.complexPolyLog 2 (Z t)))
    (L x/ComplexFunctions.sqrt (quadratic (f : ℂ) g x)) x := by
  dsimp only
  rw [← Complex.ofReal_neg, OSR.Toolkit.complex_sqrt_ofReal (neg_nonneg.2 hf.le)]
  let r := Real.sqrt (-f)
  have hr : 0 < r := Real.sqrt_pos.2 (neg_pos.2 hf)
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  have er : (r : ℂ)^2 = -(f : ℂ) := by exact_mod_cast Real.sq_sqrt (neg_nonneg.2 hf.le)
  let Q := quadratic (f : ℂ) g
  let S := fun t => ComplexFunctions.sqrt (Q t)
  let H := fun t : ℂ => ComplexFunctions.sqrt (g*t^2)
  let A := fun t => ComplexFunctions.arcsinh (S t/(r : ℂ))
  let Z := fun t => Complex.exp (-2*A t)
  let L := logFactor PowerExtension.complex Complex.log a b c d f g p
  have hs (q : ℂ) : (ComplexFunctions.sqrt q)^2 = q := Complex.cpow_nat_inv_pow q (n := 2) (by decide)
  have hG (t : ℂ) (ht : Q t ∈ Complex.slitPlane) : g*t^2 ∈ Complex.slitPlane := by
    have hp := slit_add_pos ht (neg_pos.2 hf)
    rw [Complex.ofReal_neg, show Q t + -(f : ℂ) = g*t^2 by unfold Q quadratic; ring] at hp
    exact hp
  have hGX := hG x hQ
  have hgx := Complex.slitPlane_ne_zero hGX
  have hx : x ≠ 0 := by intro e; simp [e] at hgx
  have hh : 0 < (H x).re := OSR.Toolkit.complex_sqrt_re_pos hGX
  have hsx : 0 < (S x).re := OSR.Toolkit.complex_sqrt_re_pos hQ
  let v := H x/x
  have hv : v ≠ 0 := div_ne_zero ((OSR.Toolkit.complex_sqrt_eq_zero _).not.2 hgx) hx
  have ev : v^2 = g := by dsimp [v,H]; rw [div_pow, hs]; field_simp
  have eh : H x = v*x := (div_mul_cancel₀ _ hx).symm
  have dQ : HasDerivAt Q (2*g*x) x := by
    unfold Q quadratic
    convert (((hasDerivAt_id' x).pow 2).const_mul g).const_add (f : ℂ) using 1
    ring
  have dr : FieldInterpretation.complex.rootDefined (Q x) 2 :=
    ⟨(intValue?_eq_some_iff _ _).2 (by norm_num), .inl hQ⟩
  have hS := (InverseFunctionDerivativeLaws.complex.root _ dr (Complex.slitPlane_ne_zero hQ)).comp x dQ
  have hq0 := Complex.slitPlane_ne_zero hQ
  have hS0 := (OSR.Toolkit.complex_sqrt_eq_zero _).not.2 hq0
  have hds : HasDerivAt S (g*x/S x) x := by
    apply hS.congr_deriv
    change (2:ℂ)⁻¹*(S x)⁻¹ * (2*g*x) = _
    ring
  have ec (t : ℂ) (ht : Q t ∈ Complex.slitPlane) :
      ComplexFunctions.sqrt ((S t/(r : ℂ))^2+1) = H t/(r : ℂ) := by
    apply OSR.Toolkit.complex_sqrt_unique
    · rw [Complex.div_ofReal_re]
      exact div_pos (OSR.Toolkit.complex_sqrt_re_pos (hG t ht)) hr
    · rw [div_pow, div_pow, hs, hs, er]
      change g*t^2 / -(f : ℂ) = (f+g*t^2) / -(f : ℂ) + 1
      field_simp [Complex.ofReal_ne_zero.2 hf.ne]; ring
  let T := fun t => (S t+H t)/(r : ℂ)
  let U := fun t => (H t-S t)/(r : ℂ)
  have eTU : T x*U x = 1 := by
    unfold T U; field_simp
    have hs' : (S x)^2 = (f : ℂ)+g*x^2 := hs _
    have hh' : (H x)^2 = g*x^2 := hs _
    linear_combination hh' - hs' - er
  have hT : 0 < (T x).re := by rw [Complex.div_ofReal_re, Complex.add_re]; positivity
  have hAn : FieldInterpretation.complex.fnDefined .arcsinh (S x/(r : ℂ)) := by
    change (S x/(r : ℂ))^2+1 ∈ Complex.slitPlane
    rw [← show (ComplexFunctions.sqrt ((S x/(r : ℂ))^2+1))^2 = _ from hs _, ec _ hQ]
    apply OSR.Toolkit.sq_mem_slitPlane_of_re_pos
    rw [Complex.div_ofReal_re]; exact div_pos hh hr
  have hA : HasDerivAt A (v*(S x)⁻¹) x := by
    apply ((InverseFunctionDerivativeLaws.complex.arcsinh _ hAn).comp x (hds.div_const (r : ℂ))).congr_deriv
    change (ComplexFunctions.sqrt (1+(S x/(r : ℂ))^2))⁻¹*(g*x/S x/(r : ℂ)) = _
    rw [add_comm 1, ec _ hQ, eh, ← ev]
    field_simp
  have hUa : (T x)⁻¹ = U x := by field_simp [left_ne_zero_of_mul_eq_one eTU]; linear_combination -eTU
  have hzE : Z x = (U x)^2 := by
    have eA : A x = Complex.log (T x) := by
      unfold A ComplexFunctions.arcsinh T; rw [ec _ hQ, add_div]
    change Complex.exp (-2*A x) = _
    rw [show -2*A x = -A x + -A x by ring, Complex.exp_add, Complex.exp_neg, eA,
      Complex.exp_log (left_ne_zero_of_mul_eq_one eTU), hUa]
    ring
  have hU : 0 < (U x).re := by
    rw [← hUa, Complex.inv_re]
    exact div_pos hT (Complex.normSq_pos.2 (left_ne_zero_of_mul_eq_one eTU))
  have hz : Z x ∈ Heads.polyLogPlane := by
    rw [hzE]
    by_cases hi : (U x).im = 0
    · refine .inr ?_
      have hej : (T x).im = 0 := by
        rw [← inv_inv (T x), hUa, Complex.inv_im, hi, neg_zero, zero_div]
      have hlt : (U x).re < 1 := by
        have he1 := congrArg Complex.re eTU
        rw [Complex.mul_re, hi, mul_zero, sub_zero, Complex.one_re] at he1
        have he2 : (T x).re - (U x).re = 2*(S x).re/r := by
          unfold T U; simp only [Complex.div_ofReal_re, Complex.add_re, Complex.sub_re]; ring
        have hd := div_pos (mul_pos (by norm_num : (0:ℝ)<2) hsx) hr
        rw [← he2] at hd
        by_contra! hU1
        have hbad := mul_lt_mul_of_pos_right (sub_pos.1 hd) hU
        nlinarith [mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 1) hU1]
      rw [pow_two, Complex.mul_re, hi, mul_zero, sub_zero]
      nlinarith
    · refine .inl ?_
      rw [pow_two, Complex.mul_im, mul_comm (U x).im, ← two_mul]
      exact mul_ne_zero (by norm_num) (mul_ne_zero hU.ne' hi)
  have hz0 : Z x ≠ 0 := Complex.exp_ne_zero _
  have dZ : HasDerivAt Z (-2*(v*(S x)⁻¹)*Z x) x := by
    apply ((Complex.hasDerivAt_exp (-2*A x)).comp x (hA.const_mul (-2))).congr_deriv
    unfold Z; ring
  have hj : 1-Z x ∈ Complex.slitPlane := by
    rcases hz with h | h
    · exact .inr (by simpa using h)
    · exact .inl (by simpa using sub_pos.2 h)
  have hj0 := Complex.slitPlane_ne_zero hj
  have hratio : 2*Z x/(1-Z x) = H x/S x-1 := by
    have hs' : (S x)^2 = (f : ℂ)+g*x^2 := hs _
    have hh' : (H x)^2 = g*x^2 := hs _
    have hnum : 1-(U x)^2 = 2*S x*(H x-S x)/(r : ℂ)^2 := by
      unfold U; rw [div_pow]; field_simp
      linear_combination er + hs' - hh'
    have hd : H x-S x ≠ 0 := by
      intro he
      have hu0 := right_ne_zero_of_mul_eq_one eTU
      exact hu0 (by simp [U, he])
    rw [hzE, hnum]
    change 2*((H x-S x)/(r : ℂ))^2/(2*S x*(H x-S x)/(r : ℂ)^2) = _
    rw [← div_self hS0, ← sub_div]
    field_simp [hS0, hr0, hd]; ring
  have hJ : HasDerivAt (fun t => Complex.log (1-Z t)) ((v*(S x)⁻¹)*(H x/S x-1)) x := by
    apply ((Complex.hasDerivAt_log hj).comp x (dZ.neg.const_add 1)).congr_deriv
    change (1-Z x)⁻¹ * -(-2*(v*(S x)⁻¹)*Z x) = _
    rw [← hratio]; ring
  have hL := hasDerivAt_logFactor_complex (a := a) (b := b) hD hW
  have hB : HasDerivAt (fun t => L t-2*(b*p)*Complex.log (1-Z t)) (v*(S x)⁻¹*(2*(b*p))) x := by
    apply (hL.sub (hJ.const_mul (2*(b*p)))).congr_deriv
    change 2*b*p*g*x/(Q x) - _ = _
    rw [← hs (Q x), eh, ← ev]
    field_simp; ring
  have hLi := (Heads.hasDerivAt_complexPolyLog 2 hz hz0).comp x dZ
  rw [show (2:ℂ)-1=1 by norm_num, Heads.complexPolyLog_one hz] at hLi
  have hLi' : HasDerivAt (fun t => 2*(b*p)*Heads.complexPolyLog 2 (Z t))
      (2*v*(S x)⁻¹*(L x-(L x-2*(b*p)*Complex.log (1-Z x)))) x := by
    apply (hLi.const_mul (2*(b*p))).congr_deriv
    field_simp [hz0]; ring
  have h := (arcsinh_primitive hv hA hB hLi').congr_deriv (show (S x)⁻¹*L x = L x/S x by ring)
  have hn : ∀ᶠ t : ℂ in 𝓝 x, 0 < (v*t).re := by
    have hc : Continuous (fun t : ℂ => (v*t).re) := Complex.continuous_re.comp (continuous_const.mul continuous_id)
    apply hc.continuousAt (Ioi_mem_nhds ?_)
    rwa [← eh]
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [hn] with t ht
  have he : H t = v*t := OSR.Toolkit.complex_sqrt_unique ht (by rw [mul_pow, ev])
  have ht0 : t ≠ 0 := by intro e; simp [e] at ht
  change t/H t * _ = _
  rw [he, show t/(v*t) = v⁻¹ by field_simp]
  ring

/-- The reciprocal exterior base uses a nonreal argument of `ArcTanh`.
In particular no additional chart selector is needed at a regular source point. -/
theorem rubi_extension_03_04_exterior_arctanh_quadratic_holds_complex
    (a b c d g p x : ℂ) (f : ℝ) (hf : f < 0)
    (hQ : quadratic (f : ℂ) g x ∈ Complex.slitPlane)
    (hD : PowerExtension.complex.powDefined (d*quadratic (f : ℂ) g x) p)
    (hW : logArgument PowerExtension.complex c d (f : ℂ) g p x ∈ Complex.slitPlane) :
  let r := Complex.I * ComplexFunctions.sqrt (-(f : ℂ))
  let Y := fun t => ComplexFunctions.sqrt (quadratic (f : ℂ) g t)/r
  let L := logFactor PowerExtension.complex Complex.log a b c d f g p
  HasDerivAt (fun t => (-(L t-2*b*p*Complex.log (Y t))*ComplexFunctions.arctanh (Y t) - b*p*(
    Heads.complexPolyLog 2 (1-Y t) + Complex.log (Y t)*Complex.log (1+Y t) +
      Heads.complexPolyLog 2 (-Y t)))/r)
    (L x/(x*ComplexFunctions.sqrt (quadratic (f : ℂ) g x))) x := by
  dsimp only
  rw [← Complex.ofReal_neg, OSR.Toolkit.complex_sqrt_ofReal (neg_nonneg.2 hf.le)]
  let s := Real.sqrt (-f)
  have hs : 0 < s := Real.sqrt_pos.2 (neg_pos.2 hf)
  have hsc : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
  let r := Complex.I * (s : ℂ)
  have er : (s : ℂ)^2 = -(f : ℂ) := by exact_mod_cast Real.sq_sqrt (neg_nonneg.2 hf.le)
  have hr2 : r^2 = (f : ℂ) := by unfold r; rw [mul_pow, Complex.I_sq, er]; ring
  have hG : g*x^2 ≠ 0 := Complex.slitPlane_ne_zero (by
    have h := slit_add_pos hQ (neg_pos.2 hf)
    rw [Complex.ofReal_neg, show quadratic (f : ℂ) g x + -(f : ℂ) = g*x^2 by unfold quadratic; ring] at h
    exact h)
  have hx : x ≠ 0 := by intro e; simp [e] at hG
  have hg := left_ne_zero_of_mul hG
  have h := rubi_extension_03_04_arctanh_base_holds_complex a b c d r g p x false
    (mul_ne_zero Complex.I_ne_zero hsc) hg hx (by rwa [hr2]) (by rwa [hr2]) (by rwa [hr2])
  dsimp only at h
  rw [hr2] at h
  let S := ComplexFunctions.sqrt (quadratic (f : ℂ) g x)
  have hY : (S/r).im ≠ 0 := by
    have he : S/r = (S/(s : ℂ))*(-Complex.I) := by
      apply (div_eq_iff (mul_ne_zero Complex.I_ne_zero hsc)).2
      field_simp
      linear_combination S * Complex.I_sq
    rw [he, Complex.mul_im, Complex.div_ofReal_re]
    simp only [Complex.neg_im, Complex.neg_re, Complex.I_im, Complex.I_re,
      neg_zero, mul_zero, add_zero, mul_neg, mul_one, neg_ne_zero]
    exact (div_pos (OSR.Toolkit.complex_sqrt_re_pos hQ) hs).ne'
  refine h (.inr hY) ⟨.inr ?_, .inr ?_⟩
  · simpa using hY
  · simpa using hY

/-- Both opposite imaginary roots may be used together. Each summand is
holomorphic on the whole regular complex source chart. -/
theorem rubiExtension03_04ExteriorArctanhPair_holds_complex
    (a b c d g p x : ℂ) (f : ℝ) (hf : f < 0)
    (hQ : quadratic (f : ℂ) g x ∈ Complex.slitPlane)
    (hD : PowerExtension.complex.powDefined (d*quadratic (f : ℂ) g x) p)
    (hW : logArgument PowerExtension.complex c d (f : ℂ) g p x ∈ Complex.slitPlane) :
  let r := Complex.I * ComplexFunctions.sqrt (-(f : ℂ))
  let Y := fun k t => ComplexFunctions.sqrt (quadratic (f : ℂ) g t)/k
  let L := logFactor PowerExtension.complex Complex.log a b c d f g p
  let F := fun k t => (-(L t-2*b*p*Complex.log (Y k t))*ComplexFunctions.arctanh (Y k t) - b*p*(
    Heads.complexPolyLog 2 (1-Y k t) + Complex.log (Y k t)*Complex.log (1+Y k t) +
      Heads.complexPolyLog 2 (-Y k t)))/k
  HasDerivAt (fun t => (F r t+F (-r) t)/2)
    (L x/(x*ComplexFunctions.sqrt (quadratic (f : ℂ) g x))) x := by
  dsimp only
  rw [← Complex.ofReal_neg, OSR.Toolkit.complex_sqrt_ofReal (neg_nonneg.2 hf.le)]
  let s := Real.sqrt (-f)
  have hs : 0 < s := Real.sqrt_pos.2 (neg_pos.2 hf)
  have hsc : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
  let r := Complex.I * (s : ℂ)
  have er : (s : ℂ)^2 = -(f : ℂ) := by exact_mod_cast Real.sq_sqrt (neg_nonneg.2 hf.le)
  have hr2 : r^2 = (f : ℂ) := by unfold r; rw [mul_pow, Complex.I_sq, er]; ring
  have hG : g*x^2 ≠ 0 := Complex.slitPlane_ne_zero (by
    have h := slit_add_pos hQ (neg_pos.2 hf)
    rw [Complex.ofReal_neg, show quadratic (f : ℂ) g x + -(f : ℂ) = g*x^2 by unfold quadratic; ring] at h
    exact h)
  have hx : x ≠ 0 := by intro e; simp [e] at hG
  have hg := left_ne_zero_of_mul hG
  let S := ComplexFunctions.sqrt (quadratic (f : ℂ) g x)
  have hY : (S/r).im ≠ 0 := by
    have he : S/r = (S/(s : ℂ))*(-Complex.I) := by
      apply (div_eq_iff (mul_ne_zero Complex.I_ne_zero hsc)).2
      field_simp
      linear_combination S * Complex.I_sq
    rw [he, Complex.mul_im, Complex.div_ofReal_re]
    simp only [Complex.neg_im, Complex.neg_re, Complex.I_im, Complex.I_re,
      neg_zero, mul_zero, add_zero, mul_neg, mul_one, neg_ne_zero]
    exact (div_pos (OSR.Toolkit.complex_sqrt_re_pos hQ) hs).ne'
  have chart (k : ℂ) (hk : k^2 = (f : ℂ)) (hki : (S/k).im ≠ 0) := by
    have hk0 : k ≠ 0 := by
      intro he; rw [he, div_zero, Complex.zero_im] at hki; exact hki rfl
    have h := rubi_extension_03_04_arctanh_base_holds_complex a b c d k g p x false
      hk0 hg hx (by rwa [hk]) (by rwa [hk]) (by rwa [hk])
    dsimp only at h
    rw [hk] at h
    exact h (.inr hki) ⟨.inr (by simpa using hki), .inr (by simpa using hki)⟩
  have h₁ := chart r hr2 hY
  have h₂ := chart (-r) ((neg_sq r).trans hr2) (by rwa [div_neg, Complex.neg_im, neg_ne_zero])
  exact ((h₁.add h₂).div_const 2).congr_deriv (by ring)

end OSR.RubiExtension.Logarithms
