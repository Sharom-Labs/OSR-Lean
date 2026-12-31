module

public import OSR.RubiExtension.Chapter03.Section03_04.AlignedQuadratic
import OSR.RubiExtension.Chapter03.Section03_04.QuadraticChartDomains
import OSR.Toolkit.ComplexSquareRoots
import OSR.Toolkit.EllipticRoot

@[expose] public noncomputable section

/-! # Conditional complex quadratic bases -/

namespace OSR.RubiExtension.Logarithms

open OSR.FractionalPower
open Complex ComplexFunctions

private theorem principal_sqrt_re_nonneg {z : ℂ} (hz : z ≠ 0) : 0 ≤ (sqrt z).re := by
  rw [sqrt, cpow_def_of_ne_zero hz, exp_re]
  apply mul_nonneg (Real.exp_pos _).le
  apply Real.cos_nonneg_of_mem_Icc
  have he : (log z * (2 : ℂ)⁻¹).im = arg z/2 := by
    rw [show (2⁻¹ : ℂ) = ((2⁻¹ : ℝ) : ℂ) by push_cast; rfl, im_mul_ofReal, log_im]
    ring
  rw [he]
  exact ⟨by linarith [neg_pi_lt_arg z], by linarith [arg_le_pi z]⟩

private theorem div_slit_of_re_pos {u v : ℂ} (hu : 0 < u.re) (hv : 0 ≤ v.re)
    (hv₀ : v ≠ 0) : u/v ∈ slitPlane := by
  by_cases hi : (u/v).im = 0
  · left
    by_contra! hr
    have he : u/v = ((u/v).re : ℂ) := Complex.ext (by simp) (by simpa using hi)
    have hu' := (div_eq_iff hv₀).mp he
    have hre := congrArg Complex.re hu'
    rw [re_ofReal_mul] at hre
    exact hu.not_ge (hre.trans_le (mul_nonpos_of_nonpos_of_nonneg hr hv))
  · exact .inr hi

private theorem plus_one_slit {z : ℂ} (hz : z ∈ slitPlane) : 1+z ∈ slitPlane := by
  rcases hz with h | h
  · exact .inl (by simpa only [add_re, one_re] using add_pos zero_lt_one h)
  · exact .inr (by simpa only [add_im, one_im, zero_add] using h)

private theorem inv_slit {z : ℂ} (hz : z ∈ slitPlane) : z⁻¹ ∈ slitPlane := by
  have hd : 0 < normSq z := normSq_pos.2 (slitPlane_ne_zero hz)
  rcases hz with h | h
  · exact .inl (by rw [inv_re]; exact div_pos h hd)
  · exact .inr (by rw [inv_im]; exact div_ne_zero (neg_ne_zero.2 h) hd.ne')

private theorem normalized_root_slit {f q : ℂ} (hf : f ≠ 0) (hq : q ∈ slitPlane) :
    sqrt q / sqrt f ∈ slitPlane :=
  div_slit_of_re_pos (OSR.Toolkit.re_sqrt_pos_of_mem_slitPlane hq)
    (principal_sqrt_re_nonneg hf) ((OSR.Toolkit.complex_sqrt_eq_zero f).not.2 hf)

/-- The conditional result for the reciprocal weight, with a fixed angle chart. -/
def ArctanhConditionalStatement (recip : Bool) : Prop :=
  ∀ (a b c d f g p x : ℂ), f ≠ 0 → g ≠ 0 → x ≠ 0 →
  quadratic f g x ∈ slitPlane →
  PowerExtension.complex.powDefined (d * quadratic f g x) p →
  logArgument PowerExtension.complex c d f g p x ∈ slitPlane →
  let r := sqrt f
  let Y := fun t => sqrt (quadratic f g t)/r
  let w := fun t => if recip then (Y t)⁻¹ else Y t
  let L := logFactor PowerExtension.complex log a b c d f g p
  1-w x ∈ slitPlane →
  HasDerivAt (fun t => (-(L t-2*b*p*log (Y t))*arctanh (w t) - b*p*(
    Heads.complexPolyLog 2 (1-Y t) + log (Y t)*log (1+Y t) +
    Heads.complexPolyLog 2 (-Y t)))/r) (L x/(x*sqrt (quadratic f g x))) x

/-- The `ArcTanh` formulas from the two result charts; the sign of the
constant square root is the principal one in both charts. -/
theorem arctanh_conditional_chart_holds
    (recip : Bool) : ArctanhConditionalStatement recip := by
  intro a b c d f g p x hf hg hx hQ hD hW
  have hr : (sqrt f)^2 = f := Complex.cpow_nat_inv_pow f (n := 2) (by decide)
  have h := rubi_extension_03_04_arctanh_base_holds_complex a b c d (sqrt f) g p x recip
    ((OSR.Toolkit.complex_sqrt_eq_zero f).not.2 hf) hg hx
    (by rwa [hr]) (by rwa [hr]) (by rwa [hr])
  dsimp only at h ⊢
  rw [hr] at h
  intro hw
  have hy := normalized_root_slit hf hQ
  apply h hy
  refine ⟨?_, hw⟩
  cases recip
  · exact plus_one_slit hy
  · exact plus_one_slit (inv_slit hy)

theorem rubi_extension03_04_arctanh_direct_chart_holds_complex :
    ArctanhConditionalStatement false :=
  arctanh_conditional_chart_holds false

theorem rubi_extension03_04_arctanh_reciprocal_chart_holds_complex :
    ArctanhConditionalStatement true :=
  arctanh_conditional_chart_holds true

/-- The direct argument is tried first; its reciprocal covers the missing
points of the result guard on the regular source domain. -/
theorem arctanh_conditional_chart_cover {f g x : ℂ} (hf : f ≠ 0) (hg : g ≠ 0)
    (hx : x ≠ 0) (hQ : quadratic f g x ∈ slitPlane) :
    let y := sqrt (quadratic f g x)/sqrt f
    (1-y ∈ slitPlane) ∨ (1-y⁻¹ ∈ slitPlane) := by
  dsimp only
  let y := sqrt (quadratic f g x)/sqrt f
  have hy := normalized_root_slit hf hQ
  change y ∈ slitPlane at hy
  have hy₂ : y^2 ≠ 1 := by
    intro he
    have hs (q : ℂ) : (sqrt q)^2 = q := Complex.cpow_nat_inv_pow q (n := 2) (by decide)
    rw [show y^2 = (sqrt (quadratic f g x)/sqrt f)^2 from rfl, div_pow, hs, hs] at he
    have h := (div_eq_iff hf).1 he
    rw [one_mul, quadratic, add_eq_left] at h
    exact mul_ne_zero hg (pow_ne_zero 2 hx) h
  obtain ⟨recip, h⟩ := arctanh_chart_exists (slitPlane_ne_zero hy)
    (fun e => hy₂ (by rw [e, one_pow])) (fun e => hy₂ (by rw [e, neg_sq, one_pow]))
  cases recip
  · exact .inl h.2
  · exact .inr h.2

/-- Fix either sign of a constant principal square root. -/
def chartRoot (negative : Bool) (z : ℂ) : ℂ := if negative then -sqrt z else sqrt z

private theorem chartRoot_sq (negative : Bool) (z : ℂ) : (chartRoot negative z)^2 = z := by
  have h : (sqrt z)^2 = z := Complex.cpow_nat_inv_pow z (n := 2) (by decide)
  cases negative <;> simp [chartRoot, h]

private theorem chartRoot_ne_zero (negative : Bool) {z : ℂ} (h : z ≠ 0) :
    chartRoot negative z ≠ 0 := by
  intro hzero
  exact h (by rw [← chartRoot_sq negative z, hzero]; norm_num)

private theorem one_sub_slit_iff_polyLog {z : ℂ} :
    1-z ∈ slitPlane ↔ z ∈ Heads.polyLogPlane := by
  simp only [mem_slitPlane_iff, sub_re, one_re, sub_im, one_im, zero_sub, neg_ne_zero,
    sub_pos, Heads.polyLogPlane, Set.mem_setOf_eq]
  exact or_comm

/-- The even base in the Euler expression in the source variable. The two
root signs are held fixed and both displayed logarithms are off their cuts. -/
def EvenConditionalStatement (negativeR negativeV : Bool) : Prop :=
  ∀ (a b c d f g p x : ℂ), f ≠ 0 → g ≠ 0 →
  quadratic f g x ∈ slitPlane →
  PowerExtension.complex.powDefined (d*quadratic f g x) p →
  logArgument PowerExtension.complex c d f g p x ∈ slitPlane →
  let r := chartRoot negativeR f
  let v := chartRoot negativeV g
  let S := fun t => sqrt (quadratic f g t)
  let T := fun t => (S t+v*t)/r
  let Z := fun t => -((S t-v*t)/r)^2
  let A := fun t => log (T t)
  let L := logFactor PowerExtension.complex log a b c d f g p
  T x ∈ slitPlane → 1-Z x ∈ slitPlane →
  HasDerivAt (fun t => (A t*(L t-2*b*p*log (1-Z t))-b*p*(A t)^2+
    b*p*Heads.complexPolyLog 2 (Z t))/v) (L x/S x) x

theorem even_conditional_chart_holds (negativeR negativeV : Bool) :
    EvenConditionalStatement negativeR negativeV := by
  intro a b c d f g p x hf hg hQ hD hW
  have hr := chartRoot_sq negativeR f
  have hv := chartRoot_sq negativeV g
  have h := rubi_extension_03_04_euler_base_holds_complex a b c d _ _ p x
    (chartRoot_ne_zero negativeR hf) (chartRoot_ne_zero negativeV hg)
    (by rwa [hr,hv]) (by rwa [hr,hv]) (by rwa [hr,hv])
  dsimp only at h ⊢
  rw [hr,hv] at h
  intro hT hZ
  have he (t : ℂ) : 2*(b*p)*t = 2*b*p*t := by ring
  simpa only [he] using h hT (one_sub_slit_iff_polyLog.1 hZ)

private theorem exists_chartRoot {w z : ℂ} (hw : w^2 = z) : ∃ s, w = chartRoot s z := by
  rw [← chartRoot_sq false z] at hw
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hw with h | h
  · exact ⟨false,h⟩
  · exact ⟨true,h⟩

/-- All four even-base guards jointly cover the regular nondegenerate source. -/
theorem even_conditional_chart_cover {f g x : ℂ} (hf : f ≠ 0)
    (hQ : quadratic f g x ∈ slitPlane) :
    ∃ negativeR negativeV : Bool,
      let r := chartRoot negativeR f
      let v := chartRoot negativeV g
      let s := sqrt (quadratic f g x)
      (s+v*x)/r ∈ slitPlane ∧ (1-(-((s-v*x)/r)^2)) ∈ slitPlane := by
  let s := sqrt (quadratic f g x)
  have hS : s^2 = (chartRoot false f)^2+(chartRoot false g)^2*x^2 := by
    rw [chartRoot_sq, chartRoot_sq, show s^2 = quadratic f g x from
      Complex.cpow_nat_inv_pow _ (n := 2) (by decide)]
    rfl
  have hs := (OSR.Toolkit.complex_sqrt_eq_zero _).not.2 (slitPlane_ne_zero hQ)
  obtain ⟨R,V,hr,hv,hT,hZ⟩ := euler_chart_signs hs (chartRoot_ne_zero false hf) hS
  rw [chartRoot_sq] at hr hv
  obtain ⟨sr,rfl⟩ := exists_chartRoot hr
  obtain ⟨sv,rfl⟩ := exists_chartRoot hv
  exact ⟨sr,sv,hT,one_sub_slit_iff_polyLog.2 hZ⟩

theorem rubi_extension03_04_euler_base_chart_plus_plus_holds_complex :
    EvenConditionalStatement false false := even_conditional_chart_holds false false

theorem rubi_extension03_04_euler_base_chart_minus_plus_holds_complex :
    EvenConditionalStatement true false := even_conditional_chart_holds true false

theorem rubi_extension03_04_euler_base_chart_plus_minus_holds_complex :
    EvenConditionalStatement false true := even_conditional_chart_holds false true

theorem rubi_extension03_04_euler_base_chart_minus_minus_holds_complex :
    EvenConditionalStatement true true := even_conditional_chart_holds true true

end OSR.RubiExtension.Logarithms
