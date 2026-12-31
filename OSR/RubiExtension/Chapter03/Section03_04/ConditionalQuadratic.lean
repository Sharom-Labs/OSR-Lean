module

public import OSR.RubiExtension.Chapter03.Section03_04.ComplexBaseCoverage
import OSR.Toolkit.EllipticRoot
import OSR.Toolkit.ComplexSquareRoots
import OSR.RubiExtension.Chapter03.Section03_04.QuadraticChartDomains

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
def arctanhConditionalStatement (recip : Bool) : Prop :=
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
theorem arctanhConditionalChart_holds
    (recip : Bool) : arctanhConditionalStatement recip := by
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

theorem rubiExtension03_04ArctanhDirectChart_holds_complex :
    arctanhConditionalStatement false :=
  arctanhConditionalChart_holds false

theorem rubiExtension03_04ArctanhReciprocalChart_holds_complex :
    arctanhConditionalStatement true :=
  arctanhConditionalChart_holds true

/-- The direct argument is tried first; its reciprocal covers the missing
points of the result guard on the regular source domain. -/
theorem arctanhConditionalChart_cover {f g x : ℂ} (hf : f ≠ 0) (hg : g ≠ 0)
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

end OSR.RubiExtension.Logarithms
