module

public import OSR.Heads.EllipticPi
public import OSR.Heads.EllipticE
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

/-! # Terminal real Legendre differentials

The argument is on the real arcsine chart. The third-kind formula uses the
real head on both sides of a pole, not the real part of a complex primitive.
-/
namespace OSR.RubiExtension.Toolkit

open OSR.Heads

noncomputable abbrev realAmplitude (u : ℝ) := Real.arcsin (Real.sqrt u)
noncomputable abbrev realLegendreRoot (m u : ℝ) := Real.sqrt u * Real.sqrt (1-u) * Real.sqrt (1-m*u)

private theorem realAmplitude_laws {u m : ℝ} (hu : 0 < u) (hu₁ : u < 1) (hm : 0 < 1-m*u) :
    Real.sin (realAmplitude u)^2 = u ∧ |realAmplitude u| < Real.pi/2 ∧
    RealEllipticDomain (realAmplitude u) m ∧
    HasDerivAt realAmplitude ((Real.sqrt (1-u))⁻¹ * (1 / (2 * Real.sqrt u))) u := by
  have hs := Real.sqrt_nonneg u
  have hs₁ : Real.sqrt u < 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hu.le hu₁
  have hsn : -1 < Real.sqrt u := by linarith
  have hsin := Real.sin_arcsin hsn.le hs₁.le
  have hsq := Real.sq_sqrt hu.le
  have hφ₁ := Real.neg_pi_div_two_lt_arcsin.mpr hsn
  have hφ₂ := Real.arcsin_lt_pi_div_two.mpr hs₁
  refine ⟨by rw [realAmplitude, hsin, hsq], abs_lt.mpr ⟨hφ₁, hφ₂⟩,
    realEllipticDomain_of_abs_le hφ₁.le hφ₂.le (by rwa [hsin, hsq]), ?_⟩
  simpa [hsq, one_div, Function.comp_def, realAmplitude] using
    (Real.hasDerivAt_arcsin hsn.ne' hs₁.ne).comp u (Real.hasDerivAt_sqrt hu.ne')

/-- First-kind kernel on the real Legendre chart. -/
theorem real_legendre_first {m u : ℝ} (hu : 0 < u) (hu₁ : u < 1) (hm : 0 < 1-m*u) :
    HasDerivAt (fun t => 2 * realEllipticF (realAmplitude t) m) (realLegendreRoot m u)⁻¹ u := by
  obtain ⟨hsin, -, hdom, hd⟩ := realAmplitude_laws hu hu₁ hm
  refine (((hasDerivAt_realEllipticF hdom).comp u hd).const_mul 2).congr_deriv ?_
  rw [hsin]
  dsimp [realLegendreRoot]
  field_simp [Real.sqrt_ne_zero'.mpr hu, Real.sqrt_ne_zero'.mpr (sub_pos.mpr hu₁), Real.sqrt_ne_zero'.mpr hm]

/-- The second-kind head by itself, including zero parameter. -/
theorem real_legendre_elliptic_e {m u : ℝ} (hu : 0 < u) (hu₁ : u < 1) (hm : 0 < 1-m*u) :
    HasDerivAt (fun t => realEllipticE (realAmplitude t) m)
      ((1-m*u)/(2*realLegendreRoot m u)) u := by
  obtain ⟨hsin, -, -, hd⟩ := realAmplitude_laws hu hu₁ hm
  refine ((hasDerivAt_realEllipticE (realAmplitude u) m).comp u hd).congr_deriv ?_
  rw [hsin]
  dsimp [realLegendreRoot]
  field_simp [Real.sqrt_ne_zero'.mpr hu, Real.sqrt_ne_zero'.mpr (sub_pos.mpr hu₁), Real.sqrt_ne_zero'.mpr hm]
  nlinarith [Real.sq_sqrt hm.le]

/-- The degree-one polynomial remainder is the first minus the second kind. -/
theorem real_legendre_second {m u : ℝ} (hu : 0 < u) (hu₁ : u < 1)
    (hm : 0 < 1-m*u) (hm₀ : m ≠ 0) :
    HasDerivAt (fun t => (2/m) * (realEllipticF (realAmplitude t) m - realEllipticE (realAmplitude t) m))
      (u / realLegendreRoot m u) u := by
  obtain ⟨hsin, -, hdom, hd⟩ := realAmplitude_laws hu hu₁ hm
  have hF := (hasDerivAt_realEllipticF hdom).comp u hd
  have hE := (hasDerivAt_realEllipticE (realAmplitude u) m).comp u hd
  refine ((hF.fun_sub hE).const_mul (2/m)).congr_deriv ?_
  rw [hsin]
  dsimp [realLegendreRoot]
  field_simp [hm₀, Real.sqrt_ne_zero'.mpr hu, Real.sqrt_ne_zero'.mpr (sub_pos.mpr hu₁), Real.sqrt_ne_zero'.mpr hm]
  nlinarith [Real.sq_sqrt hm.le]

/-- The simple nonbranch pole. There is no test requiring the characteristic
or the pole to lie to one side of the real arc. -/
theorem real_legendre_third {m u z : ℝ} (hu : 0 < u) (hu₁ : u < 1)
    (hm : 0 < 1-m*u) (hz : z ≠ 0) (huz : u ≠ z) :
    HasDerivAt (fun t => (-2/z) * realEllipticPi z⁻¹ (realAmplitude t) m)
      (((u-z)*realLegendreRoot m u)⁻¹) u := by
  obtain ⟨hsin, hφ, hdom, hd⟩ := realAmplitude_laws hu hu₁ hm
  have he : 1-z⁻¹*u = (z-u)/z := by field_simp [hz]
  have hp : 1-z⁻¹*u ≠ 0 := by rw [he]; exact div_ne_zero (sub_ne_zero.mpr huz.symm) hz
  have hπ : RealEllipticPiDomain z⁻¹ (realAmplitude u) m := ⟨hdom, by rwa [hsin], fun _ => hφ⟩
  refine (((hasDerivAt_realEllipticPi hπ).comp u hd).const_mul (-2/z)).congr_deriv ?_
  rw [hsin, he]
  dsimp [realLegendreRoot]
  field_simp [hz, sub_ne_zero.mpr huz, sub_ne_zero.mpr huz.symm, Real.sqrt_ne_zero'.mpr hu,
    Real.sqrt_ne_zero'.mpr (sub_pos.mpr hu₁), Real.sqrt_ne_zero'.mpr hm]
  ring

private theorem real_three_radical_amplitude {α β γ x : ℝ} (hαγ : α < γ)
    (hα : 0 < 1+α*x^2) (hβ : 0 < 1+β*x^2) (hγ : 0 < 1+γ*x^2) :
    let k := (γ-β)/(γ-α)
    let w (t : ℝ) := Real.sqrt (γ-α) * t / Real.sqrt (1+γ*t^2)
    let φ (t : ℝ) := Real.arcsin (w t)
    let Y := Real.sqrt (1+α*x^2) * Real.sqrt (1+β*x^2) * Real.sqrt (1+γ*x^2)
    let L := Real.sqrt (γ-α)
    |φ x| < Real.pi/2 ∧ RealEllipticDomain (φ x) k ∧ Real.sin (φ x) = w x ∧
    HasDerivAt φ (Real.sqrt (1-k*w x^2)*L/Y) x := by
  let A := 1+α*x^2
  let B := 1+β*x^2
  let C := 1+γ*x^2
  let L := γ-α
  let k := (γ-β)/L
  let w (t : ℝ) := Real.sqrt L * t / Real.sqrt (1+γ*t^2)
  let φ := Real.arcsin (w x)
  have hl : 0 < L := sub_pos.mpr hαγ
  have hi := Real.sqrt_pos.2 hγ
  have hL := Real.sqrt_pos.2 hl
  have hC : Real.sqrt C ^ 2 = C := Real.sq_sqrt hγ.le
  have hw : w x ^ 2 = L*x^2/C := by
    dsimp [w]
    rw [div_pow, mul_pow, Real.sq_sqrt hl.le, hC]
  have h1 : 1-w x^2 = A/C := by
    rw [hw]
    field_simp [show C ≠ 0 from hγ.ne']
    dsimp [A,C,L]
    ring
  have h2 : 1-k*w x^2 = B/C := by
    rw [hw]
    dsimp [k]
    field_simp [hl.ne', show C ≠ 0 from hγ.ne']
    dsimp [B,C,L]
    ring
  have hw1 : -1 < w x ∧ w x < 1 := by
    have := div_pos hα hγ
    rw [← h1] at this
    constructor <;> nlinarith
  have hsin := Real.sin_arcsin hw1.1.le hw1.2.le
  have hdom : RealEllipticDomain φ k := by
    apply realEllipticDomain_of_abs_le (Real.neg_pi_div_two_lt_arcsin.mpr hw1.1).le
      (Real.arcsin_lt_pi_div_two.mpr hw1.2).le
    rw [hsin, h2]
    exact div_pos hβ hγ
  have hq : HasDerivAt (fun v : ℝ => 1+γ*v^2) (2*γ*x) x := by
    convert (((hasDerivAt_id x).fun_pow 2).const_mul γ).const_add 1 using 1
    · rfl
    · simp; ring
  have hD : HasDerivAt w (Real.sqrt L / (Real.sqrt C)^3) x := by
    refine (((hasDerivAt_id x).const_mul (Real.sqrt L)).fun_div
      ((Real.hasDerivAt_sqrt hγ.ne').comp x hq) hi.ne').congr_deriv ?_
    simp only [id_eq, mul_one]
    change (Real.sqrt L * Real.sqrt C - Real.sqrt L*x * (1/(2*Real.sqrt C)*(2*γ*x)))/(Real.sqrt C)^2 = _
    field_simp [hi.ne']
    rw [hC]
    dsimp [C]
    ring
  refine ⟨abs_lt.mpr ⟨Real.neg_pi_div_two_lt_arcsin.mpr hw1.1, Real.arcsin_lt_pi_div_two.mpr hw1.2⟩,
    hdom, hsin, ((Real.hasDerivAt_arcsin hw1.1.ne' hw1.2.ne).comp x hD).congr_deriv ?_⟩
  change (1 / Real.sqrt (1-w x^2)) * (Real.sqrt L / (Real.sqrt C)^3) =
    Real.sqrt (1-k*w x^2)*Real.sqrt L/(Real.sqrt A*Real.sqrt B*Real.sqrt C)
  rw [h1, h2, Real.sqrt_div hβ.le, Real.sqrt_div hα.le]
  change _ = Real.sqrt B / Real.sqrt C * Real.sqrt L / (Real.sqrt A * Real.sqrt B * Real.sqrt C)
  have hA : Real.sqrt A ≠ 0 := (Real.sqrt_pos.2 hα).ne'
  have hB : Real.sqrt B ≠ 0 := (Real.sqrt_pos.2 hβ).ne'
  field_simp [hi.ne', hA, hB]
  rfl

/-- Signed first-kind formula, regular even at the origin. -/
theorem real_three_radical_first {α β γ x : ℝ} (hαγ : α < γ)
    (hα : 0 < 1+α*x^2) (hβ : 0 < 1+β*x^2) (hγ : 0 < 1+γ*x^2) :
    let k := (γ-β)/(γ-α)
    let w (t : ℝ) := Real.sqrt (γ-α) * t / Real.sqrt (1+γ*t^2)
    HasDerivAt (fun t => realEllipticF (Real.arcsin (w t)) k / Real.sqrt (γ-α))
      (Real.sqrt (1+α*x^2) * Real.sqrt (1+β*x^2) * Real.sqrt (1+γ*x^2))⁻¹ x := by
  obtain ⟨-, hdom, hsin, hd⟩ := real_three_radical_amplitude hαγ hα hβ hγ
  have hp := hdom 1 (by simp)
  rw [one_mul] at hp
  rw [hsin] at hp
  refine ((((hasDerivAt_realEllipticF hdom).comp x hd).div_const _)).congr_deriv ?_
  rw [hsin]
  generalize (fun t : ℝ => Real.sqrt (γ-α)*t/Real.sqrt (1+γ*t^2)) x = u at hp ⊢
  generalize (γ-β)/(γ-α) = k at hp ⊢
  generalize hs₀ : Real.sqrt (1-k*u^2) = s
  have hs : s ≠ 0 := by rw [← hs₀]; exact (Real.sqrt_pos.mpr hp).ne'
  field_simp [hs, (Real.sqrt_pos.mpr (sub_pos.mpr hαγ)).ne']

/-- Second-kind head without division by the modulus. -/
theorem real_three_radical_elliptic_e {α β γ x : ℝ} (hαγ : α < γ)
    (hα : 0 < 1+α*x^2) (hβ : 0 < 1+β*x^2) (hγ : 0 < 1+γ*x^2) :
    let k := (γ-β)/(γ-α)
    let w (t : ℝ) := Real.sqrt (γ-α)*t/Real.sqrt (1+γ*t^2)
    HasDerivAt (fun t => realEllipticE (Real.arcsin (w t)) k/Real.sqrt (γ-α))
      (((1+β*x^2)/(1+γ*x^2))/(Real.sqrt (1+α*x^2)*Real.sqrt (1+β*x^2)*Real.sqrt (1+γ*x^2))) x := by
  obtain ⟨-, -, hsin, hd⟩ := real_three_radical_amplitude hαγ hα hβ hγ
  refine (((hasDerivAt_realEllipticE _ _).comp x hd).div_const _).congr_deriv ?_
  rw [hsin]
  let u := (Real.sqrt (γ-α)*x/Real.sqrt (1+γ*x^2))^2
  let k := (γ-β)/(γ-α)
  have h := sub_pos.mpr hαγ
  have hq : 1-k*u = (1+β*x^2)/(1+γ*x^2) := by
    dsimp [k,u]
    rw [div_pow, mul_pow, Real.sq_sqrt h.le, Real.sq_sqrt hγ.le]
    field_simp [h.ne',hγ.ne']
    ring
  change Real.sqrt (1-k*u)*(Real.sqrt (1-k*u)*Real.sqrt (γ-α)/_)/Real.sqrt (γ-α) = _
  generalize Real.sqrt (1+α*x^2)*Real.sqrt (1+β*x^2)*Real.sqrt (1+γ*x^2) = Y
  rw [hq]
  have hsq := Real.sq_sqrt (div_pos hβ hγ).le
  field_simp [(Real.sqrt_pos.mpr h).ne']
  rw [mul_comm (x^2) γ, hsq, div_div]

/-- Signed second-kind remainder, in the original variable, including `x = 0`. -/
theorem real_three_radical_second {α β γ x : ℝ} (hαγ : α < γ) (hβγ : β ≠ γ)
    (hα : 0 < 1+α*x^2) (hβ : 0 < 1+β*x^2) (hγ : 0 < 1+γ*x^2) :
    let k := (γ-β)/(γ-α)
    let w (t : ℝ) := Real.sqrt (γ-α)*t/Real.sqrt (1+γ*t^2)
    let φ (t : ℝ) := Real.arcsin (w t)
    HasDerivAt (fun t => (realEllipticF (φ t) k - realEllipticE (φ t) k)/(k*Real.sqrt (γ-α)))
      (w x^2/(Real.sqrt (1+α*x^2)*Real.sqrt (1+β*x^2)*Real.sqrt (1+γ*x^2))) x := by
  obtain ⟨-, hdom, hsin, hd⟩ := real_three_radical_amplitude hαγ hα hβ hγ
  have hp := hdom 1 (by simp)
  rw [one_mul] at hp
  rw [hsin] at hp
  refine ((((hasDerivAt_realEllipticF hdom).comp x hd).fun_sub
    ((hasDerivAt_realEllipticE _ _).comp x hd)).div_const _).congr_deriv ?_
  rw [hsin]
  have hk : (γ-β)/(γ-α) ≠ 0 := div_ne_zero (sub_ne_zero.mpr hβγ.symm) (sub_pos.mpr hαγ).ne'
  generalize (fun t : ℝ => Real.sqrt (γ-α)*t/Real.sqrt (1+γ*t^2)) x = u at hp ⊢
  generalize (γ-β)/(γ-α) = k at hp hk ⊢
  generalize hs : Real.sqrt (1-k*u^2) = s
  have hsn : s ≠ 0 := by rw [← hs]; exact (Real.sqrt_pos.mpr hp).ne'
  have hsq : s^2 = 1-k*u^2 := hs ▸ Real.sq_sqrt hp.le
  field_simp [hsn, (Real.sqrt_pos.mpr (sub_pos.mpr hαγ)).ne', hk]
  rw [hsq]
  ring

/-- Signed third-kind remainder. The real head keeps its real branch on
both sides of a pole; only the endpoint pole is excluded. -/
theorem real_three_radical_third {α β γ x n : ℝ} (hαγ : α < γ)
    (hα : 0 < 1+α*x^2) (hβ : 0 < 1+β*x^2) (hγ : 0 < 1+γ*x^2)
    (hn : 1-n*(Real.sqrt (γ-α)*x/Real.sqrt (1+γ*x^2))^2 ≠ 0) :
    let k := (γ-β)/(γ-α)
    let w (t : ℝ) := Real.sqrt (γ-α)*t/Real.sqrt (1+γ*t^2)
    HasDerivAt (fun t => realEllipticPi n (Real.arcsin (w t)) k / Real.sqrt (γ-α))
      (((1-n*w x^2)*(Real.sqrt (1+α*x^2)*Real.sqrt (1+β*x^2)*Real.sqrt (1+γ*x^2)))⁻¹) x := by
  obtain ⟨hφ, hdom, hsin, hd⟩ := real_three_radical_amplitude hαγ hα hβ hγ
  have hp := hdom 1 (by simp)
  rw [one_mul] at hp
  rw [hsin] at hp
  have hπ : RealEllipticPiDomain n _ _ := ⟨hdom, by rwa [hsin], fun _ => hφ⟩
  refine (((hasDerivAt_realEllipticPi hπ).comp x hd).div_const _).congr_deriv ?_
  rw [hsin]
  generalize (fun t : ℝ => Real.sqrt (γ-α)*t/Real.sqrt (1+γ*t^2)) x = u at hp hn ⊢
  generalize (γ-β)/(γ-α) = k at hp ⊢
  generalize hs : Real.sqrt (1-k*u^2) = s
  have hsn : s ≠ 0 := by rw [← hs]; exact (Real.sqrt_pos.mpr hp).ne'
  field_simp [hn, hsn, (Real.sqrt_pos.mpr (sub_pos.mpr hαγ)).ne']

/-- The same seed in the original coefficients for positive intercepts.
Slopes have no sign restriction: the selector compares normalized slopes,
which selects the arcsine formula on the entire source chart. -/
theorem real_three_binomial_first_positive_intercepts {a b c d e f x : ℝ}
    (ha : 0 < a) (hc : 0 < c) (he : 0 < e) (horder : b/a < f/e)
    (hU : 0 < a+b*x^2) (hV : 0 < c+d*x^2) (hW : 0 < e+f*x^2) :
    let α := b/a
    let β := d/c
    let γ := f/e
    let k := (γ-β)/(γ-α)
    let w (t : ℝ) := Real.sqrt (γ-α)*t / Real.sqrt (1+γ*t^2)
    HasDerivAt (fun t => realEllipticF (Real.arcsin (w t)) k /
        (Real.sqrt (γ-α)*Real.sqrt a*Real.sqrt c*Real.sqrt e))
      (Real.sqrt (a+b*x^2)*Real.sqrt (c+d*x^2)*Real.sqrt (e+f*x^2))⁻¹ x := by
  have scaled {i j : ℝ} (hi : 0 < i) : i+j*x^2 = i*(1+(j/i)*x^2) := by
    field_simp [hi.ne']
  have hpos {i j : ℝ} (hi : 0 < i) (h : 0 < i+j*x^2) : 0 < 1+(j/i)*x^2 := by
    rw [scaled hi] at h
    exact pos_of_mul_pos_right h hi.le
  have hd := (real_three_radical_first horder (hpos ha hU) (hpos hc hV) (hpos he hW)).div_const
    (Real.sqrt a*Real.sqrt c*Real.sqrt e)
  dsimp only at hd ⊢
  convert hd using 1
  · funext v
    simp only [div_div, mul_assoc]
  · rw [scaled ha, scaled hc, scaled he, Real.sqrt_mul ha.le, Real.sqrt_mul hc.le, Real.sqrt_mul he.le]
    simp only [mul_inv]
    ring

theorem real_three_binomial_elliptic_e_positive_intercepts {a b c d e f x : ℝ}
    (ha : 0 < a) (hc : 0 < c) (he : 0 < e) (horder : b/a < f/e)
    (hU : 0 < a+b*x^2) (hV : 0 < c+d*x^2) (hW : 0 < e+f*x^2) :
    let α := b/a
    let β := d/c
    let γ := f/e
    let k := (γ-β)/(γ-α)
    let w (t : ℝ) := Real.sqrt (γ-α)*t / Real.sqrt (1+γ*t^2)
    HasDerivAt (fun t => (c/e) * (realEllipticE (Real.arcsin (w t)) k /
        (Real.sqrt (γ-α)*Real.sqrt a*Real.sqrt c*Real.sqrt e)))
      (Real.sqrt (c+d*x^2)/(Real.sqrt (a+b*x^2)*Real.sqrt (e+f*x^2)*(e+f*x^2))) x := by
  have scaled {i j : ℝ} (hi : 0 < i) : i+j*x^2 = i*(1+(j/i)*x^2) := by
    field_simp [hi.ne']
  have hpos {i j : ℝ} (hi : 0 < i) (h : 0 < i+j*x^2) : 0 < 1+(j/i)*x^2 := by
    rw [scaled hi] at h
    exact pos_of_mul_pos_right h hi.le
  have hd := (real_three_radical_elliptic_e horder (hpos ha hU) (hpos hc hV) (hpos he hW)).div_const
    (Real.sqrt a*Real.sqrt c*Real.sqrt e)
  have hd := hd.const_mul (c/e)
  dsimp only at hd ⊢
  convert hd using 1
  · funext v
    simp only [div_div, mul_assoc]
  · rw [scaled ha, scaled hc, scaled he, Real.sqrt_mul ha.le, Real.sqrt_mul hc.le, Real.sqrt_mul he.le]
    generalize hB : (1+(d/c)*x^2) = B at ⊢
    have hp : 0 < B := hB ▸ hpos hc hV
    nth_rw 2 [← Real.sq_sqrt hp.le]
    nth_rw 2 [← Real.sq_sqrt hc.le]
    field_simp [(Real.sqrt_pos.mpr hp).ne']

end OSR.RubiExtension.Toolkit
