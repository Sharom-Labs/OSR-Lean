module

public import OSR.Heads.EllipticE
public import OSR.Heads.EllipticPi
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import OSR.Toolkit.AbsoluteMonomial
import OSR.Toolkit.EllipticBoundedQuartic
import OSR.Toolkit.EllipticReal

@[expose] public section
noncomputable section

/-! Real elliptic charts for the even quartic `(1-y²)(A+B y²)`, and the half-angle
coordinate used for cosecant rules. `ellipticChartPositive` is an algebraic switch:
it is 1 in the chart centered at 0 and 0 in the chart starting at the outer root. -/

namespace OSR.Toolkit

open OSR.Heads Filter Topology

private theorem hasDerivAt_quartic_positive_constant {A B y : ℝ}
    (hA : 0 < A) (hy : y^2 < 1) (hQ : 0 < A+B*y^2) :
    let m := -B/A
    let Q := (1-y^2)*(A+B*y^2)
    RealEllipticDomain (Real.arcsin y) m ∧
    HasDerivAt (fun u => (√A)⁻¹ * realEllipticF (Real.arcsin u) m) (√Q)⁻¹ y := by
  dsimp only
  have hm : 1-(-B/A)*y^2 = (A+B*y^2)/A := by field_simp; ring
  have hm0 : 0 < 1-(-B/A)*y^2 := hm ▸ div_pos hQ hA
  have hb := neg_one_le_and_le_one_of_sq_eq (rfl : y^2 = y^2) (sub_nonneg.mpr hy.le)
  have hd := realEllipticDomain_arcsin hb.1 hb.2 hm0
  have hφ := hasDerivAt_arcsin_of_sq (hasDerivAt_id' y) (rfl : y^2 = y^2) (sub_pos.mpr hy)
  have hsin : 1-(-B/A)*Real.sin (Real.arcsin y)^2 = (A+B*y^2)/A := by
    rw [Real.sin_arcsin hb.1 hb.2,hm]
  refine ⟨hd, ((hasDerivAt_realEllipticF_comp hd hφ hsin).const_mul (√A)⁻¹).congr_deriv ?_⟩
  rw [mul_one,Real.sqrt_div hQ.le,Real.sqrt_mul (sub_nonneg.mpr hy.le)]
  field_simp [(Real.sqrt_pos.2 hA).ne']

/-- The selector of the chart centered at zero. -/
def ellipticChartPositive (A : ℝ) : ℝ := (1 + A/|A|)/2
/-- The argument of arcsine in the selected chart. -/
def ellipticChartArgument (A B y : ℝ) : ℝ :=
  let P := ellipticChartPositive A
  let N := 1-P
  P*y + √(N*(1-y^2)/(P+N*(1+A/B)))
/-- The amplitude in the selected chart. -/
def ellipticChartAmplitude (A B y : ℝ) : ℝ := Real.arcsin (ellipticChartArgument A B y)
/-- The parameter of elliptic F and Π in the selected chart. -/
def ellipticChartParameter (A B : ℝ) : ℝ :=
  let P := ellipticChartPositive A
  P*(-B/A)+(1-P)*(1+A/B)
/-- The locally constant orientation and normalization of the chart. -/
def ellipticChartFactor (A B y : ℝ) : ℝ :=
  let P := ellipticChartPositive A
  (P-(1-P)*y/(P+|y|))/√(P*A+(1-P)*B)

theorem hasDerivAt_quartic_elliptic_chart {A B y : ℝ}
    (hA : A ≠ 0) (hB : B ≠ 0) (hy : y^2 < 1) (hQ : 0 < A+B*y^2) :
    let P := ellipticChartPositive A
    let N := 1-P
    P+N*(1+A/B) ≠ 0 ∧ P+|y| ≠ 0 ∧ 0 ≤ N*(1-y^2)/(P+N*(1+A/B)) ∧ 0 < P*A+N*B ∧
    -1 ≤ ellipticChartArgument A B y ∧ ellipticChartArgument A B y ≤ 1 ∧
    RealEllipticDomain (ellipticChartAmplitude A B y) (ellipticChartParameter A B) ∧
    HasDerivAt (fun u => ellipticChartFactor A B u * realEllipticF (ellipticChartAmplitude A B u) (ellipticChartParameter A B))
      (√((1-y^2)*(A+B*y^2)))⁻¹ y := by
  rcases lt_or_gt_of_ne hA with hneg|hpos
  · have hP : ellipticChartPositive A = 0 := by
      rw [ellipticChartPositive,abs_of_neg hneg,div_neg_eq_neg_div,div_self hA]; norm_num
    have hBp : 0 < B := by
      by_contra! hn
      linarith [mul_nonpos_of_nonpos_of_nonneg hn (sq_nonneg y)]
    have hL : 0 < -A/B := div_pos (neg_pos.mpr hneg) hBp
    have hLy : -A/B < y^2 := (div_lt_iff₀ hBp).2 (by linarith)
    have hy0 : y ≠ 0 := by rintro rfl; norm_num at hQ; linarith
    have hl : 1+A/B = 1-(-A/B) := by ring
    have hD : 0 < 1+A/B := hl ▸ sub_pos.mpr (hLy.trans hy)
    obtain ⟨hd,hF,-⟩ := hasDerivAt_bounded_quartic_elliptic hBp hL hLy hy
    have hv : B*((y^2-(-A/B))*(1-y^2)) = (1-y^2)*(A+B*y^2) := by field_simp; ring
    dsimp only at hd hF

    rw [hv] at hF
    simp only [ellipticChartAmplitude, ellipticChartArgument, ellipticChartFactor, ellipticChartParameter, hP,zero_mul,sub_zero,one_mul,zero_add,mul_zero,zero_sub,ellipticChartAmplitude,
      ellipticChartFactor,ellipticChartParameter]
    have hr : 0 ≤ (1-y^2)/(1+A/B) := by positivity
    have hr' : (1-y^2)/(1+A/B) ≤ 1 := (div_le_one hD).2 (by linarith)
    refine ⟨hD.ne',abs_ne_zero.mpr hy0,hr,hBp,?_,?_,?_,?_⟩
    · linarith [Real.sqrt_nonneg ((1-y^2)/(1+A/B))]
    · exact (Real.sqrt_le_iff).2 ⟨zero_le_one, by simpa using hr'⟩
    · simpa only [hl,div_one] using hd
    · simpa only [hl,div_one,mul_one,neg_div,Real.mul_self_sqrt,div_div,neg_mul] using hF
  · have hP : ellipticChartPositive A = 1 := by
      rw [ellipticChartPositive,abs_of_pos hpos,div_self hA]; norm_num
    obtain ⟨hd,hF⟩ := hasDerivAt_quartic_positive_constant hpos hy hQ
    simp only [ellipticChartAmplitude,ellipticChartArgument,ellipticChartFactor,ellipticChartParameter,hP,sub_self,zero_mul,
      one_mul,add_zero,div_one,Real.sqrt_zero,zero_div,sub_zero,one_div]
    have hb := neg_one_le_and_le_one_of_sq_eq (rfl : y^2 = y^2) (sub_nonneg.mpr hy.le)
    exact ⟨one_ne_zero, (add_pos_of_pos_of_nonneg one_pos (abs_nonneg _)).ne', le_rfl, hpos, hb.1,hb.2,hd,hF⟩

/-- The characteristic for the additional rational factor `(1-y²)/(C+D y²)`. -/
def chartCharacteristic (A B C D : ℝ) : ℝ :=
  let P := ellipticChartPositive A
  P*(-D/C)+(1-P)*(D*(1+A/B)/(C+D))

/-- The coefficient of Π for the rational factor. -/
def chartPiCoefficient (A C D : ℝ) : ℝ :=
  let P := ellipticChartPositive A
  P*((C+D)/(C*D))+(1-P)/D

private theorem quartic_chart_data {A B y : ℝ} (ha : A ≠ 0) (hy : y^2 < 1)
    (hQ : 0 < A+B*y^2) :
    let u := ellipticChartArgument A B
    let k := ellipticChartFactor A B
    let P := ellipticChartPositive A
    let r := 1+A/B
    (-1 : ℝ) < u y ∧ u y < 1 ∧ DifferentiableAt ℝ u y ∧ (∀ᶠ v in 𝓝 y, k v = k y) ∧
      (y ^ 2 = P * (u y) ^ 2 + (1 - P) * (1 - r * (u y) ^ 2)) := by
  dsimp only
  rcases lt_or_gt_of_ne ha with hneg|hpos
  · have hP : ellipticChartPositive A = 0 := by
      rw [ellipticChartPositive,abs_of_neg hneg,div_neg,div_self ha]; norm_num
    have hBp : 0 < B := by
      by_contra! hn
      linarith [mul_nonpos_of_nonpos_of_nonneg hn (sq_nonneg y)]
    have hLy : -A/B < y^2 := (div_lt_iff₀ hBp).2 (by linarith)
    rw [neg_div] at hLy
    have hr : 0 < 1+A/B := by linarith [show -A/B = -(A/B) by ring]
    have hsq : 0 < (1-y^2)/(1+A/B) := div_pos (sub_pos.mpr hy) hr
    have hn : (1-y^2)/(1+A/B) < 1 := (div_lt_one hr).2 (by linarith)
    have hy0 : y ≠ 0 := by rintro rfl; norm_num at hQ; linarith
    obtain ⟨σ,hσ0,hσ⟩ := exists_ne_zero_eventually_abs_eq_mul continuousAt_id hy0
    simp only [ellipticChartArgument,ellipticChartFactor,hP,sub_zero,zero_mul,one_mul,zero_add,zero_sub]
    refine ⟨by linarith [Real.sqrt_nonneg ((1-y^2)/(1+A/B))], ?_, ?_, ?_, ?_⟩
    · exact (Real.sqrt_lt' zero_lt_one).2 (by simpa using hn)
    · have hux : ellipticChartArgument A B = (fun v => √((1-v^2)/(1+A/B))) := by
        funext v
        simp [ellipticChartArgument,hP]
      rw [hux]
      exact ((((hasDerivAt_id' y).fun_pow 2).const_sub 1).div_const (1+A/B)).differentiableAt.sqrt hsq.ne'
    · have hnear : ∀ᶠ v in 𝓝 y, v ≠ 0 := continuousAt_id.eventually_ne hy0
      filter_upwards [hσ,hnear] with v hv hv0
      rw [show |v| = σ*v from hv,show |y| = σ*y from hσ.self_of_nhds]
      field_simp [hv0,hy0,hσ0,(Real.sqrt_pos.2 hBp).ne']
    · rw [Real.sq_sqrt hsq.le, mul_div_cancel₀ _ hr.ne']; ring
  · have hP : ellipticChartPositive A = 1 := by
      rw [ellipticChartPositive,abs_of_pos hpos,div_self ha]; norm_num
    have ht := abs_lt.1 ((sq_lt_one_iff_abs_lt_one y).1 hy)
    have hux : ellipticChartArgument A B = id := by
      funext v
      simp [ellipticChartArgument,hP]
    have hk : ∀ᶠ v : ℝ in 𝓝 y, ellipticChartFactor A B v = ellipticChartFactor A B y :=
      .of_forall fun v => by simp [ellipticChartFactor,hP]
    rw [hux,hP]
    exact ⟨ht.1,ht.2,differentiableAt_id,hk,by simp⟩

theorem hasDerivAt_quartic_rational_elliptic {A B C D y : ℝ}
    (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0) (hD : D ≠ 0) (hCD : C+D ≠ 0) (hy : y^2 < 1)
    (hQ : 0 < A+B*y^2) (hW : C+D*y^2 ≠ 0) :
    let k := ellipticChartFactor A B
    let φ := ellipticChartAmplitude A B
    let m := ellipticChartParameter A B
    let n := chartCharacteristic A B C D
    let c := chartPiCoefficient A C D
    RealEllipticPiDomain n (φ y) m ∧
    HasDerivAt (fun u => k u * (c * realEllipticPi n (φ u) m - realEllipticF (φ u) m / D))
      (((1-y^2)/(C+D*y^2))*(√((1-y^2)*(A+B*y^2)))⁻¹) y := by
  dsimp only
  let k := ellipticChartFactor A B
  let φ := ellipticChartAmplitude A B
  let m := ellipticChartParameter A B
  let n := chartCharacteristic A B C D
  let c := chartPiCoefficient A C D
  let u := ellipticChartArgument A B
  let r := 1+A/B
  let Q := (1-y^2)*(A+B*y^2)
  obtain ⟨_,_,_,_,_,_,hdom,hF⟩ := hasDerivAt_quartic_elliptic_chart hA hB hy hQ
  obtain ⟨hu1,hu2,hu,he,hyEq⟩ := quartic_chart_data hA hy hQ
  have hφ : HasDerivAt φ _ y := (Real.hasDerivAt_arcsin hu1.ne' hu2.ne).comp y hu.hasDerivAt
  have hstrict : |φ y| < Real.pi/2 := by
    refine abs_lt.2 ⟨?_, ?_⟩
    · exact (Real.neg_pi_div_two_lt_arcsin).2 hu1
    · exact (Real.arcsin_lt_pi_div_two).2 hu2
  have hz : Real.sin (φ y) ^ 2 = (u y)^2 := by rw [show φ y = Real.arcsin (u y) from rfl,Real.sin_arcsin hu1.le hu2.le]
  have hrat : (1-n*Real.sin (φ y)^2) ≠ 0 ∧
      c*(1-n*Real.sin (φ y)^2)⁻¹ - D⁻¹ = (1-y^2)/(C+D*y^2) := by
    rw [hz]
    rcases lt_or_gt_of_ne hA with hneg|hpos
    · have hP : ellipticChartPositive A = 0 := by
        rw [ellipticChartPositive,abs_of_neg hneg,div_neg,div_self hA]; norm_num
      have hW' : 1-n*(u y)^2 = (C+D*y^2)/(C+D) := by
        simp only [n,chartCharacteristic,hP,zero_mul,sub_zero,one_mul,zero_add] at hyEq ⊢
        rw [hyEq]
        field_simp [hCD]
        ring
      refine ⟨hW' ▸ div_ne_zero hW hCD,?_⟩
      simp only [hW',c,chartPiCoefficient,hP,zero_mul,sub_zero,zero_add,one_div]
      field_simp [hD,hW]
      ring
    · have hP : ellipticChartPositive A = 1 := by
        rw [ellipticChartPositive,abs_of_pos hpos,div_self hA]; norm_num
      have hW' : 1-n*(u y)^2 = (C+D*y^2)/C := by
        simp only [n,chartCharacteristic,hP,sub_self,zero_mul,one_mul,add_zero] at hyEq ⊢
        rw [← hyEq]
        field_simp [hC]; ring
      refine ⟨hW' ▸ div_ne_zero hW hC,?_⟩
      simp only [hW',c,chartPiCoefficient,hP,sub_self,one_mul,zero_div,add_zero]
      field_simp [hC,hD,hW]
      ring
  have hπ : RealEllipticPiDomain n (φ y) m := ⟨hdom,hrat.1, fun _ => hstrict⟩
  have dF := hasDerivAt_realEllipticF_comp hdom hφ rfl
  have dkF := (dF.const_mul (k y)).congr_of_eventuallyEq (he.mono fun v hv => by
    exact (show k v * realEllipticF (φ v) m = _ from congrArg (· * realEllipticF (φ v) m) hv))
  have hval := dkF.unique hF
  have dPi := hasDerivAt_realEllipticPi_comp hπ hφ rfl rfl
  refine ⟨hπ, ((((dPi.const_mul c).sub (dF.div_const D)).const_mul (k y)).congr_deriv ?_).congr_of_eventuallyEq ?_⟩
  · rw [← hrat.2, ← hval,div_eq_mul_inv]
    ring
  · filter_upwards [he] with v hv
    change k v * (c * realEllipticPi n (φ v) m - realEllipticF (φ v) m / D) = _
    rw [show k v = k y from hv]
    rfl

theorem hasDerivAt_cosecant_half_angle {σ e f t : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (h : 0 < σ * Real.sin (e+f*t)) :
    let s := Real.sin (e+f*t)
    let y := fun v => Real.cos (e+f*v)/(1+σ*Real.sin (e+f*v))
    y t^2 = (1-σ*s)/(1+σ*s) ∧ HasDerivAt y (-(σ*f)/(1+σ*s)) t := by
  have h1 : 0 < 1+σ*Real.sin (e+f*t) := by linarith
  have hσ2 : σ^2=1 := by rcases hσ with rfl|rfl <;> norm_num
  have hu : HasDerivAt (fun v => e+f*v) f t := by
    simpa using ((hasDerivAt_id' t).const_mul f).const_add e
  refine ⟨by simpa only [div_eq_mul_inv] using cos_div_one_add_sign_mul_sin_sq hσ h, ?_⟩
  refine (hu.cos.fun_div ((hu.sin.const_mul σ).const_add 1) h1.ne').congr_deriv ?_
  have htrig := Real.sin_sq_add_cos_sq (e+f*t)
  generalize Real.sin (e+f*t) = s at htrig h1 ⊢
  generalize Real.cos (e+f*t) = c at htrig ⊢
  generalize hd : 1+σ*s = D at h1 ⊢
  field_simp [h1.ne']
  rw [← hd]
  linear_combination -σ*f*htrig + f*s*hσ2

theorem hasDerivAt_cosecant_chart {a b e f t σ : ℝ} (hf : f ≠ 0)
    (hab : a^2-b^2 ≠ 0) (hσ : σ = 1 ∨ σ = -1) (h : 0 < σ * Real.sin (e+f*t))
    (hU : 0 < a+b*(Real.sin (e+f*t))⁻¹) :
    let A := a+σ*b
    let B := σ*b-a
    let y := fun v => Real.cos (e+f*v)/(1+σ*Real.sin (e+f*v))
    let P := ellipticChartPositive A
    let N := 1-P
    let s := Real.sin (e+f*t)
    (1+σ*s ≠ 0 ∧ A ≠ 0 ∧ B ≠ 0 ∧ P+N*(1+A/B) ≠ 0 ∧ P+|y t| ≠ 0 ∧
      0 ≤ N*(1-y t^2)/(P+N*(1+A/B)) ∧ 0 < P*A+N*B ∧
      -1 ≤ ellipticChartArgument A B (y t) ∧ ellipticChartArgument A B (y t) ≤ 1 ∧
      RealEllipticDomain (ellipticChartAmplitude A B (y t)) (ellipticChartParameter A B)) ∧
    HasDerivAt (fun v => (-2/f) * (ellipticChartFactor A B (y v) *
      realEllipticF (ellipticChartAmplitude A B (y v)) (ellipticChartParameter A B)))
      ((Real.sin (e+f*t))⁻¹ * (√(a+b*(Real.sin (e+f*t))⁻¹))⁻¹) t := by
  dsimp only
  let s := Real.sin (e+f*t)
  let A := a+σ*b
  let B := σ*b-a
  let D := 1+σ*s
  let U := a+b*s⁻¹
  let y := fun v => Real.cos (e+f*v)/(1+σ*Real.sin (e+f*v))
  have h0 : s ≠ 0 := right_ne_zero_of_mul h.ne'
  have hσ2 : σ^2=1 := by rcases hσ with rfl|rfl <;> norm_num
  have hD : 0 < D := by dsimp [D,s]; linarith
  have hA : A ≠ 0 := fun h0 => hab (by dsimp [A] at h0; linear_combination (a-σ*b)*h0 + b^2*hσ2)
  have hB : B ≠ 0 := fun h0 => hab (by dsimp [B] at h0; linear_combination -(a+σ*b)*h0 + b^2*hσ2)
  obtain ⟨hy,hd⟩ := hasDerivAt_cosecant_half_angle hσ h
  have h1 : 1-y t^2 = 2*(σ*s)/D := by
    change 1 - (Real.cos (e+f*t)/(1+σ*Real.sin (e+f*t)))^2 = _
    rw [hy]; change 1-(1-σ*s)/D = _
    field_simp [hD.ne']; dsimp [D]; ring
  have h2 : A+B*y t^2 = 2*(σ*s)*U/D := by
    change A+B*(Real.cos (e+f*t)/(1+σ*Real.sin (e+f*t)))^2 = _
    rw [hy]; change A+B*((1-σ*s)/D) = _
    dsimp only [D,A,B,U] at hD ⊢
    field_simp [hD.ne',h0]; ring
  obtain ⟨h3,h4,h5,h6,h7,h8,h9,hF⟩ := hasDerivAt_quartic_elliptic_chart hA hB
    (sub_pos.mp (h1 ▸ div_pos (mul_pos two_pos h) hD : 0 < 1-y t^2))
    (h2 ▸ div_pos (mul_pos (mul_pos two_pos h) hU) hD)
  refine ⟨⟨hD.ne',hA,hB,h3,h4,h5,h6,h7,h8,h9⟩, ((hF.comp t hd).const_mul (-2/f)).congr_deriv ?_⟩
  change (-2/f) * ((√((1-y t^2)*(A+B*y t^2)))⁻¹ * (-(σ*f)/D)) = s⁻¹*(√U)⁻¹
  have he : (1-y t^2)*(A+B*y t^2) = (2*(σ*s)/D)^2*U := by rw [h1,h2]; ring
  rw [he,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (div_pos (mul_pos two_pos h) hD).le]
  have hs0 : σ ≠ 0 := left_ne_zero_of_mul h.ne'
  field_simp [hf,hD.ne',h0,hs0,(Real.sqrt_pos.2 hU).ne']
  change s / (s * √U) = 1 / √U
  field_simp [h0,(Real.sqrt_pos.2 hU).ne']

theorem sine_sign_chart {e f t : ℝ} (h : Real.sin (e+f*t) ≠ 0) :
    let s := fun v => Real.sin (e+f*v)
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ᶠ v in 𝓝 t, 0 < σ*s v ∧ s v / |s v| = σ := by
  let s := fun v => Real.sin (e+f*v)
  have hC : ContinuousAt s t := (Real.continuous_sin.continuousAt.comp
    ((continuousAt_id.const_mul f).const_add e))
  rcases lt_or_gt_of_ne h with h|h
  · refine ⟨-1, .inr rfl, (hC.eventually_lt_const h).mono fun v hv => ?_⟩
    exact ⟨by linarith, by rw [abs_of_neg hv,div_neg,div_self hv.ne]⟩
  · refine ⟨1, .inl rfl, (hC.eventually_const_lt h).mono fun v hv => ?_⟩
    exact ⟨by simpa using hv, by rw [abs_of_pos hv,div_self hv.ne']⟩


theorem hasDerivAt_cosecant_rational_chart {a b e f t σ C D : ℝ} (hf : f ≠ 0)
    (hab : a^2-b^2 ≠ 0) (hσ : σ = 1 ∨ σ = -1) (h : 0 < σ * Real.sin (e+f*t))
    (hU : 0 < a+b*(Real.sin (e+f*t))⁻¹) (hC : C ≠ 0) (hD : D ≠ 0) (hCD : C+D ≠ 0)
    (hW : C+D*(Real.cos (e+f*t)/(1+σ*Real.sin (e+f*t)))^2 ≠ 0) :
    let A := a+σ*b
    let B := σ*b-a
    let y := fun v => Real.cos (e+f*v)/(1+σ*Real.sin (e+f*v))
    let k := ellipticChartFactor A B
    let φ := ellipticChartAmplitude A B
    let m := ellipticChartParameter A B
    let n := chartCharacteristic A B C D
    let c := chartPiCoefficient A C D
    let s := Real.sin (e+f*t)
    ((1-y t^2)/(C+D*y t^2) = (2*(σ*s))/((C+D)+(C-D)*(σ*s)) ∧ RealEllipticPiDomain n (φ (y t)) m) ∧
    HasDerivAt (fun v => (-2/f) * (k (y v) * (c * realEllipticPi n (φ (y v)) m - realEllipticF (φ (y v)) m / D)))
      (s⁻¹ * (√(a+b*s⁻¹))⁻¹ * ((1-y t^2)/(C+D*y t^2))) t := by
  dsimp only
  let s := Real.sin (e+f*t)
  let y := fun v => Real.cos (e+f*v)/(1+σ*Real.sin (e+f*v))
  let A := a+σ*b
  let B := σ*b-a
  let U := a+b*s⁻¹
  have hs0 : s ≠ 0 := right_ne_zero_of_mul h.ne'
  have hσ0 : σ ≠ 0 := left_ne_zero_of_mul h.ne'
  have hden : 0 < 1+σ*s := by dsimp [s]; linarith
  obtain ⟨⟨_,hA,hB,_,_,_,_,_,_,_⟩,_⟩ := hasDerivAt_cosecant_chart hf hab hσ h hU
  obtain ⟨hy,hd⟩ := hasDerivAt_cosecant_half_angle hσ h
  change y t^2 = (1-σ*s)/(1+σ*s) at hy
  have h1 : 1-y t^2 = 2*(σ*s)/(1+σ*s) := by rw [hy]; field_simp [hden.ne']; ring
  have h2 : A+B*y t^2 = 2*(σ*s)*U/(1+σ*s) := by
    rw [hy]
    dsimp only [A,B,U]
    field_simp [hs0,hden.ne']; ring
  have he : (C+D*y t^2)*(1+σ*s) = (C+D)+(C-D)*(σ*s) := by
    rw [hy]; field_simp [hden.ne']; ring
  obtain ⟨hdom,hPi⟩ := hasDerivAt_quartic_rational_elliptic hA hB hC hD hCD
    (sub_pos.mp (h1 ▸ div_pos (mul_pos two_pos h) hden : 0 < 1-y t^2))
    (h2 ▸ div_pos (mul_pos (mul_pos two_pos h) hU) hden) hW
  refine ⟨⟨?_,hdom⟩, ((hPi.comp t hd).const_mul (-2/f)).congr_deriv ?_⟩
  · change (1-y t^2)/(C+D*y t^2) = _
    rw [← he,h1,div_div, mul_comm (C+D*y t^2)]
  · change (-2/f) * (((1-y t^2)/(C+D*y t^2))*(√((1-y t^2)*(A+B*y t^2)))⁻¹ * (-(σ*f)/(1+σ*s))) = _
    have he : (1-y t^2)*(A+B*y t^2) = (2*(σ*s)/(1+σ*s))^2*U := by rw [h1,h2]; ring
    rw [he,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (div_pos (mul_pos two_pos h) hden).le]
    have hr : √U ≠ 0 := (Real.sqrt_pos.2 hU).ne'
    change _ = s⁻¹ * (√U)⁻¹ * ((1-y t^2)/(C+D*y t^2))
    field_simp [hf,hden.ne',hσ0,hs0,hr,hW]
    rw [mul_comm (y t^2) D]
    change (1-y t^2)*s / ((C+D*y t^2)*s) = (1-y t^2)/(C+D*y t^2)
    have hv0 : C+D*y t^2 ≠ 0 := hW
    field_simp [hs0,hv0]

/-- The elliptic F and Π expression for the real cosecant charts. The optional pair is the
coefficients of a second affine cosecant factor in the denominator (with cosecant in the
numerator). Without that pair the integrand is just the reciprocal of the radical. -/
def realCosecantEllipticPiResult (θ a b f : Expr) (weight : Option (Expr × Expr)) : Expr :=
  let s := Expr.app1 .sin θ
  let σ := Expr.app2 .div s (.app1 .abs s)
  let A := Expr.app2 .add a (.app2 .mul σ b)
  let B := Expr.app2 .sub (.app2 .mul σ b) a
  let y := Expr.app2 .div (.app1 .cos θ) (.app2 .add (.int 1) (.app2 .mul σ s))
  let P := Expr.app2 .div (.app2 .add (.int 1) (.app2 .div A (.app1 .abs A))) (.int 2)
  let N := Expr.app2 .sub (.int 1) P
  let r := Expr.app2 .add (.int 1) (.app2 .div A B)
  let z := Expr.app2 .div (.app2 .mul N (.app2 .sub (.int 1) (.pow y (.int 2)))) (.app2 .add P (.app2 .mul N r))
  let φ := Expr.app1 .arcsin (.app2 .add (.app2 .mul P y) (.app2 .root z (.int 2)))
  let m := Expr.app2 .add (.app2 .mul P (.app2 .div (.app1 .neg B) A)) (.app2 .mul N r)
  let k := Expr.app2 .div (.app2 .sub P (.app2 .div (.app2 .mul N y) (.app2 .add P (.app1 .abs y))))
    (.app2 .root (.app2 .add (.app2 .mul P A) (.app2 .mul N B)) (.int 2))
  let (C,D,g) := match weight with
    | none => (Expr.int 1, Expr.int 1, Expr.app2 .mul (.app2 .div (.int (-2)) f) σ)
    | some (c,d) => (Expr.app2 .add c (.app2 .mul σ d), Expr.app2 .sub (.app2 .mul σ d) c, Expr.app2 .div (.int (-2)) f)
  let CD := Expr.app2 .add C D
  let n := Expr.app2 .add (.app2 .mul P (.app2 .div (.app1 .neg D) C))
    (.app2 .mul N (.app2 .div (.app2 .mul D r) CD))
  let coeff := Expr.app2 .add (.app2 .mul P (.app2 .div CD (.app2 .mul C D))) (.app2 .div N D)
  let F := Expr.head ⟨"rubi1", "EllipticF"⟩ (.args [φ,m])
  let piExpr := Expr.head ⟨"rubi1", "EllipticPi"⟩ (.args [n,φ,m])
  .app2 .mul g (.app2 .mul k (.app2 .sub (.app2 .mul coeff piExpr) (.app2 .div F D)))


def chartECoefficient (A B : ℝ) : ℝ := ellipticChartPositive A * (A/B) + (1-ellipticChartPositive A)

private theorem hasDerivAt_quartic_tangent {A B y : ℝ} (hy : y^2 < 1) (hQ : 0 < A+B*y^2) :
    HasDerivAt (fun u => u * √((1-u^2)*(A+B*u^2))/(1-u^2))
      (((A+B)/(1-y^2) - B*(1-y^2)) * (√((1-y^2)*(A+B*y^2)))⁻¹) y := by
  let W := fun u : ℝ => 1-u^2
  let V := fun u : ℝ => A+B*u^2
  let Q := fun u => W u * V u
  have hW : 0 < W y := sub_pos.mpr hy
  have hQV : 0 < Q y := mul_pos hW hQ
  have h1 : HasDerivAt W (-(2*y)) y := by
    simpa [W] using (((hasDerivAt_id' y).pow 2).const_sub 1)
  have h2 : HasDerivAt V (B*(2*y)) y := by
    simpa [V] using ((((hasDerivAt_id' y).pow 2).const_mul B).const_add A)
  refine ((((hasDerivAt_id' y).mul ((h1.mul h2).sqrt hQV.ne')).div h1 hW.ne')).congr_deriv ?_
  have hs := Real.sq_sqrt hQV.le
  change ((1 * √(Q y) + y * ((-(2*y)*V y + W y*(B*(2*y))) / (2*√(Q y)))) * W y -
     y * √(Q y) * (-(2*y))) / (W y)^2 = _
  simp only [one_mul]
  change _ = ((A+B)/W y-B*W y)*(√(Q y))⁻¹
  field_simp [hW.ne',(Real.sqrt_pos.2 hQV).ne']
  linear_combination (W y + 2*y^2) * hs + (by ring : (W y + 2*y^2)*Q y + y*((-(2*y)*V y + W y*(B*(2*y))))*W y/2 - ((A+B)*W y-B*(W y)^3) = 0)

private theorem quartic_chart_e_identity {A B y : ℝ} (ha : A ≠ 0) (hB : B ≠ 0) (hy : y^2 < 1)
    (hQ : 0 < A+B*y^2) :
    let φ := ellipticChartAmplitude A B
    let m := ellipticChartParameter A B
    let c := chartECoefficient A B
    ellipticChartPositive A+c - c*(1-m*Real.sin (φ y)^2) = 1-y^2 := by
  obtain ⟨hu1,hu2,_,_,hyEq⟩ := quartic_chart_data ha hy hQ
  dsimp only at hu1 hu2 hyEq ⊢
  rw [ellipticChartAmplitude, Real.sin_arcsin hu1.le hu2.le]
  rcases lt_or_gt_of_ne ha with hn|hp
  · have hP : ellipticChartPositive A = 0 := by
      rw [ellipticChartPositive,abs_of_neg hn,div_neg,div_self ha]; norm_num
    simp only [ellipticChartParameter,chartECoefficient,hP,sub_zero,zero_mul,one_mul,zero_add] at hyEq ⊢
    rw [hyEq]
  · have hP : ellipticChartPositive A = 1 := by
      rw [ellipticChartPositive,abs_of_pos hp,div_self ha]; norm_num
    simp only [ellipticChartParameter,chartECoefficient,hP,sub_self,zero_mul,one_mul,zero_add,add_zero] at hyEq ⊢
    rw [hyEq]; field_simp [ha,hB]; ring


theorem hasDerivAt_quartic_inverse_gap {A B y : ℝ} (hA : A ≠ 0) (hB : B ≠ 0) (hAB : A+B ≠ 0)
    (hy : y^2 < 1) (hQ : 0 < A+B*y^2) :
    let k := ellipticChartFactor A B
    let φ := ellipticChartAmplitude A B
    let m := ellipticChartParameter A B
    let c := chartECoefficient A B
    let P := ellipticChartPositive A
    HasDerivAt (fun u => (u * √((1-u^2)*(A+B*u^2))/(1-u^2) +
      B*(k u * ((P+c)*realEllipticF (φ u) m - c*realEllipticE (φ u) m))) / (A+B))
      ((1-y^2)⁻¹*(√((1-y^2)*(A+B*y^2)))⁻¹) y := by
  dsimp only
  let k := ellipticChartFactor A B
  let φ := ellipticChartAmplitude A B
  let m := ellipticChartParameter A B
  let c := chartECoefficient A B
  let P := ellipticChartPositive A
  let Q := (1-y^2)*(A+B*y^2)
  obtain ⟨_,_,_,_,_,_,hdom,hF⟩ := hasDerivAt_quartic_elliptic_chart hA hB hy hQ
  obtain ⟨hu1,hu2,hu,hk,_⟩ := quartic_chart_data hA hy hQ
  have hφ : HasDerivAt φ _ y := (Real.hasDerivAt_arcsin hu1.ne' hu2.ne).comp y hu.hasDerivAt
  let S := 1-m*Real.sin (φ y)^2
  have hS : 0 < S := by simpa [S,φ,m] using hdom 1 (by simp)
  have hE0 := hasDerivAt_realEllipticE_comp hφ (rfl : 1-m*Real.sin (φ y)^2 = S)
  have hF0 := hasDerivAt_realEllipticF_comp hdom hφ (rfl : 1-m*Real.sin (φ y)^2 = S)
  let dφ := deriv φ y
  have hdφ := hφ.deriv
  have alg : k y * (√S * dφ) = S * (k y * ((√S)⁻¹ * dφ)) := by
    field_simp [(Real.sqrt_pos.2 hS).ne']
    rw [← Real.sq_sqrt hS.le, Real.sqrt_sq (Real.sqrt_nonneg S)]
    ring
  have hE := ((hE0.const_mul (k y)).congr_deriv (by
    simpa only [dφ,hdφ] using alg)).congr_of_eventuallyEq (hk.mono fun v hv =>
      show k v * realEllipticE (φ v) m = k y * _ from congrArg (· * realEllipticE (φ v) m) hv)
  have heq := ((hF0.const_mul (k y)).congr_of_eventuallyEq (hk.mono fun v hv =>
      show k v * realEllipticF (φ v) m = k y * _ from congrArg (· * realEllipticF (φ v) m) hv)).unique hF
  have he : HasDerivAt (fun u => k u * realEllipticE (φ u) m) (S*(√Q)⁻¹) y := by
    rw [← heq]; exact hE
  have hw : HasDerivAt (fun u => k u * ((P+c)*realEllipticF (φ u) m-c*realEllipticE (φ u) m))
      ((1-y^2)*(√Q)⁻¹) y := by
    refine ((((hF.const_mul (P+c)).sub (he.const_mul c)).congr_deriv ?_).congr_of_eventuallyEq ?_)
    · change (P+c)*(√Q)⁻¹ - c*(S*(√Q)⁻¹) = _
      rw [← show P+c-c*S = _ from quartic_chart_e_identity hA hB hy hQ]
      ring
    · exact .of_forall fun u => by
        change k u * ((P+c)*realEllipticF (φ u) m-c*realEllipticE (φ u) m) =
          (P+c)*(k u*realEllipticF (φ u) m)-c*(k u*realEllipticE (φ u) m)
        ring
  refine (((hasDerivAt_quartic_tangent hy hQ).add (hw.const_mul B)).div_const (A+B)).congr_deriv ?_
  change (((A+B)/(1-y^2)-B*(1-y^2))*(√Q)⁻¹+B*((1-y^2)*(√Q)⁻¹))/(A+B) = _
  rw [show ((A+B)/(1-y^2)-B*(1-y^2))*(√Q)⁻¹+B*((1-y^2)*(√Q)⁻¹) =
    (A+B)*((1-y^2)⁻¹*(√Q)⁻¹) by rw [div_eq_mul_inv]; ring]
  exact mul_div_cancel_left₀ _ hAB


/-- The real elliptic primitive for `csc θ * (c+d*csc θ)/√(a+b*csc θ)`. -/
theorem hasDerivAt_cosecant_weighted_chart {a b c d e f t σ : ℝ} (hf : f ≠ 0)
    (hab : a^2-b^2 ≠ 0) (hb : b ≠ 0) (hσ : σ = 1 ∨ σ = -1) (h : 0 < σ * Real.sin (e+f*t))
    (hU : 0 < a+b*(Real.sin (e+f*t))⁻¹) :
    let A := a+σ*b
    let B := σ*b-a
    let y := fun v => Real.cos (e+f*v)/(1+σ*Real.sin (e+f*v))
    let s := Real.sin (e+f*t)
    let k := ellipticChartFactor A B
    let φ := ellipticChartAmplitude A B
    let m := ellipticChartParameter A B
    let j := chartECoefficient A B
    let P := ellipticChartPositive A
    (A+B ≠ 0 ∧ 0 < 1-y t^2 ∧ 0 < A+B*(y t)^2) ∧
    HasDerivAt (fun v => (-2/f) * ((c-σ*d)*(k (y v)*realEllipticF (φ (y v)) m) +
      (2*σ*d)*((y v * √((1-(y v)^2)*(A+B*(y v)^2))/(1-(y v)^2) +
        B*(k (y v)*((P+j)*realEllipticF (φ (y v)) m-j*realEllipticE (φ (y v)) m))) / (A+B))))
      (s⁻¹*(√(a+b*s⁻¹))⁻¹*(c+d*s⁻¹)) t := by
  dsimp only
  let s := Real.sin (e+f*t)
  let A := a+σ*b
  let B := σ*b-a
  let D := 1+σ*s
  let U := a+b*s⁻¹
  let y := fun v => Real.cos (e+f*v)/(1+σ*Real.sin (e+f*v))
  have h0 : s ≠ 0 := right_ne_zero_of_mul h.ne'
  have hσ2 : σ^2=1 := by rcases hσ with rfl|rfl <;> norm_num
  have hD : 0 < D := by dsimp [D,s]; linarith
  have hA : A ≠ 0 := fun h0 => hab (by dsimp [A] at h0; linear_combination (a-σ*b)*h0 + b^2*hσ2)
  have hB : B ≠ 0 := fun h0 => hab (by dsimp [B] at h0; linear_combination -(a+σ*b)*h0 + b^2*hσ2)
  obtain ⟨hy,hd⟩ := hasDerivAt_cosecant_half_angle hσ h
  have h1 : 1-y t^2 = 2*(σ*s)/D := by
    change 1 - (Real.cos (e+f*t)/(1+σ*Real.sin (e+f*t)))^2 = _
    rw [hy]; change 1-(1-σ*s)/D = _
    field_simp [hD.ne']; dsimp [D]; ring
  have h2 : A+B*y t^2 = 2*(σ*s)*U/D := by
    change A+B*(Real.cos (e+f*t)/(1+σ*Real.sin (e+f*t)))^2 = _
    rw [hy]; change A+B*((1-σ*s)/D) = _
    dsimp only [D,A,B,U] at hD ⊢
    field_simp [hD.ne',h0]; ring
  have hy' : (y t)^2 < 1 := sub_pos.mp (h1 ▸ div_pos (mul_pos two_pos h) hD)
  have hV : 0 < A+B*(y t)^2 := h2 ▸ div_pos (mul_pos (mul_pos two_pos h) hU) hD
  have hσ0 := left_ne_zero_of_mul h.ne'
  have hAB : A+B ≠ 0 := by
    rw [show A+B=2*σ*b by dsimp [A,B]; ring]
    exact mul_ne_zero (mul_ne_zero two_ne_zero hσ0) hb
  obtain ⟨_,_,_,_,_,_,_,dF⟩ := hasDerivAt_quartic_elliptic_chart hA hB hy' hV
  have dG := hasDerivAt_quartic_inverse_gap hA hB hAB hy' hV

  have hW := sub_pos.mpr hy'
  let Q := (1-(y t)^2)*(A+B*(y t)^2)
  have he : Q = (2*(σ*s)/D)^2*U := by dsimp only [Q]; rw [h1,h2]; ring
  have hbase : (-2/f)*((√Q)⁻¹*(-(σ*f)/D)) = s⁻¹*(√U)⁻¹ := by
    rw [he,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (div_pos (mul_pos two_pos h) hD).le]
    have hr := (Real.sqrt_pos.2 hU).ne'
    field_simp [hf,hD.ne',h0,hσ0,hr]
    change s / (s * √U) = 1 / √U
    field_simp [h0,hr]
  refine ⟨⟨hAB,hW,hV⟩, ((((dF.const_mul (c-σ*d)).add (dG.const_mul (2*σ*d))).comp t hd).const_mul (-2/f)).congr_deriv ?_⟩
  change (-2/f)*(((c-σ*d)*(√Q)⁻¹+2*σ*d*((1-(y t)^2)⁻¹*(√Q)⁻¹))*(-(σ*f)/D)) = _
  calc
    _ = ((-2/f)*((√Q)⁻¹*(-(σ*f)/D)))*(c-σ*d+2*σ*d*(1-(y t)^2)⁻¹) := by ring
    _ = _ := by
      rw [hbase,h1]
      congr 1
      change _ = c+d*s⁻¹
      field_simp [hD.ne',h0,hσ0]
      dsimp only [D]
      ring

end OSR.Toolkit
