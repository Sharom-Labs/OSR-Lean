module

public import OSR.Heads.PolyLog
public import OSR.Toolkit.ArctanByParts
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import OSR.RubiExtension.Chapter03.Section03_05.ExponentialLetterCoverage
import OSR.RubiExtension.Chapter03.Section03_05.ExponentialLogKernel

@[expose] public noncomputable section

/-! # The exponential ratio inside a single logarithm

The quotient is used to compute slopes only. No factorization of a
principal logarithm is asserted. -/

namespace OSR.RubiExtension.Logarithms

section Slopes

variable {K : Type} [NontriviallyNormedField K]

private theorem log_one_sub_of_exp {ℓ w : K → K} {x κ : K}
    (hW : HasDerivAt w (κ*w x) x)
    (hℓ : HasDerivAt ℓ (1-w x)⁻¹ (1-w x)) :
    HasDerivAt (fun t => ℓ (1-w t)) (-κ*w x/(1-w x)) x := by
  apply (hℓ.comp x (hW.const_sub 1)).congr_deriv
  rw [div_eq_mul_inv]; ring

private theorem log_ratio_of_exp {ℓ u w₁ w₂ : K → K} {c κ x : K}
    (hc : c ≠ 0) (h₁ : 1-w₁ x ≠ 0) (h₂ : 1-w₂ x ≠ 0)
    (d₁ : HasDerivAt w₁ (κ*w₁ x) x) (d₂ : HasDerivAt w₂ (κ*w₂ x) x)
    (hu : ∀ t, u t = c*(1-w₁ t)/(1-w₂ t))
    (hℓ : HasDerivAt ℓ (u x)⁻¹ (u x)) :
    HasDerivAt (fun t => ℓ (u t)) (-κ*w₁ x/(1-w₁ x) - -κ*w₂ x/(1-w₂ x)) x := by
  rw [show u = _ from funext hu] at hℓ ⊢
  have du := ((d₁.const_sub 1).const_mul c).div (d₂.const_sub 1) h₂
  apply (hℓ.comp x du).congr_deriv
  field_simp [hc, h₁, h₂]

private theorem normalize_direct {ℓ u w₁ w₂ V N₁ N₂ : K → K} {c κ x P : K}
    (hc : c ≠ 0) (h₁ : 1-w₁ x ≠ 0) (h₂ : 1-w₂ x ≠ 0)
    (d₁ : HasDerivAt w₁ (κ*w₁ x) x) (d₂ : HasDerivAt w₂ (κ*w₂ x) x)
    (hu : ∀ t, u t = c*(1-w₁ t)/(1-w₂ t))
    (hL : HasDerivAt ℓ (u x)⁻¹ (u x))
    (hℓ₁ : HasDerivAt ℓ (1-w₁ x)⁻¹ (1-w₁ x))
    (hℓ₂ : HasDerivAt ℓ (1-w₂ x)⁻¹ (1-w₂ x))
    (hV : HasDerivAt V P x)
    (hN₁ : HasDerivAt N₁ (P*ℓ (1-w₁ x)) x) (hN₂ : HasDerivAt N₂ (P*ℓ (1-w₂ x)) x) :
    HasDerivAt (fun t => V t*(ℓ (u t)-ℓ (1-w₁ t)+ℓ (1-w₂ t))+N₁ t-N₂ t)
      (P*ℓ (u x)) x := by
  have dB₁ := log_one_sub_of_exp d₁ hℓ₁
  have dB₂ := log_one_sub_of_exp d₂ hℓ₂
  have dL := log_ratio_of_exp hc h₁ h₂ d₁ d₂ hu hL
  have h := ((dL.sub dB₁).add dB₂)
  apply (((hV.mul h).add hN₁).sub hN₂).congr_deriv
  simp only [Pi.add_apply, Pi.sub_apply]; ring

end Slopes

private theorem complex_polyLogPlane_to_log_cut {w : ℂ} (h : w ∈ Heads.polyLogPlane) :
    1-w ∈ Complex.slitPlane := by
  rcases h with h | h
  · exact .inr (by simp [h])
  · exact .inl (by simpa using sub_pos.2 h)

theorem affine_exp_ratio_eq {z σ a b η : ℂ} (hz : z+σ ≠ 0) (hσ : σ ≠ 0) (hB : a-b*η ≠ 0) :
    a+b*(η*((z-σ)*(z+σ)⁻¹)) =
      (a-b*η)*(1-(-(a+b*η)/(σ*(a-b*η)))*z)/(1-(-σ⁻¹)*z) := by
  have hden : 1-(-σ⁻¹)*z = (z+σ)/σ := by field_simp [hσ]; ring
  rw [hden]
  field_simp [hz, hσ, hB]; ring

open Filter Topology

theorem exp_weighted_direct_complex {T z V N₁ N₂ : ℂ → ℂ} {a b η σ κ x P : ℂ}
    (R : OSR.Toolkit.ExponentialRatioInArctanByParts T z η σ κ x)
    (hB : a-b*η ≠ 0) (hU : a+b*T x ∈ Complex.slitPlane)
    (hw₁ : (-(a+b*η)/(σ*(a-b*η)))*z x ∈ Heads.polyLogPlane)
    (hw₂ : (-σ⁻¹)*z x ∈ Heads.polyLogPlane)
    (hV : HasDerivAt V P x)
    (hN₁ : HasDerivAt N₁ (P*Complex.log (1-(-(a+b*η)/(σ*(a-b*η)))*z x)) x)
    (hN₂ : HasDerivAt N₂ (P*Complex.log (1-(-σ⁻¹)*z x)) x) :
    let w₁ := fun t => (-(a+b*η)/(σ*(a-b*η)))*z t
    let w₂ := fun t => (-σ⁻¹)*z t
    HasDerivAt (fun t => V t*(Complex.log (a+b*T t)-Complex.log (1-w₁ t)+Complex.log (1-w₂ t))+
      N₁ t-N₂ t) (P*Complex.log (a+b*T x)) x := by
  dsimp only
  let w₁ := fun t => (-(a+b*η)/(σ*(a-b*η)))*z t
  let w₂ := fun t => (-σ⁻¹)*z t
  let u := fun t => (a-b*η)*(1-w₁ t)/(1-w₂ t)
  have hσ : σ ≠ 0 := fun h => by simpa [h] using R.sq
  have d₁ : HasDerivAt w₁ (κ*w₁ x) x := (R.deriv.const_mul _).congr_deriv (by dsimp [w₁]; ring)
  have d₂ : HasDerivAt w₂ (κ*w₂ x) x := (R.deriv.const_mul _).congr_deriv (by dsimp [w₂]; ring)
  have hL₁ : 1-w₁ x ∈ Complex.slitPlane := complex_polyLogPlane_to_log_cut hw₁
  have hL₂ : 1-w₂ x ∈ Complex.slitPlane := complex_polyLogPlane_to_log_cut hw₂
  have eqU : (fun t => a+b*T t) =ᶠ[𝓝 x] u := by
    filter_upwards [(R.deriv.continuousAt.add continuousAt_const).eventually_ne R.ne] with t ht
    change a+b*T t = u t
    rw [R.eq]
    exact affine_exp_ratio_eq ht hσ hB
  have hU' : u x ∈ Complex.slitPlane := eqU.self_of_nhds ▸ hU
  have h := normalize_direct (u := u) (w₁ := w₁) (w₂ := w₂) (x := x) hB (Complex.slitPlane_ne_zero hL₁) (Complex.slitPlane_ne_zero hL₂)
    d₁ d₂ (fun _ => rfl) (Complex.hasDerivAt_log hU')
    (Complex.hasDerivAt_log hL₁) (Complex.hasDerivAt_log hL₂) hV hN₁ hN₂
  apply (h.congr_deriv (by rw [← eqU.self_of_nhds])).congr_of_eventuallyEq
  exact eqU.mono (fun t ht => by
    change a+b*T t = u t at ht
    change V t*(Complex.log (a+b*T t)-Complex.log (1-w₁ t)+Complex.log (1-w₂ t))+N₁ t-N₂ t = _
    rw [ht])

/-- The fixed-orientation version of the weighted exponential terminal.
`J'=V` supplies just the extra polynomial correction for the change of
letter rates. The two residuals use their own normalized letters. -/
theorem exp_weighted_conditional_complex {T z V J N₁ N₂ : ℂ → ℂ} {a b η σ κ x P : ℂ}
    (R : OSR.Toolkit.ExponentialRatioInArctanByParts T z η σ κ x)
    (hB : a-b*η ≠ 0) (hU : a+b*T x ∈ Complex.slitPlane) (leftRecip rightRecip : Bool)
    (hV : HasDerivAt V P x) (hJ : HasDerivAt J (V x) x) :
    let w₁ := fun t => (-(a+b*η)/(σ*(a-b*η)))*z t
    let w₂ := fun t => (-σ⁻¹)*z t
    let B₁ := fun t => Complex.log (1-orientedExpLetter leftRecip (w₁ t))
    let B₂ := fun t => Complex.log (1-orientedExpLetter rightRecip (w₂ t))
    let ν := expLetterSlopeShift leftRecip κ-expLetterSlopeShift rightRecip κ
    complexExpLetterChartDomain leftRecip (w₁ x) → complexExpLetterChartDomain rightRecip (w₂ x) →
    HasDerivAt N₁ (P*B₁ x) x → HasDerivAt N₂ (P*B₂ x) x →
    HasDerivAt (fun t => V t*(Complex.log (a+b*T t)-B₁ t+B₂ t)-ν*J t+N₁ t-N₂ t)
      (P*Complex.log (a+b*T x)) x := by
  dsimp only
  intro h₁ h₂ hN₁ hN₂
  let w₁ := fun t => (-(a+b*η)/(σ*(a-b*η)))*z t
  let w₂ := fun t => (-σ⁻¹)*z t
  let u := fun t => (a-b*η)*(1-w₁ t)/(1-w₂ t)
  have hσ : σ ≠ 0 := fun h => by simpa [h] using R.sq
  have d₁ : HasDerivAt w₁ (κ*w₁ x) x := (R.deriv.const_mul _).congr_deriv (by dsimp [w₁]; ring)
  have d₂ : HasDerivAt w₂ (κ*w₂ x) x := (R.deriv.const_mul _).congr_deriv (by dsimp [w₂]; ring)
  have he₂ : 1-w₂ x = (z x+σ)/σ := by dsimp [w₂]; field_simp [hσ]; ring
  have hn₂ : 1-w₂ x ≠ 0 := he₂ ▸ div_ne_zero R.ne hσ
  have eqU : (fun t => a+b*T t) =ᶠ[𝓝 x] u := by
    filter_upwards [(R.deriv.continuousAt.add continuousAt_const).eventually_ne R.ne] with t ht
    change a+b*T t = u t
    rw [R.eq]
    exact affine_exp_ratio_eq ht hσ hB
  have hU' : u x ∈ Complex.slitPlane := eqU.self_of_nhds ▸ hU
  have hn₁ : 1-w₁ x ≠ 0 := by
    intro h
    apply Complex.slitPlane_ne_zero hU'
    simp [u, h]
  have dL := log_ratio_of_exp (u := u) hB hn₁ hn₂ d₁ d₂ (fun _ => rfl)
    (Complex.hasDerivAt_log hU')
  have dL' := dL.congr_of_eventuallyEq (eqU.mono fun _ h => congrArg Complex.log h)
  have dB₁ := complex_exponential_letter_on_chart d₁ (fun h => hn₁ (by simp [h])) leftRecip h₁
  have dB₂ := complex_exponential_letter_on_chart d₂ (fun h => hn₂ (by simp [h])) rightRecip h₂
  have ds := (dL'.sub dB₁).add dB₂
  exact ((((hV.mul ds).sub (hJ.const_mul _)).add hN₁).sub hN₂).congr_deriv
    (by simp only [Pi.sub_apply, Pi.add_apply]; ring)

/-- Unweighted closed form on either orientation of both letters. -/
theorem exp_base_conditional_complex {T z : ℂ → ℂ} {a b η σ κ x : ℂ}
    (R : OSR.Toolkit.ExponentialRatioInArctanByParts T z η σ κ x)
    (hκ : κ ≠ 0) (hB : a-b*η ≠ 0) (hU : a+b*T x ∈ Complex.slitPlane)
    (leftRecip rightRecip : Bool) :
    let w₁ := fun t => (-(a+b*η)/(σ*(a-b*η)))*z t
    let w₂ := fun t => (-σ⁻¹)*z t
    let u := fun t => orientedExpLetter leftRecip (w₁ t)
    let v := fun t => orientedExpLetter rightRecip (w₂ t)
    let ν := expLetterSlopeShift leftRecip κ-expLetterSlopeShift rightRecip κ
    complexExpLetterChartDomain leftRecip (w₁ x) → complexExpLetterChartDomain rightRecip (w₂ x) →
    HasDerivAt (fun t => t*(Complex.log (a+b*T t)-Complex.log (1-u t)+Complex.log (1-v t))-
      ν*t^2/2-Heads.complexPolyLog 2 (u t)/expLetterRate leftRecip κ+
      Heads.complexPolyLog 2 (v t)/expLetterRate rightRecip κ) (Complex.log (a+b*T x)) x := by
  dsimp only
  intro h₁ h₂
  let C₁ := -(a+b*η)/(σ*(a-b*η))
  let C₂ := -σ⁻¹
  let w₁ := fun t => C₁*z t
  let w₂ := fun t => C₂*z t
  have d₁ : HasDerivAt w₁ (κ*w₁ x) x := (R.deriv.const_mul C₁).congr_deriv (by dsimp [w₁]; ring)
  have d₂ : HasDerivAt w₂ (κ*w₂ x) x := (R.deriv.const_mul C₂).congr_deriv (by dsimp [w₂]; ring)
  have hz (C : ℂ) : (fun t => C*z t) = 0 ∨ C*z x ≠ 0 := by
    by_cases h : C = 0
    · exact .inl (funext fun t => by simp [h])
    · exact .inr (mul_ne_zero h R.exp_ne)
  have hN₁ := complex_exp_dilog_on_chart hκ d₁ (hz C₁) leftRecip h₁
  have hN₂ := complex_exp_dilog_on_chart hκ d₂ (hz C₂) rightRecip h₂
  have hJ : HasDerivAt (fun t => t^2/2) (id x) x := by
    apply (((hasDerivAt_id' x).pow 2).div_const 2).congr_deriv
    simp <;> ring
  have h := exp_weighted_conditional_complex R hB hU leftRecip rightRecip (hasDerivAt_id' x) hJ
    h₁ h₂ (by simpa only [one_mul] using hN₁) (by simpa only [one_mul] using hN₂)
  convert h using 1
  · funext t
    dsimp only [id_eq, w₁, w₂, C₁, C₂]
    ring
  · rw [one_mul]

/-- The complex exponential Möbius chart with a nonzero constant numerator
coefficient has a locally terminating weighted primitive at every regular
source point. The two letters do not need the same orientation. -/
private theorem weighted_mobius_log_nonzero_constant_complex {T z : ℂ → ℂ} {a b η σ κ e f x : ℂ}
    (R : OSR.Toolkit.ExponentialRatioInArctanByParts T z η σ κ x)
    (hκ : κ ≠ 0) (hf : f ≠ 0) (m : ℕ)
    (hB : a-b*η ≠ 0) (hU : a+b*T x ∈ Complex.slitPlane) :
    ∃ F : ℂ → ℂ, HasDerivAt F ((e+f*x)^m*Complex.log (a+b*T x)) x := by
  let C₁ := -(a+b*η)/(σ*(a-b*η))
  let C₂ := -σ⁻¹
  let w₁ := fun t => C₁*z t
  let w₂ := fun t => C₂*z t
  let u := fun t => (a-b*η)*(1-w₁ t)/(1-w₂ t)
  have hσ : σ ≠ 0 := fun h => by simpa [h] using R.sq
  have d₁ : HasDerivAt w₁ (κ*w₁ x) x := (R.deriv.const_mul _).congr_deriv (by dsimp [w₁]; ring)
  have d₂ : HasDerivAt w₂ (κ*w₂ x) x := (R.deriv.const_mul _).congr_deriv (by dsimp [w₂]; ring)
  have he₂ : 1-w₂ x = (z x+σ)/σ := by dsimp [w₂, C₂]; field_simp [hσ]; ring
  have h₂ : 1-w₂ x ≠ 0 := he₂ ▸ div_ne_zero R.ne hσ
  have eqU : (fun t => a+b*T t) =ᶠ[𝓝 x] u := by
    filter_upwards [(R.deriv.continuousAt.add continuousAt_const).eventually_ne R.ne] with t ht
    change a+b*T t = u t
    rw [R.eq]
    exact affine_exp_ratio_eq ht hσ hB
  have hU' : u x ∈ Complex.slitPlane := eqU.self_of_nhds ▸ hU
  have h₁ : 1-w₁ x ≠ 0 := by
    intro h
    apply Complex.slitPlane_ne_zero hU'
    simp [u, h]
  have hz₁ : w₁ = 0 ∨ w₁ x ≠ 0 := by
    by_cases h : C₁ = 0
    · exact .inl (funext fun t => by simp [w₁, h])
    · exact .inr (mul_ne_zero h R.exp_ne)
  have hz₂ : w₂ x ≠ 0 := mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero hσ)) R.exp_ne
  have dL := log_ratio_of_exp (u := u) hB h₁ h₂ d₁ d₂ (fun _ => rfl)
    (Complex.hasDerivAt_log hU')
  have dL' := dL.congr_of_eventuallyEq (eqU.mono fun _ h => congrArg Complex.log h)
  apply weighted_exponential_log_cover_complex (μ := 0) hf hκ m d₁ d₂
    (fun h => h₁ (by simp [h])) (fun h => h₂ (by simp [h])) hz₁ (.inr hz₂)
  simpa only [zero_add] using dL'

/-- Local coverage of a complex affine logarithm of an exponential ratio,
including a monomial numerator. This does not impose a common chart on the
numerator and denominator or a branch condition at any other point. -/
theorem weighted_mobius_log_cover_complex {T z : ℂ → ℂ} {a b η σ κ e f x : ℂ}
    (R : OSR.Toolkit.ExponentialRatioInArctanByParts T z η σ κ x)
    (hκ : κ ≠ 0) (hf : f ≠ 0) (m : ℕ) (hU : a+b*T x ∈ Complex.slitPlane) :
    ∃ F : ℂ → ℂ, HasDerivAt F ((e+f*x)^m*Complex.log (a+b*T x)) x := by
  by_cases hB : a-b*η ≠ 0
  · exact weighted_mobius_log_nonzero_constant_complex R hκ hf m hB hU
  have ha : a = b*η := sub_eq_zero.mp (not_ne_iff.mp hB)
  have hσ : σ ≠ 0 := fun h => by simpa [h] using R.sq
  let w := fun t => (-σ⁻¹)*z t
  let C := 2*a/σ
  let u := fun t => C*z t/(1-w t)
  have dz := R.deriv
  have dw : HasDerivAt w (κ*w x) x := (dz.const_mul _).congr_deriv (by dsimp [w]; ring)
  have hden (t : ℂ) : 1-w t = (z t+σ)/σ := by dsimp [w]; field_simp [hσ]; ring
  have hw : 1-w x ≠ 0 := by rw [hden]; exact div_ne_zero R.ne hσ
  have eqU : (fun t => a+b*T t) =ᶠ[𝓝 x] u := by
    filter_upwards [(dz.continuousAt.add continuousAt_const).eventually_ne R.ne] with t ht
    change z t+σ ≠ 0 at ht
    change a+b*T t = u t
    rw [R.eq, show u t = C*z t/(1-w t) from rfl, hden]
    dsimp [C]
    rw [ha]
    field_simp [hσ, ht]
    ring
  have hU' : u x ∈ Complex.slitPlane := eqU.self_of_nhds ▸ hU
  have hC : C ≠ 0 := fun h => Complex.slitPlane_ne_zero hU' (by simp [u, h])
  have dU := ((dz.const_mul C).div (dw.const_sub 1) hw)
  have dL : HasDerivAt (fun t => Complex.log (u t)) (κ-(-κ*w x/(1-w x))) x := by
    apply ((Complex.hasDerivAt_log hU').comp x dU).congr_deriv
    dsimp [u]
    field_simp [hC, R.exp_ne, hw]
  have dL' := dL.congr_of_eventuallyEq (eqU.mono fun _ h => congrArg Complex.log h)
  have d₀ : HasDerivAt (0 : ℂ → ℂ) (κ*(0 : ℂ → ℂ) x) x := by simp
  have hw₀ : w x ≠ 0 := mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero hσ)) R.exp_ne
  apply weighted_exponential_log_cover_complex (μ := κ) hf hκ m d₀ dw
    (by simp) (fun h => hw (by simp [h])) (.inl rfl) (.inr hw₀)
  simpa using dL'

/-- A regular complex tan logarithm with any nonnegative affine weight order. -/
theorem weighted_tan_log_cover_complex (a b c d e f x : ℂ) (m : ℕ)
    (hd : d ≠ 0) (hf : f ≠ 0) (hp : Complex.cos (c+d*x) ≠ 0)
    (hU : a+b*Complex.tan (c+d*x) ∈ Complex.slitPlane) :
    ∃ F : ℂ → ℂ, HasDerivAt F ((e+f*x)^m*Complex.log (a+b*Complex.tan (c+d*x))) x :=
  weighted_mobius_log_cover_complex (OSR.Toolkit.ExponentialRatioInArctanByParts.tan hp)
    (mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) hd) hf m hU

/-- A regular complex cot logarithm with any nonnegative affine weight order. -/
theorem weighted_cot_log_cover_complex (a b c d e f x : ℂ) (m : ℕ)
    (hd : d ≠ 0) (hf : f ≠ 0) (hp : Complex.sin (c+d*x) ≠ 0)
    (hU : a+b*Complex.cot (c+d*x) ∈ Complex.slitPlane) :
    ∃ F : ℂ → ℂ, HasDerivAt F ((e+f*x)^m*Complex.log (a+b*Complex.cot (c+d*x))) x :=
  weighted_mobius_log_cover_complex (OSR.Toolkit.ExponentialRatioInArctanByParts.cot hp)
    (mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) hd) hf m hU

/-- A regular complex tanh logarithm with any nonnegative affine weight order. -/
theorem weighted_tanh_log_cover_complex (a b c d e f x : ℂ) (m : ℕ)
    (hd : d ≠ 0) (hf : f ≠ 0) (hp : Complex.cosh (c+d*x) ≠ 0)
    (hU : a+b*Complex.tanh (c+d*x) ∈ Complex.slitPlane) :
    ∃ F : ℂ → ℂ, HasDerivAt F ((e+f*x)^m*Complex.log (a+b*Complex.tanh (c+d*x))) x :=
  weighted_mobius_log_cover_complex (OSR.Toolkit.ExponentialRatioInArctanByParts.tanh hp)
    (mul_ne_zero two_ne_zero hd) hf m hU

private theorem integrate_exp_dilog_complex {z : ℂ → ℂ} {C κ x : ℂ}
    (hZ : HasDerivAt z (κ*z x) x) (hz : z x ≠ 0) (hκ : κ ≠ 0)
    (hw : C*z x ∈ Heads.polyLogPlane) :
    HasDerivAt (fun t => -Heads.complexPolyLog 2 (C*z t)/κ) (Complex.log (1-C*z x)) x := by
  by_cases he : C = 0
  · simpa [he, Heads.complexPolyLog_zero_right] using (hasDerivAt_const x (0 : ℂ))
  · have hW : HasDerivAt (fun t => C*z t) (κ*(C*z x)) x := (hZ.const_mul C).congr_deriv (by ring)
    have h := (derivative_complex_exp_dilog hW hw (mul_ne_zero he hz)).div_const κ
    exact h.congr_deriv (by field_simp [hκ])

/-- The Möbius-log base on the direct charts, using the original argument. -/
theorem exp_base_direct_complex {T z : ℂ → ℂ} {a b η σ κ x : ℂ}
    (R : OSR.Toolkit.ExponentialRatioInArctanByParts T z η σ κ x)
    (hκ : κ ≠ 0) (hB : a-b*η ≠ 0) (hU : a+b*T x ∈ Complex.slitPlane)
    (hw₁ : (-(a+b*η)/(σ*(a-b*η)))*z x ∈ Heads.polyLogPlane)
    (hw₂ : (-σ⁻¹)*z x ∈ Heads.polyLogPlane) :
    let w₁ := fun t => (-(a+b*η)/(σ*(a-b*η)))*z t
    let w₂ := fun t => (-σ⁻¹)*z t
    HasDerivAt (fun t => t*(Complex.log (a+b*T t)-Complex.log (1-w₁ t)+Complex.log (1-w₂ t))-
      Heads.complexPolyLog 2 (w₁ t)/κ+Heads.complexPolyLog 2 (w₂ t)/κ) (Complex.log (a+b*T x)) x := by
  dsimp only
  have h₁ := integrate_exp_dilog_complex R.deriv R.exp_ne hκ hw₁
  have h₂ := integrate_exp_dilog_complex R.deriv R.exp_ne hκ hw₂
  have h := exp_weighted_direct_complex R hB hU hw₁ hw₂ (hasDerivAt_id' x)
    (by simpa using h₁) (by simpa using h₂)
  convert h using 1
  · funext t
    simp only [id_eq, div_eq_mul_inv]; ring
  · simp

private theorem unit_letter_in_polylog_plane {w : ℂ} (hw : ‖w‖ = 1) (h₁ : w ≠ 1) :
    w ∈ Heads.polyLogPlane := by
  by_cases hi : w.im = 0
  · right
    have hle := Complex.re_le_norm w
    rw [hw] at hle
    exact lt_of_le_of_ne hle (fun he => h₁ (Complex.ext (by simpa using he) (by simpa using hi)))
  · exact .inl hi

private theorem logarithmic_unit_ratio_letters {T z : ℂ → ℂ} {a b η σ k x : ℂ}
    (R : OSR.Toolkit.ExponentialRatioInArctanByParts T z η σ k x)
    (hσ : ‖σ‖ = 1) (hz : ‖z x‖ = 1) (hB : a-b*η ≠ 0)
    (hη : ‖a+b*η‖ = ‖a-b*η‖) (hU : a+b*T x ≠ 0) :
    (-(a+b*η)/(σ*(a-b*η)))*z x ∈ Heads.polyLogPlane ∧
      (-σ⁻¹)*z x ∈ Heads.polyLogPlane := by
  have hσ₀ : σ ≠ 0 := norm_ne_zero_iff.mp (by rw [hσ]; exact one_ne_zero)
  have hb : ‖a-b*η‖ ≠ 0 := norm_ne_zero_iff.mpr hB
  have hu₀ : ‖(-(a+b*η)/(σ*(a-b*η)))*z x‖ = 1 := by
    rw [norm_mul, norm_div, norm_neg, norm_mul, hσ, one_mul, hη, div_self hb, hz, mul_one]
  have hv₀ : ‖(-σ⁻¹)*z x‖ = 1 := by simp [norm_mul, norm_inv, hz, hσ]
  have hu : (-(a+b*η)/(σ*(a-b*η)))*z x ≠ 1 := by
    intro e
    apply hU
    rw [R.eq, affine_exp_ratio_eq R.ne hσ₀ hB, e, sub_self, mul_zero, zero_div]
  have hv : (-σ⁻¹)*z x ≠ 1 := by
    intro e
    apply R.ne
    have he : (-σ⁻¹)*z x = 1 := e
    field_simp [hσ₀] at he
    linear_combination -he
  exact ⟨unit_letter_in_polylog_plane hu₀ hu, unit_letter_in_polylog_plane hv₀ hv⟩

private theorem norm_conjugate_linear_letters (a b : ℝ) :
    ‖(a : ℂ)+(b : ℂ)*Complex.I‖ = ‖(a : ℂ)-(b : ℂ)*Complex.I‖ := by
  simpa only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, sub_eq_add_neg]
    using (Complex.norm_conj ((a : ℂ)+(b : ℂ)*Complex.I)).symm

private theorem real_exponential_unit (c d x : ℝ) :
    ‖Complex.exp (2*Complex.I*(c : ℂ)+2*Complex.I*(d : ℂ)*(x : ℂ))‖ = 1 := by
  rw [← Complex.norm_exp_ofReal_mul_I (2*(c+d*x))]
  push_cast
  ring_nf

private theorem real_coefficients_of_zero_letter {a b : ℝ}
    (h : (a : ℂ)+(b : ℂ)*Complex.I = 0) : a = 0 ∧ b = 0 := by
  constructor
  · simpa [Complex.mul_re] using congrArg Complex.re h
  · simpa [Complex.mul_im] using congrArg Complex.im h

/-- For real parameters and points the direct Tan letters cannot encounter
an output-only cut: both have modulus one and neither can be `1`. -/
theorem tan_log_letters_on_real_axis (a b c d x : ℝ)
    (hp : Complex.cos ((c : ℂ)+(d : ℂ)*x) ≠ 0)
    (hU : (a : ℂ)+(b : ℂ)*Complex.tan ((c : ℂ)+(d : ℂ)*x) ≠ 0) :
    let z := Complex.exp (2*Complex.I*(c : ℂ)+2*Complex.I*(d : ℂ)*x)
    (-(↑a-↑b*Complex.I)*z/(↑a+↑b*Complex.I) ∈ Heads.polyLogPlane ∧ -z ∈ Heads.polyLogPlane) := by
  have hB : (a : ℂ)+(b : ℂ)*Complex.I ≠ 0 := by
    intro h
    obtain ⟨rfl, rfl⟩ := real_coefficients_of_zero_letter h
    simp at hU
  have h := logarithmic_unit_ratio_letters (a := (a : ℂ)) (b := (b : ℂ))
    (OSR.Toolkit.ExponentialRatioInArctanByParts.tan hp) (by simp) (real_exponential_unit c d x)
    (by simpa only [mul_neg, sub_neg_eq_add] using hB)
    (by simpa only [mul_neg, sub_eq_add_neg, neg_neg] using (norm_conjugate_linear_letters a b).symm) hU
  simpa only [one_mul, inv_one, neg_one_mul, mul_neg, sub_eq_add_neg, neg_neg, div_mul_eq_mul_div] using h

/-- The direct Cot letters likewise have no auxiliary cut at regular real input. -/
theorem cot_log_letters_on_real_axis (a b c d x : ℝ)
    (hp : Complex.sin ((c : ℂ)+(d : ℂ)*x) ≠ 0)
    (hU : (a : ℂ)+(b : ℂ)*Complex.cot ((c : ℂ)+(d : ℂ)*x) ≠ 0) :
    let z := Complex.exp (2*Complex.I*(c : ℂ)+2*Complex.I*(d : ℂ)*x)
    (↑a+↑b*Complex.I)*z/(↑a-↑b*Complex.I) ∈ Heads.polyLogPlane ∧ z ∈ Heads.polyLogPlane := by
  have hB : (a : ℂ)-(b : ℂ)*Complex.I ≠ 0 := by
    intro h
    have e : (a : ℂ)+(((-b : ℝ) : ℂ))*Complex.I = 0 := by
      simpa only [Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg] using h
    obtain ⟨ha, hb⟩ := real_coefficients_of_zero_letter e
    simp [ha, neg_eq_zero.mp hb] at hU
  have h := logarithmic_unit_ratio_letters (a := (a : ℂ)) (b := (b : ℂ))
    (OSR.Toolkit.ExponentialRatioInArctanByParts.cot hp) (by simp) (real_exponential_unit c d x)
    hB (norm_conjugate_linear_letters a b) hU
  simpa only [neg_one_mul, inv_neg, inv_one, neg_neg, div_neg, neg_div, one_mul, neg_div_neg_eq,
    div_mul_eq_mul_div] using h

/-- The unweighted primitive on the direct Tan chart. -/
theorem rubiExtension03_05TanLogExponentialBase_holds_complex
    (a b c d x : ℂ) (hd : d ≠ 0)
    (hB : a+b*Complex.I ≠ 0) (hp : Complex.cos (c+d*x) ≠ 0)
    (hU : a+b*Complex.tan (c+d*x) ∈ Complex.slitPlane)
    (h₁ : -(a-b*Complex.I)*Complex.exp (2*Complex.I*c+2*Complex.I*d*x)/(a+b*Complex.I) ∈ Heads.polyLogPlane)
    (h₂ : -Complex.exp (2*Complex.I*c+2*Complex.I*d*x) ∈ Heads.polyLogPlane) :
    let L := fun t => Complex.log (a+b*Complex.tan (c+d*t))
    let z := fun t => Complex.exp (2*Complex.I*c+2*Complex.I*d*t)
    let u := fun t => -(a-b*Complex.I)*z t/(a+b*Complex.I)
    let v := fun t => -z t
    HasDerivAt (fun t => t*(L t-Complex.log (1-u t)+Complex.log (1-v t))-
      (Heads.complexPolyLog 2 (u t)-Heads.complexPolyLog 2 (v t))/(2*Complex.I*d)) (L x) x := by
  dsimp only
  have hk : 2*Complex.I*d ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) hd
  have h := exp_base_direct_complex (OSR.Toolkit.ExponentialRatioInArctanByParts.tan hp)
    (a := a) (b := b) hk (by simpa using hB) hU
    (by convert h₁ using 1; simp only [one_mul, neg_one_mul, div_neg, neg_neg, mul_neg, sub_neg_eq_add,
      inv_one, inv_neg, div_eq_mul_inv] <;> ring <;> simp)
    (by simpa using h₂)
  convert h using 1
  funext t
  simp only [one_mul, neg_one_mul, div_neg, neg_neg, mul_neg, sub_neg_eq_add,
      inv_one, inv_neg, div_eq_mul_inv] <;> ring <;> simp

/-- The positive affine weight on the direct Tan chart. -/
theorem rubiExtension03_05TanLogExponentialWeight_holds_complex
    (a b c d e f x : ℂ) (m : ℕ) (hf : f ≠ 0) (N₁ N₂ : ℂ → ℂ)
    (hB : a+b*Complex.I ≠ 0) (hp : Complex.cos (c+d*x) ≠ 0)
    (hU : a+b*Complex.tan (c+d*x) ∈ Complex.slitPlane)
    (h₁ : -(a-b*Complex.I)*Complex.exp (2*Complex.I*c+2*Complex.I*d*x)/(a+b*Complex.I) ∈ Heads.polyLogPlane)
    (h₂ : -Complex.exp (2*Complex.I*c+2*Complex.I*d*x) ∈ Heads.polyLogPlane) :
    let L := fun t => Complex.log (a+b*Complex.tan (c+d*t))
    let z := fun t => Complex.exp (2*Complex.I*c+2*Complex.I*d*t)
    let u := fun t => -(a-b*Complex.I)*z t/(a+b*Complex.I)
    let v := fun t => -z t
    HasDerivAt N₁ ((e+f*x)^m*Complex.log (1-u x)) x →
    HasDerivAt N₂ ((e+f*x)^m*Complex.log (1-v x)) x →
    HasDerivAt (fun t => (e+f*t)^(m+1)/(f*((m : ℂ)+1)) *
      (L t-Complex.log (1-u t)+Complex.log (1-v t))+N₁ t-N₂ t) ((e+f*x)^m*L x) x := by
  dsimp only
  intro hN₁ hN₂
  have h := exp_weighted_direct_complex (OSR.Toolkit.ExponentialRatioInArctanByParts.tan hp)
    (a := a) (b := b) (by simpa using hB) hU
    (by convert h₁ using 1; simp only [one_mul, neg_one_mul, div_neg, neg_neg, mul_neg, sub_neg_eq_add,
      inv_one, inv_neg, div_eq_mul_inv] <;> ring <;> simp)
    (by simpa using h₂) (affine_nat_primitive e f x m hf)
    (by convert hN₁ using 1; simp only [one_mul, neg_one_mul, div_neg, neg_neg, mul_neg, sub_neg_eq_add,
      inv_one, inv_neg, div_eq_mul_inv] <;> ring <;> simp)
    (by simpa using hN₂)
  convert h using 1
  funext t
  simp only [one_mul, neg_one_mul, div_neg, neg_neg, mul_neg, sub_neg_eq_add,
      inv_one, inv_neg, div_eq_mul_inv] <;> ring <;> simp

/-- The unweighted primitive on the direct Cot chart. -/
theorem rubiExtension03_05CotLogExponentialBase_holds_complex
    (a b c d x : ℂ) (hd : d ≠ 0)
    (hB : a-b*Complex.I ≠ 0) (hp : Complex.sin (c+d*x) ≠ 0)
    (hU : a+b*Complex.cot (c+d*x) ∈ Complex.slitPlane)
    (h₁ : (a+b*Complex.I)*Complex.exp (2*Complex.I*c+2*Complex.I*d*x)/(a-b*Complex.I) ∈ Heads.polyLogPlane)
    (h₂ : Complex.exp (2*Complex.I*c+2*Complex.I*d*x) ∈ Heads.polyLogPlane) :
    let L := fun t => Complex.log (a+b*Complex.cot (c+d*t))
    let z := fun t => Complex.exp (2*Complex.I*c+2*Complex.I*d*t)
    let u := fun t => (a+b*Complex.I)*z t/(a-b*Complex.I)
    let v := fun t => z t
    HasDerivAt (fun t => t*(L t-Complex.log (1-u t)+Complex.log (1-v t))-
      (Heads.complexPolyLog 2 (u t)-Heads.complexPolyLog 2 (v t))/(2*Complex.I*d)) (L x) x := by
  dsimp only
  have hk : 2*Complex.I*d ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) hd
  have h := exp_base_direct_complex (OSR.Toolkit.ExponentialRatioInArctanByParts.cot hp)
    (a := a) (b := b) hk (by simpa using hB) hU
    (by convert h₁ using 1; simp only [one_mul, neg_one_mul, div_neg, neg_neg, mul_neg, sub_neg_eq_add,
      inv_one, inv_neg, div_eq_mul_inv] <;> ring <;> simp)
    (by simpa using h₂)
  convert h using 1
  funext t
  simp only [one_mul, neg_one_mul, div_neg, neg_neg, mul_neg, sub_neg_eq_add,
      inv_one, inv_neg, div_eq_mul_inv] <;> ring <;> simp

/-- The positive affine weight on the direct Cot chart. -/
theorem rubiExtension03_05CotLogExponentialWeight_holds_complex
    (a b c d e f x : ℂ) (m : ℕ) (hf : f ≠ 0) (N₁ N₂ : ℂ → ℂ)
    (hB : a-b*Complex.I ≠ 0) (hp : Complex.sin (c+d*x) ≠ 0)
    (hU : a+b*Complex.cot (c+d*x) ∈ Complex.slitPlane)
    (h₁ : (a+b*Complex.I)*Complex.exp (2*Complex.I*c+2*Complex.I*d*x)/(a-b*Complex.I) ∈ Heads.polyLogPlane)
    (h₂ : Complex.exp (2*Complex.I*c+2*Complex.I*d*x) ∈ Heads.polyLogPlane) :
    let L := fun t => Complex.log (a+b*Complex.cot (c+d*t))
    let z := fun t => Complex.exp (2*Complex.I*c+2*Complex.I*d*t)
    let u := fun t => (a+b*Complex.I)*z t/(a-b*Complex.I)
    let v := fun t => z t
    HasDerivAt N₁ ((e+f*x)^m*Complex.log (1-u x)) x →
    HasDerivAt N₂ ((e+f*x)^m*Complex.log (1-v x)) x →
    HasDerivAt (fun t => (e+f*t)^(m+1)/(f*((m : ℂ)+1)) *
      (L t-Complex.log (1-u t)+Complex.log (1-v t))+N₁ t-N₂ t) ((e+f*x)^m*L x) x := by
  dsimp only
  intro hN₁ hN₂
  have h := exp_weighted_direct_complex (OSR.Toolkit.ExponentialRatioInArctanByParts.cot hp)
    (a := a) (b := b) (by simpa using hB) hU
    (by convert h₁ using 1; simp only [one_mul, neg_one_mul, div_neg, neg_neg, mul_neg, sub_neg_eq_add,
      inv_one, inv_neg, div_eq_mul_inv] <;> ring <;> simp)
    (by simpa using h₂) (affine_nat_primitive e f x m hf)
    (by convert hN₁ using 1; simp only [one_mul, neg_one_mul, div_neg, neg_neg, mul_neg, sub_neg_eq_add,
      inv_one, inv_neg, div_eq_mul_inv] <;> ring <;> simp)
    (by simpa using hN₂)
  convert h using 1
  funext t
  simp only [one_mul, neg_one_mul, div_neg, neg_neg, mul_neg, sub_neg_eq_add,
      inv_one, inv_neg, div_eq_mul_inv] <;> ring <;> simp

/-- The unweighted primitive on the direct Tanh chart. -/
theorem rubiExtension03_05TanhLogExponentialBase_holds_complex
    (a b c d x : ℂ) (hd : d ≠ 0)
    (hB : a-b ≠ 0) (hp : Complex.cosh (c+d*x) ≠ 0)
    (hU : a+b*Complex.tanh (c+d*x) ∈ Complex.slitPlane)
    (h₁ : -(a+b)*Complex.exp (2*c+2*d*x)/(a-b) ∈ Heads.polyLogPlane)
    (h₂ : -Complex.exp (2*c+2*d*x) ∈ Heads.polyLogPlane) :
    let L := fun t => Complex.log (a+b*Complex.tanh (c+d*t))
    let z := fun t => Complex.exp (2*c+2*d*t)
    let u := fun t => -(a+b)*z t/(a-b)
    let v := fun t => -z t
    HasDerivAt (fun t => t*(L t-Complex.log (1-u t)+Complex.log (1-v t))-
      (Heads.complexPolyLog 2 (u t)-Heads.complexPolyLog 2 (v t))/(2*d)) (L x) x := by
  dsimp only
  have hk : 2*d ≠ 0 := mul_ne_zero two_ne_zero hd
  have h := exp_base_direct_complex (OSR.Toolkit.ExponentialRatioInArctanByParts.tanh hp)
    (a := a) (b := b) hk (by simpa using hB) hU
    (by convert h₁ using 1; simp only [one_mul, neg_one_mul, div_neg, neg_neg, mul_neg, sub_neg_eq_add,
      inv_one, inv_neg, div_eq_mul_inv] <;> ring <;> simp)
    (by simpa using h₂)
  convert h using 1
  funext t
  simp only [one_mul, neg_one_mul, div_neg, neg_neg, mul_neg, sub_neg_eq_add,
      inv_one, inv_neg, div_eq_mul_inv] <;> ring <;> simp

/-- The positive affine weight on the direct Tanh chart. -/
theorem rubiExtension03_05TanhLogExponentialWeight_holds_complex
    (a b c d e f x : ℂ) (m : ℕ) (hf : f ≠ 0) (N₁ N₂ : ℂ → ℂ)
    (hB : a-b ≠ 0) (hp : Complex.cosh (c+d*x) ≠ 0)
    (hU : a+b*Complex.tanh (c+d*x) ∈ Complex.slitPlane)
    (h₁ : -(a+b)*Complex.exp (2*c+2*d*x)/(a-b) ∈ Heads.polyLogPlane)
    (h₂ : -Complex.exp (2*c+2*d*x) ∈ Heads.polyLogPlane) :
    let L := fun t => Complex.log (a+b*Complex.tanh (c+d*t))
    let z := fun t => Complex.exp (2*c+2*d*t)
    let u := fun t => -(a+b)*z t/(a-b)
    let v := fun t => -z t
    HasDerivAt N₁ ((e+f*x)^m*Complex.log (1-u x)) x →
    HasDerivAt N₂ ((e+f*x)^m*Complex.log (1-v x)) x →
    HasDerivAt (fun t => (e+f*t)^(m+1)/(f*((m : ℂ)+1)) *
      (L t-Complex.log (1-u t)+Complex.log (1-v t))+N₁ t-N₂ t) ((e+f*x)^m*L x) x := by
  dsimp only
  intro hN₁ hN₂
  have h := exp_weighted_direct_complex (OSR.Toolkit.ExponentialRatioInArctanByParts.tanh hp)
    (a := a) (b := b) (by simpa using hB) hU
    (by convert h₁ using 1; simp only [one_mul, neg_one_mul, div_neg, neg_neg, mul_neg, sub_neg_eq_add,
      inv_one, inv_neg, div_eq_mul_inv] <;> ring <;> simp)
    (by simpa using h₂) (affine_nat_primitive e f x m hf)
    (by convert hN₁ using 1; simp only [one_mul, neg_one_mul, div_neg, neg_neg, mul_neg, sub_neg_eq_add,
      inv_one, inv_neg, div_eq_mul_inv] <;> ring <;> simp)
    (by simpa using hN₂)
  convert h using 1
  funext t
  simp only [one_mul, neg_one_mul, div_neg, neg_neg, mul_neg, sub_neg_eq_add,
      inv_one, inv_neg, div_eq_mul_inv] <;> ring <;> simp

/-- The unweighted primitive on the direct Coth chart. -/
theorem rubiExtension03_05CothLogExponentialBase_holds_complex
    (a b c d x : ℂ) (hd : d ≠ 0)
    (hB : a-b ≠ 0) (hp : Complex.sinh (c+d*x) ≠ 0)
    (hU : a+b*OSR.ComplexFunctions.coth (c+d*x) ∈ Complex.slitPlane)
    (h₁ : (a+b)*Complex.exp (2*c+2*d*x)/(a-b) ∈ Heads.polyLogPlane)
    (h₂ : Complex.exp (2*c+2*d*x) ∈ Heads.polyLogPlane) :
    let L := fun t => Complex.log (a+b*OSR.ComplexFunctions.coth (c+d*t))
    let z := fun t => Complex.exp (2*c+2*d*t)
    let u := fun t => (a+b)*z t/(a-b)
    let v := fun t => z t
    HasDerivAt (fun t => t*(L t-Complex.log (1-u t)+Complex.log (1-v t))-
      (Heads.complexPolyLog 2 (u t)-Heads.complexPolyLog 2 (v t))/(2*d)) (L x) x := by
  dsimp only
  have hk : 2*d ≠ 0 := mul_ne_zero two_ne_zero hd
  have h := exp_base_direct_complex (OSR.Toolkit.ExponentialRatioInArctanByParts.coth hp)
    (a := a) (b := b) hk (by simpa using hB) hU
    (by convert h₁ using 1; simp only [one_mul, neg_one_mul, div_neg, neg_neg, mul_neg, sub_neg_eq_add,
      inv_one, inv_neg, div_eq_mul_inv] <;> ring <;> simp)
    (by simpa using h₂)
  convert h using 1
  funext t
  simp only [one_mul, neg_one_mul, div_neg, neg_neg, mul_neg, sub_neg_eq_add,
      inv_one, inv_neg, div_eq_mul_inv] <;> ring <;> simp

/-- The positive affine weight on the direct Coth chart. -/
theorem rubiExtension03_05CothLogExponentialWeight_holds_complex
    (a b c d e f x : ℂ) (m : ℕ) (hf : f ≠ 0) (N₁ N₂ : ℂ → ℂ)
    (hB : a-b ≠ 0) (hp : Complex.sinh (c+d*x) ≠ 0)
    (hU : a+b*OSR.ComplexFunctions.coth (c+d*x) ∈ Complex.slitPlane)
    (h₁ : (a+b)*Complex.exp (2*c+2*d*x)/(a-b) ∈ Heads.polyLogPlane)
    (h₂ : Complex.exp (2*c+2*d*x) ∈ Heads.polyLogPlane) :
    let L := fun t => Complex.log (a+b*OSR.ComplexFunctions.coth (c+d*t))
    let z := fun t => Complex.exp (2*c+2*d*t)
    let u := fun t => (a+b)*z t/(a-b)
    let v := fun t => z t
    HasDerivAt N₁ ((e+f*x)^m*Complex.log (1-u x)) x →
    HasDerivAt N₂ ((e+f*x)^m*Complex.log (1-v x)) x →
    HasDerivAt (fun t => (e+f*t)^(m+1)/(f*((m : ℂ)+1)) *
      (L t-Complex.log (1-u t)+Complex.log (1-v t))+N₁ t-N₂ t) ((e+f*x)^m*L x) x := by
  dsimp only
  intro hN₁ hN₂
  have h := exp_weighted_direct_complex (OSR.Toolkit.ExponentialRatioInArctanByParts.coth hp)
    (a := a) (b := b) (by simpa using hB) hU
    (by convert h₁ using 1; simp only [one_mul, neg_one_mul, div_neg, neg_neg, mul_neg, sub_neg_eq_add,
      inv_one, inv_neg, div_eq_mul_inv] <;> ring <;> simp)
    (by simpa using h₂) (affine_nat_primitive e f x m hf)
    (by convert hN₁ using 1; simp only [one_mul, neg_one_mul, div_neg, neg_neg, mul_neg, sub_neg_eq_add,
      inv_one, inv_neg, div_eq_mul_inv] <;> ring <;> simp)
    (by simpa using hN₂)
  convert h using 1
  funext t
  simp only [one_mul, neg_one_mul, div_neg, neg_neg, mul_neg, sub_neg_eq_add,
      inv_one, inv_neg, div_eq_mul_inv] <;> ring <;> simp

/-- Reflect the exponential when the tan numerator is a single monomial. -/
theorem rubiExtension03_05TanLogMonomialBase_holds_complex
    (a b c d x : ℂ) (hd : d ≠ 0) (h₀ : a + b*Complex.I = 0)
    (hB : a - b*Complex.I ≠ 0) (hp : Complex.cos (c+d*x) ≠ 0)
    (hU : a+b*Complex.tan (c+d*x) ∈ Complex.slitPlane)
    (hv : -Complex.exp (2*Complex.I*(-c)+2*Complex.I*(-d)*x) ∈ Heads.polyLogPlane) :
    let L := fun t => Complex.log (a+b*Complex.tan (c+d*t))
    let v := fun t => -Complex.exp (2*Complex.I*(-c)+2*Complex.I*(-d)*t)
    HasDerivAt (fun t => t*(L t+Complex.log (1-v t))+
      Heads.complexPolyLog 2 (v t)/(2*Complex.I*(-d))) (L x) x := by
  dsimp only
  have hL (t : ℂ) : a+(-b)*Complex.tan (-c+(-d)*t) = a+b*Complex.tan (c+d*t) := by
    rw [show -c+(-d)*t = -(c+d*t) by ring, Complex.tan_neg, neg_mul_neg]
  have hZ : a - (-b)*Complex.I = 0 := by simpa only [neg_mul, sub_neg_eq_add] using h₀
  have hz : -(a-(-b)*Complex.I) *Complex.exp (2*Complex.I*(-c)+2*Complex.I*(-d)*x)/
      (a + (-b)*Complex.I) ∈ Heads.polyLogPlane := by
    rw [hZ]
    exact .inr (by simp)
  have h := rubiExtension03_05TanLogExponentialBase_holds_complex a (-b) (-c) (-d) x
    (neg_ne_zero.mpr hd) (by simpa only [neg_mul, ← sub_eq_add_neg] using hB)
    (by rwa [show -c+(-d)*x = -(c+d*x) by ring, Complex.cos_neg]) (by rwa [hL]) hz hv
  simp only [hL, hZ, neg_zero, zero_mul, zero_div, sub_zero, Complex.log_one,
    Heads.complexPolyLog_zero_right, zero_sub, neg_div, sub_neg_eq_add] at h
  simpa only [sub_neg_eq_add] using h

/-- Reflect the exponential when the cot numerator is a single monomial. -/
theorem rubiExtension03_05CotLogMonomialBase_holds_complex
    (a b c d x : ℂ) (hd : d ≠ 0) (h₀ : a - b*Complex.I = 0)
    (hB : a + b*Complex.I ≠ 0) (hp : Complex.sin (c+d*x) ≠ 0)
    (hU : a+b*Complex.cot (c+d*x) ∈ Complex.slitPlane)
    (hv : Complex.exp (2*Complex.I*(-c)+2*Complex.I*(-d)*x) ∈ Heads.polyLogPlane) :
    let L := fun t => Complex.log (a+b*Complex.cot (c+d*t))
    let v := fun t => Complex.exp (2*Complex.I*(-c)+2*Complex.I*(-d)*t)
    HasDerivAt (fun t => t*(L t+Complex.log (1-v t))+
      Heads.complexPolyLog 2 (v t)/(2*Complex.I*(-d))) (L x) x := by
  dsimp only
  have hL (t : ℂ) : a+(-b)*Complex.cot (-c+(-d)*t) = a+b*Complex.cot (c+d*t) := by
    rw [show -c+(-d)*t = -(c+d*t) by ring]
    simp only [Complex.cot, Complex.cos_neg, Complex.sin_neg, div_neg, neg_mul_neg]
  have hZ : a + (-b)*Complex.I = 0 := by simpa only [neg_mul, ← sub_eq_add_neg] using h₀
  have hz : (a+(-b)*Complex.I) *Complex.exp (2*Complex.I*(-c)+2*Complex.I*(-d)*x)/
      (a - (-b)*Complex.I) ∈ Heads.polyLogPlane := by
    rw [hZ]
    exact .inr (by simp)
  have h := rubiExtension03_05CotLogExponentialBase_holds_complex a (-b) (-c) (-d) x
    (neg_ne_zero.mpr hd) (by simpa only [neg_mul, sub_neg_eq_add] using hB)
    (by rwa [show -c+(-d)*x = -(c+d*x) by ring, Complex.sin_neg, neg_ne_zero]) (by rwa [hL]) hz hv
  simp only [hL, hZ, neg_zero, zero_mul, zero_div, sub_zero, Complex.log_one,
    Heads.complexPolyLog_zero_right, zero_sub, neg_div, sub_neg_eq_add] at h
  exact h

/-- Reflect the exponential for a weighted Tan logarithm with a monomial numerator. -/
theorem rubiExtension03_05TanLogMonomialWeight_holds_complex
    (a b c d e f x : ℂ) (m : ℕ) (hf : f ≠ 0) (N : ℂ → ℂ) (h₀ : a + b*Complex.I = 0)
    (hB : a - b*Complex.I ≠ 0) (hp : Complex.cos (c+d*x) ≠ 0)
    (hU : a+b*Complex.tan (c+d*x) ∈ Complex.slitPlane)
    (hv : -Complex.exp (2*Complex.I*(-c)+2*Complex.I*(-d)*x) ∈ Heads.polyLogPlane) :
    let L := fun t => Complex.log (a+b*Complex.tan (c+d*t))
    let v := fun t => -Complex.exp (2*Complex.I*(-c)+2*Complex.I*(-d)*t)
    HasDerivAt N ((e+f*x)^m*Complex.log (1-v x)) x →
    HasDerivAt (fun t => (e+f*t)^(m+1)/(f*((m : ℂ)+1)) *
      (L t+Complex.log (1-v t))-N t) ((e+f*x)^m*L x) x := by
  dsimp only
  intro dN
  have hL (t : ℂ) : a+(-b)*Complex.tan (-c+(-d)*t) = a+b*Complex.tan (c+d*t) := by
    rw [show -c+(-d)*t = -(c+d*t) by ring, Complex.tan_neg, neg_mul_neg]
  have hZ : a - (-b)*Complex.I = 0 := by simpa only [neg_mul, sub_neg_eq_add] using h₀
  have hz : -(a-(-b)*Complex.I) *Complex.exp (2*Complex.I*(-c)+2*Complex.I*(-d)*x)/
      (a + (-b)*Complex.I) ∈ Heads.polyLogPlane := by
    rw [hZ]
    exact .inr (by simp)
  have h := rubiExtension03_05TanLogExponentialWeight_holds_complex a (-b) (-c) (-d) e f x m hf 0 N
    (by simpa only [neg_mul, ← sub_eq_add_neg] using hB)
    (by rwa [show -c+(-d)*x = -(c+d*x) by ring, Complex.cos_neg]) (by rwa [hL]) hz hv
    (by
      simp only [hZ, neg_zero, zero_mul, zero_div, sub_zero, Complex.log_one, mul_zero]
      exact hasDerivAt_zero x) dN
  simpa only [hL, hZ, neg_zero, zero_mul, zero_div, sub_zero, Complex.log_one,
    Pi.zero_apply, add_zero, sub_neg_eq_add] using h

/-- Reflect the exponential for a weighted Cot logarithm with a monomial numerator. -/
theorem rubiExtension03_05CotLogMonomialWeight_holds_complex
    (a b c d e f x : ℂ) (m : ℕ) (hf : f ≠ 0) (N : ℂ → ℂ) (h₀ : a - b*Complex.I = 0)
    (hB : a + b*Complex.I ≠ 0) (hp : Complex.sin (c+d*x) ≠ 0)
    (hU : a+b*Complex.cot (c+d*x) ∈ Complex.slitPlane)
    (hv : Complex.exp (2*Complex.I*(-c)+2*Complex.I*(-d)*x) ∈ Heads.polyLogPlane) :
    let L := fun t => Complex.log (a+b*Complex.cot (c+d*t))
    let v := fun t => Complex.exp (2*Complex.I*(-c)+2*Complex.I*(-d)*t)
    HasDerivAt N ((e+f*x)^m*Complex.log (1-v x)) x →
    HasDerivAt (fun t => (e+f*t)^(m+1)/(f*((m : ℂ)+1)) *
      (L t+Complex.log (1-v t))-N t) ((e+f*x)^m*L x) x := by
  dsimp only
  intro dN
  have hL (t : ℂ) : a+(-b)*Complex.cot (-c+(-d)*t) = a+b*Complex.cot (c+d*t) := by
    rw [show -c+(-d)*t = -(c+d*t) by ring]
    simp only [Complex.cot, Complex.cos_neg, Complex.sin_neg, div_neg, neg_mul_neg]
  have hZ : a + (-b)*Complex.I = 0 := by simpa only [neg_mul, ← sub_eq_add_neg] using h₀
  have hz : (a+(-b)*Complex.I) *Complex.exp (2*Complex.I*(-c)+2*Complex.I*(-d)*x)/
      (a - (-b)*Complex.I) ∈ Heads.polyLogPlane := by
    rw [hZ]
    exact .inr (by simp)
  have h := rubiExtension03_05CotLogExponentialWeight_holds_complex a (-b) (-c) (-d) e f x m hf 0 N
    (by simpa only [neg_mul, sub_neg_eq_add] using hB)
    (by rwa [show -c+(-d)*x = -(c+d*x) by ring, Complex.sin_neg, neg_ne_zero]) (by rwa [hL]) hz hv
    (by
      simp only [hZ, neg_zero, zero_mul, zero_div, sub_zero, Complex.log_one, mul_zero]
      exact hasDerivAt_zero x) dN
  simpa only [hL, hZ, neg_zero, zero_mul, zero_div, sub_zero, Complex.log_one,
    Pi.zero_apply, add_zero, sub_neg_eq_add] using h

end OSR.RubiExtension.Logarithms
