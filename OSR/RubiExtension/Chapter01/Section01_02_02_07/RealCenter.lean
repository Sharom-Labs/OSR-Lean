module

public import OSR.RubiExtension.Chapter01.Section01_02_02_07.ReciprocalWritten
import OSR.RubiExtension.Toolkit.RealSquareEndpoint
import OSR.Toolkit.RealPowerValues

@[expose] public section

/-! # Glue a fixed real cubic primitive at the original regular center -/
namespace OSR.RubiExtension.QuarticQuotients

open OSR FractionalPower OSR.Toolkit OSR.RubiExtension.Toolkit Filter Set
open scoped Topology

noncomputable section

/-- Any fixed positive-sheet primitive on the image of a small right
interval in `t = x²` yields a real primitive through the original
center. The hypothesis `m : ℕ` prevents gluing across an actual pole. -/
theorem real_weighted_center {a b c d e : ℝ} (ha : 0 < a) (hd : 0 < d) (he : e ≠ 0)
    (w : ℝ → ℝ) (hw : ContinuousAt w 0) (m : ℕ) (j k : ℤ) (F : ℝ → ℝ)
    (hF : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      let u := (linear d e t)⁻¹
      HasDerivAt F (WrittenReciprocal.rationalWeight a b c d e w m j k u /
        Real.sqrt (cubic a b c d e u)) u) :
    let G (x : ℝ) := F (reciprocalCoordinate d e x)
    ∃ L R : ℝ, ∀ᶠ x in 𝓝 (0 : ℝ),
      HasDerivAt (fun v => if v < 0 then -G v-L else if 0 < v then G v-R else 0)
        (poweredSource PowerExtension.real a b c d e w m j k x) x := by
  intro G
  let D := linear d e
  let T := quadratic a b c
  let Y (t : ℝ) := Real.sqrt (D t)*Real.sqrt (T t)
  let W (t : ℝ) := w t*D t^j*T t^k
  have hD : ContinuousAt D 0 := by unfold D linear; fun_prop
  have hT : ContinuousAt T 0 := by unfold T quadratic; fun_prop
  have hd₀ : 0 < D 0 := by simpa [D,linear] using hd
  have ha₀ : 0 < T 0 := by simpa [T,quadratic] using ha
  have hd' := hD.eventually (Ioi_mem_nhds hd₀)
  have ha' := hT.eventually (Ioi_mem_nhds ha₀)
  have hWt : ContinuousAt W 0 := (hw.mul (hD.zpow₀ j (Or.inl hd₀.ne'))).mul (hT.zpow₀ k (Or.inl ha₀.ne'))
  have hY : ContinuousAt Y 0 := hD.sqrt.mul hT.sqrt
  have hYn : Y 0 ≠ 0 := mul_ne_zero (Real.sqrt_ne_zero'.2 hd₀) (Real.sqrt_ne_zero'.2 ha₀)
  have hz : ContinuousAt (fun v : ℝ => v^2) 0 := continuousAt_id.pow 2
  have hg : ContinuousAt (fun v : ℝ => v^(2*(m : ℤ))*W (v^2)/Y (v^2)) 0 := by
    have hWt' := hWt.comp_of_eq hz (zero_pow two_ne_zero)
    have hY' := hY.comp_of_eq hz (zero_pow two_ne_zero)
    exact ((continuousAt_id.zpow₀ _ (Or.inr (by omega : 0 ≤ 2*(m : ℤ)))).mul hWt').div hY'
      (by simpa only [Function.comp_def, zero_pow two_ne_zero] using hYn)
  let H (t : ℝ) := 2*F (D t)⁻¹
  have hH : ∀ᶠ t in 𝓝[>] (0 : ℝ), HasDerivAt H (t^(m : ℤ)*W t/(Real.sqrt t*Y t)) t := by
    filter_upwards [hF, hd'.filter_mono nhdsWithin_le_nhds, ha'.filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with t hF hdt hat ht
    let u := (D t)⁻¹
    have ht' : 0 < t := ht
    have hss : Real.sqrt (cubic a b c d e u) = u^2*(Real.sqrt t*Y t) := by
      have hs := square_reciprocal_sheet (x := Real.sqrt t) (a := a) (b := b) (c := c) he
        (by rw [Real.sq_sqrt ht'.le]; exact hdt.ne')
        (r := Real.sqrt (D t)) (s := Real.sqrt (T t))
        (by rw [Real.sq_sqrt hdt.le,Real.sq_sqrt ht'.le])
        (by rw [Real.sq_sqrt hat.le,Real.sq_sqrt ht'.le])
      rw [Real.sq_sqrt ht'.le] at hs
      change (u^2*(Real.sqrt t*Real.sqrt (D t)*Real.sqrt (T t)))^2 = _ at hs
      rw [← hs, Real.sqrt_sq (by positivity)]
      dsimp only [Y]
      ring
    have hu' : HasDerivAt (fun v => (D v)⁻¹) (-e/(D t)^2) t := by
      have hD' : HasDerivAt D e t := by
        unfold D linear
        simpa only [id_eq,mul_one] using ((hasDerivAt_id t).const_mul e).const_add d
      convert (hasDerivAt_inv hdt.ne').comp t hD' using 1
      · rfl
      · ring
    have hW : WrittenReciprocal.rationalWeight a b c d e w m j k u = -(t^(m : ℤ)*W t)/(2*e) := by
      have h := inverse_linear (d := d) he hdt.ne'
      change WrittenReciprocal.inverseSquare d e u = t at h
      simp only [WrittenReciprocal.rationalWeight,h,W,D,T,mul_assoc]
    refine ((hF.comp t hu').const_mul 2).congr_deriv ?_
    change 2 * ((WrittenReciprocal.rationalWeight a b c d e w m j k u /
      Real.sqrt (cubic a b c d e u)) * (-e/(D t)^2)) = _
    rw [hW,hss]
    dsimp only [u]
    field_simp [hdt.ne', Real.sqrt_ne_zero'.2 ht', Real.sqrt_ne_zero'.2 hdt, Real.sqrt_ne_zero'.2 hat, Y]
  have hY' : ∀ᶠ t in 𝓝[>] (0 : ℝ), Y t ≠ 0 := by
    filter_upwards [hd'.filter_mono nhdsWithin_le_nhds, ha'.filter_mono nhdsWithin_le_nhds] with t hdt hat
    exact mul_ne_zero (Real.sqrt_ne_zero'.2 hdt) (Real.sqrt_ne_zero'.2 hat)
  obtain ⟨L,R,h⟩ := real_square_endpoint (m : ℤ) hH hY' hg
  refine ⟨L,R,?_⟩
  have ht0 : Tendsto (fun x : ℝ => x^2) (𝓝 0) (𝓝 0) := by simpa using hz.tendsto
  filter_upwards [h, ht0.eventually hd', ht0.eventually ha'] with x hx hd' ha'
  have hval := weighted_elliptic InterpretationLaws.real x (D (x^2)) (T (x^2)) w (m : ℤ) j k
    (Or.inl hd') (Or.inl ha')
  have hy := mul_ne_zero (Real.sqrt_ne_zero'.2 hd') (Real.sqrt_ne_zero'.2 ha')
  have hfun (v : ℝ) : (2 : ℝ)⁻¹ * H (v^2) = G v := by
    change 2⁻¹*(2*F ((D (v^2))⁻¹)) = F ((D (v^2))⁻¹)
    ring
  simp only [hfun] at hx
  refine hx.congr_deriv ?_
  symm
  apply (eq_div_iff hy).2
  rw [zpow_mul]
  unfold poweredSource W
  change _ * (Real.sqrt (D (x^2)) * Real.sqrt (T (x^2))) = _
  simpa only [D,T,weight,mul_assoc,real_root_two_eq,zpow_ofNat] using hval

end
end OSR.RubiExtension.QuarticQuotients
