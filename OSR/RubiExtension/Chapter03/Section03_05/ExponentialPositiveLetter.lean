module

public import OSR.Heads.PolyLog
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

@[expose] public noncomputable section

/-! # Complementary exponential letters

At a positive exponential letter `w`, `1-w` stays off the real
`PolyLog` cut. The square inside the logarithm avoids choosing a sign
for `1-w`, and the result is differentiated as written. -/

namespace OSR.RubiExtension.Logarithms

private theorem square_log_slope {K : Type} [NontriviallyNormedField K] [CharZero K]
    {w ell : K → K} {k x : K} (dw : HasDerivAt w (k*w x) x) (h₁ : 1-w x ≠ 0)
    (dell : HasDerivAt ell ((1-w x)^2)⁻¹ ((1-w x)^2)) :
    HasDerivAt (fun t => ell ((1-w t)^2)/2) (-k*w x/(1-w x)) x := by
  apply ((dell.comp x ((dw.const_sub 1).pow 2)).div_const 2).congr_deriv
  norm_num
  field_simp [h₁]

private theorem complementary_log_primitive {K : Type} [NontriviallyNormedField K]
    {A B D : K → K} {k s x : K}
    (hk : k ≠ 0) (dA : HasDerivAt A k x) (dB : HasDerivAt B (-s) x)
    (dD : HasDerivAt D (s*A x) x) :
    HasDerivAt (fun t => (D t+A t*B t)/k) (B x) x := by
  apply ((dD.add (dA.mul dB)).div_const k).congr_deriv
  field_simp [hk]
  ring

/-- A positive exponential letter needs neither reflection nor a branch
choice in the real primitive of its square-log correction. -/
theorem positive_letter_kernel_real {w : ℝ → ℝ} {k x : ℝ}
    (hk : k ≠ 0) (dw : HasDerivAt w (k*w x) x) (hw : 0 < w x) (h₁ : 1-w x ≠ 0) :
    let B := fun t => Real.log ((1-w t)^2)/2
    HasDerivAt B (-k*w x/(1-w x)) x ∧
      HasDerivAt (fun t => (Heads.realPolyLog 2 (1-w t)+Real.log (w t)*B t)/k) (B x) x := by
  dsimp only
  have dA := ((Real.hasDerivAt_log hw.ne').comp x dw).congr_deriv (show _ = k by field_simp [hw.ne'])
  have dB := square_log_slope dw h₁ (Real.hasDerivAt_log (pow_ne_zero _ h₁))
  have dD := (Heads.hasDerivAt_realPolyLog 2 (show 1-w x < 1 by linarith only [hw]) h₁).comp x
    (dw.const_sub 1)
  rw [show (2:ℝ)-1=1 by norm_num, Heads.realPolyLog_one (by linarith only [hw]), sub_sub_cancel] at dD
  have dD' := dD.congr_deriv (show _ = k*w x/(1-w x)*Real.log (w x) by ring)
  refine ⟨dB, complementary_log_primitive hk dA ?_ dD'⟩
  exact dB.congr_deriv (by ring)

/-- The same written complement, on the two indicated complex log charts. -/
theorem positive_letter_kernel_complex {w : ℂ → ℂ} {k x : ℂ}
    (hk : k ≠ 0) (dw : HasDerivAt w (k*w x) x) (hw : w x ∈ Complex.slitPlane)
    (h₁ : (1-w x)^2 ∈ Complex.slitPlane) :
    let B := fun t => Complex.log ((1-w t)^2)/2
    HasDerivAt B (-k*w x/(1-w x)) x ∧
      HasDerivAt (fun t => (Heads.complexPolyLog 2 (1-w t)+Complex.log (w t)*B t)/k) (B x) x := by
  dsimp only
  have h0 := Complex.slitPlane_ne_zero hw
  have hne : 1-w x ≠ 0 := fun h => Complex.slitPlane_ne_zero h₁ (by simp [h])
  have hc : 1-w x ∈ Heads.polyLogPlane := by
    rcases hw with h | h
    · exact .inr (by simpa using h)
    · exact .inl (by simpa using h)
  have dA := ((Complex.hasDerivAt_log hw).comp x dw).congr_deriv (show _ = k by field_simp [h0])
  have dB := square_log_slope dw hne (Complex.hasDerivAt_log h₁)
  have dD := (Heads.hasDerivAt_complexPolyLog 2 hc hne).comp x (dw.const_sub 1)
  rw [show (2:ℂ)-1=1 by norm_num, Heads.complexPolyLog_one hc, sub_sub_cancel] at dD
  have dD' := dD.congr_deriv (show _ = k*w x/(1-w x)*Complex.log (w x) by ring)
  refine ⟨dB, complementary_log_primitive hk dA ?_ dD'⟩
  exact dB.congr_deriv (by ring)

end OSR.RubiExtension.Logarithms
