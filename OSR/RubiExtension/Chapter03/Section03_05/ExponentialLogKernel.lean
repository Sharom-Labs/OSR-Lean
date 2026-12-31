module

public import OSR.Heads.PolyLog

@[expose] public noncomputable section

/-! # Polynomial weights against exponential logarithms

After the argument has an affine exponential numerator and denominator,
the constant difference of the three log slopes is absorbed without
changing the value of the written logarithm. -/

namespace OSR.RubiExtension.Logarithms

section Parts

variable {K : Type} [NontriviallyNormedField K]

/-- `V'=P`, `H'=xP`, and `N₁,N₂` integrate the two normalized logarithms. -/
theorem exponential_log_normalize {L B₁ B₂ V H N₁ N₂ : K → K} {x P ν w₁ w₂ : K}
    (hL : HasDerivAt L (ν+w₁-w₂) x)
    (hB₁ : HasDerivAt B₁ w₁ x) (hB₂ : HasDerivAt B₂ w₂ x)
    (hV : HasDerivAt V P x) (hH : HasDerivAt H (x*P) x)
    (hN₁ : HasDerivAt N₁ (P*B₁ x) x) (hN₂ : HasDerivAt N₂ (P*B₂ x) x) :
    HasDerivAt (fun t => V t*(L t-B₁ t+B₂ t-ν*t)+ν*H t+N₁ t-N₂ t) (P*L x) x := by
  have h := hL.sub hB₁ |>.add hB₂ |>.sub ((hasDerivAt_id' x).const_mul ν)
  exact ((((hV.mul h).add (hH.const_mul ν)).add hN₁).sub hN₂).congr_deriv (by simp only [Pi.sub_apply, Pi.add_apply]; ring)

private theorem exponential_ladder {S T R : K → K} {e f κ x : K} {m : ℕ}
    (hκ : κ ≠ 0) (hT : HasDerivAt T (κ*S x) x)
    (hR : HasDerivAt R (f*(m : K)*(e+f*x)^(m-1)*T x) x) :
    HasDerivAt (fun t => ((e+f*t)^m*T t-R t)/κ) ((e+f*x)^m*S x) x := by
  have hA := ((hasDerivAt_id' x).const_mul f).const_add e
  have hP := hA.pow m
  apply (((hP.mul hT).sub hR).div_const κ).congr_deriv
  simp only [Pi.pow_apply, mul_one]
  field_simp [hκ]; ring

private theorem exp_ladder_zero {S T : K → K} {κ x : K} (hκ : κ ≠ 0)
    (hT : HasDerivAt T (κ*S x) x) : HasDerivAt (fun t => T t/κ) (S x) x := by
  exact (hT.div_const κ).congr_deriv (by field_simp [hκ])

/-- Primitive of the nonnegative affine monomial weight. -/
theorem affine_nat_primitive [CharZero K] (e f x : K) (m : ℕ) (hf : f ≠ 0) :
    HasDerivAt (fun t => (e+f*t)^(m+1)/(f*((m : K)+1))) ((e+f*x)^m) x := by
  have h := ((((hasDerivAt_id' x).const_mul f).const_add e).pow (m+1)).div_const (f*((m : K)+1))
  have hm : (m : K)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  apply h.congr_deriv
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, mul_one]
  field_simp [hf, hm]

end Parts

/-- The normalized exponential logarithm starts the complex ladder at Li₂. -/
theorem derivative_complex_exp_dilog {w : ℂ → ℂ} {κ x : ℂ}
    (hW : HasDerivAt w (κ*w x) x) (hw : w x ∈ Heads.polyLogPlane) (hw₀ : w x ≠ 0) :
    HasDerivAt (fun t => -Heads.complexPolyLog 2 (w t))
      (κ*Complex.log (1-w x)) x := by
  have h := (Heads.hasDerivAt_complexPolyLog 2 hw hw₀).comp x hW
  rw [show (2:ℂ)-1=1 by norm_num, Heads.complexPolyLog_one hw] at h
  apply h.neg.congr_deriv
  field_simp [hw₀]

/-- The real ladder uses only real `PolyLog` arguments on the stated chart. -/
theorem derivative_real_exp_dilog {w : ℝ → ℝ} {κ x : ℝ}
    (hW : HasDerivAt w (κ*w x) x) (hw : w x < 1) (hw₀ : w x ≠ 0) :
    HasDerivAt (fun t => -Heads.realPolyLog 2 (w t))
      (κ*Real.log (1-w x)) x := by
  have h := (Heads.hasDerivAt_realPolyLog 2 hw hw₀).comp x hW
  rw [show (2:ℝ)-1=1 by norm_num, Heads.realPolyLog_one hw] at h
  apply h.neg.congr_deriv
  field_simp [hw₀]

/-- One step of the released exponential polylogarithm ladder, over ℂ. -/
theorem exponential_polyLog_step_complex {w R : ℂ → ℂ} {e f κ n x : ℂ} {m : ℕ}
    (hκ : κ ≠ 0) (hW : HasDerivAt w (κ*w x) x)
    (hw : w x ∈ Heads.polyLogPlane) (hw₀ : w x ≠ 0)
    (hR : HasDerivAt R (f*(m : ℂ)*(e+f*x)^(m-1)*Heads.complexPolyLog (n+1) (w x)) x) :
    HasDerivAt (fun t => ((e+f*t)^m*Heads.complexPolyLog (n+1) (w t)-R t)/κ)
      ((e+f*x)^m*Heads.complexPolyLog n (w x)) x := by
  have h := (Heads.hasDerivAt_complexPolyLog (n+1) hw hw₀).comp x hW
  rw [add_sub_cancel_right] at h
  have hT := h.congr_deriv (show _ = κ*Heads.complexPolyLog n (w x) by field_simp [hw₀])
  exact exponential_ladder (S := fun t => Heads.complexPolyLog n (w t))
    (T := fun t => Heads.complexPolyLog (n+1) (w t)) (e := e) (f := f) (m := m) hκ hT hR

/-- The same released step over ℝ. -/
theorem exponential_polyLog_step_real {w R : ℝ → ℝ} {e f κ n x : ℝ} {m : ℕ}
    (hκ : κ ≠ 0) (hW : HasDerivAt w (κ*w x) x)
    (hw : w x < 1) (hw₀ : w x ≠ 0)
    (hR : HasDerivAt R (f*(m : ℝ)*(e+f*x)^(m-1)*Heads.realPolyLog (n+1) (w x)) x) :
    HasDerivAt (fun t => ((e+f*t)^m*Heads.realPolyLog (n+1) (w t)-R t)/κ)
      ((e+f*x)^m*Heads.realPolyLog n (w x)) x := by
  have h := (Heads.hasDerivAt_realPolyLog (n+1) hw hw₀).comp x hW
  rw [add_sub_cancel_right] at h
  have hT := h.congr_deriv (show _ = κ*Heads.realPolyLog n (w x) by field_simp [hw₀])
  exact exponential_ladder (S := fun t => Heads.realPolyLog n (w t))
    (T := fun t => Heads.realPolyLog (n+1) (w t)) (e := e) (f := f) (m := m) hκ hT hR

end OSR.RubiExtension.Logarithms
