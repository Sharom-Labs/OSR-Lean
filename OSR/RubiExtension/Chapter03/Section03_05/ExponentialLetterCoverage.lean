module

public import OSR.Heads.PolyLog
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import OSR.RubiExtension.Chapter03.Section03_04.QuadraticChartDomains
import OSR.RubiExtension.Chapter03.Section03_05.ExponentialLogKernel

@[expose] public noncomputable section

/-! # Local chart choices for exponential logarithms

A reciprocal choice is frozen at the evaluation point. Its change in the
logarithmic slope is a constant, recorded separately from the exponential
logarithm that goes to the polylogarithm ladder. -/

namespace OSR.RubiExtension.Logarithms

private theorem exponential_letter_inv {K : Type} [NontriviallyNormedField K]
    {w : K → K} {k x : K} (hW : HasDerivAt w (k*w x) x) (h0 : w x ≠ 0) :
    HasDerivAt (fun t => (w t)⁻¹) ((-k)*(w x)⁻¹) x := by
  apply (hW.inv h0).congr_deriv
  field_simp [h0]

private theorem exponential_letter_log {K : Type} [NontriviallyNormedField K]
    {w ell : K → K} {k x : K} (hW : HasDerivAt w (k*w x) x)
    (hL : HasDerivAt ell ((1-w x)⁻¹) (1-w x)) :
    HasDerivAt (fun t => ell (1-w t)) (-k*w x/(1-w x)) x := by
  apply (hL.comp x (hW.const_sub 1)).congr_deriv
  simp [div_eq_mul_inv, mul_comm]

private theorem reciprocal_letter_slope {K : Type} [Field K] {k w : K}
    (h0 : w ≠ 0) (h1 : w ≠ 1) :
    -(-k)*w⁻¹/(1-w⁻¹) = -k*w/(1-w)-k := by
  have h : 1-w⁻¹ ≠ 0 := by
    intro e
    apply h1
    have u := (sub_eq_zero.mp e).symm
    apply (inv_eq_iff_eq_inv).1 u |>.trans inv_one
  field_simp [h0, h, sub_ne_zero.mpr h1.symm]
  ring

/-- A real letter other than `1` selects a direct or reciprocal argument below `1`. -/
theorem real_exponential_letter_chart {w : ℝ → ℝ} {k x : ℝ}
    (hW : HasDerivAt w (k*w x) x) (h1 : w x ≠ 1) :
    ∃ reciprocal : Bool,
      let W := fun t => if reciprocal then (w t)⁻¹ else w t
      let K := if reciprocal then -k else k
      let ν := if reciprocal then k else 0
      W x < 1 ∧ HasDerivAt W (K*W x) x ∧
        HasDerivAt (fun t => Real.log (1-W t)) (-k*w x/(1-w x)-ν) x := by
  rcases lt_or_gt_of_ne h1 with h | h
  · refine ⟨false, h, hW, ?_⟩
    simpa using exponential_letter_log hW (Real.hasDerivAt_log (sub_pos.mpr h).ne')
  · have h₀ : w x ≠ 0 := (zero_lt_one.trans h).ne'
    have hv := inv_lt_one_of_one_lt₀ h
    have dv := exponential_letter_inv hW h₀
    refine ⟨true, hv, dv, ?_⟩
    exact (exponential_letter_log dv (Real.hasDerivAt_log (sub_pos.mpr hv).ne')).congr_deriv
      (reciprocal_letter_slope h₀ h1)

private theorem one_sub_exponential_letter_slit {w : ℂ} (hw : w ∈ Heads.polyLogPlane) :
    1-w ∈ Complex.slitPlane := by
  rcases hw with h | h
  · exact .inr (by simp [h])
  · exact .inl (by simpa using sub_pos.mpr h)

/-- Orientation of a single normalized exponential letter. -/
def orientedExpLetter {K : Type} [Inv K] (recip : Bool) (w : K) : K :=
  if recip then w⁻¹ else w

/-- The shift in logarithmic slope from replacing a letter by its reciprocal. -/
def expLetterSlopeShift {K : Type} [Zero K] (recip : Bool) (k : K) : K :=
  if recip then k else 0

/-- A reciprocal chart needs a nonzero original letter; the direct log
can be used at the identically zero letter. -/
def complexExpLetterChartDomain (recip : Bool) (w : ℂ) : Prop :=
  (recip = true → w ≠ 0) ∧ orientedExpLetter recip w ∈ Heads.polyLogPlane

/-- The logarithmic correction for either fixed complex orientation. -/
theorem complex_exponential_letter_on_chart {w : ℂ → ℂ} {k x : ℂ}
    (hW : HasDerivAt w (k*w x) x) (h1 : w x ≠ 1) (recip : Bool)
    (h : complexExpLetterChartDomain recip (w x)) :
    HasDerivAt (fun t => Complex.log (1-orientedExpLetter recip (w t)))
      (-k*w x/(1-w x)-expLetterSlopeShift recip k) x := by
  cases recip
  · simpa [orientedExpLetter, expLetterSlopeShift] using exponential_letter_log hW
      (Complex.hasDerivAt_log (one_sub_exponential_letter_slit h.2))
  · have h₀ := h.1 rfl
    have dv := exponential_letter_inv hW h₀
    exact (exponential_letter_log dv
      (Complex.hasDerivAt_log (one_sub_exponential_letter_slit h.2))).congr_deriv
      (reciprocal_letter_slope h₀ h1)

/-- The direct and reciprocal result conditions jointly cover every finite
letter other than the original zero of its affine factor. -/
theorem complexExpLetterChartDomain_cover {w : ℂ} (h1 : w ≠ 1) :
    complexExpLetterChartDomain false w ∨ complexExpLetterChartDomain true w := by
  rcases polyLogPlane_or_inv h1 with h | ⟨hi, hw⟩
  · exact .inl ⟨by simp, h⟩
  · exact .inr ⟨fun _ => Complex.slitPlane_ne_zero hw, hi⟩

/-- Rate and closed unweighted primitive of either fixed complex letter. -/
def expLetterRate {K : Type} [Neg K] (recip : Bool) (k : K) : K :=
  if recip then -k else k

theorem complex_exp_dilog_on_chart {w : ℂ → ℂ} {k x : ℂ} (hk : k ≠ 0)
    (hW : HasDerivAt w (k*w x) x) (hz : w = 0 ∨ w x ≠ 0) (recip : Bool)
    (h : complexExpLetterChartDomain recip (w x)) :
    HasDerivAt (fun t => -Heads.complexPolyLog 2 (orientedExpLetter recip (w t))/
      expLetterRate recip k) (Complex.log (1-orientedExpLetter recip (w x))) x := by
  cases recip
  · rcases hz with rfl | hn
    · simpa [orientedExpLetter, expLetterRate, Heads.complexPolyLog_zero_right]
        using hasDerivAt_const x (0 : ℂ)
    · have hp := derivative_complex_exp_dilog hW h.2 hn
      exact (hp.div_const k).congr_deriv (by dsimp [orientedExpLetter]; field_simp)
  · have h₀ := h.1 rfl
    have dv := exponential_letter_inv hW h₀
    have hp := derivative_complex_exp_dilog dv h.2 (inv_ne_zero h₀)
    exact (hp.div_const (-k)).congr_deriv (by dsimp [orientedExpLetter]; field_simp)

/-- The complex choice covers every finite nonunit letter, without assuming
that the cut of the original log is a cut of either auxiliary letter. -/
theorem complex_exponential_letter_chart {w : ℂ → ℂ} {k x : ℂ}
    (hW : HasDerivAt w (k*w x) x) (h1 : w x ≠ 1) :
    ∃ reciprocal : Bool,
      let W := fun t => if reciprocal then (w t)⁻¹ else w t
      let K := if reciprocal then -k else k
      let ν := if reciprocal then k else 0
      W x ∈ Heads.polyLogPlane ∧ HasDerivAt W (K*W x) x ∧
        HasDerivAt (fun t => Complex.log (1-W t)) (-k*w x/(1-w x)-ν) x := by
  rcases polyLogPlane_or_inv h1 with h | ⟨hv, hw⟩
  · refine ⟨false, h, hW, ?_⟩
    simpa using exponential_letter_log hW
      (Complex.hasDerivAt_log (one_sub_exponential_letter_slit h))
  · have h₀ := Complex.slitPlane_ne_zero hw
    have dv := exponential_letter_inv hW h₀
    refine ⟨true, hv, dv, ?_⟩
    exact (exponential_letter_log dv
      (Complex.hasDerivAt_log (one_sub_exponential_letter_slit hv))).congr_deriv
      (reciprocal_letter_slope h₀ h1)

/-- The released degree-lowering recurrence terminates on every direct complex letter. -/
theorem weighted_exponential_polylog_complex {w : ℂ → ℂ} {e f k x : ℂ}
    (hk : k ≠ 0) (dw : HasDerivAt w (k*w x) x)
    (hw : w x ∈ Heads.polyLogPlane) (h0 : w x ≠ 0) (m : ℕ) (n : ℂ) :
    ∃ J : ℂ → ℂ, HasDerivAt J ((e+f*x)^m*Heads.complexPolyLog n (w x)) x := by
  induction m generalizing n with
  | zero =>
    have hR : HasDerivAt (fun _ : ℂ => (0 : ℂ))
        (f*(↑(0 : ℕ) : ℂ)*(e+f*x)^((0 : ℕ)-1)*Heads.complexPolyLog (n+1) (w x)) x := by
      simpa using hasDerivAt_const x (0 : ℂ)
    exact ⟨_, exponential_polyLog_step_complex hk dw hw h0 hR⟩
  | succ m ih =>
    obtain ⟨J, dJ⟩ := ih (n+1)
    have dR := dJ.const_mul (f*(↑(m+1) : ℂ))
    have hR : HasDerivAt (fun t => f*(↑(m+1) : ℂ)*J t)
        (f*(↑(m+1) : ℂ)*(e+f*x)^((m+1)-1)*Heads.complexPolyLog (n+1) (w x)) x := by
      simpa only [Nat.add_sub_cancel, mul_assoc] using dR
    exact ⟨_, exponential_polyLog_step_complex hk dw hw h0 hR⟩

/-- Termination on a direct real letter uses the same recurrence with real arguments. -/
theorem weighted_exponential_polylog_real {w : ℝ → ℝ} {e f k x : ℝ}
    (hk : k ≠ 0) (dw : HasDerivAt w (k*w x) x)
    (hw : w x < 1) (h0 : w x ≠ 0) (m : ℕ) (n : ℝ) :
    ∃ J : ℝ → ℝ, HasDerivAt J ((e+f*x)^m*Heads.realPolyLog n (w x)) x := by
  induction m generalizing n with
  | zero =>
    have hR : HasDerivAt (fun _ : ℝ => (0 : ℝ))
        (f*(↑(0 : ℕ) : ℝ)*(e+f*x)^((0 : ℕ)-1)*Heads.realPolyLog (n+1) (w x)) x := by
      simpa using hasDerivAt_const x (0 : ℝ)
    exact ⟨_, exponential_polyLog_step_real hk dw hw h0 hR⟩
  | succ m ih =>
    obtain ⟨J, dJ⟩ := ih (n+1)
    have dR := dJ.const_mul (f*(↑(m+1) : ℝ))
    have hR : HasDerivAt (fun t => f*(↑(m+1) : ℝ)*J t)
        (f*(↑(m+1) : ℝ)*(e+f*x)^((m+1)-1)*Heads.realPolyLog (n+1) (w x)) x := by
      simpa only [Nat.add_sub_cancel, mul_assoc] using dR
    exact ⟨_, exponential_polyLog_step_real hk dw hw h0 hR⟩

/-- The real exponential-log residual follows the released polylogarithm
recurrence. The zero coefficient takes the constant-zero branch. -/
theorem weighted_direct_exponential_log_real {w : ℝ → ℝ} {e f k x : ℝ}
    (hk : k ≠ 0) (dw : HasDerivAt w (k*w x) x) (hw : w x < 1)
    (hz : w = 0 ∨ w x ≠ 0) (m : ℕ) :
    ∃ N : ℝ → ℝ, HasDerivAt N ((e+f*x)^m*Real.log (1-w x)) x := by
  rcases hz with rfl | h0
  · exact ⟨0, by simp⟩
  obtain ⟨J, dJ⟩ := weighted_exponential_polylog_real (e := e) (f := f) hk dw hw h0 m 1
  exact ⟨-J, by simpa only [Heads.realPolyLog_one hw, mul_neg, neg_neg] using dJ.neg⟩

private theorem affine_nat_first_moment {K : Type} [NontriviallyNormedField K] [CharZero K]
    (e f x : K) (m : ℕ) (hf : f ≠ 0) :
    ∃ H : K → K, HasDerivAt H (x*(e+f*x)^m) x := by
  have d₀ := affine_nat_primitive e f x m hf
  have d₁ := affine_nat_primitive e f x (m+1) hf
  refine ⟨_, ((d₁.sub (d₀.const_mul e)).div_const f).congr_deriv ?_⟩
  rw [pow_succ]
  field_simp [hf]
  ring

private theorem weighted_exponential_letter_complex {w : ℂ → ℂ} {e f k x : ℂ}
    (hk : k ≠ 0) (dw : HasDerivAt w (k*w x) x) (h1 : w x ≠ 1)
    (hz : w = 0 ∨ w x ≠ 0) (m : ℕ) :
    ∃ (ν : ℂ) (B N : ℂ → ℂ),
      HasDerivAt B (-k*w x/(1-w x)-ν) x ∧
      HasDerivAt N ((e+f*x)^m*B x) x := by
  rcases hz with rfl | h0
  · refine ⟨0, 0, 0, ?_, ?_⟩ <;> simp
  obtain ⟨r, hW⟩ := complex_exponential_letter_chart dw h1
  let W := fun t => if r then (w t)⁻¹ else w t
  let K := if r then -k else k
  let ν := if r then k else 0
  change (W x ∈ Heads.polyLogPlane) ∧ HasDerivAt W (K*W x) x ∧ _ at hW
  have hW₀ : W x ≠ 0 := by cases r <;> simp [W, h0]
  have hK : K ≠ 0 := by cases r <;> simp [K, hk]
  obtain ⟨J, dJ⟩ := weighted_exponential_polylog_complex (e := e) (f := f)
    hK hW.2.1 hW.1 hW₀ m 1
  refine ⟨ν, (fun t => Complex.log (1-W t)), -J, hW.2.2, ?_⟩
  simpa only [Heads.complexPolyLog_one hW.1, mul_neg, neg_neg] using dJ.neg

/-- On a regular exponential chart the two letter choices can be made
independently. Any net monomial slope `μ` is integrated with the first moment. -/
theorem weighted_exponential_log_cover_complex {L w₁ w₂ : ℂ → ℂ} {e f k μ x : ℂ}
    (hf : f ≠ 0) (hk : k ≠ 0) (m : ℕ)
    (dw₁ : HasDerivAt w₁ (k*w₁ x) x) (dw₂ : HasDerivAt w₂ (k*w₂ x) x)
    (h₁ : w₁ x ≠ 1) (h₂ : w₂ x ≠ 1)
    (hz₁ : w₁ = 0 ∨ w₁ x ≠ 0) (hz₂ : w₂ = 0 ∨ w₂ x ≠ 0)
    (dL : HasDerivAt L (μ + (-k*w₁ x/(1-w₁ x)) - (-k*w₂ x/(1-w₂ x))) x) :
    ∃ F : ℂ → ℂ, HasDerivAt F ((e+f*x)^m*L x) x := by
  obtain ⟨ν₁, B₁, N₁, dB₁, dN₁⟩ := weighted_exponential_letter_complex
    (e := e) (f := f) hk dw₁ h₁ hz₁ m
  obtain ⟨ν₂, B₂, N₂, dB₂, dN₂⟩ := weighted_exponential_letter_complex
    (e := e) (f := f) hk dw₂ h₂ hz₂ m
  obtain ⟨H, dH⟩ := affine_nat_first_moment e f x m hf
  have hL := dL.congr_deriv (show _ = (μ+ν₁-ν₂)+(-k*w₁ x/(1-w₁ x)-ν₁)-
    (-k*w₂ x/(1-w₂ x)-ν₂) by ring)
  exact ⟨_, exponential_log_normalize hL dB₁ dB₂ (affine_nat_primitive e f x m hf) dH dN₁ dN₂⟩

private theorem weighted_exponential_letter_real {w : ℝ → ℝ} {e f k x : ℝ}
    (hk : k ≠ 0) (dw : HasDerivAt w (k*w x) x) (h1 : w x ≠ 1)
    (hz : w = 0 ∨ w x ≠ 0) (m : ℕ) :
    ∃ (ν : ℝ) (B N : ℝ → ℝ),
      HasDerivAt B (-k*w x/(1-w x)-ν) x ∧
      HasDerivAt N ((e+f*x)^m*B x) x := by
  rcases hz with rfl | h0
  · refine ⟨0, 0, 0, ?_, ?_⟩ <;> simp
  obtain ⟨r, hW⟩ := real_exponential_letter_chart dw h1
  let W := fun t => if r then (w t)⁻¹ else w t
  let K := if r then -k else k
  let ν := if r then k else 0
  change (W x < 1) ∧ HasDerivAt W (K*W x) x ∧ _ at hW
  have hW₀ : W x ≠ 0 := by cases r <;> simp [W, h0]
  have hK : K ≠ 0 := by cases r <;> simp [K, hk]
  obtain ⟨J, dJ⟩ := weighted_exponential_polylog_real (e := e) (f := f)
    hK hW.2.1 hW.1 hW₀ m 1
  refine ⟨ν, (fun t => Real.log (1-W t)), -J, hW.2.2, ?_⟩
  simpa only [Heads.realPolyLog_one hW.1, mul_neg, neg_neg] using dJ.neg

/-- On a regular exponential chart the two letter choices can be made
independently. Any net monomial slope `μ` is integrated with the first moment. -/
theorem weighted_exponential_log_cover_real {L w₁ w₂ : ℝ → ℝ} {e f k μ x : ℝ}
    (hf : f ≠ 0) (hk : k ≠ 0) (m : ℕ)
    (dw₁ : HasDerivAt w₁ (k*w₁ x) x) (dw₂ : HasDerivAt w₂ (k*w₂ x) x)
    (h₁ : w₁ x ≠ 1) (h₂ : w₂ x ≠ 1)
    (hz₁ : w₁ = 0 ∨ w₁ x ≠ 0) (hz₂ : w₂ = 0 ∨ w₂ x ≠ 0)
    (dL : HasDerivAt L (μ + (-k*w₁ x/(1-w₁ x)) - (-k*w₂ x/(1-w₂ x))) x) :
    ∃ F : ℝ → ℝ, HasDerivAt F ((e+f*x)^m*L x) x := by
  obtain ⟨ν₁, B₁, N₁, dB₁, dN₁⟩ := weighted_exponential_letter_real
    (e := e) (f := f) hk dw₁ h₁ hz₁ m
  obtain ⟨ν₂, B₂, N₂, dB₂, dN₂⟩ := weighted_exponential_letter_real
    (e := e) (f := f) hk dw₂ h₂ hz₂ m
  obtain ⟨H, dH⟩ := affine_nat_first_moment e f x m hf
  have hL := dL.congr_deriv (show _ = (μ+ν₁-ν₂)+(-k*w₁ x/(1-w₁ x)-ν₁)-
    (-k*w₂ x/(1-w₂ x)-ν₂) by ring)
  exact ⟨_, exponential_log_normalize hL dB₁ dB₂ (affine_nat_primitive e f x m hf) dH dN₁ dN₂⟩

end OSR.RubiExtension.Logarithms
