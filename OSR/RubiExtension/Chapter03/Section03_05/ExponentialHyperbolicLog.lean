module

public import OSR.Heads.PolyLog
import OSR.RubiExtension.Chapter03.Section03_05.ExponentialLetterCoverage
import OSR.RubiExtension.Chapter03.Section03_05.ExponentialLogKernel
import OSR.Toolkit.ArctanByParts

@[expose] public noncomputable section

/-! # Real exponential charts for hyperbolic logarithms -/

namespace OSR.RubiExtension.Logarithms

open Filter Topology

private theorem real_tanh_eq_exp_ratio (x : ℝ) :
    Real.tanh x = (Real.exp (2*x)-1)/(Real.exp (2*x)+1) := by
  apply Complex.ofReal_injective
  simpa [div_eq_mul_inv] using (OSR.Toolkit.tanh_eq_exp_ratio (x : ℂ)).1

private theorem real_coth_eq_exp_ratio (x : ℝ) :
    OSR.RealFunctions.coth x = (Real.exp (2*x)+1)/(Real.exp (2*x)-1) := by
  rw [OSR.RealFunctions.coth, real_tanh_eq_exp_ratio, one_div, inv_div]

private theorem hasDerivAt_real_affine_exp (c d x : ℝ) :
    HasDerivAt (fun t => Real.exp (2*c+2*d*t)) (2*d*Real.exp (2*c+2*d*x)) x := by
  exact (((hasDerivAt_id' x).const_mul (2*d)).const_add (2*c)).exp.congr_deriv (by ring)

private theorem real_log_chart {T z V N₁ N₂ : ℝ → ℝ} {a b σ κ x P : ℝ}
    (R : T = fun t => (z t-σ)/(z t+σ)) (hσ : σ = 1 ∨ σ = -1)
    (dZ : HasDerivAt z (κ*z x) x) (hB : a-b ≠ 0)
    (hw₁ : (-(a+b)/(σ*(a-b)))*z x < 1) (hw₂ : (-σ⁻¹)*z x < 1)
    (hV : HasDerivAt V P x)
    (hN₁ : HasDerivAt N₁ (P*Real.log (1-(-(a+b)/(σ*(a-b)))*z x)) x)
    (hN₂ : HasDerivAt N₂ (P*Real.log (1-(-σ⁻¹)*z x)) x) :
    let w₁ := fun t => (-(a+b)/(σ*(a-b)))*z t
    let w₂ := fun t => (-σ⁻¹)*z t
    HasDerivAt (fun t => V t*(Real.log (a+b*T t)-Real.log (1-w₁ t)+Real.log (1-w₂ t))+
      N₁ t-N₂ t) (P*Real.log (a+b*T x)) x := by
  dsimp only
  let w₁ := fun t => (-(a+b)/(σ*(a-b)))*z t
  let w₂ := fun t => (-σ⁻¹)*z t
  let U := fun t => (a-b)*(1-w₁ t)/(1-w₂ t)
  have d₁ : HasDerivAt w₁ (κ*w₁ x) x := (dZ.const_mul _).congr_deriv (by dsimp [w₁]; ring)
  have d₂ : HasDerivAt w₂ (κ*w₂ x) x := (dZ.const_mul _).congr_deriv (by dsimp [w₂]; ring)
  have h₁ : 1-w₁ x ≠ 0 := (sub_pos.2 hw₁).ne'
  have h₂ : 1-w₂ x ≠ 0 := (sub_pos.2 hw₂).ne'
  have hU : U x ≠ 0 := div_ne_zero (mul_ne_zero hB h₁) h₂
  have eqU : (fun t => a+b*T t) =ᶠ[𝓝 x] U := by
    filter_upwards [(d₂.continuousAt.const_sub 1).eventually_ne h₂] with t ht
    change a+b*T t = U t
    rw [R]
    rcases hσ with rfl | rfl
    · have hc : z t+1 ≠ 0 := by simpa [w₂, sub_neg_eq_add, add_comm] using ht
      dsimp [U, w₁, w₂]
      simp only [one_mul, inv_one, neg_mul, one_mul, sub_neg_eq_add]
      field_simp [hB, hc, add_comm (1 : ℝ) (z t)]; ring
    · have hn : 1-z t ≠ 0 := by simpa [w₂] using ht
      have hc : z t-1 ≠ 0 := sub_ne_zero.mpr (sub_ne_zero.mp hn).symm
      dsimp [U, w₁, w₂]
      simp only [neg_one_mul, div_neg, neg_neg, inv_neg, inv_one, one_mul, sub_neg_eq_add]
      rw [← sub_eq_add_neg]
      field_simp [hB, hc, hn]; ring
  have dU := ((d₁.const_sub 1).const_mul (a-b)).div (d₂.const_sub 1) h₂
  have dL := (Real.hasDerivAt_log hU).comp x dU
  have dB₁ := (Real.hasDerivAt_log h₁).comp x (d₁.const_sub 1)
  have dB₂ := (Real.hasDerivAt_log h₂).comp x (d₂.const_sub 1)
  have dD : HasDerivAt (fun t => Real.log (U t)-Real.log (1-w₁ t)+Real.log (1-w₂ t)) 0 x := by
    apply ((dL.sub dB₁).add dB₂).congr_deriv
    dsimp only [U, Function.comp_apply]
    field_simp [hB, h₁, h₂]
    ring
  have h := (((hV.mul dD).add hN₁).sub hN₂).congr_deriv (show _ = P*Real.log (U x) by
    ring)
  apply (h.congr_deriv (by rw [← eqU.self_of_nhds])).congr_of_eventuallyEq
  exact eqU.mono (fun t ht => by
    change a+b*T t = U t at ht
    change V t*(Real.log (a+b*T t)-Real.log (1-w₁ t)+Real.log (1-w₂ t))+N₁ t-N₂ t = _
    rw [ht]
    rfl)

private theorem integrate_exp_dilog_real {z : ℝ → ℝ} {C κ x : ℝ}
    (hZ : HasDerivAt z (κ*z x) x) (hz : z x ≠ 0) (hκ : κ ≠ 0) (hw : C*z x < 1) :
    HasDerivAt (fun t => -Heads.realPolyLog 2 (C*z t)/κ) (Real.log (1-C*z x)) x := by
  by_cases he : C = 0
  · simpa [he, Heads.realPolyLog_zero_right] using (hasDerivAt_const x (0 : ℝ))
  · have hW : HasDerivAt (fun t => C*z t) (κ*(C*z x)) x := (hZ.const_mul C).congr_deriv (by ring)
    have h := (derivative_real_exp_dilog hW hw (mul_ne_zero he hz)).div_const κ
    exact h.congr_deriv (by field_simp [hκ])

private theorem real_log_base {T z : ℝ → ℝ} {a b σ κ x : ℝ}
    (R : T = fun t => (z t-σ)/(z t+σ)) (hσ : σ = 1 ∨ σ = -1)
    (dZ : HasDerivAt z (κ*z x) x) (hz : z x ≠ 0) (hκ : κ ≠ 0) (hB : a-b ≠ 0)
    (hw₁ : (-(a+b)/(σ*(a-b)))*z x < 1) (hw₂ : (-σ⁻¹)*z x < 1) :
    let u := fun t => (-(a+b)/(σ*(a-b)))*z t
    let v := fun t => (-σ⁻¹)*z t
    HasDerivAt (fun t => t*(Real.log (a+b*T t)-Real.log (1-u t)+Real.log (1-v t))-
      (Heads.realPolyLog 2 (u t)-Heads.realPolyLog 2 (v t))/κ) (Real.log (a+b*T x)) x := by
  dsimp only
  have h₁ := integrate_exp_dilog_real dZ hz hκ hw₁
  have h₂ := integrate_exp_dilog_real dZ hz hκ hw₂
  have h := real_log_chart R hσ dZ hB hw₁ hw₂ (hasDerivAt_id' x)
    (by simpa using h₁) (by simpa using h₂)
  convert h using 1
  · funext t
    simp only [id_eq, div_eq_mul_inv]; ring
  · simp

/-- The unweighted primitive on the real direct Tanh chart. -/
theorem rubiExtension03_05TanhLogExponentialBase_holds_real
    (a b c d x : ℝ) (hd : d ≠ 0)
    (hB : a-b ≠ 0)
    (h₁ : -(a+b)*Real.exp (2*c+2*d*x)/(a-b) < 1)
    (h₂ : -Real.exp (2*c+2*d*x) < 1) :
    let L := fun t => Real.log (a+b*Real.tanh (c+d*t))
    let z := fun t => Real.exp (2*c+2*d*t)
    let u := fun t => -(a+b)*z t/(a-b)
    let v := fun t => -z t
    HasDerivAt (fun t => t*(L t-Real.log (1-u t)+Real.log (1-v t))-
      (Heads.realPolyLog 2 (u t)-Heads.realPolyLog 2 (v t))/(2*d)) (L x) x := by
  dsimp only
  have hk : 2*d ≠ 0 := mul_ne_zero two_ne_zero hd
  let z := fun t => Real.exp (2*c+2*d*t)
  have R : (fun t => Real.tanh (c+d*t)) =
      (fun t => (z t-(1))/(z t+(1))) := by
    funext t
    dsimp [z]
    rw [show 2*c+2*d*t = 2*(c+d*t) by ring]
    simpa only [sub_neg_eq_add, sub_eq_add_neg, neg_neg] using real_tanh_eq_exp_ratio (c+d*t)
  have h := real_log_base R (Or.inl rfl)
    (hasDerivAt_real_affine_exp c d x) (Real.exp_ne_zero _) hk hB
    (by convert h₁ using 1; simp only [z, one_mul, neg_one_mul, div_neg, neg_neg, mul_neg, inv_neg, div_eq_mul_inv]; ring)
    (by simpa [z] using h₂)
  convert h using 1
  funext t
  simp only [z, one_mul, neg_one_mul, div_neg, neg_neg, mul_neg, inv_one, inv_neg, div_eq_mul_inv] <;> ring <;> simp

/-- The positive affine weight on the real direct Tanh chart. -/
theorem rubiExtension03_05TanhLogExponentialWeight_holds_real
    (a b c d e f x : ℝ) (m : ℕ) (hf : f ≠ 0) (N₁ N₂ : ℝ → ℝ)
    (hB : a-b ≠ 0)
    (h₁ : -(a+b)*Real.exp (2*c+2*d*x)/(a-b) < 1)
    (h₂ : -Real.exp (2*c+2*d*x) < 1) :
    let L := fun t => Real.log (a+b*Real.tanh (c+d*t))
    let z := fun t => Real.exp (2*c+2*d*t)
    let u := fun t => -(a+b)*z t/(a-b)
    let v := fun t => -z t
    HasDerivAt N₁ ((e+f*x)^m*Real.log (1-u x)) x →
    HasDerivAt N₂ ((e+f*x)^m*Real.log (1-v x)) x →
    HasDerivAt (fun t => (e+f*t)^(m+1)/(f*((m : ℝ)+1)) *
      (L t-Real.log (1-u t)+Real.log (1-v t))+N₁ t-N₂ t) ((e+f*x)^m*L x) x := by
  dsimp only
  intro hN₁ hN₂
  let z := fun t => Real.exp (2*c+2*d*t)
  have R : (fun t => Real.tanh (c+d*t)) =
      (fun t => (z t-(1))/(z t+(1))) := by
    funext t
    dsimp [z]
    rw [show 2*c+2*d*t = 2*(c+d*t) by ring]
    simpa only [sub_neg_eq_add, sub_eq_add_neg, neg_neg] using real_tanh_eq_exp_ratio (c+d*t)
  have h := real_log_chart R (Or.inl rfl)
    (hasDerivAt_real_affine_exp c d x) hB
    (by convert h₁ using 1; simp only [z, one_mul, neg_one_mul, div_neg, neg_neg, mul_neg, inv_neg, div_eq_mul_inv]; ring)
    (by simpa [z] using h₂) (affine_nat_primitive e f x m hf)
    (by convert hN₁ using 1 <;> simp only [z, one_mul, neg_one_mul, div_neg, neg_neg, mul_neg, inv_neg, div_eq_mul_inv] <;> ring <;> simp)
    (by simpa [z] using hN₂)
  convert h using 1
  funext t
  simp only [z, one_mul, neg_one_mul, div_neg, neg_neg, mul_neg, inv_one, inv_neg, div_eq_mul_inv] <;> ring <;> simp

/-- The unweighted primitive on the real direct Coth chart. -/
theorem rubiExtension03_05CothLogExponentialBase_holds_real
    (a b c d x : ℝ) (hd : d ≠ 0)
    (hB : a-b ≠ 0)
    (h₁ : (a+b)*Real.exp (2*c+2*d*x)/(a-b) < 1)
    (h₂ : Real.exp (2*c+2*d*x) < 1) :
    let L := fun t => Real.log (a+b*OSR.RealFunctions.coth (c+d*t))
    let z := fun t => Real.exp (2*c+2*d*t)
    let u := fun t => (a+b)*z t/(a-b)
    let v := fun t => z t
    HasDerivAt (fun t => t*(L t-Real.log (1-u t)+Real.log (1-v t))-
      (Heads.realPolyLog 2 (u t)-Heads.realPolyLog 2 (v t))/(2*d)) (L x) x := by
  dsimp only
  have hk : 2*d ≠ 0 := mul_ne_zero two_ne_zero hd
  let z := fun t => Real.exp (2*c+2*d*t)
  have R : (fun t => OSR.RealFunctions.coth (c+d*t)) =
      (fun t => (z t-(-1))/(z t+(-1))) := by
    funext t
    dsimp [z]
    rw [show 2*c+2*d*t = 2*(c+d*t) by ring]
    simpa only [sub_neg_eq_add, sub_eq_add_neg, neg_neg] using real_coth_eq_exp_ratio (c+d*t)
  have h := real_log_base R (Or.inr rfl)
    (hasDerivAt_real_affine_exp c d x) (Real.exp_ne_zero _) hk hB
    (by convert h₁ using 1; simp only [z, one_mul, neg_one_mul, div_neg, neg_neg, mul_neg, inv_neg, div_eq_mul_inv]; ring)
    (by simpa [z] using h₂)
  convert h using 1
  funext t
  simp only [z, one_mul, neg_one_mul, div_neg, neg_neg, mul_neg, inv_one, inv_neg, div_eq_mul_inv] <;> ring <;> simp

/-- The positive affine weight on the real direct Coth chart. -/
theorem rubiExtension03_05CothLogExponentialWeight_holds_real
    (a b c d e f x : ℝ) (m : ℕ) (hf : f ≠ 0) (N₁ N₂ : ℝ → ℝ)
    (hB : a-b ≠ 0)
    (h₁ : (a+b)*Real.exp (2*c+2*d*x)/(a-b) < 1)
    (h₂ : Real.exp (2*c+2*d*x) < 1) :
    let L := fun t => Real.log (a+b*OSR.RealFunctions.coth (c+d*t))
    let z := fun t => Real.exp (2*c+2*d*t)
    let u := fun t => (a+b)*z t/(a-b)
    let v := fun t => z t
    HasDerivAt N₁ ((e+f*x)^m*Real.log (1-u x)) x →
    HasDerivAt N₂ ((e+f*x)^m*Real.log (1-v x)) x →
    HasDerivAt (fun t => (e+f*t)^(m+1)/(f*((m : ℝ)+1)) *
      (L t-Real.log (1-u t)+Real.log (1-v t))+N₁ t-N₂ t) ((e+f*x)^m*L x) x := by
  dsimp only
  intro hN₁ hN₂
  let z := fun t => Real.exp (2*c+2*d*t)
  have R : (fun t => OSR.RealFunctions.coth (c+d*t)) =
      (fun t => (z t-(-1))/(z t+(-1))) := by
    funext t
    dsimp [z]
    rw [show 2*c+2*d*t = 2*(c+d*t) by ring]
    simpa only [sub_neg_eq_add, sub_eq_add_neg, neg_neg] using real_coth_eq_exp_ratio (c+d*t)
  have h := real_log_chart R (Or.inr rfl)
    (hasDerivAt_real_affine_exp c d x) hB
    (by convert h₁ using 1; simp only [z, one_mul, neg_one_mul, div_neg, neg_neg, mul_neg, inv_neg, div_eq_mul_inv]; ring)
    (by simpa [z] using h₂) (affine_nat_primitive e f x m hf)
    (by convert hN₁ using 1 <;> simp only [z, one_mul, neg_one_mul, div_neg, neg_neg, mul_neg, inv_neg, div_eq_mul_inv] <;> ring <;> simp)
    (by simpa [z] using hN₂)
  convert h using 1
  funext t
  simp only [z, one_mul, neg_one_mul, div_neg, neg_neg, mul_neg, inv_one, inv_neg, div_eq_mul_inv] <;> ring <;> simp

/-- At a regular real tanh logarithm, the sign of the constant numerator
coefficient chooses an admissible exponential orientation. -/
theorem tanh_log_exponential_chart_real (a b c d x : ℝ)
    (hU : 0 < a+b*Real.tanh (c+d*x)) :
    let z := Real.exp (2*c+2*d*x)
    let v := Real.exp (2*(-c)+2*(-d)*x)
    (0 < a-b ∧ -(a+b)*z/(a-b) < 1) ∨
    (a-b ≤ 0 ∧ 0 < a+b ∧ -(a-b)*v/(a+b) < 1) := by
  dsimp only
  let z := Real.exp (2*c+2*d*x)
  have hz : 0 < z := Real.exp_pos _
  have hT : Real.tanh (c+d*x) = (z-1)/(z+1) := by
    simpa [z, show 2*(c+d*x) = 2*c+2*d*x by ring] using real_tanh_eq_exp_ratio (c+d*x)
  have h₂ : 0 < z+1 := by positivity
  have hN : 0 < (a+b)*z+(a-b) := by
    have h := mul_pos hU h₂
    rw [hT, add_mul, mul_assoc b, div_mul_cancel₀ _ h₂.ne'] at h
    linarith only [h]
  change (0 < a-b ∧ -(a+b)*z/(a-b) < 1) ∨ _
  by_cases h : 0 < a-b
  · refine .inl ⟨h, ?_⟩
    rw [div_lt_iff₀ h]
    linarith only [hN]
  · have hb := le_of_not_gt h
    have hA : 0 < a+b := by
      by_contra! hn
      have hx := mul_nonpos_of_nonpos_of_nonneg hn hz.le
      linarith only [hx, hb, hN]
    refine .inr ⟨hb, hA, ?_⟩
    rw [show 2*(-c)+2*(-d)*x = -(2*c+2*d*x) by ring, Real.exp_neg, div_lt_iff₀ hA,
      ← div_eq_mul_inv, div_lt_iff₀ hz]
    linarith only [hN]

private theorem weighted_direct_tanh_log_real (a b c d e f x : ℝ) (m : ℕ)
    (hd : d ≠ 0) (hf : f ≠ 0) (hB : a-b ≠ 0)
    (hu : -(a+b)*Real.exp (2*c+2*d*x)/(a-b) < 1) :
    ∃ F : ℝ → ℝ, HasDerivAt F ((e+f*x)^m*Real.log (a+b*Real.tanh (c+d*x))) x := by
  let z := fun t => Real.exp (2*c+2*d*t)
  let u := fun t => -(a+b)*z t/(a-b)
  let v := fun t => -z t
  have hk : 2*d ≠ 0 := mul_ne_zero two_ne_zero hd
  have dz : HasDerivAt z (2*d*z x) x := hasDerivAt_real_affine_exp c d x
  have du : HasDerivAt u (2*d*u x) x :=
    ((dz.const_mul (-(a+b))).div_const (a-b)).congr_deriv (by dsimp [u]; ring)
  have dv : HasDerivAt v (2*d*v x) x := dz.neg.congr_deriv (by dsimp [v]; ring)
  have hzu : u = 0 ∨ u x ≠ 0 := by
    by_cases h : a+b = 0
    · exact .inl (funext fun t => by simp [u, h])
    · exact .inr (div_ne_zero (mul_ne_zero (neg_ne_zero.mpr h) (Real.exp_ne_zero _)) hB)
  have hzv : v x ≠ 0 := neg_ne_zero.mpr (Real.exp_ne_zero _)
  have hv : v x < 1 := by dsimp [v, z]; linarith [Real.exp_pos (2*c+2*d*x)]
  obtain ⟨N₁, dN₁⟩ := weighted_direct_exponential_log_real (e := e) (f := f) hk du hu hzu m
  obtain ⟨N₂, dN₂⟩ := weighted_direct_exponential_log_real (e := e) (f := f) hk dv hv (.inr hzv) m
  exact ⟨_, rubiExtension03_05TanhLogExponentialWeight_holds_real a b c d e f x m hf N₁ N₂
    hB hu hv dN₁ dN₂⟩

/-- The two written Tanh orientations terminate for all regular positive
real sources at any nonnegative affine weight order. -/
theorem weighted_tanh_log_cover_real (a b c d e f x : ℝ) (m : ℕ)
    (hd : d ≠ 0) (hf : f ≠ 0) (hU : 0 < a+b*Real.tanh (c+d*x)) :
    ∃ F : ℝ → ℝ, HasDerivAt F ((e+f*x)^m*Real.log (a+b*Real.tanh (c+d*x))) x := by
  rcases tanh_log_exponential_chart_real a b c d x hU with ⟨hB, hu⟩ | ⟨_, hA, hu⟩
  · exact weighted_direct_tanh_log_real a b c d e f x m hd hf hB.ne' hu
  · have hL : Real.tanh (-c+(-d)*x) = -Real.tanh (c+d*x) := by
      rw [show -c+(-d)*x = -(c+d*x) by ring, Real.tanh_neg]
    have h := weighted_direct_tanh_log_real a (-b) (-c) (-d) e f x m (neg_ne_zero.mpr hd) hf
      (by simpa only [sub_neg_eq_add] using hA.ne') (by simpa only [sub_eq_add_neg, neg_neg] using hu)
    simpa only [hL, neg_mul_neg] using h

end OSR.RubiExtension.Logarithms
