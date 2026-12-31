module

public import OSR.RubiExtension.Toolkit.ThreeRadicalEvenMoments
import OSR.RubiExtension.Toolkit.ThreeRadicalInfinityPole

@[expose] public section

/-! # Even moments in the positive-intercept chart -/
namespace OSR.RubiExtension.Toolkit

/-- The quartic step uses the written first-kind, infinity pole, and
second-kind terminals in exactly the same labeling of the three bases. -/
theorem positive_three_radical_moment_seeds {a b c d e f x : ℝ}
    (ha : 0 < a) (hc : 0 < c) (he : 0 < e) (ho : b/a < f/e)
    (hb : b ≠ 0) (hd : d ≠ 0) (hf : f ≠ 0)
    (hU : 0 < a+b*x^2) (hV : 0 < c+d*x^2) (hW : 0 < e+f*x^2) :
    let Y := momentSheet a b c d e f
    ∃ F₀ F₂ F₄ : ℝ → ℝ, HasDerivAt F₀ (Y x)⁻¹ x ∧
      HasDerivAt F₂ (x^2/Y x) x ∧ HasDerivAt F₄ (x^4/Y x) x := by
  intro Y
  let U (t : ℝ) := a+b*t^2
  let V (t : ℝ) := c+d*t^2
  let W (t : ℝ) := e+f*t^2
  have hF : HasDerivAt _ (Y x)⁻¹ x := real_three_binomial_first_positive_intercepts ha hc he ho hU hV hW
  have hP : HasDerivAt _ (x^2/Y x) x := real_three_binomial_infinity_pole ha hc he ho hf hU hV hW
  have Hₑ := real_three_binomial_elliptic_e_positive_intercepts ha hc he ho hU hV hW
  have hE : HasDerivAt _ (V x/W x/Y x) x := Hₑ.congr_deriv (by
    change Real.sqrt (V x)/(Real.sqrt (U x)*Real.sqrt (W x)*W x) =
      V x/W x/(Real.sqrt (U x)*Real.sqrt (V x)*Real.sqrt (W x))
    nth_rw 2 [← Real.sq_sqrt (show 0 ≤ V x from hV.le)]
    field_simp [(Real.sqrt_pos.mpr hU).ne', (Real.sqrt_pos.mpr hV).ne',
      (Real.sqrt_pos.mpr hW).ne', show W x ≠ 0 from hW.ne'])
  have hA : HasDerivAt (fun t => t*Y t/W t)
      ((x^2*(d*U x+b*V x)+e*V x*U x/W x)/Y x) x := by
    simpa only [momentSheet,momentRadicand,Y,U,V,W,mul_comm,mul_left_comm,mul_assoc] using
      real_three_radical_divisor_boundary hW hV hU
  let k := 2*b*d*f
  have hk : k ≠ 0 := by dsimp [k]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hb) hd) hf
  have hY : Y x ≠ 0 := mul_ne_zero (mul_ne_zero (Real.sqrt_pos.mpr hU).ne'
    (Real.sqrt_pos.mpr hV).ne') (Real.sqrt_pos.mpr hW).ne'
  have hQ := (((((hA.const_mul f).fun_sub (hF.const_mul (e*b*c))).fun_sub
    (hP.const_mul (f*(b*c+a*d)+e*b*d))).fun_sub
    (hE.const_mul (e*(a*f-b*e)))).div_const k)
  refine ⟨_,_,_,hF,hP,hQ.congr_deriv ?_⟩
  field_simp [hk,hY,show W x ≠ 0 from hW.ne']
  dsimp [U,V,W,k]
  ring

/-- The written moment steps close at these three terminals on the regular
positive-intercept domain, including zero at nonnegative order. -/
theorem positive_even_three_radical_moments {a b c d e f x : ℝ}
    (ha : 0 < a) (hc : 0 < c) (he : 0 < e) (ho : b/a < f/e)
    (hb : b ≠ 0) (hd : d ≠ 0) (hf : f ≠ 0)
    (hU : 0 < a+b*x^2) (hV : 0 < c+d*x^2) (hW : 0 < e+f*x^2) :
    let Y := momentSheet a b c d e f
    ∃ F₀ F₂ F₄ : ℝ → ℝ,
      HasDerivAt F₀ (Y x)⁻¹ x ∧ HasDerivAt F₂ (x^2/Y x) x ∧ HasDerivAt F₄ (x^4/Y x) x ∧
      ∀ j : ℤ, (x ≠ 0 ∨ 0 ≤ j) → ∃ H ∈ Submodule.span ℝ ({F₀,F₂,F₄} ∪ Set.range (fun h : ℤ => fun t => t^h*Y t)),
        HasDerivAt H (x^(2*j)/Y x) x := by
  intro Y
  obtain ⟨F₀,F₂,F₄,hF,hP,hQ⟩ := positive_three_radical_moment_seeds ha hc he ho hb hd hf hU hV hW
  refine ⟨F₀,F₂,F₄,hF,hP,hQ,?_⟩
  intro j hj
  refine even_moments_of_three_terminals hU hV hW
    (mul_ne_zero (mul_ne_zero ha.ne' hc.ne') he.ne') (mul_ne_zero (mul_ne_zero hb hd) hf)
    _ ?_ ?_ j hj
  · exact fun h => Submodule.subset_span (Or.inr ⟨h,rfl⟩)
  · intro i
    fin_cases i
    · exact ⟨F₀,Submodule.subset_span (Or.inl (Set.mem_insert _ _)),by simpa [Y] using hF⟩
    · exact ⟨F₂,Submodule.subset_span (Or.inl (Set.mem_insert_of_mem _ (Set.mem_insert _ _))),by simpa [Y] using hP⟩
    · exact ⟨F₄,Submodule.subset_span (Or.inl (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
        (Set.mem_singleton _)))),by simpa [Y] using hQ⟩

open scoped BigOperators in
/-- The positive chart needs only two different normalized slopes. Use
those as the first and third factors, with the smaller one first. -/
theorem positive_even_three_radical_binding (a b : Fin 3 → ℝ) {x : ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, b i ≠ 0) (hp : ∀ i, 0 < a i+b i*x^2)
    (hρ : Function.Injective (fun i => -a i/b i)) :
    let Y (t : ℝ) := ∏ i : Fin 3, Real.sqrt (a i+b i*t^2)
    ∃ F₀ F₂ F₄ : ℝ → ℝ,
      HasDerivAt F₀ (Y x)⁻¹ x ∧ HasDerivAt F₂ (x^2/Y x) x ∧ HasDerivAt F₄ (x^4/Y x) x ∧
      ∀ j : ℤ, (x ≠ 0 ∨ 0 ≤ j) → ∃ H ∈ Submodule.span ℝ ({F₀,F₂,F₄} ∪ Set.range (fun h : ℤ => fun t => t^h*Y t)),
        HasDerivAt H (x^(2*j)/Y x) x := by
  intro Y
  have hn : b 0/a 0 ≠ b 1/a 1 := by
    intro h
    apply (show (0 : Fin 3) ≠ 1 by decide) (hρ ?_)
    field_simp [(ha 0).ne',(ha 1).ne'] at h
    field_simp [hb 0,hb 1]
    linarith only [h]
  rcases lt_or_gt_of_ne hn with h | h
  · have H := positive_even_three_radical_moments (ha 0) (ha 2) (ha 1) h
      (hb 0) (hb 2) (hb 1) (hp 0) (hp 2) (hp 1)
    have hY : momentSheet (a 0) (b 0) (a 2) (b 2) (a 1) (b 1) = Y := by
      funext t
      simp only [momentSheet,momentRadicand,Y,Fin.prod_univ_three]
      ac_rfl
    dsimp only at H
    rwa [hY] at H
  · have H := positive_even_three_radical_moments (ha 1) (ha 2) (ha 0) h
      (hb 1) (hb 2) (hb 0) (hp 1) (hp 2) (hp 0)
    have hY : momentSheet (a 1) (b 1) (a 2) (b 2) (a 0) (b 0) = Y := by
      funext t
      simp only [momentSheet,momentRadicand,Y,Fin.prod_univ_three]
      ac_rfl
    dsimp only at H
    rwa [hY] at H

end OSR.RubiExtension.Toolkit
