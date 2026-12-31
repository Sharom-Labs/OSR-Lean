module

public import OSR.RubiExtension.Toolkit.ComplexThreeRadicals
import OSR.SymbolicDerivative.ComplexInverseFunctions
import OSR.Toolkit.ComplexSquareRoots
import Mathlib.Topology.Order.IntermediateValue
import OSR.Toolkit.EllipticRoot
import OSR.Toolkit.UniqueSquareRoots
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

/-! # Quotients of two positive-intercept affine bases

For two real slopes the principal square roots of `1 + α z` and `1 + γ z`
can be divided on the common slit domain. The intercepts are normalized to
one. Both branches are continued from `z = 0` along the straight segment,
which stays in the common domain. This is a check on a fixed formula, not
an alternative elliptic chart.
-/
namespace OSR.RubiExtension.Toolkit

open OSR OSR.Toolkit OSR.Heads Set Filter Topology

private theorem affine_im (a : ℝ) (z : ℂ) : (1+(a : ℂ)*z).im = a*z.im := by
  simp [Complex.mul_im]

/-- Slit avoidance for the quotient, including opposite signs of the slopes. -/
theorem complex_affine_ratio_slit {a c : ℝ} {z : ℂ}
    (ha : 1+(a : ℂ)*z ∈ Complex.slitPlane) (hc : 1+(c : ℂ)*z ∈ Complex.slitPlane) :
    (1+(a : ℂ)*z)/(1+(c : ℂ)*z) ∈ Complex.slitPlane := by
  by_cases hz : z.im = 0
  · have ha' : 0 < (1+(a : ℂ)*z).re := (Complex.mem_slitPlane_iff.mp ha).resolve_right (by simp [affine_im, hz])
    have hc' : 0 < (1+(c : ℂ)*z).re := (Complex.mem_slitPlane_iff.mp hc).resolve_right (by simp [affine_im, hz])
    have hcast (j : ℝ) : (((1+(j : ℂ)*z).re : ℝ) : ℂ) = 1+(j : ℂ)*z :=
      Complex.ext (by simp) (by simp [affine_im, hz])
    rw [← hcast a, ← hcast c, ← Complex.ofReal_div, Complex.ofReal_mem_slitPlane]
    exact div_pos ha' hc'
  · by_cases he : a = c
    · subst c
      rw [div_self (Complex.slitPlane_ne_zero ha)]
      exact Complex.one_mem_slitPlane
    · apply Complex.mem_slitPlane_iff.mpr ∘ Or.inr
      rw [Complex.div_im, affine_im, affine_im]
      have hx : a*z.im*(1+(c : ℂ)*z).re - (1+(a : ℂ)*z).re*(c*z.im) = (a-c)*z.im := by
        simp [Complex.mul_re]; ring
      rw [← sub_div, hx]
      exact div_ne_zero (mul_ne_zero (sub_ne_zero.mpr he) hz)
        (fun h => Complex.slitPlane_ne_zero hc (Complex.normSq_eq_zero.mp h))

private theorem affine_segment_slit {a : ℝ} {z : ℂ} (ha : 1+(a : ℂ)*z ∈ Complex.slitPlane)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : 1+(a : ℂ)*((t : ℂ)*z) ∈ Complex.slitPlane := by
  by_cases hi : a*z.im = 0
  · have hp := (Complex.mem_slitPlane_iff.mp ha).resolve_right (by rw [affine_im]; exact fun h => h hi)
    apply Complex.mem_slitPlane_iff.mpr ∘ Or.inl
    simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero] at hp ⊢
    have hh : 0 < (1-t) + t*(1+a*z.re) := by
      rcases ht.1.lt_or_eq with hp' | hzero
      · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr ht.2) (mul_pos hp' hp)
      · simp [← hzero]
    convert hh using 1; ring
  · rcases ht.1.lt_or_eq with htp | hzero
    · apply Complex.mem_slitPlane_iff.mpr ∘ Or.inr
      rw [affine_im, Complex.mul_im]
      simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, ← mul_assoc]
      exact mul_ne_zero (mul_ne_zero (left_ne_zero_of_mul hi) htp.ne') (right_ne_zero_of_mul hi)
    · simp [← hzero, Complex.one_mem_slitPlane]

/-- In this fixed normalized chart the transported square-root ratio is the
principal one; no sign factor needs to appear in the written answer. -/
theorem complex_affine_sqrt_div {a c : ℝ} {z : ℂ}
    (ha : 1+(a : ℂ)*z ∈ Complex.slitPlane) (hc : 1+(c : ℂ)*z ∈ Complex.slitPlane) :
    ComplexFunctions.sqrt ((1+(a : ℂ)*z)/(1+(c : ℂ)*z)) =
      ComplexFunctions.sqrt (1+(a : ℂ)*z)/ComplexFunctions.sqrt (1+(c : ℂ)*z) := by
  let A (t : ℝ) := 1+(a : ℂ)*((t : ℂ)*z)
  let C (t : ℝ) := 1+(c : ℂ)*((t : ℂ)*z)
  let s := ComplexFunctions.sqrt
  let F (t : ℝ) := s (A t/C t)*s (C t)/s (A t)
  have ca : Continuous A := by dsimp [A]; fun_prop
  have cc : Continuous C := by dsimp [C]; fun_prop
  have hs {w : ℂ} (hw : w ∈ Complex.slitPlane) : ContinuousAt s w :=
    (SymbolicDerivative.FnC.hasStrictDerivAt_sqrt_comp (hasStrictDerivAt_id w) hw).hasDerivAt.continuousAt
  have hsl (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : A t ∈ Complex.slitPlane ∧ C t ∈ Complex.slitPlane :=
    ⟨affine_segment_slit ha ht, affine_segment_slit hc ht⟩
  have hf : ContinuousOn (fun t => (F t).re) (Icc 0 1) := by
    intro t ht
    obtain ⟨hA,hC⟩ := hsl t ht
    have hC₀ := Complex.slitPlane_ne_zero hC
    have hg : ContinuousAt (fun t : ℝ => A t/C t) t := ca.continuousAt.div cc.continuousAt hC₀
    have hb : ContinuousAt (fun t => s (A t/C t)) t :=
      (hs (complex_affine_ratio_slit hA hC)).comp (f := fun t => A t/C t) hg
    exact (((Complex.continuous_re.continuousAt.comp
      ((hb.mul ((hs hC).comp cc.continuousAt)).div ((hs hA).comp ca.continuousAt)
        (SymbolicDerivative.FnC.sqrt_ne_zero hA))) : ContinuousAt (fun t => (F t).re) t)).continuousWithinAt
  have hsq (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : F t ^ 2 = 1 := by
    obtain ⟨hA,hC⟩ := hsl t ht
    dsimp [F, s]
    rw [div_pow, mul_pow, SymbolicDerivative.FnC.sqrt_sq, SymbolicDerivative.FnC.sqrt_sq, SymbolicDerivative.FnC.sqrt_sq]
    field_simp [Complex.slitPlane_ne_zero hA, Complex.slitPlane_ne_zero hC]
  have h0 : F 0 = 1 := by simp [F,A,C,s,complex_sqrt_one]
  have h1 : F 1 = 1 := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show F 1^2 = (1:ℂ)^2 by simpa using hsq 1 (by simp)) with h | h
    · exact h
    · have hbetween : (0 : ℝ) ∈ Icc (F 1).re (F 0).re := by simp [h,h0]
      obtain ⟨t, ht, hz⟩ := intermediate_value_Icc' (by norm_num) hf hbetween
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show F t^2 = (1:ℂ)^2 by simpa using hsq t ht) with e | e <;>
        simp [e] at hz
  have hci : s (C 1) ≠ 0 := SymbolicDerivative.FnC.sqrt_ne_zero (hsl 1 (by simp)).2
  have hai : s (A 1) ≠ 0 := SymbolicDerivative.FnC.sqrt_ne_zero (hsl 1 (by simp)).1
  have hh : s (A 1/C 1) = s (A 1)/s (C 1) := by
    apply (eq_div_iff hci).mpr
    exact (div_eq_iff hai).mp h1 |>.trans (one_mul _)
  simpa [A,C,s] using hh

theorem complex_three_radical_sheet_eq_one {α β γ : ℝ} {x : ℂ}
    (hA : 1+(α : ℂ)*x^2 ∈ Complex.slitPlane) (hB : 1+(β : ℂ)*x^2 ∈ Complex.slitPlane)
    (hC : 1+(γ : ℂ)*x^2 ∈ Complex.slitPlane) :
    let A (t : ℂ) := 1+(α : ℂ)*t^2
    let B (t : ℂ) := 1+(β : ℂ)*t^2
    let C (t : ℂ) := 1+(γ : ℂ)*t^2
    let s := ComplexFunctions.sqrt
    ∀ᶠ t in 𝓝 x, C t*s (A t/C t)*s (B t/C t)/(s (A t)*s (B t)) = 1 := by
  let A (t : ℂ) := 1+(α : ℂ)*t^2
  let B (t : ℂ) := 1+(β : ℂ)*t^2
  let C (t : ℂ) := 1+(γ : ℂ)*t^2
  let s := ComplexFunctions.sqrt
  have han : Continuous A := by dsimp [A]; fun_prop
  have hbn : Continuous B := by dsimp [B]; fun_prop
  have hcn : Continuous C := by dsimp [C]; fun_prop
  filter_upwards [han.continuousAt.eventually (Complex.isOpen_slitPlane.mem_nhds hA),
    hbn.continuousAt.eventually (Complex.isOpen_slitPlane.mem_nhds hB),
    hcn.continuousAt.eventually (Complex.isOpen_slitPlane.mem_nhds hC)] with t ha hb hc
  have he : C t*s (A t/C t)*s (B t/C t)/(s (A t)*s (B t)) = 1 := by
    have e₁ : s (A t/C t) = s (A t)/s (C t) := complex_affine_sqrt_div ha hc
    have e₂ : s (B t/C t) = s (B t)/s (C t) := complex_affine_sqrt_div hb hc
    rw [e₁,e₂]
    field_simp [SymbolicDerivative.FnC.sqrt_ne_zero ha, SymbolicDerivative.FnC.sqrt_ne_zero hb,
      SymbolicDerivative.FnC.sqrt_ne_zero hc]
    rw [show s (C t)^2 = C t from SymbolicDerivative.FnC.sqrt_sq _]
    field_simp [SymbolicDerivative.FnC.sqrt_ne_zero ha, SymbolicDerivative.FnC.sqrt_ne_zero hb,
      Complex.slitPlane_ne_zero hc]
    exact div_self (mul_ne_zero (SymbolicDerivative.FnC.sqrt_ne_zero ha) (SymbolicDerivative.FnC.sqrt_ne_zero hb))
  exact he

/-- Positive intercept and real slopes give the same signed-amplitude first
kind on the complex source chart as on the real one. The quotient slit
conditions are consequences of the source domain, not additional exclusions. -/
theorem complex_three_radical_first_real_slopes {α β γ : ℝ} {x : ℂ} (hαγ : α < γ)
    (hA : 1+(α : ℂ)*x^2 ∈ Complex.slitPlane) (hB : 1+(β : ℂ)*x^2 ∈ Complex.slitPlane)
    (hC : 1+(γ : ℂ)*x^2 ∈ Complex.slitPlane) :
    let L := ((γ-α : ℝ) : ℂ)
    let k := ((γ-β : ℝ) : ℂ)/L
    let s := ComplexFunctions.sqrt
    HasDerivAt (fun t => complexEllipticF (ComplexFunctions.arcsin
        (s L*t/s (1+(γ : ℂ)*t^2))) k / s L)
      (s (1+(α : ℂ)*x^2)*s (1+(β : ℂ)*x^2)*s (1+(γ : ℂ)*x^2))⁻¹ x := by
  let A (t : ℂ) := 1+(α : ℂ)*t^2
  let B (t : ℂ) := 1+(β : ℂ)*t^2
  let C (t : ℂ) := 1+(γ : ℂ)*t^2
  let s := ComplexFunctions.sqrt
  have hP : ((γ : ℂ) - (α : ℂ)) ∈ Complex.slitPlane := by
    rw [← Complex.ofReal_sub, Complex.ofReal_mem_slitPlane]
    exact sub_pos.mpr hαγ
  have h := complex_three_radical_first hP hA hB hC (complex_affine_ratio_slit hA hC) (complex_affine_ratio_slit hB hC)
  push_cast
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [complex_three_radical_sheet_eq_one hA hB hC] with t ht
  rw [ht, one_mul]

theorem complex_three_radical_elliptic_e_real_slopes {α β γ : ℝ} {x : ℂ} (hαγ : α < γ)
    (hA : 1+(α : ℂ)*x^2 ∈ Complex.slitPlane) (hB : 1+(β : ℂ)*x^2 ∈ Complex.slitPlane)
    (hC : 1+(γ : ℂ)*x^2 ∈ Complex.slitPlane) :
    let L := ((γ-α : ℝ) : ℂ)
    let k := ((γ-β : ℝ) : ℂ)/L
    let s := ComplexFunctions.sqrt
    HasDerivAt (fun t => complexEllipticE (ComplexFunctions.arcsin
        (s L*t/s (1+(γ : ℂ)*t^2))) k / s L)
      (((1+(β : ℂ)*x^2)/(1+(γ : ℂ)*x^2))/(s (1+(α : ℂ)*x^2)*s (1+(β : ℂ)*x^2)*s (1+(γ : ℂ)*x^2))) x := by
  let A (t : ℂ) := 1+(α : ℂ)*t^2
  let B (t : ℂ) := 1+(β : ℂ)*t^2
  let C (t : ℂ) := 1+(γ : ℂ)*t^2
  let s := ComplexFunctions.sqrt
  have hP : ((γ : ℂ) - (α : ℂ)) ∈ Complex.slitPlane := by
    rw [← Complex.ofReal_sub, Complex.ofReal_mem_slitPlane]
    exact sub_pos.mpr hαγ
  have h := complex_three_radical_elliptic_e hP hA hB hC (complex_affine_ratio_slit hA hC) (complex_affine_ratio_slit hB hC)
  push_cast
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [complex_three_radical_sheet_eq_one hA hB hC] with t ht
  rw [ht, one_mul]

theorem slit_positive_scale {a : ℝ} {z : ℂ} (ha : 0 < a) :
    (a : ℂ)*z ∈ Complex.slitPlane ↔ z ∈ Complex.slitPlane := by
  simp only [Complex.mem_slitPlane_iff, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, add_zero]
  constructor
  · rintro (h | h)
    · exact Or.inl (pos_of_mul_pos_right h ha.le)
    · exact Or.inr (right_ne_zero_of_mul h)
  · rintro (h | h)
    · exact Or.inl (mul_pos ha h)
    · exact Or.inr (mul_ne_zero ha.ne' h)

theorem sqrt_positive_scale {a : ℝ} {z : ℂ} (ha : 0 < a) (hz : z ∈ Complex.slitPlane) :
    ComplexFunctions.sqrt ((a : ℂ)*z) = ComplexFunctions.sqrt (a : ℂ) * ComplexFunctions.sqrt z := by
  apply complex_functions_sqrt_eq_of_sq_eq
  · rw [complex_sqrt_ofReal ha.le]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_pos (Real.sqrt_pos.mpr ha) (complex_sqrt_re_pos hz)
  · rw [mul_pow, SymbolicDerivative.FnC.sqrt_sq, SymbolicDerivative.FnC.sqrt_sq]

/-- Original positive-intercept seed on the complex domain, for real
parameters. No new cut test is needed beyond those of the three radicals. -/
theorem complex_three_binomial_first_positive_intercepts {a b c d e f : ℝ} {x : ℂ}
    (ha : 0 < a) (hc : 0 < c) (he : 0 < e) (horder : b/a < f/e)
    (hU : (a : ℂ)+(b : ℂ)*x^2 ∈ Complex.slitPlane)
    (hV : (c : ℂ)+(d : ℂ)*x^2 ∈ Complex.slitPlane)
    (hW : (e : ℂ)+(f : ℂ)*x^2 ∈ Complex.slitPlane) :
    let α := (b : ℂ)/(a : ℂ)
    let β := (d : ℂ)/(c : ℂ)
    let γ := (f : ℂ)/(e : ℂ)
    let k := (γ-β)/(γ-α)
    let s := ComplexFunctions.sqrt
    let w (t : ℂ) := s (γ-α)*t / s (1+γ*t^2)
    HasDerivAt (fun t => complexEllipticF (ComplexFunctions.arcsin (w t)) k /
        (s (γ-α)*s (a : ℂ)*s (c : ℂ)*s (e : ℂ)))
      (s ((a : ℂ)+(b : ℂ)*x^2)*s ((c : ℂ)+(d : ℂ)*x^2)*s ((e : ℂ)+(f : ℂ)*x^2))⁻¹ x := by
  have scaled {i j : ℝ} (hi : 0 < i) : (i : ℂ)+(j : ℂ)*x^2 = (i : ℂ)*(1+((j/i : ℝ) : ℂ)*x^2) := by
    push_cast
    field_simp [show (i : ℂ) ≠ 0 by exact_mod_cast hi.ne']
  have hpos {i j : ℝ} (hi : 0 < i) (h : (i : ℂ)+(j : ℂ)*x^2 ∈ Complex.slitPlane) :
      1+((j/i : ℝ) : ℂ)*x^2 ∈ Complex.slitPlane :=
    (slit_positive_scale hi).mp (scaled hi ▸ h)
  have h₁ := hpos ha hU
  have h₂ := hpos hc hV
  have h₃ := hpos he hW
  have hd := (complex_three_radical_first_real_slopes horder h₁ h₂ h₃).div_const
    (ComplexFunctions.sqrt (a : ℂ)*ComplexFunctions.sqrt (c : ℂ)*ComplexFunctions.sqrt (e : ℂ))
  push_cast at hd
  convert hd using 1
  · funext t
    simp only [div_div, mul_assoc]
  · rw [scaled ha, scaled hc, scaled he, sqrt_positive_scale ha h₁, sqrt_positive_scale hc h₂, sqrt_positive_scale he h₃]
    push_cast
    simp only [mul_inv]
    ring

theorem complex_three_binomial_elliptic_e_positive_intercepts {a b c d e f : ℝ} {x : ℂ}
    (ha : 0 < a) (hc : 0 < c) (he : 0 < e) (horder : b/a < f/e)
    (hU : (a : ℂ)+(b : ℂ)*x^2 ∈ Complex.slitPlane)
    (hV : (c : ℂ)+(d : ℂ)*x^2 ∈ Complex.slitPlane)
    (hW : (e : ℂ)+(f : ℂ)*x^2 ∈ Complex.slitPlane) :
    let α := (b : ℂ)/(a : ℂ)
    let β := (d : ℂ)/(c : ℂ)
    let γ := (f : ℂ)/(e : ℂ)
    let k := (γ-β)/(γ-α)
    let s := ComplexFunctions.sqrt
    let w (t : ℂ) := s (γ-α)*t / s (1+γ*t^2)
    HasDerivAt (fun t => ((c : ℂ)/(e : ℂ)) * (complexEllipticE (ComplexFunctions.arcsin (w t)) k /
        (s (γ-α)*s (a : ℂ)*s (c : ℂ)*s (e : ℂ))))
      (s ((c : ℂ)+(d : ℂ)*x^2)/(s ((a : ℂ)+(b : ℂ)*x^2)*s ((e : ℂ)+(f : ℂ)*x^2)*((e : ℂ)+(f : ℂ)*x^2))) x := by
  have scaled {i j : ℝ} (hi : 0 < i) : (i : ℂ)+(j : ℂ)*x^2 = (i : ℂ)*(1+((j/i : ℝ) : ℂ)*x^2) := by
    push_cast
    field_simp [show (i : ℂ) ≠ 0 by exact_mod_cast hi.ne']
  have hpos {i j : ℝ} (hi : 0 < i) (h : (i : ℂ)+(j : ℂ)*x^2 ∈ Complex.slitPlane) :
      1+((j/i : ℝ) : ℂ)*x^2 ∈ Complex.slitPlane :=
    (slit_positive_scale hi).mp (scaled hi ▸ h)
  have h₁ := hpos ha hU
  have h₂ := hpos hc hV
  have h₃ := hpos he hW
  have hd := (complex_three_radical_elliptic_e_real_slopes horder h₁ h₂ h₃).div_const
    (ComplexFunctions.sqrt (a : ℂ)*ComplexFunctions.sqrt (c : ℂ)*ComplexFunctions.sqrt (e : ℂ))
  have hd := hd.const_mul ((c : ℂ)/(e : ℂ))
  push_cast at hd
  convert hd using 1
  · funext t
    simp only [div_div, mul_assoc]
  · rw [scaled ha, scaled hc, scaled he, sqrt_positive_scale ha h₁, sqrt_positive_scale hc h₂, sqrt_positive_scale he h₃]
    push_cast
    generalize hB : (1+(d : ℂ)/(c : ℂ)*x^2) = B at h₂ ⊢
    have hBs : B ∈ Complex.slitPlane := hB ▸ (by push_cast at h₂; exact h₂)
    nth_rw 2 [← SymbolicDerivative.FnC.sqrt_sq B]
    nth_rw 2 [← SymbolicDerivative.FnC.sqrt_sq (c : ℂ)]
    field_simp [SymbolicDerivative.FnC.sqrt_ne_zero hBs]

end OSR.RubiExtension.Toolkit
