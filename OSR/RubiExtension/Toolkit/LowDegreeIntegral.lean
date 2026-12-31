module

public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Analysis.Complex.Basic
public import OSR.RubiExtension.Toolkit.RationalGerm
public import OSR.RubiExtension.Toolkit.SquarefreeSheet
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Topology.Algebra.Polynomial
import OSR.RubiExtension.Toolkit.ConicIntegral
import OSR.RubiExtension.Toolkit.SquareNormalization

@[expose] public section

/-! # B4 after removing coincident radical factors

This terminal works on any written square extraction with a squarefree
remainder of degree at most two. In particular a collision can turn a
cubic or quartic into a rational or conic problem. The remainder's degree,
not the unreduced degree of the radicand, chooses the terminal.
-/
namespace OSR.RubiExtension.Toolkit

open Polynomial Filter Topology

private theorem squarefree_conic_shape {K : Type} [RCLike K] {Q : Polynomial K}
    (hq : Squarefree Q) (hd₀ : Q.natDegree ≠ 0) (hd₂ : Q.natDegree ≤ 2) :
    ∃ a b c : K, b^2-4*a*c ≠ 0 ∧ ∀ t, Q.eval t = c+b*t+a*t^2 := by
  by_cases h₁ : Q.natDegree = 1
  · let b := Q.leadingCoeff
    let c := Q.coeff 0
    have he : Q = C b * X + C c := eq_X_add_C_of_degree_eq_one (by rw [degree_eq_natDegree hq.ne_zero,h₁]; rfl)
    refine ⟨0,b,c,?_,fun t => ?_⟩
    · simp only [mul_zero,zero_mul,sub_zero]
      exact pow_ne_zero _ (leadingCoeff_ne_zero.mpr hq.ne_zero)
    · rw [he]
      simp [add_comm]
  · have h₂ : Q.natDegree = 2 := by omega
    let a := Q.leadingCoeff
    let b := Q.coeff 1
    let c := Q.coeff 0
    have ha : a ≠ 0 := leadingCoeff_ne_zero.mpr hq.ne_zero
    have he (t : K) : Q.eval t = c+b*t+a*t^2 := by
      rw [eval_eq_sum_range, h₂]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, mul_one, pow_one]
      have ha' : Q.coeff 2 = a := by rw [← h₂]; rfl
      rw [ha']
    refine ⟨a,b,c,?_,he⟩
    intro hdisc
    let G : Polynomial K := X+C (b/(2*a))
    have hf : Q = G*G*C a := by
      apply Polynomial.funext
      intro t
      rw [he]
      simp only [G,eval_mul,eval_add,eval_X,eval_C]
      field_simp [ha]
      linear_combination -hdisc
    have hunit := hq G ⟨C a,hf⟩
    have hdegree := degree_eq_zero_of_isUnit hunit
    rw [show G.degree = 1 by simp [G]] at hdegree
    exact one_ne_zero hdegree

private theorem low_degree_terminal {K : Type} [RCLike K] {x : K}
    {Y : K → K} {P S Q : Polynomial K} (hP : P = S^2*Q) (hQ : Squarefree Q)
    (hdeg : Q.natDegree ≤ 2) (hY : Y x ≠ 0) (hYd : DifferentiableAt K Y x)
    (hs : (fun t => Y t^2) =ᶠ[𝓝 x] P.eval) (N D : Polynomial K) (hD : D.eval x ≠ 0)
    (rational : ∀ N D : Polynomial K, D.eval x ≠ 0 →
      ∃ F : K → K, HasDerivAt F (N.eval x/D.eval x) x)
    (conic : ∀ {a b c : K} {Z : K → K}, b^2-4*a*c ≠ 0 → Z x ≠ 0 → DifferentiableAt K Z x →
      (fun t => Z t^2) =ᶠ[𝓝 x] (fun t => c+b*t+a*t^2) →
      ∀ N D : Polynomial K, D.eval x ≠ 0 → ∃ F : K → K, HasDerivAt F (N.eval x/D.eval x/Z x) x) :
    ∃ F : K → K, HasDerivAt F (N.eval x/D.eval x/Y x) x := by
  obtain ⟨hS,hZ,hZd,hZsq⟩ := normalize_polynomial_sheet hY hYd hs hP
  have hD' : (D*S).eval x ≠ 0 := by rw [eval_mul]; exact mul_ne_zero hD hS
  have hTerminal : ∃ F : K → K, HasDerivAt F (N.eval x/(D*S).eval x/(Y x/S.eval x)) x := by
    by_cases h₀ : Q.natDegree = 0
    · obtain ⟨F,hF⟩ := rational N (D*S) hD'
      exact ⟨_,hF.div_const (Y x/S.eval x)⟩
    · obtain ⟨a,b,c,hdisc,he⟩ := squarefree_conic_shape hQ h₀ hdeg
      have hZsq' : (fun t => (Y t / S.eval t)^2) =ᶠ[𝓝 x] fun t => c+b*t+a*t^2 :=
        hZsq.trans (.of_forall he)
      exact conic hdisc hZ hZd hZsq' N (D*S) hD'
  obtain ⟨F,hF⟩ := hTerminal
  refine ⟨F,hF.congr_deriv ?_⟩
  rw [eval_mul]
  field_simp [hD,hY,hS]

/-- Real B4 on a regular sheet once the radical part, after square
extraction, has degree at most two. This includes repeated radical roots. -/
theorem real_low_degree_integral {x : ℝ} {Y : ℝ → ℝ} {P S Q : Polynomial ℝ}
    (hP : P = S^2*Q) (hQ : Squarefree Q) (hdeg : Q.natDegree ≤ 2)
    (hY : Y x ≠ 0) (hYd : DifferentiableAt ℝ Y x)
    (hs : (fun t => Y t^2) =ᶠ[𝓝 x] P.eval) (N D : Polynomial ℝ) (hD : D.eval x ≠ 0) :
    ∃ F : ℝ → ℝ, HasDerivAt F (N.eval x/D.eval x/Y x) x := by
  refine low_degree_terminal hP hQ hdeg hY hYd hs N D hD (fun N D h => real_rational_integral N D h) ?_
  intro a b c Z hd hz hdZ hsq N' D' hD'
  obtain ⟨s,t,F,_,_,hF⟩ := real_conic_rational_integral (p₀ := c) (p₂ := a) (by simpa only [mul_comm c, mul_assoc, mul_left_comm] using hd) hz hdZ hsq N' D' hD'
  exact ⟨_,hF⟩

/-- Complex B4 with the original sheet kept through square extraction. -/
theorem complex_low_degree_integral {x : ℂ} {Y : ℂ → ℂ} {P S Q : Polynomial ℂ}
    (hP : P = S^2*Q) (hQ : Squarefree Q) (hdeg : Q.natDegree ≤ 2)
    (hY : Y x ≠ 0) (hYd : DifferentiableAt ℂ Y x)
    (hs : (fun t => Y t^2) =ᶠ[𝓝 x] P.eval) (N D : Polynomial ℂ) (hD : D.eval x ≠ 0) :
    ∃ F : ℂ → ℂ, HasDerivAt F (N.eval x/D.eval x/Y x) x := by
  refine low_degree_terminal hP hQ hdeg hY hYd hs N D hD (fun N D h => complex_rational_integral N D h) ?_
  intro a b c Z hd hz hdZ hsq N' D' hD'
  obtain ⟨s,t,F,_,_,hF⟩ := complex_conic_rational_integral (p₀ := c) (p₂ := a) (by simpa only [mul_comm c, mul_assoc, mul_left_comm] using hd) hz hdZ hsq N' D' hD'
  exact ⟨_,hF⟩

private theorem low_degree_terminal_near {K : Type} [RCLike K] {x : K}
    {Y : K → K} {P S Q : Polynomial K} (hP : P = S^2*Q) (hQ : Squarefree Q)
    (hdeg : Q.natDegree ≤ 2) (hY : Y x ≠ 0) (hYd : ∀ᶠ t in 𝓝 x, DifferentiableAt K Y t)
    (hs : (fun t => Y t^2) =ᶠ[𝓝 x] P.eval) (N D : Polynomial K) (hD : D.eval x ≠ 0)
    (rational : ∀ N D : Polynomial K, D.eval x ≠ 0 →
      ∃ F : K → K, ∀ᶠ t in 𝓝 x, HasDerivAt F (N.eval t/D.eval t) t)
    (conic : ∀ {a b c : K} {Z : K → K}, b^2-4*a*c ≠ 0 → Z x ≠ 0 →
      (∀ᶠ t in 𝓝 x, DifferentiableAt K Z t) →
      (fun t => Z t^2) =ᶠ[𝓝 x] (fun t => c+b*t+a*t^2) →
      ∀ N D : Polynomial K, D.eval x ≠ 0 →
        ∃ F : K → K, ∀ᶠ t in 𝓝 x, HasDerivAt F (N.eval t/D.eval t/Z t) t) :
    ∃ F : K → K, ∀ᶠ t in 𝓝 x, HasDerivAt F (N.eval t/D.eval t/Y t) t := by
  let Z (t : K) := Y t/S.eval t
  obtain ⟨hS,hZ,hZd,hZsq⟩ := normalize_polynomial_sheet hY hYd.self_of_nhds hs hP
  have hSnear := (Polynomial.continuousAt S).eventually_ne hS
  have hD' : (D*S).eval x ≠ 0 := by rw [eval_mul]; exact mul_ne_zero hD hS
  have hTerminal : ∃ F : K → K, ∀ᶠ t in 𝓝 x, HasDerivAt F (N.eval t/(D*S).eval t/Z t) t := by
    by_cases h₀ : Q.natDegree = 0
    · have hnot : Z x ≠ -Z x := by
        intro he
        apply mul_ne_zero two_ne_zero hZ
        linear_combination he
      have he : ∀ᶠ t in 𝓝 x, Z t = Z x := by
        have hh : ContinuousAt Z x := hZd.continuousAt
        have hQ' (t : K) : Q.eval t = Q.eval x := by rw [eq_C_of_natDegree_eq_zero h₀]; simp
        filter_upwards [hZsq,hh.eventually_ne hnot] with t hsq hne
        exact ((sq_eq_sq_iff_eq_or_eq_neg).mp (hsq.trans ((hQ' t).trans hZsq.self_of_nhds.symm))).resolve_right hne
      obtain ⟨F,hF⟩ := rational N (D*S) hD'
      refine ⟨fun t => F t/Z x,?_⟩
      filter_upwards [he,hF] with t ht hf
      rw [ht]
      exact hf.div_const _
    · obtain ⟨a,b,c,hdisc,he⟩ := squarefree_conic_shape hQ h₀ hdeg
      have hZd' : ∀ᶠ t in 𝓝 x, DifferentiableAt K Z t := by
        filter_upwards [hSnear,hYd] with t ht hd
        exact hd.div (S.hasDerivAt t).differentiableAt ht
      exact conic hdisc hZ hZd' (hZsq.trans (.of_forall he)) N (D*S) hD'
  obtain ⟨F,hF⟩ := hTerminal
  refine ⟨F,?_⟩
  filter_upwards [hF,hSnear,(Polynomial.continuousAt D).eventually_ne hD,
    hYd.self_of_nhds.continuousAt.eventually_ne hY] with t hf hn hd hy
  refine hf.congr_deriv ?_
  dsimp [Z]
  rw [eval_mul]
  field_simp [hn,hd,hy]

/-- A single real rational or conic primitive works on a neighborhood
after square extraction. The normalized constant sheet cannot change sign
at the anchor. -/
theorem real_low_degree_integral_near {x : ℝ} {Y : ℝ → ℝ} {P S Q : Polynomial ℝ}
    (hP : P = S^2*Q) (hQ : Squarefree Q) (hdeg : Q.natDegree ≤ 2)
    (hY : Y x ≠ 0) (hYd : ∀ᶠ t in 𝓝 x, DifferentiableAt ℝ Y t)
    (hs : (fun t => Y t^2) =ᶠ[𝓝 x] P.eval) (N D : Polynomial ℝ) (hD : D.eval x ≠ 0) :
    ∃ F : ℝ → ℝ, ∀ᶠ t in 𝓝 x, HasDerivAt F (N.eval t/D.eval t/Y t) t := by
  refine low_degree_terminal_near hP hQ hdeg hY hYd hs N D hD (fun N D h => real_rational_integral_near N D h) ?_
  intro a b c Z hd hz hdZ hsq N' D' hD'
  obtain ⟨s,t,F,_,_,hF⟩ := real_conic_rational_integral_near (p₀ := c) (p₂ := a)
    (by simpa only [mul_comm c, mul_assoc, mul_left_comm] using hd) hz hdZ hsq N' D' hD'
  exact ⟨_,hF⟩

/-- Complex B4 on a fixed neighborhood, without taking a new principal
root of the reduced polynomial. -/
theorem complex_low_degree_integral_near {x : ℂ} {Y : ℂ → ℂ} {P S Q : Polynomial ℂ}
    (hP : P = S^2*Q) (hQ : Squarefree Q) (hdeg : Q.natDegree ≤ 2)
    (hY : Y x ≠ 0) (hYd : ∀ᶠ t in 𝓝 x, DifferentiableAt ℂ Y t)
    (hs : (fun t => Y t^2) =ᶠ[𝓝 x] P.eval) (N D : Polynomial ℂ) (hD : D.eval x ≠ 0) :
    ∃ F : ℂ → ℂ, ∀ᶠ t in 𝓝 x, HasDerivAt F (N.eval t/D.eval t/Y t) t := by
  refine low_degree_terminal_near hP hQ hdeg hY hYd hs N D hD (fun N D h => complex_rational_integral_near N D h) ?_
  intro a b c Z hd hz hdZ hsq N' D' hD'
  obtain ⟨s,t,F,_,_,hF⟩ := complex_conic_rational_integral_near (p₀ := c) (p₂ := a)
    (by simpa only [mul_comm c, mul_assoc, mul_left_comm] using hd) hz hdZ hsq N' D' hD'
  exact ⟨_,hF⟩

private theorem square_pullback_low_degree {K : Type} [RCLike K]
    {x y : K} {R Y : K → K} (j : ℤ) (odd : Bool)
    (hx : odd = false → x ≠ 0) (hj : j < 0 → x ≠ 0) (hy : y ≠ 0)
    (hY : Y (x^2) = if odd then y else x*y) (hr : RationalGerm (x^2) R)
    (terminal : ∀ N D : Polynomial K, D.eval (x^2) ≠ 0 →
      ∃ F : K → K, HasDerivAt F (N.eval (x^2)/D.eval (x^2)/Y (x^2)) (x^2)) :
    ∃ F : K → K, HasDerivAt (fun t => (2 : K)⁻¹*F (t^2))
      (x^(2*j+(if odd then 1 else 0 : ℤ))*R (x^2)/y) x := by
  have hX : RationalGerm (x^2) (fun t : K => t) := by
    have he : (X : Polynomial K).eval = (fun t : K => t) := _root_.funext fun _ => eval_X
    simpa only [he] using RationalGerm.ofPolynomial (x := x^2) X
  obtain ⟨N,D,hD,he⟩ := (hX.zpow j (fun h => pow_ne_zero _ (hj h))).mul hr
  obtain ⟨F,hF⟩ := terminal N D hD
  have he₀ : (x^2)^j*R (x^2) = N.eval (x^2)/D.eval (x^2) := he.self_of_nhds
  rw [← he₀,hY] at hF
  refine ⟨F,?_⟩
  cases odd with
  | false =>
    simp only [Bool.false_eq_true,ite_false,add_zero] at hF ⊢
    exact square_pullback_even j (hx rfl) hy hF
  | true =>
    simp only [ite_true] at hF ⊢
    rw [mul_div_assoc] at hF ⊢
    exact square_pullback_odd j hF

/-- B1/B4 in the original real variable when square extraction leaves a
rational or conic differential. `j` is the integral order after squaring;
`odd` records whether its original monomial order was `2j+1`. The
remaining rational coefficient can contain integer-order numerator zeros. -/
theorem real_low_degree_square_pullback {x y : ℝ} {R Y : ℝ → ℝ} {P S Q : Polynomial ℝ}
    (j : ℤ) (odd : Bool) (hx : odd = false → x ≠ 0) (hj : j < 0 → x ≠ 0) (hy : y ≠ 0)
    (hY : Y (x^2) = if odd then y else x*y) (hYd : DifferentiableAt ℝ Y (x^2))
    (hs : (fun t => Y t^2) =ᶠ[𝓝 (x^2)] P.eval) (hr : RationalGerm (x^2) R)
    (hP : P = S^2*Q) (hQ : Squarefree Q) (hdeg : Q.natDegree ≤ 2) :
    ∃ F : ℝ → ℝ, HasDerivAt (fun t => (2 : ℝ)⁻¹*F (t^2))
      (x^(2*j+(if odd then 1 else 0 : ℤ))*R (x^2)/y) x := by
  have hn : Y (x^2) ≠ 0 := by
    rw [hY]
    split <;> rename_i h
    · exact hy
    · exact mul_ne_zero (hx (by simpa only [Bool.not_eq_true] using h)) hy
  exact square_pullback_low_degree j odd hx hj hy hY hr (real_low_degree_integral hP hQ hdeg hn hYd hs)

/-- Complex B1/B4 in the original variable with the supplied source
sheet. Square extraction does not choose a new branch of any radical. -/
theorem complex_low_degree_square_pullback {x y : ℂ} {R Y : ℂ → ℂ} {P S Q : Polynomial ℂ}
    (j : ℤ) (odd : Bool) (hx : odd = false → x ≠ 0) (hj : j < 0 → x ≠ 0) (hy : y ≠ 0)
    (hY : Y (x^2) = if odd then y else x*y) (hYd : DifferentiableAt ℂ Y (x^2))
    (hs : (fun t => Y t^2) =ᶠ[𝓝 (x^2)] P.eval) (hr : RationalGerm (x^2) R)
    (hP : P = S^2*Q) (hQ : Squarefree Q) (hdeg : Q.natDegree ≤ 2) :
    ∃ F : ℂ → ℂ, HasDerivAt (fun t => (2 : ℂ)⁻¹*F (t^2))
      (x^(2*j+(if odd then 1 else 0 : ℤ))*R (x^2)/y) x := by
  have hn : Y (x^2) ≠ 0 := by
    rw [hY]
    split <;> rename_i h
    · exact hy
    · exact mul_ne_zero (hx (by simpa only [Bool.not_eq_true] using h)) hy
  exact square_pullback_low_degree j odd hx hj hy hY hr (complex_low_degree_integral hP hQ hdeg hn hYd hs)

/-- A collision in a real cubic or quartic automatically takes the
rational/conic path. The source's rational part is not altered before the
original sheet is normalized. -/
theorem real_collision_square_pullback {x y : ℝ} {R Y : ℝ → ℝ} {P : Polynomial ℝ}
    (j : ℤ) (odd : Bool) (hx : odd = false → x ≠ 0) (hj : j < 0 → x ≠ 0) (hy : y ≠ 0)
    (hY : Y (x^2) = if odd then y else x*y) (hYd : DifferentiableAt ℝ Y (x^2))
    (hs : (fun t => Y t^2) =ᶠ[𝓝 (x^2)] P.eval) (hr : RationalGerm (x^2) R)
    (hP : P.natDegree ≤ 4) (hc : ¬Squarefree P) :
    ∃ F : ℝ → ℝ, HasDerivAt (fun t => (2 : ℝ)⁻¹*F (t^2))
      (x^(2*j+(if odd then 1 else 0 : ℤ))*R (x^2)/y) x := by
  have hne : Y (x^2) ≠ 0 := by
    rw [hY]
    split <;> rename_i ho
    · exact hy
    · exact mul_ne_zero (hx (by simpa only [Bool.not_eq_true] using ho)) hy
  have hP₀ : P ≠ 0 := by
    intro h
    exact (pow_ne_zero 2 hne) (by simpa [h] using hs.self_of_nhds)
  obtain ⟨S,Q,_,hQ,he,hd⟩ := polynomial_collision_low_degree hP₀ hP hc
  exact real_low_degree_square_pullback j odd hx hj hy hY hYd hs hr he hQ hd

/-- The complex collision also takes the conic path without any elliptic
chart choice, while keeping the original complex sheet. -/
theorem complex_collision_square_pullback {x y : ℂ} {R Y : ℂ → ℂ} {P : Polynomial ℂ}
    (j : ℤ) (odd : Bool) (hx : odd = false → x ≠ 0) (hj : j < 0 → x ≠ 0) (hy : y ≠ 0)
    (hY : Y (x^2) = if odd then y else x*y) (hYd : DifferentiableAt ℂ Y (x^2))
    (hs : (fun t => Y t^2) =ᶠ[𝓝 (x^2)] P.eval) (hr : RationalGerm (x^2) R)
    (hP : P.natDegree ≤ 4) (hc : ¬Squarefree P) :
    ∃ F : ℂ → ℂ, HasDerivAt (fun t => (2 : ℂ)⁻¹*F (t^2))
      (x^(2*j+(if odd then 1 else 0 : ℤ))*R (x^2)/y) x := by
  have hne : Y (x^2) ≠ 0 := by
    rw [hY]
    split <;> rename_i ho
    · exact hy
    · exact mul_ne_zero (hx (by simpa only [Bool.not_eq_true] using ho)) hy
  have hP₀ : P ≠ 0 := by
    intro h
    exact (pow_ne_zero 2 hne) (by simpa [h] using hs.self_of_nhds)
  obtain ⟨S,Q,_,hQ,he,hd⟩ := polynomial_collision_low_degree hP₀ hP hc
  exact complex_low_degree_square_pullback j odd hx hj hy hY hYd hs hr he hQ hd

end OSR.RubiExtension.Toolkit
