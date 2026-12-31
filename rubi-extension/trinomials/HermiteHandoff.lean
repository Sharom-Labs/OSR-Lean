module

public import OSR.RubiExtension.Chapter01.Section01_02_02_04.CubicDenominator
public import OSR.RubiExtension.Toolkit.CubicHermiteReduction
public import OSR.RubiExtension.Chapter01.Section01_02_02_04.CubicBranchRegularity
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Sqrt


@[expose] public section

namespace OSR.RubiExtension.Trinomials.CubicDenominator

open Polynomial CubicNormalization CubicPolynomial CubicChart OSR.RubiExtension.Toolkit

/-- Specialize the shared reduction to the reciprocal trinomial. The branch
quadratic stays intact, and the possible simple pole is at zero. -/
theorem reciprocal_reduction_uniform {a b c d e f : ℝ} (j k l : ℤ) (hc : 0 < c)
    (hΔ : b ^ 2 < 4 * a * c) (hd : d ≠ 0) (he : e ≠ 0) :
    let τ := anchor d e
    let lead := -d * quad a b c τ
    let r := e / d
    let α := center a b c τ
    let β := height a b c τ
    ∃ (A : ℝ → ℝ) (h₀ h₁ h₂ : ℝ), ∀ {u : ℝ} (_ : u ≠ 0) (Y : ℝ → ℝ) (_ : Y u ≠ 0),
      Y u ^ 2 = cubic lead r α β u →
      HasDerivAt Y (cubicSlope lead r α β u / (2 * Y u)) u →
      RationalGerm u A ∧ HasDerivAt (fun v => A v * Y v)
        ((numerator a b c d e f j k l u - (h₀ + h₁ * u + h₂ / u)) / Y u) u := by
  intro τ lead r α β
  have hlead : lead ≠ 0 := mul_ne_zero (neg_ne_zero.2 hd) (quad_pos hc hΔ τ).ne'
  have hr : r ≠ 0 := div_ne_zero he hd
  have hb : β ≠ 0 := (height_pos hc hΔ).ne'
  let G := factors r α β
  let n := fun i : Fin 3 => (-(orders j k l i)).toNat
  let N := polynomialNumerator a b c d e f j k l
  let q₀ := -lead * r * (α ^ 2 + β ^ 2)
  let q₁ := lead * (α ^ 2 + β ^ 2 + 2 * r * α)
  let q₂ := -lead * (2 * α + r)
  have hBasis : curve lead r α β = C q₀ + C q₁ * X + C q₂ * X ^ 2 + C lead * X ^ 3 :=
    curve_in_power_basis lead r α β
  obtain ⟨hP, hG, hpair, hcases⟩ := factor_data hlead hr hb
  have hcase (i : Fin 3) : G i ∣ curve lead r α β ∨ Squarefree (G i) ∧ IsCoprime (curve lead r α β) (G i) := by
    by_cases hi : i = 2
    · exact .inr (by simpa [hi] using hcases i)
    · exact .inl (by simpa [hi] using hcases i)
  obtain ⟨A, h₀, h₁, R, hR, hA⟩ :=
    hermite_reduce_cubic_rational_uniform (s := Finset.univ) (G := G) hlead
      (fun i _ => hG i) (by simpa using hpair) n N
      (hBasis ▸ hP) (fun i _ => hBasis ▸ hcase i)
  obtain ⟨h₂, h₂eq⟩ := collapse_reciprocal_poles (c := lead) (r := r) (α := α) (β := β) R
    (fun i j => hBasis.symm ▸ hR i (Finset.mem_univ _) j)
  refine ⟨A, h₀, h₁, h₂, ?_⟩
  intro u hu Y hy hs hY
  have hs' : Y u ^ 2 = q₀ + q₁ * u + q₂ * u ^ 2 + lead * u ^ 3 := by
    rw [hs, ← eval_curve, hBasis]
    simp
  have hY' : HasDerivAt Y ((q₁ + 2 * q₂ * u + 3 * lead * u ^ 2) / (2 * Y u)) u := by
    refine hY.congr_deriv ?_
    congr 1
    unfold cubicSlope q₁ q₂
    ring
  have heval (i : Fin 3) : (G i).eval u ≠ 0 := factors_eval_ne_zero hu hy hs i
  obtain ⟨hAg, hAd'⟩ := hA (fun i _ => heval i)
  have hAd := hAd' hy hs' hY'
  rw [h₂eq u, ← eval_reciprocal_fraction j k l hc hΔ hd he hu] at hAd
  exact ⟨hAg, hAd⟩

/-- Close a noncentral reciprocal chart by the shared reduction followed
by one of the four proved real terminal formulas. -/
theorem reciprocal_primitive {a b c d e f x : ℝ} (j k l : ℤ) (hc : 0 < c)
    (hΔ : b ^ 2 < 4 * a * c) (hd : d ≠ 0) (he : e ≠ 0) (hx : x ≠ 0)
    (hD : 0 < linear d e (x ^ 2)) :
    ∃ F : ℝ → ℝ, HasDerivAt F
      (((f * x) ^ (2 * j) * (linear d e (x ^ 2)) ^ k * (quad a b c (x ^ 2)) ^ l) /
        (Real.sqrt (linear d e (x ^ 2)) * Real.sqrt (quad a b c (x ^ 2)))) x := by
  let τ := anchor d e
  let lead := -d * quad a b c τ
  let r := e / d
  let α := center a b c τ
  let β := height a b c τ
  let u := reciprocal d e x
  have hu : u ≠ 0 := div_ne_zero he hD.ne'
  let W := u ^ 2 * x * Real.sqrt (linear d e (x ^ 2)) * Real.sqrt (quad a b c (x ^ 2))
  have hW : W ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hu) hx) (Real.sqrt_pos.2 hD).ne')
      (Real.sqrt_pos.2 (quad_pos hc hΔ _)).ne'
  have hWsq : W ^ 2 = cubic lead r α β u := reciprocal_sheet_sq hc hΔ hd he hD
  have hP : 0 < cubic lead r α β u := hWsq ▸ sq_pos_of_ne_zero hW
  let Y := fun v => Real.sqrt (cubic lead r α β v)
  have hY₀ : Y u ≠ 0 := (Real.sqrt_pos.2 hP).ne'
  have hYsq : Y u ^ 2 = cubic lead r α β u := Real.sq_sqrt hP.le
  have hY : HasDerivAt Y (cubicSlope lead r α β u / (2 * Y u)) u := by
    have h := (curve lead r α β).hasDerivAt u
    rw [eval_derivative] at h
    have heq : (curve lead r α β).eval = cubic lead r α β := funext (eval_curve lead r α β)
    rw [heq] at h
    exact h.sqrt hP.ne'
  obtain ⟨A, h₀, h₁, h₂, h⟩ := reciprocal_reduction_uniform (f := f) j k l hc hΔ hd he
  obtain ⟨hAg, hA⟩ := h hu Y hY₀ hYsq hY
  obtain ⟨N, D, hD₀, hND⟩ := hAg
  let derivA := (N.derivative.eval u * D.eval u - N.eval u * D.derivative.eval u) / D.eval u ^ 2
  have hAc : HasDerivAt A derivA u :=
    ((N.hasDerivAt u).fun_div (D.hasDerivAt u) hD₀).congr_of_eventuallyEq hND
  have hEq := (hAc.fun_mul hY).unique hA
  have hDec : numerator a b c d e f j k l u =
      cubic lead r α β u * derivA + cubicSlope lead r α β u * A u / 2 + (h₀ + h₁ * u + h₂ / u) := by
    let R := h₀ + h₁ * u + h₂ / u
    calc
      _ = ((numerator a b c d e f j k l u - R) / Y u) * Y u + R := by
        rw [div_mul_cancel₀ _ hY₀, sub_add_cancel]
      _ = _ := by
        change (derivA * Y u + A u * (cubicSlope lead r α β u / (2 * Y u))) = _ at hEq
        rw [← hEq, add_mul, mul_assoc derivA, ← pow_two, hYsq, mul_assoc (A u)]
        rw [show cubicSlope lead r α β u / (2 * Y u) * Y u = cubicSlope lead r α β u / 2 by field_simp]
        change _ + R = _ + R
        ring
  obtain ⟨_, _, hF⟩ := hermite_terminal hc hΔ hd he hD hAc hDec
  exact ⟨_, hF⟩

/-- The constant-binomial chart uses the same reducer, with only branch
factors. No simple pole survives to the elliptic terminal. -/
theorem constant_binomial_primitive {a b c f M x : ℝ} (j l : ℤ) (hc : 0 < c)
    (hΔ : b ^ 2 < 4 * a * c) (hx : x ≠ 0) :
    ∃ F : ℝ → ℝ, HasDerivAt F
      ((f * x) ^ (2 * j) * M * quad a b c (x ^ 2) ^ l / Real.sqrt (quad a b c (x ^ 2))) x := by
  let α := -b / (2 * c)
  let β := Real.sqrt (4 * a * c - b ^ 2) / (2 * c)
  let u := x ^ 2
  have hu : 0 < u := sq_pos_of_ne_zero hx
  have hb : 0 < β := div_pos (Real.sqrt_pos.2 (sub_pos.2 hΔ)) (by positivity)
  let P := curve c 0 α β
  let Y := fun v => Real.sqrt (P.eval v)
  have hP : 0 < P.eval u := by
    rw [show P.eval u = cubic c 0 α β u from eval_curve c 0 α β u]
    unfold cubic
    rw [sub_zero]
    exact mul_pos (mul_pos hc hu) (by positivity)
  have hy : Y u ≠ 0 := (Real.sqrt_pos.2 hP).ne'
  let G := constantFactors α β
  let n (i : Fin 2) := (-(constantOrders j l i)).toNat
  let N := constantPolynomialNumerator c f M α β j l
  let q₁ := c * (α ^ 2 + β ^ 2 + 2 * 0 * α)
  let q₂ := -c * (2 * α + 0)
  have hBasis : P = C 0 + C q₁ * X + C q₂ * X ^ 2 + C c * X ^ 3 := by
    simpa only [P, q₁, q₂, mul_zero, zero_mul, neg_zero] using curve_in_power_basis c 0 α β
  have hs : Y u ^ 2 = 0 + q₁ * u + q₂ * u ^ 2 + c * u ^ 3 := by
    change Real.sqrt (P.eval u) ^ 2 = _
    rw [Real.sq_sqrt hP.le, hBasis]
    simp
  have hY : HasDerivAt Y ((q₁ + 2 * q₂ * u + 3 * c * u ^ 2) / (2 * Y u)) u := by
    refine ((P.hasDerivAt u).sqrt hP.ne').congr_deriv ?_
    congr 1
    rw [show P.derivative.eval u = cubicSlope c 0 α β u from eval_derivative c 0 α β u]
    unfold cubicSlope q₁ q₂
    ring
  obtain ⟨hSq, hG, hpair, hbranch⟩ := constant_factor_data (α := α) hc.ne' hb.ne'
  have heval (i : Fin 2) : (G i).eval u ≠ 0 := by
    fin_cases i
    · simpa [G, constantFactors] using hu.ne'
    · change (branch α β).eval u ≠ 0
      rw [eval_branch]
      positivity
  obtain ⟨A, h₀, h₁, R, hR, hAg, hA⟩ :=
    hermite_reduce_cubic_rational (s := Finset.univ) (G := G) hc.ne' hy hs hY
      (fun i _ => hG i) (by simpa using hpair) (fun i _ => heval i) n N
      (hBasis ▸ hSq) (fun i _ => .inl (hBasis ▸ hbranch i))
  have hzero (i : Fin 2) (v : Fin (n i)) : R i v = 0 :=
    (hR i (Finset.mem_univ _) v).2 (hBasis ▸ hbranch i)
  simp only [hzero, eval_zero, zero_div, Finset.sum_const_zero, add_zero] at hA
  rw [← eval_constant_fraction j l hc.ne' hΔ] at hA
  obtain ⟨U, V, hv, hUV⟩ := hAg
  let A' := (U.derivative.eval u * V.eval u - U.eval u * V.derivative.eval u) / V.eval u ^ 2
  have hdA : HasDerivAt A A' u :=
    ((U.hasDerivAt u).fun_div (V.hasDerivAt u) hv).congr_of_eventuallyEq hUV
  have hderiv : HasDerivAt Y (cubicSlope c 0 α β u / (2 * Y u)) u := by
    refine ((P.hasDerivAt u).sqrt hP.ne').congr_deriv ?_
    rw [show P.derivative.eval u = cubicSlope c 0 α β u from eval_derivative c 0 α β u]
  have hEq := (hdA.fun_mul hderiv).unique hA
  have hDec : ConstantConicCubic.numerator a b c f M j l u =
      cubic c 0 α β u * A' + cubicSlope c 0 α β u * A u / 2 + (h₀ + h₁ * u) := by
    let R₀ := h₀ + h₁ * u
    calc
      _ = ((ConstantConicCubic.numerator a b c f M j l u - R₀) / Y u) * Y u + R₀ := by
        rw [div_mul_cancel₀ _ hy, sub_add_cancel]
      _ = _ := by
        change A' * Y u + A u * (cubicSlope c 0 α β u / (2 * Y u)) = _ at hEq
        rw [← hEq, add_mul, mul_assoc A', ← pow_two, show Y u ^ 2 = P.eval u from Real.sq_sqrt hP.le]
        rw [eval_curve, mul_assoc (A u)]
        rw [show cubicSlope c 0 α β u / (2 * Y u) * Y u = cubicSlope c 0 α β u / 2 by field_simp]
        change _ + R₀ = _ + R₀
        ring
  exact ⟨_, ConstantConicCubic.hermite_constant_binomial hc hΔ hdA hDec⟩

open Filter Topology

/-- At the constant-binomial branch center the reduction correction is
regular when the original even monomial has nonnegative order. -/
theorem constant_binomial_center {a b c f M : ℝ} {j : ℤ} (l : ℤ) (hj : 0 ≤ j)
    (hc : 0 < c) (hΔ : b ^ 2 < 4 * a * c) :
    ∃ F : ℝ → ℝ, HasDerivAt F
      ((f * (0 : ℝ)) ^ (2 * j) * M * quad a b c 0 ^ l / Real.sqrt (quad a b c 0)) 0 := by
  let α := -b / (2 * c)
  let β := Real.sqrt (4 * a * c - b ^ 2) / (2 * c)
  have hb : 0 < β := div_pos (Real.sqrt_pos.2 (sub_pos.2 hΔ)) (by positivity)
  let P := curve c 0 α β
  let G := constantFactors α β
  let n (i : Fin 2) := (-(constantOrders j l i)).toNat
  let N := constantPolynomialNumerator c f M α β j l
  let F := ∏ i, G i ^ n i
  let q₁ := c * (α ^ 2 + β ^ 2 + 2 * 0 * α)
  let q₂ := -c * (2 * α + 0)
  have hBasis : P = C 0 + C q₁ * X + C q₂ * X ^ 2 + C c * X ^ 3 := by
    simpa only [P, q₁, q₂, mul_zero, zero_mul, neg_zero] using curve_in_power_basis c 0 α β
  let B := C c * branch α β
  have hPfactor : P = (X - C 0) * B := by unfold P B curve; ring
  have hB : B.eval 0 ≠ 0 := by simp only [B, eval_mul, eval_C, eval_branch]; positivity
  obtain ⟨hSq, hG, hpair, hbranch⟩ := constant_factor_data (α := α) hc.ne' hb.ne'
  obtain ⟨A, h₀, h₁, R, hR, hA⟩ :=
    hermite_reduce_cubic_rational_uniform (s := Finset.univ) (G := G) hc.ne'
      (fun i _ => hG i) (by simpa using hpair) n N (by rw [← hBasis]; exact hSq)
      (fun i _ => .inl (by rw [← hBasis]; exact hbranch i))
  have hzero (i : Fin 2) (v : Fin (n i)) : R i v = 0 :=
    (hR i (Finset.mem_univ _) v).2 (by rw [← hBasis]; exact hbranch i)
  have heval {v : ℝ} (hv : 0 < v) (i : Fin 2) : (G i).eval v ≠ 0 := by
    fin_cases i
    · simpa [G, constantFactors] using hv.ne'
    · change (branch α β).eval v ≠ 0
      rw [eval_branch]
      positivity
  have hPos {v : ℝ} (hv : 0 < v) : 0 < P.eval v := by
    rw [show P.eval v = cubic c 0 α β v from eval_curve c 0 α β v]
    unfold cubic
    rw [sub_zero]
    exact mul_pos (mul_pos hc hv) (by positivity)
  let Y := fun v => Real.sqrt (P.eval v)
  have hlocal {v : ℝ} (hv : 0 < v) : RationalGerm v A ∧
      HasDerivAt (fun t => A t * Y t) ((N.eval v / F.eval v - (C h₀ + C h₁ * X).eval v) / Y v) v := by
    have hp := hPos hv
    have hs : Y v ^ 2 = 0 + q₁ * v + q₂ * v ^ 2 + c * v ^ 3 := by
      change Real.sqrt (P.eval v) ^ 2 = _
      rw [Real.sq_sqrt hp.le, hBasis]
      simp
    have hY : HasDerivAt Y ((q₁ + 2 * q₂ * v + 3 * c * v ^ 2) / (2 * Y v)) v := by
      refine ((P.hasDerivAt v).sqrt hp.ne').congr_deriv ?_
      congr 1
      rw [show P.derivative.eval v = cubicSlope c 0 α β v from eval_derivative c 0 α β v]
      unfold cubicSlope q₁ q₂
      ring
    obtain ⟨hg, hd'⟩ := hA (fun i _ => heval hv i)
    have hd := hd' (Real.sqrt_pos.2 hp).ne' hs hY
    refine ⟨hg, ?_⟩
    simpa only [F, eval_prod, eval_pow, eval_add, eval_mul, eval_C, eval_X, hzero, eval_zero,
      zero_div, Finset.sum_const_zero, add_zero] using hd
  have onePos : (0 : ℝ) < 1 := zero_lt_one
  obtain ⟨U,V,hV,hUV⟩ := (hlocal onePos).1
  have hF0 : F.eval 0 ≠ 0 := by
    simpa only [F, eval_prod, eval_pow] using constant_denominator_at_center (α := α) hb.ne' hj l
  have hF1 : F.eval 1 ≠ 0 := by
    simpa only [F, eval_prod, eval_pow] using Finset.prod_ne_zero_iff.mpr
      (fun i (_ : i ∈ Finset.univ) => pow_ne_zero (n i) (heval onePos i))
  have hloc : ∀ᶠ v in 𝓝 (1 : ℝ), HasDerivAt (fun t => A t * Y t)
      ((N.eval v / F.eval v - (C h₀ + C h₁ * X).eval v / (1 : Polynomial ℝ).eval v) / Y v) v := by
    filter_upwards [Ioi_mem_nhds onePos] with v hv
    simpa only [eval_one, div_one] using (hlocal hv).2
  have hTrans := CubicBranchRegularity.transfer (S := 1) hB hF0 (by simp) hF1 (by simp) hV
    (by rw [← hPfactor]; exact hPos onePos) hUV (by
      rw [← hPfactor]
      exact hloc)
  obtain ⟨T,T',hT,hDec⟩ := hTrans
  rw [← hPfactor, show P.eval 0 = cubic c 0 α β 0 from eval_curve c 0 α β 0,
    show P.derivative.eval 0 = cubicSlope c 0 α β 0 from eval_derivative c 0 α β 0] at hDec
  simp only [eval_one, div_one, eval_add, eval_mul, eval_X, eval_C] at hDec
  have hNum : ConstantConicCubic.numerator a b c f M j l 0 = N.eval 0 / F.eval 0 := by
    simpa only [N, F, eval_prod, eval_pow] using eval_constant_fraction (a := a) (b := b) (f := f)
      (M := M) (u := 0) j l hc.ne' hΔ
  rw [← hNum] at hDec
  have hFinal :=
    ConstantConicCubic.hermite_constant_binomial (x := 0) (A := T) (A' := T') (f := f)
      (M := M) (j := j) (l := l) (h₀ := h₀) (h₁ := h₁) hc hΔ
      (by simpa only [zero_pow two_ne_zero] using hT)
      (by simpa only [zero_pow two_ne_zero] using hDec)
  exact ⟨_, by simpa only [zero_pow two_ne_zero] using hFinal⟩

/-- The signed reciprocal chart includes the source center. The branch
pole is removable from the correction when the source weight is regular. -/
theorem reciprocal_center {a b c d e f : ℝ} {j : ℤ} (k l : ℤ) (hj : 0 ≤ j)
    (hc : 0 < c) (hΔ : b ^ 2 < 4 * a * c) (hd : 0 < d) (he : e ≠ 0) :
    ∃ F : ℝ → ℝ, HasDerivAt F
      ((f * (0 : ℝ)) ^ (2 * j) * d ^ k * a ^ l / (Real.sqrt d * Real.sqrt a)) 0 := by
  let τ := anchor d e
  let lead := -d * quad a b c τ
  let r := e / d
  let α := center a b c τ
  let β := height a b c τ
  let P := curve lead r α β
  let B := C lead * branch α β
  have hPfactor : P = (X - C r) * B := by unfold P B curve; ring
  have hlead : lead ≠ 0 := mul_ne_zero (neg_ne_zero.2 hd.ne') (quad_pos hc hΔ τ).ne'
  have hr : r ≠ 0 := div_ne_zero he hd.ne'
  have hb : 0 < β := height_pos hc hΔ
  have hB : B.eval r ≠ 0 := by
    simp only [B, eval_mul, eval_C, eval_branch]
    exact mul_ne_zero hlead (by positivity)
  let F := ∏ i, factors r α β i ^ (-(orders j k l i)).toNat
  let N := polynomialNumerator a b c d e f j k l
  obtain ⟨A,h₀,h₁,h₂,hA⟩ := reciprocal_reduction_uniform (f := f) j k l hc hΔ hd.ne' he
  let R := (C h₀ + C h₁ * X) * X + C h₂
  have hR (v : ℝ) (hv : v ≠ 0) : R.eval v / (X : Polynomial ℝ).eval v = h₀ + h₁ * v + h₂ / v := by
    simp only [R, eval_add, eval_mul, eval_C, eval_X]
    rw [add_div, mul_div_cancel_right₀ _ hv]
  let Y := fun v => Real.sqrt (P.eval v)
  have hlocal {v : ℝ} (hv : v ≠ 0) (hp : 0 < P.eval v) : RationalGerm v A ∧
      HasDerivAt (fun t => A t * Y t) ((N.eval v / F.eval v - R.eval v / (X : Polynomial ℝ).eval v) / Y v) v := by
    have hs : Y v ^ 2 = cubic lead r α β v := by
      rw [show Y v = Real.sqrt (P.eval v) from rfl, Real.sq_sqrt hp.le, eval_curve]
    have hDerivY : HasDerivAt Y (cubicSlope lead r α β v / (2 * Y v)) v := by
      rw [← eval_derivative]
      exact (P.hasDerivAt v).sqrt hp.ne'
    obtain ⟨hg, hAd⟩ := hA hv Y (Real.sqrt_pos.2 hp).ne' hs hDerivY
    rw [hR v hv]
    have hNum := eval_reciprocal_fraction (f := f) j k l hc hΔ hd.ne' he hv
    have hEq : N.eval v / F.eval v = numerator a b c d e f j k l v := by
      simpa only [N, F, eval_prod, eval_pow] using hNum.symm
    rw [hEq]
    exact ⟨hg, hAd⟩
  have hseed : ∃ z : ℝ, z ≠ 0 ∧ 0 < P.eval z := by
    have hpos (v : ℝ) (hv : 0 < v) : 0 < P.eval (r + lead * v) := by
      rw [eval_curve]
      unfold cubic
      rw [add_sub_cancel_left, ← mul_assoc, ← pow_two]
      exact mul_pos (mul_pos (sq_pos_of_ne_zero hlead) hv) (by positivity)
    by_cases hz : r + lead = 0
    · refine ⟨r + lead * 2, ?_, hpos 2 (by norm_num)⟩
      intro hz'
      exact hlead (by linarith)
    · exact ⟨r + lead, hz, by simpa only [mul_one] using hpos 1 zero_lt_one⟩
  obtain ⟨z,hz,hPz⟩ := hseed
  obtain ⟨U,V,hV,hUV⟩ := (hlocal hz hPz).1
  have hFr : F.eval r ≠ 0 := by
    simpa only [F, eval_prod, eval_pow] using reciprocal_denominator_at_center (α := α) hr hb.ne' hj k l
  have hFz : F.eval z ≠ 0 := by
    have hs : Real.sqrt (P.eval z) ^ 2 = cubic lead r α β z := by rw [Real.sq_sqrt hPz.le, eval_curve]
    simp only [F, eval_prod, eval_pow]
    exact Finset.prod_ne_zero_iff.mpr fun i _ =>
      pow_ne_zero _ (factors_eval_ne_zero hz (Real.sqrt_pos.2 hPz).ne' hs i)
  have hloc : ∀ᶠ v in 𝓝 z, HasDerivAt (fun t => A t * Y t)
      ((N.eval v / F.eval v - R.eval v / (X : Polynomial ℝ).eval v) / Y v) v := by
    filter_upwards [continuousAt_id.eventually_ne hz, (isOpen_lt continuous_const P.continuous).mem_nhds hPz]
      with v hv hp
    exact (hlocal hv hp).2
  obtain ⟨T,T',hT,hDec⟩ := CubicBranchRegularity.transfer (S := X) hB hFr (by simpa using hr)
    hFz (by simpa using hz) hV (by rw [← hPfactor]; exact hPz) hUV (by rw [← hPfactor]; exact hloc)
  rw [← hPfactor, show P.eval r = cubic lead r α β r from eval_curve lead r α β r,
    show P.derivative.eval r = cubicSlope lead r α β r from eval_derivative lead r α β r, hR r hr] at hDec
  have hNum : numerator a b c d e f j k l r = N.eval r / F.eval r := by
    simpa only [N, F, eval_prod, eval_pow] using eval_reciprocal_fraction (f := f) j k l hc hΔ hd.ne' he hr
  rw [← hNum] at hDec
  have hD : 0 < linear d e ((0 : ℝ) ^ 2) := by simpa [linear] using hd
  have hrec : reciprocal d e 0 = r := by simp [reciprocal, linear, r]
  obtain ⟨_, _, h⟩ := hermite_terminal (x := 0) (A := T) (A' := T') (f := f)
    (j := j) (k := k) (l := l) (h₀ := h₀) (h₁ := h₁) (h₂ := h₂) hc hΔ hd.ne' he hD
      (by simpa only [hrec] using hT) (by simpa only [hrec] using hDec)
  exact ⟨_, by simpa [quad, linear] using h⟩

/-- The reciprocal chart closes at any regular source point, including
zero if the integer weight is nonnegative. -/
theorem reciprocal_primitive_on_domain {a b c d e f x : ℝ} (j k l : ℤ)
    (hc : 0 < c) (hΔ : b ^ 2 < 4 * a * c) (hd : d ≠ 0) (he : e ≠ 0)
    (hD : 0 < linear d e (x ^ 2)) (hx : x ≠ 0 ∨ 0 ≤ j) :
    ∃ F : ℝ → ℝ, HasDerivAt F
      (((f * x) ^ (2 * j) * (linear d e (x ^ 2)) ^ k * (quad a b c (x ^ 2)) ^ l) /
        (Real.sqrt (linear d e (x ^ 2)) * Real.sqrt (quad a b c (x ^ 2)))) x := by
  by_cases h : x = 0
  · subst x
    have hd₀ : 0 < d := by simpa [linear] using hD
    simpa [linear, quad] using reciprocal_center (f := f) k l
      (hx.resolve_left (not_not_intro rfl)) hc hΔ hd₀ he
  · exact reciprocal_primitive j k l hc hΔ hd he h hD

/-- The constant-binomial chart closes at any regular source point,
including zero if the integer weight is nonnegative. -/
theorem constant_binomial_primitive_on_domain {a b c f M x : ℝ} (j l : ℤ)
    (hc : 0 < c) (hΔ : b ^ 2 < 4 * a * c) (hx : x ≠ 0 ∨ 0 ≤ j) :
    ∃ F : ℝ → ℝ, HasDerivAt F
      ((f * x) ^ (2 * j) * M * quad a b c (x ^ 2) ^ l / Real.sqrt (quad a b c (x ^ 2))) x := by
  by_cases h : x = 0
  · subst x
    simpa only [zero_pow two_ne_zero] using constant_binomial_center (f := f) (M := M) l
      (hx.resolve_left (not_not_intro rfl)) hc hΔ
  · exact constant_binomial_primitive j l hc hΔ h

end OSR.RubiExtension.Trinomials.CubicDenominator
