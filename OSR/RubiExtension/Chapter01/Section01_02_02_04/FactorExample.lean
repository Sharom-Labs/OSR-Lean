module

public import Mathlib.Analysis.Calculus.Deriv.Basic
import OSR.Toolkit.MathlibImports

@[expose] public section

namespace OSR.RubiExtension.Trinomials

/-- The Euler handoff for the inverse fourth-degree square gives this exact
rational differential. The square-root sheet `Y` may be either real or
complex; no factorization of the resulting rational denominator is used. -/
theorem factor_example_euler {K : Type*} [NontriviallyNormedField K] [CharZero K]
    {a c d e b x : K} {Y : K → K} (hb : b ^ 2 = d) (hb₀ : b ≠ 0)
    (hY : Y x ^ 2 = d + e * x ^ 2) (hy : Y x ≠ 0) (hadd : Y x + b ≠ 0)
    (hDeriv : HasDerivAt Y (e * x / Y x) x) :
    let z := x / (Y x + b)
    let D := 1 - e * z ^ 2
    let P := a * D ^ 4 + 16 * c * d ^ 2 * z ^ 4
    HasDerivAt (fun t => t / (Y t + b)) (D / (2 * Y x)) x ∧
      D ≠ 0 ∧ P = D ^ 4 * (a + c * x ^ 4) ∧
      (2 * D ^ 7 / P ^ 2) * (D / (2 * Y x)) = 1 / (Y x * (a + c * x ^ 4) ^ 2) := by
  intro z D P
  have hD : D = 2 * b / (Y x + b) := by
    dsimp only [D, z]
    field_simp [hadd]
    linear_combination hY - hb
  have hD₀ : D ≠ 0 := hD ▸ div_ne_zero (mul_ne_zero two_ne_zero hb₀) hadd
  have hback : D * x = 2 * b * z := by
    rw [hD]
    dsimp only [z]
    ring
  have hP : P = D ^ 4 * (a + c * x ^ 4) := by
    have h := congrArg (fun u : K => u ^ 4) hback
    simp only [mul_pow, show b ^ 4 = d ^ 2 by rw [show b ^ 4 = (b ^ 2) ^ 2 by ring, hb], show (2 : K) ^ 4 = 16 by norm_num] at h
    dsimp only [P]
    linear_combination -c * h
  refine ⟨?_, hD₀, hP, ?_⟩
  · refine ((hasDerivAt_id x).fun_div (hDeriv.add_const b) hadd).congr_deriv ?_
    rw [hD]
    simp only [id_eq]
    field_simp [hy, hadd]
    linear_combination hY - hb
  · by_cases h : a + c * x ^ 4 = 0
    · simp [hP, h]
    · rw [hP]
      field_simp [hD₀, hy, h]

/-- Assemble the written first, second and infinity-pole terminals for
the positive-intercept specialization of work problem 38978. -/
theorem factor_example_moments {x : ℝ} {F E P : ℝ → ℝ} :
    let U (v : ℝ) := 4 + 2 * v ^ 2
    let V (v : ℝ) := 2 + 2 * v ^ 2
    let W (v : ℝ) := 1 + 3 * v ^ 2
    let Y := Real.sqrt (U x) * Real.sqrt (V x) * Real.sqrt (W x)
    HasDerivAt F (1 / Y) x →
    HasDerivAt E ((V x / W x) / Y) x →
    HasDerivAt P (x ^ 2 / Y) x →
    HasDerivAt (fun v => 3 / 4 * (v * Real.sqrt (U v) * Real.sqrt (V v) / Real.sqrt (W v))
      - F v - 8 * P v - 5 / 2 * E v)
      (x ^ 2 * Real.sqrt (W x) / Real.sqrt (2 + 3 * x ^ 2 + x ^ 4)) x := by
  intro U V W Y hF hE hP
  let a := Real.sqrt (U x)
  let b := Real.sqrt (V x)
  let c := Real.sqrt (W x)
  have hU : 0 < U x := by dsimp [U]; positivity
  have hV : 0 < V x := by dsimp [V]; positivity
  have hW : 0 < W x := by dsimp [W]; positivity
  have ha : 0 < a := Real.sqrt_pos.2 hU
  have hb : 0 < b := Real.sqrt_pos.2 hV
  have hc : 0 < c := Real.sqrt_pos.2 hW
  have ha₂ : a ^ 2 = U x := Real.sq_sqrt hU.le
  have hb₂ : b ^ 2 = V x := Real.sq_sqrt hV.le
  have hc₂ : c ^ 2 = W x := Real.sq_sqrt hW.le
  have hA : HasDerivAt (fun v => Real.sqrt (U v)) (2 * x / a) x := by
    refine (((hasDerivAt_pow 2 x).const_mul 2).const_add 4 |>.sqrt hU.ne').congr_deriv ?_
    simp only [a, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    ring
  have hB : HasDerivAt (fun v => Real.sqrt (V v)) (2 * x / b) x := by
    refine (((hasDerivAt_pow 2 x).const_mul 2).const_add 2 |>.sqrt hV.ne').congr_deriv ?_
    simp only [b, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    ring
  have hC : HasDerivAt (fun v => Real.sqrt (W v)) (3 * x / c) x := by
    refine (((hasDerivAt_pow 2 x).const_mul 3).const_add 1 |>.sqrt hW.ne').congr_deriv ?_
    simp only [c, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    ring
  have hAlg := (((hasDerivAt_id x).fun_mul hA).fun_mul hB).fun_div hC hc.ne'
  have hQ : 2 + 3 * x ^ 2 + x ^ 4 = (U x * V x) / 4 := by dsimp [U, V]; ring
  have hs : Real.sqrt (2 + 3 * x ^ 2 + x ^ 4) = a * b / 2 := by
    rw [hQ, Real.sqrt_div (mul_nonneg hU.le hV.le), Real.sqrt_mul hU.le]
    rw [show Real.sqrt (4 : ℝ) = 2 by norm_num]
  refine ((((hAlg.const_mul (3 / 4)).fun_sub hF).fun_sub (hP.const_mul 8)).fun_sub
    (hE.const_mul (5 / 2))).congr_deriv ?_
  rw [hs]
  change 3 / 4 * ((((1 * a + x * (2 * x / a)) * b + x * a * (2 * x / b)) * c -
    x * a * b * (3 * x / c)) / c ^ 2) - 1 / (a * b * c) - 8 * (x ^ 2 / (a * b * c)) -
      5 / 2 * (V x / W x / (a * b * c)) = x ^ 2 * c / (a * b / 2)
  rw [← hb₂, ← hc₂]
  field_simp [ha.ne', hb.ne', hc.ne']
  ring_nf
  have h4 : c ^ 4 = (1 + 3 * x ^ 2) ^ 2 := by
    rw [show c ^ 4 = (c ^ 2) ^ 2 by ring, hc₂]
  simp only [show a ^ 2 = 4 + 2 * x ^ 2 from ha₂, show b ^ 2 = 2 + 2 * x ^ 2 from hb₂,
    h4, show c ^ 2 = 1 + 3 * x ^ 2 from hc₂]
  ring

end OSR.RubiExtension.Trinomials
