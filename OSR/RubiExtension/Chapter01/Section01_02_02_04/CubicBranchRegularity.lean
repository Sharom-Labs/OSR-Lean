module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import OSR.Toolkit.MathlibImports

@[expose] public section

/-! # Extending a rational correction to a simple branch point

This only changes the representative of a correction already produced
by a reduction. It does not construct a correction or a remainder.
-/

namespace OSR.RubiExtension.Trinomials.CubicBranchRegularity

open Polynomial

/-- The denominator-cleared identity `P A' + P' A / 2 = Z / H`
for the rational correction `A = N / D`. -/
def Clears (P H Z N D : Polynomial ℝ) : Prop :=
  H * (2 * P * (D * N.derivative - N * D.derivative) + P.derivative * N * D) = 2 * Z * D ^ 2

theorem cancel_common_factor {P H Z N D L : Polynomial ℝ} (hL : L ≠ 0)
    (h : Clears P H Z (L * N) (L * D)) : Clears P H Z N D := by
  unfold Clears at h ⊢
  simp only [derivative_mul (f := L)] at h
  apply mul_left_cancel₀ (pow_ne_zero 2 hL)
  calc
    _ = H * (2 * P * ((L * D) * (L.derivative * N + L * N.derivative) -
        (L * N) * (L.derivative * D + L * D.derivative)) + P.derivative * (L * N) * (L * D)) := by ring
    _ = 2 * Z * (L * D) ^ 2 := h
    _ = _ := by ring

private theorem no_genuine_pole {a : ℝ} {B H Z N D : Polynomial ℝ}
    (hB : B.eval a ≠ 0) (hH : H.eval a ≠ 0) (hN : N.eval a ≠ 0)
    (hD : D ≠ 0) (h : Clears ((X - C a) * B) H Z N D) : D.eval a ≠ 0 := by
  intro hda
  obtain ⟨E, hde, hE⟩ := D.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hD a
  have hEvalE : E.eval a ≠ 0 := fun he => hE (dvd_iff_isRoot.2 he)
  generalize D.rootMultiplicity a = k at hde
  cases k with
  | zero => exact hEvalE (by simpa [hde] using hda)
  | succ n =>
    let L : Polynomial ℝ := X - C a
    have hL : L ≠ 0 := X_sub_C_ne_zero a
    change D = L ^ (n + 1) * E at hde
    change Clears (L * B) H Z N D at h
    rw [hde] at h
    unfold Clears at h
    have hL' : L.derivative = 1 := derivative_X_sub_C a
    rw [derivative_mul (f := L), derivative_mul (f := L ^ (n + 1)), derivative_pow_succ, hL'] at h
    have hCancel :
        H * (2 * B * (L * E * N.derivative - N * (C (n + 1 : ℝ) * E + L * E.derivative)) +
          (B + L * B.derivative) * N * E) = 2 * Z * L ^ (n + 1) * E ^ 2 := by
      apply mul_left_cancel₀ (pow_ne_zero (n + 1) hL)
      calc
        _ = H * (2 * (L * B) * (L ^ (n + 1) * E * N.derivative -
            N * (C (n + 1 : ℝ) * L ^ n * 1 * E + L ^ (n + 1) * E.derivative)) +
            (1 * B + L * B.derivative) * N * (L ^ (n + 1) * E)) := by
          simp only [pow_succ L n]
          ring
        _ = 2 * Z * (L ^ (n + 1) * E) ^ 2 := h
        _ = _ := by ring
    have he := congrArg (eval a) hCancel
    have hl : L.eval a = 0 := by simp [L]
    simp [eval_mul, eval_pow, eval_add, eval_sub, hl] at he
    have hne : (1 - 2 * ((n : ℝ) + 1)) * B.eval a * N.eval a * E.eval a * H.eval a ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by linarith [Nat.cast_nonneg (α := ℝ) n]) hB) hN) hEvalE) hH
    apply hne
    linear_combination H.eval a * (he.resolve_left hH)

/-- A rational correction satisfying the cleared identity has a
representative whose denominator does not vanish over a simple root of
`P`, provided the residual difference is regular there. -/
theorem regularize {a : ℝ} {B H Z N D : Polynomial ℝ}
    (hB : B.eval a ≠ 0) (hH : H.eval a ≠ 0) (hD : D ≠ 0)
    (h : Clears ((X - C a) * B) H Z N D) :
    ∃ U V : Polynomial ℝ, V.eval a ≠ 0 ∧ Clears ((X - C a) * B) H Z U V := by
  generalize hdeg : D.natDegree = n
  induction n using Nat.strong_induction_on generalizing N D with
  | ind n ih =>
    by_cases hd : D.eval a = 0
    · by_cases hn : N.eval a = 0
      · obtain ⟨U, hu⟩ := dvd_iff_isRoot.2 hn
        obtain ⟨V, hv⟩ := dvd_iff_isRoot.2 hd
        have hV : V ≠ 0 := by intro hz; simp [hv, hz] at hD
        rw [hv, natDegree_mul (X_sub_C_ne_zero a) hV, natDegree_X_sub_C] at hdeg
        have hlt : V.natDegree < n := by omega
        rw [hu, hv] at h
        exact ih _ hlt hV (cancel_common_factor (X_sub_C_ne_zero a) h) rfl
      · exact (no_genuine_pole hB hH hn hD h hd).elim
    · exact ⟨N, D, hd, h⟩

open Filter Topology

/-- The product derivative of a shared correction on any positive open
piece determines its cleared polynomial identity everywhere. -/
theorem clears_of_local_derivative {b : ℝ} {P H Z N D : Polynomial ℝ} {A : ℝ → ℝ}
    (hD : D.eval b ≠ 0) (hH : H.eval b ≠ 0) (hP : 0 < P.eval b)
    (hA : A =ᶠ[𝓝 b] fun v => N.eval v / D.eval v)
    (h : ∀ᶠ v in 𝓝 b, HasDerivAt (fun t => A t * Real.sqrt (P.eval t))
      ((Z.eval v / H.eval v) / Real.sqrt (P.eval v)) v) : Clears P H Z N D := by
  unfold Clears
  apply eq_of_infinite_eval_eq
  apply infinite_of_mem_nhds b
  filter_upwards [h, hA.eventuallyEq_nhds, (Polynomial.continuousAt D).eventually_ne hD,
    (Polynomial.continuousAt H).eventually_ne hH,
    (isOpen_lt continuous_const P.continuous).mem_nhds hP] with v hv hEv hd hh hp
  change 0 < P.eval v at hp
  have hy : Real.sqrt (P.eval v) ≠ 0 := (Real.sqrt_pos.2 hp).ne'
  have hAv := ((N.hasDerivAt v).fun_div (D.hasDerivAt v) hd).congr_of_eventuallyEq hEv
  have hY := (P.hasDerivAt v).sqrt hp.ne'
  have hEq := (hAv.fun_mul hY).unique hv
  change (N.derivative.eval v * D.eval v - N.eval v * D.derivative.eval v) / D.eval v ^ 2 *
      Real.sqrt (P.eval v) + A v * (P.derivative.eval v / (2 * Real.sqrt (P.eval v))) = _ at hEq
  rw [hEv.eq_of_nhds] at hEq
  have hp' : Real.sqrt (P.eval v) ^ 2 = P.eval v := Real.sq_sqrt hp.le
  field_simp [hd, hh, hy] at hEq
  simp only [eval_mul, eval_add, eval_sub, eval_pow, eval_ofNat]
  linear_combination hEq -
    (2 * H.eval v * (N.derivative.eval v * D.eval v - N.eval v * D.derivative.eval v)) * hp'

/-- At a point where both denominators are nonzero, the cleared identity
supplies the undivided differential without needing `P` to be nonzero. -/
theorem evaluated_correction {a : ℝ} {P H Z N D : Polynomial ℝ}
    (h : Clears P H Z N D) (hH : H.eval a ≠ 0) (hD : D.eval a ≠ 0) :
    ∃ A : ℝ → ℝ, ∃ A' : ℝ, HasDerivAt A A' a ∧
      Z.eval a / H.eval a = P.eval a * A' + P.derivative.eval a * A a / 2 := by
  refine ⟨_, _, (N.hasDerivAt a).fun_div (D.hasDerivAt a) hD, ?_⟩
  have he := congrArg (eval a) h
  simp only [eval_mul, eval_add, eval_sub, eval_pow, eval_ofNat] at he
  field_simp [hH, hD]
  linear_combination -he

/-- Transfer a local decomposition to a simple branch point at which
both the input and the residual numerator are regular. -/
theorem transfer {a b : ℝ} {B F N S R U V : Polynomial ℝ} {A : ℝ → ℝ}
    (hB : B.eval a ≠ 0) (hF : F.eval a ≠ 0) (hS : S.eval a ≠ 0)
    (hFb : F.eval b ≠ 0) (hSb : S.eval b ≠ 0) (hV : V.eval b ≠ 0)
    (hP : 0 < ((X - C a) * B).eval b)
    (hA : A =ᶠ[𝓝 b] fun t => U.eval t / V.eval t)
    (h : ∀ᶠ v in 𝓝 b, HasDerivAt (fun t => A t * Real.sqrt (((X - C a) * B).eval t))
      ((N.eval v / F.eval v - R.eval v / S.eval v) / Real.sqrt (((X - C a) * B).eval v)) v) :
    ∃ T : ℝ → ℝ, ∃ T' : ℝ, HasDerivAt T T' a ∧
      N.eval a / F.eval a = ((X - C a) * B).eval a * T' +
        ((X - C a) * B).derivative.eval a * T a / 2 + R.eval a / S.eval a := by
  let H := F * S
  let Z := N * S - R * F
  have hf (v : ℝ) (hf : F.eval v ≠ 0) (hs : S.eval v ≠ 0) :
      Z.eval v / H.eval v = N.eval v / F.eval v - R.eval v / S.eval v := by
    simp only [Z, H, eval_sub, eval_mul]
    field_simp
  have hHb : H.eval b ≠ 0 := by simpa [H] using mul_ne_zero hFb hSb
  have hHa : H.eval a ≠ 0 := by simpa [H] using mul_ne_zero hF hS
  have hC : Clears ((X - C a) * B) H Z U V := by
    apply clears_of_local_derivative hV hHb hP hA
    filter_upwards [h, (Polynomial.continuousAt F).eventually_ne hFb,
      (Polynomial.continuousAt S).eventually_ne hSb] with v hv hvF hvS
    rwa [hf v hvF hvS]
  obtain ⟨U', V', hV', hC'⟩ := regularize hB hHa (fun hv => hV (by simp [hv])) hC
  obtain ⟨T, T', hT, he⟩ := evaluated_correction hC' hHa hV'
  rw [hf a hF hS, sub_eq_iff_eq_add] at he
  exact ⟨T, T', hT, he⟩

end OSR.RubiExtension.Trinomials.CubicBranchRegularity
