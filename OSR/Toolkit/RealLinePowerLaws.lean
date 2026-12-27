module

public import OSR.FractionalPower.Toolkit

@[expose] public section
noncomputable section

/-! # Laws of powers for a base that is a positive real number. -/

set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace OSR.Toolkit

section
open OSR OSR.Calculus OSR.Toolkit
open Lean.Parser.Tactic
variable {K : Type} [NontriviallyNormedField K] [CharZero K]

def oneOverAToThePowerM : Expr := .app2 .mul (.int (1)) (.pow (.pow (.var "a") (.var "m")) (.int (-1)))

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- Laws for products of exponents and of bases, where the powers involved are defined. -/
structure PowerLaws (I : FieldInterpretation 𝕜) (P : PowerExtension I) : Prop where
  pow_ne : ∀ u p, P.powDefined u p → P.pow u p ≠ 0
  defined_mul_int : ∀ u p (k : ℤ), P.powDefined u p → P.powDefined u (p * k)
  pow_mul_int : ∀ u p (k : ℤ), P.powDefined u p → P.pow u (p * k) = P.pow u p ^ k
  defined_add : ∀ u p q, P.powDefined u p → P.powDefined u q → P.powDefined u (p + q)
  pow_add : ∀ u p q, P.powDefined u p → P.powDefined u q →
    P.pow u (p + q) = P.pow u p * P.pow u q
  pos_defined : ∀ e q, I.lt 0 e → P.powDefined e q
  pos_mul_defined : ∀ e u q, I.lt 0 e → P.powDefined u q → P.powDefined (e * u) q
  pos_mul_pow : ∀ e u q, I.lt 0 e → P.powDefined u q →
    P.pow (e * u) q = P.pow e q * P.pow u q

theorem exists_real_pos_eq_of_complex_pos {e : ℂ} (h : FieldInterpretation.complex.lt 0 e) :
    ∃ r : ℝ, 0 < r ∧ e = r := by
  obtain ⟨-, h1, h2⟩ := h
  exact ⟨e.re, by simpa using h2, Complex.ext (by simp) (by simpa using h1)⟩

/-- Splitting `x ^ s` as `x ^ r * x ^ (s - r)`. -/
theorem _root_.OSR.FractionalPower.PowerDerivativeLaws.pow_eq_pow_mul_pow_sub {I : FieldInterpretation 𝕜} {P : PowerExtension I}
    (_ : PowerDerivativeLaws I P) (L : PowerLaws I P) {x r s : 𝕜} (hr : P.powDefined x r)
    (hs : P.powDefined x s) :
    P.powDefined x (s + -r) ∧ P.pow x s = P.pow x r * P.pow x (s + -r) := by
  have hn : P.powDefined x (-r) := by
    have := L.defined_mul_int x r (-1) hr
    rwa [show r * ((-1 : ℤ) : 𝕜) = -r by push_cast; ring] at this
  have hd := L.defined_add x s (-r) hs hn
  refine ⟨hd, ?_⟩
  rw [← L.pow_add x r _ hr hd]
  congr 1; ring

/-- Moving the power `(x ^ r) ^ k` into a power of `e x`, when `k r` is an integer or `e` is
positive. -/
theorem _root_.OSR.FractionalPower.PowerDerivativeLaws.scaled {I : FieldInterpretation 𝕜} {P : PowerExtension I}
    (K : PowerDerivativeLaws I P) (L : PowerLaws I P) {e x m r : 𝕜} {k : ℤ}
    (hX : P.powDefined (e * x) m) (hR : P.powDefined x r)
    (hc : (∃ j : ℤ, (k : 𝕜) * r = j) ∨ I.lt 0 e) :
    P.powDefined e (k * r) ∧ P.pow e (k * r) ≠ 0 ∧ P.powDefined (e * x) (m + k * r) ∧
      P.pow (e * x) (m + k * r) = P.pow (e * x) m * (P.pow e (k * r) * P.pow x r ^ k) := by
  have hex := K.ne_zero _ _ hX
  have he : e ≠ 0 := left_ne_zero_of_mul hex
  have hxk : P.pow x r ^ k = P.pow x (k * r) := by rw [← L.pow_mul_int x r k hR, mul_comm]
  have hxd : P.powDefined x (k * r) := by
    have := L.defined_mul_int x r k hR
    rwa [mul_comm] at this
  rw [hxk]
  rcases hc with ⟨j, hj⟩ | hpos
  · rw [hj]
    refine ⟨K.int_defined e j he, ?_, K.shift_defined _ _ j hX, ?_⟩
    · rw [K.pow_int]; exact zpow_ne_zero j he
    · rw [K.pow_add_int _ _ j hex, K.pow_int, K.pow_int, mul_zpow]
  · have hd := L.pos_mul_defined e x _ hpos hxd
    refine ⟨L.pos_defined e _ hpos, L.pow_ne _ _ (L.pos_defined e _ hpos),
      L.defined_add _ _ _ hX hd, ?_⟩
    rw [L.pow_add _ _ _ hX hd, L.pos_mul_pow e x _ hpos hxd]

end

end OSR.Toolkit
