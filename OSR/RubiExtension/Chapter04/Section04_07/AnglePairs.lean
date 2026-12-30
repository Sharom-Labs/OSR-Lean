module

public import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic.Lemma

@[expose] public section

/-! # An addition-law interface for circular and hyperbolic angles -/

namespace OSR.RubiExtension

/-- `k=1` for circular functions and `k=-1` for hyperbolic functions. -/
structure AnglePair (K : Type) [Field K] where
  S : K → K
  C : K → K
  k : K
  unit : ∀ u, C u ^ 2 + k * S u ^ 2 = 1
  sadd : ∀ u v, S (u+v) = S u * C v + C u * S v
  cadd : ∀ u v, C (u+v) = C u * C v - k * S u * S v
  sneg : ∀ u, S (-u) = -S u
  cneg : ∀ u, C (-u) = C u

noncomputable def circularReal : AnglePair ℝ where
  S := Real.sin
  C := Real.cos
  k := 1
  unit u := by simp
  sadd := Real.sin_add
  cadd u v := by simpa using Real.cos_add u v
  sneg := Real.sin_neg
  cneg := Real.cos_neg

noncomputable def circularComplex : AnglePair ℂ where
  S := Complex.sin
  C := Complex.cos
  k := 1
  unit u := by simp
  sadd := Complex.sin_add
  cadd u v := by simpa using Complex.cos_add u v
  sneg := Complex.sin_neg
  cneg := Complex.cos_neg

noncomputable def hyperbolicReal : AnglePair ℝ where
  S := Real.sinh
  C := Real.cosh
  k := -1
  unit u := by simpa [sub_eq_add_neg] using Real.cosh_sq_sub_sinh_sq u
  sadd := Real.sinh_add
  cadd u v := by simpa using Real.cosh_add u v
  sneg := Real.sinh_neg
  cneg := Real.cosh_neg

noncomputable def hyperbolicComplex : AnglePair ℂ where
  S := Complex.sinh
  C := Complex.cosh
  k := -1
  unit u := by simpa [sub_eq_add_neg] using Complex.cosh_sq_sub_sinh_sq u
  sadd := Complex.sinh_add
  cadd u v := by simpa using Complex.cosh_add u v
  sneg := Complex.sinh_neg
  cneg := Complex.cosh_neg

variable {K : Type} [Field K] (P : AnglePair K)

lemma AnglePair.ssub (u v : K) : P.S (u-v) = P.S u * P.C v - P.C u * P.S v := by
  rw [sub_eq_add_neg, P.sadd, P.sneg, P.cneg]
  ring

lemma AnglePair.csub (u v : K) : P.C (u-v) = P.C u * P.C v + P.k * P.S u * P.S v := by
  rw [sub_eq_add_neg, P.cadd, P.sneg, P.cneg]
  ring

lemma AnglePair.c_ne_zero_of_s_eq_zero {δ : K} (h : P.S δ = 0) : P.C δ ≠ 0 := by
  intro hc
  simpa [h, hc] using P.unit δ

end OSR.RubiExtension
