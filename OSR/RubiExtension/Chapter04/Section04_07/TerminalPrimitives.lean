module

public import OSR.RubiExtension.Chapter04.Section04_07.OneAngleReduction
public import OSR.RubiExtension.Chapter04.Section04_07.HalfAngleCharts
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-! # The elementary one-angle terminal table

The logarithm always has a representative on the original neighborhood.
A half-angle chart is only needed to express a primitive of the reciprocal
sine in a form that also works for complex hyperbolic parameters.
-/

namespace OSR.RubiExtension

open Filter Topology

variable {K : Type} [NontriviallyNormedField K] [CharZero K]

/-- The reciprocal-sine terminal: take a local logarithm of either
half-angle coordinate. The regularity hypothesis implies that coordinate is nonzero. -/
theorem AnglePair.cosecantPrimitive (P : AnglePair K) (hS : ∀ x, HasDerivAt P.S (P.C x) x)
    (hC : ∀ x, HasDerivAt P.C (-P.k * P.S x) x) (hlog : HasLocalLog K) (x : K) (hx : P.S x ≠ 0) :
    LocalPrimitive (fun y => (P.S y)⁻¹) x := by
  obtain ⟨ε, hε, hp⟩ := halfAngleChart_exists (P.C x)
  let t (y : K) := P.S y / (1+ε*P.C y)
  have hdom : ∀ᶠ y in 𝓝 x, 1+ε*P.C y ≠ 0 :=
    (((hC x).const_mul ε).const_add 1).continuousAt.eventually_ne hp
  have hs : ∀ᶠ y in 𝓝 x, P.S y ≠ 0 := (hS x).continuousAt.eventually_ne hx
  have hd : ∀ᶠ y in 𝓝 x, HasDerivAt t (ε * 1 * (1+P.k*(t y)^2)/2) y := hdom.mono fun y hy => by
    simpa only [t, zero_add, one_mul] using P.hasDerivAt_halfAngle hS hC 0 1 y ε hε (by simpa using hy)
  refine ((hlog t _ x (div_ne_zero hx hp) hd).const_mul ε).congr ((hdom.and hs).mono fun y ⟨hy, hs'⟩ => ?_)
  obtain ⟨e, -, -, -⟩ := halfAngleValues _ _ P.k ε (P.unit y) hε hy
  change 1+P.k*(t y)^2 = 2/(1+ε*P.C y) at e
  dsimp only
  rw [e]
  dsimp only [t]
  generalize 1+ε*P.C y = d at *
  field_simp
  linear_combination hε

/-- The four positive or zero entries are polynomial primitives. The entries
with negative orders use a logarithm or one of the two reciprocal terminals. -/
theorem AnglePair.terminalPrimitive (P : AnglePair K) (hS : ∀ x, HasDerivAt P.S (P.C x) x)
    (hC : ∀ x, HasDerivAt P.C (-P.k * P.S x) x) (hk : P.k ≠ 0) (hlog : HasLocalLog K)
    (hsec : ∀ x, P.C x ≠ 0 → LocalPrimitive (fun y => (P.C y)⁻¹) x)
    (m n : ℤ) (ml : -1 ≤ m) (mh : m ≤ 1) (nl : -1 ≤ n) (nh : n ≤ 1) (x : K)
    (hm : PowerRegular (P.S x) m) (hn : PowerRegular (P.C x) n) :
    LocalPrimitive (P.pairedPower m n) x := by
  have h0 : ∀ᶠ y in 𝓝 x, HasDerivAt P.S (P.C y) y := Eventually.of_forall hS
  have h1 : ∀ᶠ y in 𝓝 x, HasDerivAt P.C (-P.k*P.S y) y := Eventually.of_forall hC
  change LocalPrimitive (fun y => P.S y ^ m * P.C y ^ n) x
  rcases (show m = -1 ∨ m = 0 ∨ m = 1 by omega) with rfl | rfl | rfl <;>
    rcases (show n = -1 ∨ n = 0 ∨ n = 1 by omega) with rfl | rfl | rfl <;>
    simp only [ zpow_neg_one, zpow_zero, zpow_one, one_mul, mul_one]
  · have hs : P.S x ≠ 0 := hm.resolve_right (by decide)
    have hc : P.C x ≠ 0 := hn.resolve_right (by decide)
    refine ((hlog P.S P.C x hs h0).sub (hlog P.C _ x hc h1)).congr ?_
    filter_upwards [(hS x).continuousAt.eventually_ne hs, (hC x).continuousAt.eventually_ne hc] with y a b
    field_simp
    linear_combination P.unit y
  · exact P.cosecantPrimitive hS hC hlog x (hm.resolve_right (by decide))
  · exact (hlog P.S P.C x (hm.resolve_right (by decide)) h0).congr
      (Eventually.of_forall fun y => by simp [div_eq_mul_inv, mul_comm])
  · exact hsec x (hn.resolve_right (by decide))
  · exact ⟨id, Eventually.of_forall hasDerivAt_id⟩
  · exact ⟨P.S, h0⟩
  · refine ((hlog P.C _ x (hn.resolve_right (by decide)) h1).const_mul (-P.k⁻¹)).congr
      (Eventually.of_forall fun y => ?_)
    simp only [div_eq_mul_inv, neg_mul, mul_neg, neg_neg, ← mul_assoc, inv_mul_cancel₀ hk, one_mul]
  · refine ⟨fun y => (-P.k⁻¹) * P.C y, h1.mono fun y hy => ?_⟩
    simpa only [neg_mul, mul_neg, neg_neg, ← mul_assoc, inv_mul_cancel₀ hk, one_mul] using hy.const_mul (-P.k⁻¹)
  · refine ⟨fun y => P.S y ^ 2 / 2, h0.mono fun y hy => ?_⟩
    convert (hy.pow 2).div_const 2 using 1
    push_cast
    have htwo : (2 : K) ≠ 0 := two_ne_zero
    field_simp

end OSR.RubiExtension
