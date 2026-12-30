module

public import OSR.RubiExtension.Chapter04.Section04_07.LocalPrimitives
public import OSR.RubiExtension.Chapter04.Section04_07.PairedPowerRecurrences
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! # Termination of the one-angle integration recurrences -/

namespace OSR.RubiExtension

open Filter Topology

variable {K : Type} [NontriviallyNormedField K]

private theorem solveLeft {f g : K → K} {x : K} {a b : K} (ha : a ≠ 0)
    (h : LocalPrimitive (fun y => a*f y - b*g y) x) (hg : LocalPrimitive g x) : LocalPrimitive f x :=
  ((h.add (hg.const_mul b)).const_mul a⁻¹).congr (Eventually.of_forall fun y => by
    dsimp
    rw [sub_add_cancel, ← mul_assoc, inv_mul_cancel₀ ha, one_mul])

private theorem solveRight {f g : K → K} {x : K} {a b : K} (hb : b ≠ 0)
    (h : LocalPrimitive (fun y => a*f y - b*g y) x) (hf : LocalPrimitive f x) : LocalPrimitive g x :=
  (((hf.const_mul a).sub h).const_mul b⁻¹).congr (Eventually.of_forall fun y => by
    dsimp
    rw [sub_sub_cancel, ← mul_assoc, inv_mul_cancel₀ hb, one_mul])

variable [CharZero K] (P : AnglePair K) (hS : ∀ x, HasDerivAt P.S (P.C x) x)
  (hC : ∀ x, HasDerivAt P.C (-P.k * P.S x) x) (hk : P.k ≠ 0)

include hS hC hk in
/-- Reduce any one-angle power at a regular point to the elementary terminal
square `−1 ≤ m,n ≤ 1`. Every recursive call decreases the sum of excesses.
The denominator in the positive-order recurrences is nonzero after the
negative orders below `−1` have been reduced. -/
theorem AnglePair.oneAngleReduction
    (base : ∀ m n : ℤ, -1 ≤ m → m ≤ 1 → -1 ≤ n → n ≤ 1 → ∀ x,
      PowerRegular (P.S x) m → PowerRegular (P.C x) n → LocalPrimitive (P.pairedPower m n) x)
    (m n : ℤ) (x : K) (hm : PowerRegular (P.S x) m) (hn : PowerRegular (P.C x) n) :
    LocalPrimitive (P.pairedPower m n) x := by
  let rec go (m n : ℤ) (hm : PowerRegular (P.S x) m) (hn : PowerRegular (P.C x) n) :
      LocalPrimitive (P.pairedPower m n) x := by
    have Hm : ∀ᶠ y in 𝓝 x, PowerRegular (P.S y) m := hm.elim
      (fun h => ((hS x).continuousAt.eventually_ne h).mono fun _ e => Or.inl e)
      (fun h => Eventually.of_forall fun _ => Or.inr h)
    have Hn : ∀ᶠ y in 𝓝 x, PowerRegular (P.C y) n := hn.elim
      (fun h => ((hC x).continuousAt.eventually_ne h).mono fun _ e => Or.inl e)
      (fun h => Eventually.of_forall fun _ => Or.inr h)
    by_cases hml : m < -1
    · have decm := orderExcess_up hml
      have hg := go (m+2) n (hm.imp_right (by omega)) hn
      have a : (m : K)+1 ≠ 0 := by exact_mod_cast (show m+1 ≠ 0 by omega)
      exact solveLeft a ⟨P.pairedPower (m+1) (n+1),
        (Hm.and Hn).mono fun y ⟨hy, hy'⟩ => P.pairedPower_sineStep hS hC m n y hy hy'⟩ hg
    by_cases hnl : n < -1
    · have decn := orderExcess_up hnl
      have hf := go m (n+2) hm (hn.imp_right (by omega))
      have b : (n : K)+1 ≠ 0 := by exact_mod_cast (show n+1 ≠ 0 by omega)
      exact solveRight b ⟨P.pairedPower (m+1) (n+1),
        (Hm.and Hn).mono fun y ⟨hy, hy'⟩ => P.pairedPower_cosineStep hS hC m n y hy hy'⟩ hf
    by_cases hmh : 1 < m
    · have decm := orderExcess_down hmh
      have hf := go (m-2) n (.inr (by omega)) hn
      have b : ((m : K)-2)+(n : K)+2 ≠ 0 := by exact_mod_cast (show (m-2)+n+2 ≠ 0 by omega)
      refine solveRight (a := (m : K)-2+1) (mul_ne_zero hk b) ?_ hf
      refine ⟨P.pairedPower (m-2+1) (n+1), Hn.mono fun y hy => ?_⟩
      simpa only [sub_add_cancel, Int.cast_sub, Int.cast_ofNat] using
        P.pairedPower_sineStep hS hC (m-2) n y (.inr (by omega)) hy
    by_cases hnh : 1 < n
    · have decn := orderExcess_down hnh
      have hg := go m (n-2) hm (.inr (by omega))
      have a : (m : K)+((n : K)-2)+2 ≠ 0 := by exact_mod_cast (show m+(n-2)+2 ≠ 0 by omega)
      refine solveLeft (b := (n : K)-2+1) a ?_ hg
      refine ⟨P.pairedPower (m+1) (n-2+1), Hm.mono fun y hy => ?_⟩
      simpa only [sub_add_cancel, Int.cast_sub, Int.cast_ofNat] using
        P.pairedPower_cosineStep hS hC m (n-2) y hy (.inr (by omega))
    exact base m n (by omega) (by omega) (by omega) (by omega) x hm hn
  termination_by orderExcess m + orderExcess n
  decreasing_by all_goals omega
  exact go m n hm hn

end OSR.RubiExtension
