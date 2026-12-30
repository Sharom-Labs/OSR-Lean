module

public import OSR.RubiExtension.Chapter04.Section04_07.AnglePairs
public import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-! # Existing-style reductions for powers of one angular pair

Negative orders below `−1` move up by two. After those are removed, positive
orders above `1` move down by two. This leaves a nine-entry elementary table.
-/

namespace OSR.RubiExtension

variable {K : Type} [NontriviallyNormedField K]

/-- Definition of an integer power as a partial operation: a zero base is
allowed at every nonnegative order. -/
def PowerRegular (v : K) (m : ℤ) : Prop := v ≠ 0 ∨ 0 ≤ m

/-- The one-angle residual after normalization and expansion. -/
def AnglePair.pairedPower (P : AnglePair K) (m n : ℤ) (x : K) : K := P.S x ^ m * P.C x ^ n

/-- Multiplying by a nonnegative power is safe at zero as long as the original
power is defined there. -/
theorem PowerRegular.add_nat {v : K} {m : ℤ} (h : PowerRegular v m) (n : ℕ) :
    v ^ (m+(n : ℤ)) = v ^ m * v ^ n := by
  rcases h with hv | hm
  · rw [zpow_add₀ hv, zpow_natCast]
  · lift m to ℕ using hm
    rw [← Int.natCast_add, zpow_natCast, zpow_natCast, pow_add]

variable [CharZero K] (P : AnglePair K) (hS : ∀ x, HasDerivAt P.S (P.C x) x)
  (hC : ∀ x, HasDerivAt P.C (-P.k * P.S x) x)

include hS hC

/-- Differentiate `S^(m+1) C^(n+1)` and eliminate `C^2`. -/
theorem AnglePair.pairedPower_sineStep (m n : ℤ) (x : K)
    (hm : PowerRegular (P.S x) m) (hn : PowerRegular (P.C x) n) :
    HasDerivAt (P.pairedPower (m+1) (n+1))
      (((m : K)+1) * P.pairedPower m n x - P.k*((m : K)+(n : K)+2) * P.pairedPower (m+2) n x) x := by
  have hm' : PowerRegular (P.S x) (m+1) := hm.imp_right (by omega)
  have hn' : PowerRegular (P.C x) (n+1) := hn.imp_right (by omega)
  have E := ((hasDerivAt_zpow (m+1) (P.S x) hm').comp x (hS x)).mul
    ((hasDerivAt_zpow (n+1) (P.C x) hn').comp x (hC x))
  simp only [Int.add_sub_cancel, Int.cast_add, Int.cast_one, Function.comp_apply] at E
  convert E using 1
  · rfl
  · have h1 : P.S x ^ (m+1) = P.S x ^ m * P.S x := by simpa only [pow_one, Int.natCast_one] using hm.add_nat 1
    have h2 : P.S x ^ (m+2) = P.S x ^ m * P.S x ^ 2 := hm.add_nat 2
    have h3 : P.C x ^ (n+1) = P.C x ^ n * P.C x := by simpa only [pow_one, Int.natCast_one] using hn.add_nat 1
    simp only [AnglePair.pairedPower, Function.comp_apply, h1, h2, h3]
    have hu := P.unit x
    generalize P.S x ^ m = A at *
    generalize P.C x ^ n = B at *
    linear_combination -((m : K)+1)*A*B*hu

/-- Differentiate the same product and eliminate `k*S^2`. -/
theorem AnglePair.pairedPower_cosineStep (m n : ℤ) (x : K)
    (hm : PowerRegular (P.S x) m) (hn : PowerRegular (P.C x) n) :
    HasDerivAt (P.pairedPower (m+1) (n+1))
      (((m : K)+(n : K)+2) * P.pairedPower m (n+2) x - ((n : K)+1) * P.pairedPower m n x) x := by
  convert P.pairedPower_sineStep hS hC m n x hm hn using 1
  have h1 : P.S x ^ (m+2) = P.S x ^ m * P.S x ^ 2 := hm.add_nat 2
  have h2 : P.C x ^ (n+2) = P.C x ^ n * P.C x ^ 2 := hn.add_nat 2
  simp only [AnglePair.pairedPower, h1, h2]
  have hu := P.unit x
  generalize P.S x ^ m = A at *
  generalize P.C x ^ n = B at *
  linear_combination ((m : K)+(n : K)+2)*A*B*hu

omit hS hC

/-- The distance from the terminal square for one integer order. -/
def orderExcess (m : ℤ) : ℕ := (m-1).toNat + (-1-m).toNat

theorem orderExcess_up {m : ℤ} (h : m < -1) : orderExcess (m+2) < orderExcess m := by
  unfold orderExcess; omega

theorem orderExcess_down {m : ℤ} (h : 1 < m) : orderExcess (m-2) < orderExcess m := by
  unfold orderExcess; omega

end OSR.RubiExtension
