module

public import OSR.RubiExtension.Chapter04.Section04_07.PairedPowerRecurrences
import Mathlib.Data.Nat.Choose.Sum -- shake: keep (`add_pow`)
import Mathlib.Tactic.Ring -- shake: keep (`ring`)

@[expose] public section

/-! # Eliminate a nonnegative numerator at the other angle

Normalize denominators first. The two binomial indices then stay bounded by
the nonnegative sine and cosine orders of the angle that is eliminated.
-/

namespace OSR.RubiExtension

open Finset

variable {K : Type} [NontriviallyNormedField K]

/-- Both orders of the other angle are nonnegative, so addition and finite
binomial expansion remove that angle. The anchor orders may be any integers. -/
theorem AnglePair.expand_numerator (P : AnglePair K) (δ z : K) (p q : ℕ) (m n : ℤ)
    (hm : PowerRegular (P.S z) m) (hn : PowerRegular (P.C z) n) :
    P.S (δ+z)^p * P.C (δ+z)^q * P.pairedPower m n z =
      ∑ i ∈ range (p+1), ∑ j ∈ range (q+1),
        ((p.choose i : K) * (q.choose j : K) * P.S δ ^ i * P.C δ ^ (p-i) *
          P.C δ ^ j * (-P.k * P.S δ) ^ (q-j)) *
        P.pairedPower (m + ((p-i + (q-j) : ℕ) : ℤ)) (n + ((i+j : ℕ) : ℤ)) z := by
  rw [P.sadd, P.cadd, sub_eq_add_neg, show -(P.k * P.S δ * P.S z) = (-P.k * P.S δ) * P.S z by ring,
    add_pow, add_pow, sum_mul, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum, sum_mul]
  refine sum_congr rfl fun j _ => ?_
  simp only [AnglePair.pairedPower, hm.add_nat, hn.add_nat, mul_pow, pow_add]
  ring

end OSR.RubiExtension
