module

public import OSR.Heads.Binomial
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Nat.Choose.Sum

@[expose] public section

/-!
# The sum of the binomial theorem

`osr1#binomial_sum[u, w, p]` is the sum over `k` from `0` to `p` of `binomial(p, k) u^(p - k) w^k`.
Here `u` and `w` are the two terms of a sum and `p` is its exponent.  It has a value when `p` is a
natural number, 0 included.  All powers in it have natural numbers as exponents, and a power with
the exponent 0 is 1, also for `u = 0` or `w = 0`.

RUBI's `ExpandIntegrand[(a + b x^n)^p, x]` is this sum with `u = a` and `w = b x^n`.  The bodies of
`arith1#sum` are read with integer exponents only.  The arguments of this head are read with every
exponent, so `w = b x^n` may have any `n`, for example `n = 1/2`.

`binomial_sum_value_natCast`: the value is `(u + w)^p`.
-/

namespace OSR.Heads

variable {α : Type} [Field α] [CharZero α]

/-- `Σₖ binomial(p, k) u^(p - k) w^k`, with `k` from 0 to the natural number `p`. -/
noncomputable def binomialSumValue (u w p : α) : α :=
  ∑ k ∈ Finset.range (natValue p + 1), ((natValue p).choose k : α) * u ^ (natValue p - k) * w ^ k

/-- **The binomial theorem**: the value of `osr1#binomial_sum[u, w, p]` is `(u + w)^p`. -/
theorem binomial_sum_value_natCast (u w : α) (N : ℕ) :
    binomialSumValue u w (N : α) = (u + w) ^ N := by
  rw [binomialSumValue, natValue_cast, add_comm u w, add_pow]
  exact Finset.sum_congr rfl fun k _ => by ring

noncomputable def binomialSumMeaning : HeadMeaning α :=
  .point (fun xs => match xs with
      | [u, w, p] => binomialSumValue u w p
      | _ => 0)
    (fun xs => match xs with
      | [_, _, p] => ∃ m : ℕ, (m : α) = p
      | _ => False)

noncomputable def binomialSum : HeadSemantics :=
  { sym := ⟨"osr1", "binomial_sum"⟩, real := some binomialSumMeaning,
    complex := some binomialSumMeaning }

end OSR.Heads
