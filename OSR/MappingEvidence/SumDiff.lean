module

public import OSR.Heads.Derivative
public import OSR.Heads.Sum

@[expose] public section

/-!
# What the heads `arith1#sum` and `calculus1#diff` mean

The export writes `Sum[u, {k, a, b}]` as `sum(integer_interval(a, b), λk. u)`.  The FMP of
`interval1#integer_interval` says that `n` is in it if and only if `n` is an integer, `a ≤ n`, and `n ≤ b`.
`mem_sumRange_iff` is this property for the range over which `OSR.Heads.finiteSum` adds up; the end `b` may be any
rational number, and if `b < a` the sum is empty and has the value `0`.
-/

namespace OSR.MappingEvidence

open OSR.Heads

/-- The range of a sum has the integers between the two ends, as the FMP of
`interval1#integer_interval` says. -/
theorem mem_sumRange_iff {α : Type} [Field α] [CharZero α] (m : ℤ) (q : ℚ) (n : ℤ) :
    n ∈ sumRange (m : α) (q : α) ↔ (m : ℚ) ≤ n ∧ (n : ℚ) ≤ q := by
  rw [sumRange_cast, Finset.mem_Icc, Int.le_floor, Int.cast_le]

/-- Where `sum(integer_interval(m, n), f)` has a value, it is the sum of `f` over the integers from `m` to `n`. -/
theorem finiteSumMeaning_eq_sum_Icc {α : Type} [Field α] [CharZero α] {v : List (α → α) → List α → α}
    {d : List (PartialFunction α) → List α → Prop} (h : finiteSumMeaning = HeadMeaning.binder v d) (f : α → α) (m n : ℤ) :
    v [f] [(m : α), (n : α)] = ∑ k ∈ Finset.Icc m n, f (k : α) := by
  obtain ⟨rfl, -⟩ := HeadMeaning.binder.inj h
  have : sumRange (m : α) (n : α) = Finset.Icc m n := by simpa using sumRange_cast (α := α) m (n : ℚ)
  simp only [this]

section Derivative

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {v : List (𝕜 → 𝕜) → List 𝕜 → 𝕜}
  {d : List (PartialFunction 𝕜) → List 𝕜 → Prop}

/-- Where `diff(f)(t)` has a value, it is the derivative of `f` at `t`. -/
theorem derivativeMeaning_hasDerivAt (h : derivativeMeaning = HeadMeaning.binder v d) (f : PartialFunction 𝕜) (t : 𝕜) (hd : d [f] [t]) :
    HasDerivAt f.val (v [f.val] [t]) t := by
  obtain ⟨rfl, rfl⟩ := HeadMeaning.binder.inj h
  exact hd.2.hasDerivAt

/-- The first CMP of `calculus1#diff`: `diff(λy. a(y) + b(y))(x) = diff(λy. a(y))(x) + diff(λy. b(y))(x)`. -/
theorem derivativeMeaning_add (h : derivativeMeaning = HeadMeaning.binder v d) (a b : PartialFunction 𝕜) (x : 𝕜)
    (ha : d [a] [x]) (hb : d [b] [x]) :
    v [fun y => a.val y + b.val y] [x] = v [a.val] [x] + v [b.val] [x] := by
  obtain ⟨rfl, rfl⟩ := HeadMeaning.binder.inj h
  exact (ha.2.hasDerivAt.add hb.2.hasDerivAt).deriv

/-- The second CMP of `calculus1#diff`:
`diff(λy. a(y) * b(y))(x) = diff(λy. a(y))(x) * b(x) + a(x) * diff(λy. b(y))(x)`. -/
theorem derivativeMeaning_mul (h : derivativeMeaning = HeadMeaning.binder v d) (a b : PartialFunction 𝕜) (x : 𝕜)
    (ha : d [a] [x]) (hb : d [b] [x]) :
    v [fun y => a.val y * b.val y] [x] = v [a.val] [x] * b.val x + a.val x * v [b.val] [x] := by
  obtain ⟨rfl, rfl⟩ := HeadMeaning.binder.inj h
  exact (ha.2.hasDerivAt.mul hb.2.hasDerivAt).deriv

end Derivative

end OSR.MappingEvidence
