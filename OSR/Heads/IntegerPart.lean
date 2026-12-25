module

public import OSR.HeadSemantics

@[expose] public section

/-!
# `IntPart` and `FracPart`

The integer part of a real value, rounding toward zero, and `FracPart[m] = m - IntPart[m]`:
Mathematica's `IntegerPart` and `FractionalPart`.  RUBI's `IntPart` and `FracPart` go by the form of
an expression instead: `IntPart[Pi]` is 0 and `FracPart[Pi]` is `Pi`.  No rule is stated with these
heads; the rules that RUBI writes with them are stated for every integer `k` in place of
`IntPart[m]`.  They have no complex meaning here.
-/

namespace OSR.Heads

/-- The integer part of a real number, rounding toward zero. -/
noncomputable def intPart (v : ℝ) : ℤ := if 0 ≤ v then ⌊v⌋ else ⌈v⌉

noncomputable def integerPart : HeadSemantics :=
  { sym := ⟨"rubi1", "IntPart"⟩,
    real := some (.point (fun xs => match xs with | [v] => (intPart v : ℝ) | _ => 0)
      (fun xs => ∃ v, xs = [v])) }

noncomputable def fractionalPart : HeadSemantics :=
  { sym := ⟨"rubi1", "FracPart"⟩,
    real := some (.point (fun xs => match xs with | [v] => v - (intPart v : ℝ) | _ => 0)
      (fun xs => ∃ v, xs = [v])) }

end OSR.Heads
