module

public import OSR.Toolkit.LinearCombination

@[expose] public section

/-!
# Powers with an exponent that is changed by an integer

`Laws.pow_shift_int` writes `u ^ (p + k)` with `u ^ p` and an integer power, and gives its domain.
-/

namespace OSR.Toolkit

open OSR OSR.FractionalPower

/-- `u ^ (p + k) = u ^ p * u ^ k` for an integer `k`, and the left side has a value. -/
theorem Laws.pow_shift_int {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    {u p q : 𝕜} (h : P.powDefined u p) (k : ℤ) (e : q = p + k) :
    P.powDefined u q ∧ P.pow u q = P.pow u p * u ^ k := by
  subst e
  exact ⟨L.pow.shift_defined _ _ k h, L.pow.pow_add_int _ _ k (L.pow.ne_zero _ _ h)⟩

end OSR.Toolkit
