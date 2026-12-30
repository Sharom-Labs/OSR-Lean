module

public import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace OSR.Toolkit

/-- In a balanced product, the linear term cancels. No intercept or slope needs to be nonzero. -/
theorem balanced_affine_product {K : Type} [CommRing K] {a b d e : K}
    (h : b * d + a * e = 0) (x : K) :
    (a + d * x) * (b + e * x) = a * b + d * e * x ^ 2 := by
  linear_combination x * h

end OSR.Toolkit
