module

public import Mathlib.Algebra.Field.Defs
import Mathlib.Tactic.Ring.RingNF

@[expose] public section

/-! # Degree balance for powers of binomials and trinomials -/

namespace OSR.Toolkit.BinomialPowerDegree

/-- Adding the logarithmic derivative contribution of each factor to its degree defect
leaves its designated degree times the exponent. -/
theorem degree_balance {𝕜 : Type} [Field 𝕜] {a d e bx cx N N2 xN m q p : 𝕜}
    (B0 : d+e*xN ≠ 0) (C0 : a+bx+cx ≠ 0) :
    1 + m + (q*(e*(N*xN))*(d+e*xN)⁻¹ + p*(N*bx+N2*cx)*(a+bx+cx)⁻¹) +
      (N*q*d*(d+e*xN)⁻¹ + p*(N2*a+(N2-N)*bx)*(a+bx+cx)⁻¹) = m+N*q+N2*p+1 := by
  calc
    _ = 1+m + N*q*((d+e*xN)*(d+e*xN)⁻¹) + N2*p*((a+bx+cx)*(a+bx+cx)⁻¹) := by ring
    _ = _ := by simp [B0, C0]; ring

end OSR.Toolkit.BinomialPowerDegree
