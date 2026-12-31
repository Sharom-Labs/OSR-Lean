module

public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.TypeStar

@[expose] public section

/-! # Fractional linear changes of the differential on a quartic radical -/
namespace OSR.RubiExtension.Toolkit

variable {K : Type*} [NontriviallyNormedField K]

/-- The slope of a fractional linear coordinate is its determinant divided
by the square of its denominator. -/
theorem hasDerivAt_fractional_linear {a b c d x : K} (hx : c*x+d ≠ 0) :
    HasDerivAt (fun t => (a*t+b)/(c*t+d)) ((a*d-b*c)/(c*x+d)^2) x := by
  have h (s v : K) : HasDerivAt (fun t => s*t+v) s x := by
    simpa only [id_eq, mul_one] using ((hasDerivAt_id x).const_mul s).add_const v
  refine ((h a b).fun_div (h c d) hx).congr_deriv ?_
  congr 1
  ring

/-- `Y` is the radical before changing coordinates. The new radical value is
`(c*x+d)^2 * Y`; lifting the rational coefficient uses no choice of square
root of the product. -/
theorem fractional_linear_radical_pullback {F : K → K} {a b c d x r Y : K}
    (hx : c*x+d ≠ 0) (hY : Y ≠ 0)
    (hF : HasDerivAt F (r/Y) ((a*x+b)/(c*x+d))) :
    HasDerivAt (fun t => F ((a*t+b)/(c*t+d)))
      ((a*d-b*c)*r/((c*x+d)^2*Y)) x := by
  refine (hF.comp x (hasDerivAt_fractional_linear hx)).congr_deriv ?_
  field_simp [hx, hY]

/-- The reciprocal chart at a finite quartic branch point. Its fourth-degree
coefficient vanishes exactly because the point is a root, so there is no
order-dependent divisor in the choice of chart. -/
theorem reciprocal_quartic_at_root [CharZero K] {a b c d e s v : K} (hv : v ≠ 0)
    (hs : a+b*s+c*s^2+d*s^3+e*s^4 = 0) :
    v^4*(a+b*(s+v⁻¹)+c*(s+v⁻¹)^2+d*(s+v⁻¹)^3+e*(s+v⁻¹)^4) =
      (b+2*c*s+3*d*s^2+4*e*s^3)*v^3 + (c+3*d*s+6*e*s^2)*v^2 +
        (d+4*e*s)*v + e := by
  field_simp [hv]
  linear_combination v^4 * hs

end OSR.RubiExtension.Toolkit
