module

public import OSR.RubiExtension.Chapter03.Section03_04.FirstOrderResonance
import Mathlib.Tactic.FieldSimp

@[expose] public noncomputable section

/-! # Splitting the two first-order poles of the reciprocal weight -/

namespace OSR.RubiExtension.Logarithms

open OSR.FractionalPower

private theorem split_reciprocal {K : Type} [NontriviallyNormedField K]
    {L U V : K → K} {f g x : K} (hf : f ≠ 0) (hx : x ≠ 0) (hQ : quadratic f g x ≠ 0)
    (hU : HasDerivAt U (L x/x) x) (hV : HasDerivAt V (x*L x/quadratic f g x) x) :
    HasDerivAt (fun t => (U t-g*V t)/f) (L x/(x*quadratic f g x)) x := by
  apply ((hU.sub (hV.const_mul g)).div_const f).congr_deriv
  field_simp
  unfold quadratic
  ring

/-- The reciprocal integer-order base over the reals. The first child has
no quadratic weight; the second has first monomial order and a simple
quadratic pole. -/
theorem rubiExtension03_04SplitReciprocalPole_holds_real
    (a b c d f g p x : ℝ) (hf : f ≠ 0) (hx : x ≠ 0) (hQ : quadratic f g x ≠ 0)
    (U V : ℝ → ℝ) :
    let L := logFactor PowerExtension.real Real.log a b c d f g p
    HasDerivAt U (L x/x) x → HasDerivAt V (x*L x/quadratic f g x) x →
    HasDerivAt (fun t => (U t-g*V t)/f) (L x/(x*quadratic f g x)) x :=
  split_reciprocal hf hx hQ

/-- The complex version takes the same written logarithm in both children,
without any change of its power or logarithm branch. -/
theorem rubiExtension03_04SplitReciprocalPole_holds_complex
    (a b c d f g p x : ℂ) (hf : f ≠ 0) (hx : x ≠ 0) (hQ : quadratic f g x ≠ 0)
    (U V : ℂ → ℂ) :
    let L := logFactor PowerExtension.complex Complex.log a b c d f g p
    HasDerivAt U (L x/x) x → HasDerivAt V (x*L x/quadratic f g x) x →
    HasDerivAt (fun t => (U t-g*V t)/f) (L x/(x*quadratic f g x)) x :=
  split_reciprocal hf hx hQ

end OSR.RubiExtension.Logarithms
