module

public import OSR.RubiExtension.Chapter03.Section03_04.AlignedQuadratic
import OSR.RubiExtension.Chapter03.Section03_04.RationalLogKernel

@[expose] public noncomputable section

/-! # Polynomial monomials and higher poles in the rational kernel -/

namespace OSR.RubiExtension.Logarithms

open OSR.FractionalPower

section Calculus

variable {K : Type} [NontriviallyNormedField K] [CharZero K]

/-- An affine integral power other than a simple pole has a rational primitive.
The regularity premise permits zero at a nonnegative integer order. -/
theorem affine_integer_primitive (e h x : K) (m : ℤ)
    (hx : e+h*x ≠ 0 ∨ 0 ≤ m) (hh : h*((m : K)+1) ≠ 0) :
    HasDerivAt (fun t => (e+h*t)^(m+1)/(h*((m : K)+1))) ((e+h*x)^m) x := by
  have hp := hasDerivAt_zpow (m+1) (e+h*x) (hx.imp_right (by omega))
  have h' := (hp.comp x (((hasDerivAt_id' x).const_mul h).const_add e)).div_const (h*((m : K)+1))
  apply h'.congr_deriv
  rw [add_sub_cancel_right, Int.cast_add, Int.cast_one]
  apply (div_eq_iff hh).2
  ring

private theorem affine_integer_log_parts (e h f g β x : K) (m : ℤ) (L U : K → K)
    (hx : e+h*x ≠ 0 ∨ 0 ≤ m) (hh : h*((m : K)+1) ≠ 0)
    (hL : HasDerivAt L (2*β*g*x/quadratic f g x) x)
    (hU : HasDerivAt U ((e+h*x)^(m+1)*x/quadratic f g x) x) :
    HasDerivAt (fun t => ((e+h*t)^(m+1)*L t-2*β*g*U t)/(h*((m : K)+1)))
      ((e+h*x)^m*L x) x := by
  have hP := affine_integer_primitive e h x m hx hh
  let V := fun t : K => (e+h*t)^(m+1)/(h*((m : K)+1))
  have hU' : HasDerivAt (fun t => 2*β*g*U t/(h*((m : K)+1)))
      (V x*(2*β*g*x/quadratic f g x)) x := by
    apply ((hU.const_mul (2*β*g)).div_const _).congr_deriv
    dsimp [V]; ring
  have he := rational_parts V _ hP hL hU'
  convert he using 1
  funext t
  dsimp [V]; ring

end Calculus

/-- Real rational parts step, without splitting or rescaling the source log. -/
theorem rubiExtension03_04AffinePowerLogParts_holds_real
    (a b c f g p e h x : ℝ) (m : ℤ) (hx : e+h*x ≠ 0 ∨ 0 ≤ m)
    (hh : h*((m : ℝ)+1) ≠ 0)
    (hD : PowerExtension.real.powDefined (quadratic f g x) p)
    (hW : 0 < logArgument PowerExtension.real c 1 f g p x)
    (U : ℝ → ℝ) (hU : HasDerivAt U ((e+h*x)^(m+1)*x/quadratic f g x) x) :
    let L := logFactor PowerExtension.real Real.log a b c 1 f g p
    HasDerivAt (fun t => ((e+h*t)^(m+1)*L t-2*b*p*g*U t)/(h*((m : ℝ)+1)))
      ((e+h*x)^m*L x) x := by
  dsimp only
  have dL := hasDerivAt_logFactor_real (a := a) (b := b) (d := 1) (by simpa using hD) hW
  have hp := affine_integer_log_parts e h f g (b*p) x m _ U hx hh (dL.congr_deriv (by ring)) hU
  convert hp using 1
  funext t; ring

/-- Complex rational parts step on the original power and log domains. -/
theorem rubiExtension03_04AffinePowerLogParts_holds_complex
    (a b c f g p e h x : ℂ) (m : ℤ) (hx : e+h*x ≠ 0 ∨ 0 ≤ m)
    (hh : h*((m : ℂ)+1) ≠ 0)
    (hD : PowerExtension.complex.powDefined (quadratic f g x) p)
    (hW : logArgument PowerExtension.complex c 1 f g p x ∈ Complex.slitPlane)
    (U : ℂ → ℂ) (hU : HasDerivAt U ((e+h*x)^(m+1)*x/quadratic f g x) x) :
    let L := logFactor PowerExtension.complex Complex.log a b c 1 f g p
    HasDerivAt (fun t => ((e+h*t)^(m+1)*L t-2*b*p*g*U t)/(h*((m : ℂ)+1)))
      ((e+h*x)^m*L x) x := by
  dsimp only
  have dL := hasDerivAt_logFactor_complex (a := a) (b := b) (d := 1) (by simpa using hD) hW
  have hp := affine_integer_log_parts e h f g (b*p) x m _ U hx hh (dL.congr_deriv (by ring)) hU
  convert hp using 1
  funext t; ring

end OSR.RubiExtension.Logarithms
