module

public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.QuadraticToolkit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.Deriv.Pow

@[expose] public section

/-! # Square substitution without splitting principal roots -/
namespace OSR.RubiExtension.Toolkit

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {K : Type} [RCLike K] {I : FieldInterpretation K} {P : PowerExtension I}

/-- Move the integer part of a nonintegral half-order into the rational
coefficient, keeping the square root of precisely the original base. -/
theorem half_order_numerator (L : InterpretationLaws I P) (j : ℤ) {u : K}
    (h : P.powDefined u (2⁻¹ + j)) :
    I.rootDefined u 2 ∧ I.root u 2 ≠ 0 ∧ P.pow u (2⁻¹ + j) = u ^ (j+1) / I.root u 2 := by
  have hu := L.pow.ne_zero _ _ h
  have hr := L.root_of_half u _ (j+1) h (by push_cast; ring)
  have hs := L.root_sq u hr
  have hn := L.root_ne_zero hr hu
  refine ⟨hr, hn, ?_⟩
  rw [L.pow.pow_add_int _ _ j hu, L.pow_half _ hu, zpow_add_one₀ hu, div_eq_mul_inv]
  calc
    I.root u 2 * u ^ j = (u ^ j * I.root u 2 ^ 2) * (I.root u 2)⁻¹ := by
      rw [pow_two, mul_assoc (u ^ j), mul_assoc (I.root u 2), mul_inv_cancel₀ hn, mul_one, mul_comm]
    _ = _ := by rw [hs]

/-- Odd integral monomial order gives the ordinary square substitution. -/
theorem square_pullback_odd (j : ℤ) {F : K → K} {s x : K}
    (h : HasDerivAt F ((x^2)^j*s) (x^2)) :
    HasDerivAt (fun t => (2 : K)⁻¹ * F (t^2)) (x^(2*j+1)*s) x := by
  have hx := (hasDerivAt_id x).fun_pow 2
  convert (h.comp x hx).const_mul ((2 : K)⁻¹) using 1
  · rfl
  · simp only [id_eq, Nat.cast_ofNat, show 2-1=1 by decide, pow_one, mul_one]
    by_cases h₀ : x = 0
    · subst x
      have hne : 2*j+1 ≠ 0 := by omega
      simp [zero_zpow _ hne]
    · rw [zpow_add_one₀ h₀, ← zpow_natCast, ← zpow_mul]
      field_simp
      exact mul_comm _ _

/-- Even integral monomial order uses the root on the pulled-back sheet;
`y` is the value of that root and may be signed or complex. -/
theorem square_pullback_even (j : ℤ) {F : K → K} {s x y : K}
    (hx : x ≠ 0) (hy : y ≠ 0)
    (h : HasDerivAt F ((x^2)^j*s/(x*y)) (x^2)) :
    HasDerivAt (fun t => (2 : K)⁻¹ * F (t^2)) (x^(2*j)*s/y) x := by
  have hd := (hasDerivAt_id x).fun_pow 2
  convert (h.comp x hd).const_mul ((2 : K)⁻¹) using 1
  · rfl
  · simp only [id_eq, Nat.cast_ofNat, show 2-1=1 by decide, pow_one, mul_one]
    rw [← zpow_natCast, ← zpow_mul]
    field_simp [hx, hy]
    exact mul_comm _ _

/-- Integer and half-integer orders give the coefficient and radical
separately, so normalization never multiplies radicals inside a principal
root. In the integral case the radical factor is exactly one. -/
inductive QuadraticOrder where
  | integral (j : ℤ)
  | half (j : ℤ)

def QuadraticOrder.value (n : QuadraticOrder) : K :=
  match n with
  | .integral j => j
  | .half j => 2⁻¹ + j

def QuadraticOrder.numerator (n : QuadraticOrder) (u : K) : K :=
  match n with
  | .integral j => u^j
  | .half j => u^(j+1)

def QuadraticOrder.radicand (n : QuadraticOrder) (u : K) : K :=
  match n with
  | .integral _ => 1
  | .half _ => u

noncomputable def QuadraticOrder.sheet (n : QuadraticOrder) (I : FieldInterpretation K) (u : K) : K :=
  match n with
  | .integral _ => 1
  | .half _ => I.root u 2

theorem QuadraticOrder.normalize (L : InterpretationLaws I P) (n : QuadraticOrder) (u : K)
    (h : P.powDefined u n.value) : n.sheet I u ≠ 0 ∧ (n.sheet I u)^2 = n.radicand u ∧
      P.pow u n.value = n.numerator u / n.sheet I u := by
  cases n with
  | integral j => simp [value, sheet, radicand, numerator, L.pow.pow_int]
  | half j =>
    obtain ⟨hr, hn, he⟩ := half_order_numerator L j h
    exact ⟨hn, L.root_sq u hr, he⟩

/-- Assembling the three lifted powers uses only products of their existing
roots. The product is a sheet of the radicand, not its principal root. -/
theorem normalize_three_quadratic_orders (L : InterpretationLaws I P) (p q r : QuadraticOrder)
    {u v w : K} (hu : P.powDefined u p.value) (hv : P.powDefined v q.value)
    (hw : P.powDefined w r.value) :
    let Y := p.sheet I u * q.sheet I v * r.sheet I w
    Y ≠ 0 ∧ Y^2 = p.radicand u * q.radicand v * r.radicand w ∧
    P.pow u p.value * P.pow v q.value * P.pow w r.value =
      (p.numerator u * q.numerator v * r.numerator w)/Y := by
  obtain ⟨h₀, h₁, h₂⟩ := p.normalize L u hu
  obtain ⟨h₃, h₄, h₅⟩ := q.normalize L v hv
  obtain ⟨h₆, h₇, h₈⟩ := r.normalize L w hw
  dsimp only
  refine ⟨mul_ne_zero (mul_ne_zero h₀ h₃) h₆, ?_, ?_⟩
  · rw [mul_pow, mul_pow, h₁, h₄, h₇]
  · rw [h₂, h₅, h₈, div_mul_div_comm, div_mul_div_comm]

/-- Differentiating a sheet identity gives the slope used by the Hermite
recurrence. Neither a choice of principal root of the product nor a sign
inequality is needed for this inference. -/
theorem hasDerivAt_of_sheet_square {Y Q : K → K} {x dY dQ : K}
    (hy : HasDerivAt Y dY x) (hq : HasDerivAt Q dQ x) (hY : Y x ≠ 0)
    (h : (fun t => Y t ^ 2) =ᶠ[𝓝 x] Q) : HasDerivAt Y (dQ / (2*Y x)) x := by
  have hh := ((hy.fun_pow 2).congr_of_eventuallyEq h.symm).unique hq
  simp only [Nat.cast_ofNat, show 2-1=1 by decide, pow_one] at hh
  refine hy.congr_deriv ?_
  exact (eq_div_iff (mul_ne_zero two_ne_zero hY)).mpr (by simpa only [mul_comm dY] using hh)

end OSR.RubiExtension.Toolkit
