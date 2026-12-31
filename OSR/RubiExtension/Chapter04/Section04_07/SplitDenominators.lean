module

public import OSR.RubiExtension.Chapter04.Section04_07.AnglePairs
public import OSR.RubiExtension.Chapter04.Section04_07.PartialFractionCoefficients
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section

/-! # Two different poles of one speed: all partial fractions at once

`Sin[a+b*x]^(-r)*Sin[c+b*x]^(-s)` and its two relatives with cosines, as `r+s` integrals with one pole
each. A term with a pole of order `j` has the derivative of its denominator as a factor, up to
sign and the factor `b`, if `r+s-j` is odd, and no other factor if it is even. -/

namespace OSR.RubiExtension.SplitDenominators

open Finset PartialFractions

section Field
variable {K : Type} [Field K]

/-- What stands before the integral with the pole of order `j` in the denominator of order `r`.
`π` is the inverse of the sine or cosine of the angle between the two, `ρ` their cotangent. -/
def poleCoefficient (π ρ : K) (r s j : ℕ) : K := π^s * coefficient 1 ρ s (r-j)

/-- The integrand with one pole: `U*X^Mod[r+s-j,2]*S^(-j)`. -/
def poleIntegrand (U S X : K) (r s j : ℕ) : K := U * X^((r+s-j)%2) * S^(-(j : ℤ))

private theorem expansion_as_poles (q π S T X Y U : K) (r s : ℕ) :
    U * expansion 1 q π S⁻¹ T⁻¹ X Y r s =
      ∑ j ∈ Icc 1 r, poleCoefficient (-π) (q*π) r s j * poleIntegrand U S X r s j +
      ∑ j ∈ Icc 1 s, poleCoefficient π (-(q*π)) s r j * poleIntegrand U T Y s r j := by
  have half (κ' ρ S X : K) (r s : ℕ) : U*(κ'^s*poleSum 1 ρ S⁻¹ X r s) =
      ∑ j ∈ Icc 1 r, poleCoefficient κ' ρ r s j * poleIntegrand U S X r s j := by
    rw [poleSum, mul_sum, mul_sum]
    refine sum_bij' (fun n _ => r-n) (fun j _ => r-j) ?_ ?_ ?_ ?_ ?_
    · intro n hn; rw [mem_range] at hn; rw [mem_Icc]; omega
    · intro j hj; rw [mem_Icc] at hj; rw [mem_range]; omega
    · intro n hn; rw [mem_range] at hn; omega
    · intro j hj; rw [mem_Icc] at hj; omega
    · intro n hn
      rw [mem_range] at hn
      rw [poleCoefficient, poleIntegrand, show r-(r-n) = n by omega, show r+s-(r-n) = s+n by omega,
        zpow_neg, zpow_natCast, inv_pow]
      ring
  rw [expansion, mul_add, half, half]

end Field

section Derivative
variable {K : Type} [NontriviallyNormedField K]

/-- `S`, `T` are the two denominators and `X`, `Y` the factors of the odd terms; `p`, `ρ` come
from the angle between them. `U` is a further factor of the integrand. -/
def Splits (S T X Y U : K → K) (p ρ : K) : Prop :=
  ∀ (x : K) (r s : ℕ) (F G : ℕ → K → K), 0 < r → 0 < s → S x ≠ 0 → T x ≠ 0 →
    (∀ j ∈ Icc 1 r, HasDerivAt (F j) (poleIntegrand (U x) (S x) (X x) r s j) x) →
    (∀ j ∈ Icc 1 s, HasDerivAt (G j) (poleIntegrand (U x) (T x) (Y x) s r j) x) →
    HasDerivAt (fun t => ∑ j ∈ Icc 1 r, poleCoefficient (-p⁻¹) ρ r s j * F j t +
      ∑ j ∈ Icc 1 s, poleCoefficient p⁻¹ (-ρ) s r j * G j t)
      (U x * S x ^ (-(r : ℤ)) * T x ^ (-(s : ℤ))) x

private theorem splits_of_relations {S T X Y U : K → K} {p q : K}
    (h : ∀ x, S x ≠ 0 → T x ≠ 0 → Relations 1 q p⁻¹ (S x)⁻¹ (T x)⁻¹ (X x) (Y x)) :
    Splits S T X Y U p (q*p⁻¹) := by
  intro x r s F G hr _ hS hT hF hG
  have e := expansion_as_poles q p⁻¹ (S x) (T x) (X x) (Y x) (U x) r s
  rw [expansion_eq (h x hS hT) r s (by omega)] at e
  refine ((HasDerivAt.fun_sum fun j hj => (hF j hj).const_mul _).fun_add
    (HasDerivAt.fun_sum fun j hj => (hG j hj).const_mul _)).congr_deriv ?_
  rw [← e, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, inv_pow, inv_pow, mul_assoc]

/-- Two denominators `S = q*T+p*Y`, `T = q*S-p*X` with `S^2+T^2-2*q*S*T = p^2`. -/
private theorem relations_of {S T X Y p q : K} (hS : S ≠ 0) (hT : T ≠ 0) (hp : p ≠ 0)
    (hq : q^2+p^2 = 1) (h1 : S = q*T+p*Y) (h2 : T = q*S-p*X) (h : S^2+T^2-2*q*S*T = p^2) :
    Relations 1 q p⁻¹ S⁻¹ T⁻¹ X Y where
  unit := by field_simp; linear_combination -hq
  both := by field_simp; linear_combination -h
  left := by field_simp; linear_combination -h + S*h1
  right := by field_simp; linear_combination -h + T*h2
  one := by
    have e : p*(Y*S-X*T) = p*p := by linear_combination h - S*h1 - T*h2
    have e' := mul_left_cancel₀ hp e
    field_simp
    linear_combination -e'

variable (P : AnglePair K)

/-- `Int[u*Sin[a+b*x]^(-r)*Sin[c+b*x]^(-s),x]`. -/
def SinesStatement (P : AnglePair K) : Prop :=
  ∀ (a b c : K) (U : K → K), P.S (a-c) ≠ 0 →
    Splits (fun x => P.S (a+b*x)) (fun x => P.S (c+b*x)) (fun x => P.C (a+b*x)) (fun x => P.C (c+b*x)) U
      (P.S (a-c)) (P.C (a-c) * (P.S (a-c))⁻¹)

/-- `Int[u*Cos[a+b*x]^(-r)*Cos[c+b*x]^(-s),x]`. -/
def CosinesStatement (P : AnglePair K) : Prop :=
  ∀ (a b c : K) (U : K → K), P.S (a-c) ≠ 0 →
    Splits (fun x => P.C (a+b*x)) (fun x => P.C (c+b*x)) (fun x => -P.S (a+b*x)) (fun x => -P.S (c+b*x)) U
      (P.S (a-c)) (P.C (a-c) * (P.S (a-c))⁻¹)

/-- `Int[u*Sin[a+b*x]^(-r)*Cos[c+b*x]^(-s),x]`. -/
def SineCosineStatement (P : AnglePair K) : Prop :=
  ∀ (a b c : K) (U : K → K), P.C (a-c) ≠ 0 →
    Splits (fun x => P.S (a+b*x)) (fun x => P.C (c+b*x)) (fun x => P.C (a+b*x)) (fun x => -P.S (c+b*x)) U
      (-P.C (a-c)) (P.S (a-c) * (-P.C (a-c))⁻¹)

private theorem sines_hold (hk : P.k = 1) : SinesStatement P := by
  intro a b c U hp
  refine splits_of_relations fun x hS hT => ?_
  have e : a-c = (a+b*x)-(c+b*x) := by ring
  rw [e] at hp ⊢
  have hu := P.unit (a+b*x); have hv := P.unit (c+b*x)
  refine relations_of hS hT hp ?_ ?_ ?_ ?_ <;> simp only [P.ssub, P.csub, hk] at * 
  · linear_combination (P.C (c+b*x)^2+P.S (c+b*x)^2)*hu + hv
  · linear_combination -P.S (a+b*x)*hv
  · linear_combination -P.S (c+b*x)*hu
  · linear_combination P.S (a+b*x)^2*hv*(-1) + P.S (c+b*x)^2*hu*(-1)

private theorem cosines_hold (hk : P.k = 1) : CosinesStatement P := by
  intro a b c U hp
  refine splits_of_relations fun x hS hT => ?_
  have e : a-c = (a+b*x)-(c+b*x) := by ring
  rw [e] at hp ⊢
  have hu := P.unit (a+b*x); have hv := P.unit (c+b*x)
  refine relations_of hS hT hp ?_ ?_ ?_ ?_ <;> simp only [P.ssub, P.csub, hk] at *
  · linear_combination (P.C (c+b*x)^2+P.S (c+b*x)^2)*hu + hv
  · linear_combination -P.C (a+b*x)*hv
  · linear_combination -P.C (c+b*x)*hu
  · linear_combination P.C (a+b*x)^2*hv*(-1) + P.C (c+b*x)^2*hu*(-1)

private theorem sine_cosine_hold (hk : P.k = 1) : SineCosineStatement P := by
  intro a b c U hp
  refine splits_of_relations fun x hS hT => ?_
  have e : a-c = (a+b*x)-(c+b*x) := by ring
  rw [e] at hp ⊢
  have hu := P.unit (a+b*x); have hv := P.unit (c+b*x)
  refine relations_of hS hT (neg_ne_zero.2 hp) ?_ ?_ ?_ ?_ <;> simp only [P.ssub, P.csub, hk] at *
  · linear_combination (P.C (c+b*x)^2+P.S (c+b*x)^2)*hu + hv
  · linear_combination -P.S (a+b*x)*hv
  · linear_combination -P.C (c+b*x)*hu
  · linear_combination P.S (a+b*x)^2*hv*(-1) + P.C (c+b*x)^2*hu*(-1)

end Derivative

theorem sines_holds_real : SinesStatement circularReal := sines_hold _ rfl
theorem sines_holds_complex : SinesStatement circularComplex := sines_hold _ rfl
theorem cosines_holds_real : CosinesStatement circularReal := cosines_hold _ rfl
theorem cosines_holds_complex : CosinesStatement circularComplex := cosines_hold _ rfl
theorem sine_cosine_holds_real : SineCosineStatement circularReal := sine_cosine_hold _ rfl
theorem sine_cosine_holds_complex : SineCosineStatement circularComplex := sine_cosine_hold _ rfl

end OSR.RubiExtension.SplitDenominators
