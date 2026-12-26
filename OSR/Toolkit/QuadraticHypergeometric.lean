module

public import OSR.HeadSemantics
public import OSR.Toolkit.Hypergeometric2F1
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import OSR.FractionalPower.WithExt
import OSR.Toolkit.Hypergeometric2F1Complex

@[expose] public section
noncomputable section

namespace OSR.Toolkit

open OSR OSR.FractionalPower Filter

/-- The quadratic argument uses the selected square root `k` of the discriminant.
The proof never splits a principal power of the quadratic into powers of its factors. -/
theorem hasDerivAt_quadratic_hypergeometric2F1 {E : HeadInterpretation ℂ}
    {a b c k p t : ℂ} (hk : k ≠ 0) (hsq : k ^ 2 = b ^ 2 - 4 * a * c)
    (hp : ¬IsNonpositiveInteger (p + 1))
    (hQ : (PowerExtension.complexWithHeads E).powDefined (a + b * t + c * t ^ 2) p)
    (hcut : 1 - (b + k + 2 * c * t) / (2 * k) ∈ Complex.slitPlane) :
    let z := fun x => (b + k + 2 * c * x) / (2 * k)
    let Q := fun x => a + b * x + c * x ^ 2
    HasDerivAt (fun x => -(Q x ^ (p + 1)) / (k * (p + 1) * (1 - z x) ^ (p + 1)) *
      hypergeometric2F1 (-p) (p + 1) (p + 2) (z x)) (Q t ^ p) t := by
  dsimp only
  let z := fun x => (b + k + 2 * c * x) / (2 * k)
  let Q := fun x => a + b * x + c * x ^ 2
  let B := fun x => 1 - z x
  change HasDerivAt (fun x => -(Q x ^ (p + 1)) / (k * (p + 1) * B x ^ (p + 1)) *
    hypergeometric2F1 (-p) (p + 1) (p + 2) (z x)) (Q t ^ p) t
  have K := PowerDerivativeLaws.complexWithHeads E
  have hQ0 : Q t ≠ 0 := K.ne_zero _ _ hQ
  have hB : B t ≠ 0 := Complex.slitPlane_ne_zero hcut
  have hp0 : p + 1 ≠ 0 := by simpa using not_isNonpositiveInteger_iff.mp hp 0
  have dz : HasDerivAt z (c / k) t := by
    have d := (((hasDerivAt_id' t).const_mul (2 * c)).const_add (b + k)).div_const (2 * k)
    convert d using 1
    ring
  have dB : HasDerivAt B (-(c / k)) t := dz.const_sub 1
  have dQ : HasDerivAt Q (b + 2 * c * t) t := by
    have d := (((hasDerivAt_id' t).const_mul b).const_add a).fun_add
      (((hasDerivAt_id' t).pow 2).const_mul c)
    convert d using 1
    ring
  have ratio : Q t * (c / k) / B t = -k * z t := by
    apply (div_eq_iff hB).2
    dsimp only [Q, B, z]
    field_simp
    linear_combination hsq
  have qd : b + 2 * c * t - k * z t = -k * B t := by
    dsimp only [B, z]
    field_simp
    ring
  let y := fun x => Q x ^ (p + 1) / B x ^ (p + 1)
  let R := -k * (Q t ^ p / B t ^ p)
  have hBP : B t ^ p ≠ 0 := fun h => hB ((Complex.cpow_eq_zero_iff _ _).mp h).1
  have hBP1 : B t ^ (p + 1) ≠ 0 := fun h => hB ((Complex.cpow_eq_zero_iff _ _).mp h).1
  have dy : HasDerivAt y ((p + 1) * R) t := by
    have d1 := K.hasDerivAt_comp_div (f := Q) (K.defined_of_eq_add_int 1 hQ (by simp : p + 1 = _)) dQ
    have d2 := dB.cpow_const (c := p + 1) hcut
    refine (d1.fun_div d2 hBP1).congr_deriv ?_
    change (((p + 1) * Q t ^ (p + 1) * (b + 2 * c * t) / Q t) * B t ^ (p + 1) -
      Q t ^ (p + 1) * ((p + 1) * B t ^ (p + 1 - 1) * -(c / k))) / (B t ^ (p + 1)) ^ 2 = _
    simp only [add_sub_cancel_right, Complex.cpow_add _ _ hQ0, Complex.cpow_add _ _ hB, Complex.cpow_one]
    calc
      _ = (p + 1) * (Q t ^ p / B t ^ p) * ((b + 2 * c * t + Q t * (c / k) / B t) / B t) := by
        field_simp [hB, hBP, hQ0, hk]
        ring
      _ = _ := by
        rw [ratio, neg_mul, ← sub_eq_add_neg, qd]
        dsimp only [R]
        field_simp
  have rel : y t * (c / k) = R * z t := by
    calc
      _ = (Q t ^ p / B t ^ p) * (Q t * (c / k) / B t) := by
        dsimp only [y]
        rw [Complex.cpow_add _ _ hQ0, Complex.cpow_add _ _ hB, Complex.cpow_one, Complex.cpow_one]
        field_simp
      _ = _ := by rw [ratio]; dsimp only [R]; ring
  have d := hasDerivAt_mul_hypergeometric2F1_complex (p := p) (z := z) (y := y) hp (.inl hcut) dy dz rel
  have d' := d.mul_const ((-k * (p + 1))⁻¹)
  refine (d'.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)).congr_deriv ?_
  · dsimp only
    rw [show p + 1 + 1 = p + 2 by ring,
      hypergeometric2F1_symm (a := -p) (b := p + 1) (c := p + 2) _ (Or.inl (by ring))]
    simp only [y,
      div_eq_mul_inv, mul_inv, neg_mul, inv_neg]
    ring
  · change (p + 1) * R * B t ^ p * (-k * (p + 1))⁻¹ = Q t ^ p
    dsimp only [R]
    field_simp

end OSR.Toolkit
