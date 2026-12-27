module

public import OSR.FractionalPower.Semantics
import Mathlib.Tactic.Linter.Style
import OSR.Toolkit.LinearCombination

@[expose] public section

/-!
# Shift a half power on the magnitude, keeping the phase

For a base `u` with a defined power, write `r = |u|`. Then
`(u/r)^m r^(m+1/2) = u^m √r`, without asking for a square root of `u` itself.
-/

namespace OSR.Toolkit.MagnitudeHalfShift
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

abbrev mul := Expr.app2 .mul
abbrev add := Expr.app2 .add
abbrev v := Expr.var
abbrev i := Expr.int
abbrev inv (a : Expr) := Expr.pow a (.int (-1))
abbrev sqrt (a : Expr) := Expr.app2 .root a (i 2)

def shifted (base exponent radical rational : Expr) : Expr :=
  let magnitude := Expr.app1 .abs base
  mul (inv (mul (sqrt magnitude) radical))
    (mul (.pow (mul base (inv magnitude)) exponent)
      (mul (.pow magnitude (add exponent (mul (i 1) (inv (i 2))))) (inv rational)))

/-- Shift the exponent of the magnitude in a product with an unchanged weight. -/
def shiftedWithWeight (base exponent weight : Expr) : Expr :=
  let magnitude := Expr.app1 .abs base
  mul (inv (sqrt magnitude))
    (mul weight (mul (.pow (mul base (inv magnitude)) exponent)
      (.pow magnitude (add exponent (mul (i 1) (inv (i 2)))))))

def HalfShiftLaw {𝕜 : Type} [NontriviallyNormedField 𝕜]
    (I : FieldInterpretation 𝕜) (P : PowerExtension I) : Prop :=
  ∀ u m : 𝕜, P.powDefined u m →
    let r := I.fn .abs u
    I.fnDefined .abs u ∧ r ≠ 0 ∧ I.rootDefined r 2 ∧
      P.powDefined (u * r⁻¹) m ∧ P.powDefined r (m + 1 * 2⁻¹) ∧
        P.pow (u * r⁻¹) m * P.pow r (m + 1 * 2⁻¹) = P.pow u m * I.root r 2

theorem half_shift_real : HalfShiftLaw .real .real := by
  intro u m hm
  have h0 := InterpretationLaws.real.pow.ne_zero _ _ hm
  have hr := abs_pos.mpr h0
  have hDecomp : (PowerExtension.real.powDefined (u * |u|⁻¹) m) ∧
      (u * |u|⁻¹) ^ m * |u| ^ m = u ^ m := by
    rcases lt_or_gt_of_ne h0 with hneg | hpos
    · obtain ⟨-, j, rfl⟩ := hm.resolve_left hneg.not_gt
      have hw : u * |u|⁻¹ ≠ 0 := mul_ne_zero h0 (inv_ne_zero hr.ne')
      refine ⟨InterpretationLaws.real.pow.int_defined _ _ hw, ?_⟩
      rw [Real.rpow_intCast, Real.rpow_intCast, Real.rpow_intCast, ← mul_zpow]
      congr 1
      field_simp
    · rw [abs_of_pos hpos, mul_inv_cancel₀ h0, Real.one_rpow, one_mul]
      exact ⟨.inl zero_lt_one, rfl⟩
  refine ⟨trivial, hr.ne', InterpretationLaws.real.root_of_half |u| (2⁻¹) 1 (.inl hr) (by norm_num), hDecomp.1, .inl hr, ?_⟩
  show (u * |u|⁻¹) ^ m * |u| ^ (m + 1 * 2⁻¹) = u ^ m * Real.sqrt |u|
  rw [Real.rpow_add hr, ← mul_assoc, hDecomp.2, Real.sqrt_eq_rpow, one_mul, one_div]

theorem half_shift_complex : HalfShiftLaw .complex .complex := by
  intro u m hm
  let r := (‖u‖ : ℂ)
  have h0 := InterpretationLaws.complex.pow.ne_zero _ _ hm
  have hrR : 0 < ‖u‖ := norm_pos_iff.mpr h0
  have hr : r ≠ 0 := Complex.ofReal_ne_zero.mpr hrR.ne'
  let w := u * r⁻¹
  have hw : w ≠ 0 := mul_ne_zero h0 (inv_ne_zero hr)
  have hs : r ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (.inl (by simpa [r] using hrR))
  have hwD : PowerExtension.complex.powDefined w m := by
    rcases hm with hu | ⟨-, j, rfl⟩
    · refine .inl (Complex.mem_slitPlane_iff.mpr ?_)
      rcases Complex.mem_slitPlane_iff.mp hu with hre | him
      · exact .inl (by simpa [w, r, ← Complex.ofReal_inv, Complex.mul_re] using mul_pos hre (inv_pos.mpr hrR))
      · exact .inr (by simpa [w, r, ← Complex.ofReal_inv, Complex.mul_im] using mul_ne_zero him (inv_ne_zero hrR.ne'))
    · exact InterpretationLaws.complex.pow.int_defined _ _ hw
  have hrD := InterpretationLaws.complex.root_of_half r (2⁻¹) 1 (.inl hs) (by norm_num)
  refine ⟨trivial, hr, hrD, hwD, .inl hs, ?_⟩
  change w ^ m * r ^ (m + 1 * 2⁻¹) = u ^ m * FieldInterpretation.complex.root r 2
  rw [← InterpretationLaws.complex.pow_half r hr, Complex.cpow_add _ _ hr, ← mul_assoc, one_mul]
  congr 1
  have hwr : w*r = u := by dsimp [w]; field_simp
  have hlog : Complex.log u = Complex.log r + Complex.log w := by
    rw [← hwr, Complex.log_mul_ofReal ‖u‖ hrR w hw, Complex.ofReal_log hrR.le]
  rw [Complex.cpow_def_of_ne_zero hw, Complex.cpow_def_of_ne_zero hr, Complex.cpow_def_of_ne_zero h0, ← Complex.exp_add, hlog]
  congr 1
  ring

theorem combine {𝕜 : Type} [Field 𝕜] {s r k A B F : 𝕜}
    (hs : s ≠ 0) (h : A * B = F*s) :
    (s*r)⁻¹ * (A * (B*k⁻¹)) = F * (r*k)⁻¹ := by
  simp only [mul_inv_rev]
  calc
    _ = r⁻¹ * s⁻¹ * ((A*B)*k⁻¹) := by ring
    _ = F * (k⁻¹ * r⁻¹) := by rw [h]; field_simp

theorem combine_weight {𝕜 : Type} [Field 𝕜] {s A B F w : 𝕜} (hs : s ≠ 0) (h : A * B = F*s) :
    s⁻¹ * (w * (A * B)) = w * F := by
  rw [h]
  field_simp

end OSR.Toolkit.MagnitudeHalfShift
