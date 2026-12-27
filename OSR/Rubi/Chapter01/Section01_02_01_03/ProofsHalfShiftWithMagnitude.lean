module

public import OSR.Rubi.Chapter01.Section01_02_01_03.StatedRules001To024WithPowersOfLinearAndQuadratic
public import OSR.Rubi.Chapter01.Section01_02_01_03.StatedRules093To118WithPowersOfLinear
import Mathlib.Tactic.Linter.Style
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

/-!
# Move a half power to a square-root denominator without cutting the affine base

Replace `u` by its positive magnitude `r` in the half shift, keeping the phase power `(u/r)^m`.
Over ℝ the phase is a sign; over ℂ, division by a positive number preserves the principal argument.
-/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

namespace MagnitudeHalfShift

abbrev mul := Expr.app2 .mul
abbrev add := Expr.app2 .add
abbrev v := Expr.var
abbrev i := Expr.int
abbrev inv (a : Expr) := Expr.pow a (.int (-1))
abbrev sqrt (a : Expr) := Expr.app2 .root a (i 2)
def firstAffine := add (v "d") (mul (v "e") (v "x"))
def secondAffine := add (v "f") (mul (v "g") (v "x"))
def quadratic := add (add (v "a") (mul (v "b") (v "x"))) (mul (v "c") (.pow (v "x") (i 2)))

def shifted (base exponent radical rational : Expr) : Expr :=
  let magnitude := Expr.app1 .abs base
  mul (inv (mul (sqrt magnitude) radical))
    (mul (.pow (mul base (inv magnitude)) exponent)
      (mul (.pow magnitude (add exponent (mul (i 1) (inv (i 2))))) (inv rational)))

def source (rootOnQuadratic : Bool) : CalculusRule :=
  if rootOnQuadratic then rubi01_02_01_03Rule112LinearPowerOverProductOfLinearAndSqrtQuadraticRewriting
  else rubi01_02_01_03Rule024LinearPowerOverProductOfSqrtLinearAndQuadraticRewriting

def integrand (rootOnQuadratic : Bool) : Expr :=
  if rootOnQuadratic then shifted secondAffine (v "n") (sqrt quadratic) firstAffine
  else shifted firstAffine (v "m") (sqrt secondAffine) quadratic

def rewrite (rootOnQuadratic : Bool) : CalculusRule := { source rootOnQuadratic with
  conditions := []
  integrals := [("I1", integrand rootOnQuadratic)] }

private def HalfShiftLaw {𝕜 : Type} [NontriviallyNormedField 𝕜]
    (I : FieldInterpretation 𝕜) (P : PowerExtension I) : Prop :=
  ∀ u m : 𝕜, P.powDefined u m →
    let r := I.fn .abs u
    I.fnDefined .abs u ∧ r ≠ 0 ∧ I.rootDefined r 2 ∧
      P.powDefined (u * r⁻¹) m ∧ P.powDefined r (m + 1 * 2⁻¹) ∧
        P.pow (u * r⁻¹) m * P.pow r (m + 1 * 2⁻¹) = P.pow u m * I.root r 2

private theorem half_shift_real : HalfShiftLaw .real .real := by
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

private theorem half_shift_complex : HalfShiftLaw .complex .complex := by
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

private theorem combine {𝕜 : Type} [Field 𝕜] {s r k A B F : 𝕜}
    (hs : s ≠ 0) (h : A * B = F*s) :
    (s*r)⁻¹ * (A * (B*k⁻¹)) = F * (r*k)⁻¹ := by
  simp only [mul_inv_rev]
  calc
    _ = r⁻¹ * s⁻¹ * ((A*B)*k⁻¹) := by ring
    _ = F * (k⁻¹ * r⁻¹) := by rw [h]; field_simp

private theorem rewrite_holds {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I}
    (L : InterpretationLaws I P) (S : HalfShiftLaw I P) (wantQuadratic : Bool) :
    ReductionHoldsForAllExponents I P "x" (rewrite wantQuadratic).conditions (rewrite wantQuadratic).body
      (rewrite wantQuadratic).result (rewrite wantQuadratic).integrals := by
  cases wantQuadratic
  · refine L.same_integral (by decide) fun env _ x hF => ?_
    simp only [rewrite, source, ite_false, Bool.false_eq_true,
      rubi01_02_01_03Rule024LinearPowerOverProductOfSqrtLinearAndQuadraticRewriting,
      integrand, shifted, firstAffine, secondAffine, quadratic] at hF ⊢
    read_rule at hF ⊢
    obtain ⟨hA, hB, hden⟩ := hF
    obtain ⟨ha, ha0, hr, hw, hp, he⟩ := S _ _ hA
    have hs := L.root_ne_zero hr ha0
    have hb0 : I.root (env "f" + env "g" * x) 2 ≠ 0 := fun h => hden (by rw [h, zero_mul])
    have hc0 : env "a" + env "b" * x + env "c" * x ^ 2 ≠ 0 := fun h => hden (by rw [h, mul_zero])
    exact ⟨⟨⟨⟨⟨ha, hr⟩, hB⟩, mul_ne_zero hs hb0⟩,
      ⟨⟨⟨ha, ha0⟩, hw⟩, ⟨ha, hp⟩, hc0⟩⟩, combine hs he⟩
  · refine L.same_integral (by decide) fun env _ x hF => ?_
    simp only [rewrite, source, ite_true,
      rubi01_02_01_03Rule112LinearPowerOverProductOfLinearAndSqrtQuadraticRewriting,
      integrand, shifted, firstAffine, secondAffine, quadratic] at hF ⊢
    read_rule at hF ⊢
    obtain ⟨hA, hB, hden⟩ := hF
    obtain ⟨ha, ha0, hr, hw, hp, he⟩ := S _ _ hA
    have hs := L.root_ne_zero hr ha0
    have hb0 : I.root (env "a" + env "b" * x + env "c" * x ^ 2) 2 ≠ 0 :=
      fun h => hden (by rw [h, mul_zero])
    have hc0 : env "d" + env "e" * x ≠ 0 := fun h => hden (by rw [h, zero_mul])
    refine ⟨⟨⟨⟨⟨ha, hr⟩, hB⟩, mul_ne_zero hs hb0⟩,
      ⟨⟨⟨ha, ha0⟩, hw⟩, ⟨ha, hp⟩, hc0⟩⟩, ?_⟩
    rw [mul_comm (env "d" + env "e" * x) (I.root (env "a" + env "b" * x + env "c" * x ^ 2) 2)]
    exact combine hs he

end MagnitudeHalfShift

/-- Shift the half power of the magnitude, keeping the sign or phase power in the integrand. -/
def rubi01_02_01_03Rule024HalfShiftWithMagnitude : CalculusRule where
  id := "integration.rubi01_02_01_03Rule024HalfShiftWithMagnitude"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:100"
  shape := .antiderivRec; x := "x"
  body := rubi01_02_01_03Rule024LinearPowerOverProductOfSqrtLinearAndQuadraticRewriting.body
  result := .var "I1"
  integrals := [("I1", MagnitudeHalfShift.integrand false)]
  independent := rubi01_02_01_03Rule024LinearPowerOverProductOfSqrtLinearAndQuadraticRewriting.independent
  conditions := []
  priority := rubi01_02_01_03Rule024LinearPowerOverProductOfSqrtLinearAndQuadraticRewriting.priority
  description := "RUBI 1.2.1.3 #100: half shift with the magnitude of the affine base"
  provenance := rubi01_02_01_03Rule024LinearPowerOverProductOfSqrtLinearAndQuadraticRewriting.provenance

theorem rubi01_02_01_03Rule024HalfShiftWithMagnitude_holds_real :
    rubi01_02_01_03Rule024HalfShiftWithMagnitude.HoldsForAllExponents .real :=
  MagnitudeHalfShift.rewrite_holds InterpretationLaws.real MagnitudeHalfShift.half_shift_real false

example :
    let env : String → ℝ := fun k => if k = "d" then -1 else if k = "f" ∨ k = "a" ∨ k = "m" then 1 else 0
    TermIsDefined .real .real env rubi01_02_01_03Rule024HalfShiftWithMagnitude.body := by
  norm_num [rubi01_02_01_03Rule024HalfShiftWithMagnitude, rubi01_02_01_03Rule024LinearPowerOverProductOfSqrtLinearAndQuadraticRewriting, TermIsDefined, DefinedWithPowers, evalWithPowers, exprValue,
    FieldInterpretation.real, PowerExtension.real, Complex.mem_slitPlane_iff, Complex.cpow_def, intValue?_eq_some_iff, ComplexFunctions.sqrt]
  exact ⟨1, by norm_num⟩

theorem rubi01_02_01_03Rule024HalfShiftWithMagnitude_holds_complex :
    rubi01_02_01_03Rule024HalfShiftWithMagnitude.HoldsForAllExponents .complex :=
  MagnitudeHalfShift.rewrite_holds InterpretationLaws.complex MagnitudeHalfShift.half_shift_complex false

example :
    let env : String → ℂ := fun k => if k = "d" then -1 else if k = "f" ∨ k = "a" ∨ k = "m" then 1 else 0
    TermIsDefined .complex .complex env rubi01_02_01_03Rule024HalfShiftWithMagnitude.body := by
  norm_num [rubi01_02_01_03Rule024HalfShiftWithMagnitude, rubi01_02_01_03Rule024LinearPowerOverProductOfSqrtLinearAndQuadraticRewriting, TermIsDefined, DefinedWithPowers, evalWithPowers, exprValue,
    FieldInterpretation.complex, PowerExtension.complex, Complex.mem_slitPlane_iff, Complex.cpow_def, intValue?_eq_some_iff, ComplexFunctions.sqrt]
  exact ⟨1, by norm_num⟩


/-- Shift the half power of the magnitude, keeping the sign or phase power in the integrand. -/
def rubi01_02_01_03Rule112HalfShiftWithMagnitude : CalculusRule where
  id := "integration.rubi01_02_01_03Rule112HalfShiftWithMagnitude"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:173"
  shape := .antiderivRec; x := "x"
  body := rubi01_02_01_03Rule112LinearPowerOverProductOfLinearAndSqrtQuadraticRewriting.body
  result := .var "I1"
  integrals := [("I1", MagnitudeHalfShift.integrand true)]
  independent := rubi01_02_01_03Rule112LinearPowerOverProductOfLinearAndSqrtQuadraticRewriting.independent
  conditions := []
  priority := rubi01_02_01_03Rule112LinearPowerOverProductOfLinearAndSqrtQuadraticRewriting.priority
  description := "RUBI 1.2.1.3 #173: half shift with the magnitude of the affine base"
  provenance := rubi01_02_01_03Rule112LinearPowerOverProductOfLinearAndSqrtQuadraticRewriting.provenance

theorem rubi01_02_01_03Rule112HalfShiftWithMagnitude_holds_real :
    rubi01_02_01_03Rule112HalfShiftWithMagnitude.HoldsForAllExponents .real :=
  MagnitudeHalfShift.rewrite_holds InterpretationLaws.real MagnitudeHalfShift.half_shift_real true

example :
    let env : String → ℝ := fun k => if k = "f" then -1 else if k = "d" ∨ k = "a" ∨ k = "n" then 1 else 0
    TermIsDefined .real .real env rubi01_02_01_03Rule112HalfShiftWithMagnitude.body := by
  norm_num [rubi01_02_01_03Rule112HalfShiftWithMagnitude, rubi01_02_01_03Rule112LinearPowerOverProductOfLinearAndSqrtQuadraticRewriting, TermIsDefined, DefinedWithPowers, evalWithPowers, exprValue,
    FieldInterpretation.real, PowerExtension.real, Complex.mem_slitPlane_iff, Complex.cpow_def, intValue?_eq_some_iff, ComplexFunctions.sqrt]
  exact ⟨1, by norm_num⟩

theorem rubi01_02_01_03Rule112HalfShiftWithMagnitude_holds_complex :
    rubi01_02_01_03Rule112HalfShiftWithMagnitude.HoldsForAllExponents .complex :=
  MagnitudeHalfShift.rewrite_holds InterpretationLaws.complex MagnitudeHalfShift.half_shift_complex true

example :
    let env : String → ℂ := fun k => if k = "f" then -1 else if k = "d" ∨ k = "a" ∨ k = "n" then 1 else 0
    TermIsDefined .complex .complex env rubi01_02_01_03Rule112HalfShiftWithMagnitude.body := by
  norm_num [rubi01_02_01_03Rule112HalfShiftWithMagnitude, rubi01_02_01_03Rule112LinearPowerOverProductOfLinearAndSqrtQuadraticRewriting, TermIsDefined, DefinedWithPowers, evalWithPowers, exprValue,
    FieldInterpretation.complex, PowerExtension.complex, Complex.mem_slitPlane_iff, Complex.cpow_def, intValue?_eq_some_iff, ComplexFunctions.sqrt]
  exact ⟨1, by norm_num⟩

end OSR.Rubi
