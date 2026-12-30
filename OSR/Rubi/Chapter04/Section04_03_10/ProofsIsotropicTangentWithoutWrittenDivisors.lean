module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_03_10.StatedRules005To028
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Int
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.String
import Mathlib.Tactic.TypeStar
import OSR.Rubi.Chapter04.Section04_03_10.ProofsRules009To014WithPowersOfLinearAndLinearInTan
import OSR.Toolkit.WeightedDegreeReductions

@[expose] public section
noncomputable section

/-! Isotropic affine-tangent denominators can be removed by a double-angle identity. -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

private theorem isotropic_reciprocal_double_angle {K : Type*} [Field K] [CharZero K]
    {a b S C T U V : K} (hc : C ≠ 0) (ht : T = S / C) (h : a ^ 2 + b ^ 2 = 0)
    (hD : a + b * T ≠ 0) (hsc : S ^ 2 + C ^ 2 = 1) (hu : U = 1 - 2 * S ^ 2)
    (hv : V = 2 * S * C) :
    (2*a)⁻¹ * (1 + U) + (2*b)⁻¹ * V = (a + b*T)⁻¹ := by
  have ha : a ≠ 0 := by
    intro h0
    have h1 : b = 0 := by simpa [h0] using h
    simp [h0, h1] at hD
  have hb : b ≠ 0 := by
    intro h0
    exact ha (by simpa [h0] using h)
  rw [← one_div (a + b * T)]
  apply (eq_div_iff hD).2
  rw [hu, hv, ht, show 1 + (1 - 2 * S ^ 2) = 2 * C ^ 2 by linear_combination -2 * hsc]
  field_simp
  linear_combination a*b * hsc + S*C * h

/-- Keep the reciprocal affine weight inside two residual integrals. -/
def isotropicDoubleAngleReduction (r : CalculusRule) (R : Expr) : CalculusRule :=
  let u := .app2 .mul (.int 2) (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))
  let k (s : String) := Expr.pow (.app2 .mul (.int 2) (.var s)) (.int (-1))
  { r with
    id := r.id ++ "WithoutWrittenDivisors"
    result := .app2 .add (.app2 .mul (k "a") (.var "I1")) (.app2 .mul (k "b") (.var "I2"))
    integrals := [("I1", .app2 .mul (.app2 .add (.int 1) (.app1 .cos u)) (.pow R (.int (-1)))),
      ("I2", .app2 .mul (.app1 .sin u) (.pow R (.int (-1))))] }

local macro "angle_values" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" l:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp (config := {decide := true}) only [$ts,*, Toolkit.sumExpression, Toolkit.productExpression,
    powerExpression, variableExpression, integerExpression, AllConditionsHold, ConditionHolds, AllIntegrandsDefined,
    TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, not_lt_of_ge, one_mul, List.lookup,
    List.map_cons, List.map_nil] $[$l]?)

section
variable {K : Type} [NontriviallyNormedField K] [CharZero K] {I : FieldInterpretation K} {P : PowerExtension I}

def rubi04_03_10Rule009OneOverProductOfLinearSquaredAndLinearInTanReductionWithoutWrittenDivisors : CalculusRule := isotropicDoubleAngleReduction rubi04_03_10Rule009OneOverProductOfLinearSquaredAndLinearInTanReduction (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2))

private theorem rubi04_03_10Rule009OneOverProductOfLinearSquaredAndLinearInTanReductionWithoutWrittenDivisors_holds_of_laws (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_10Rule009OneOverProductOfLinearSquaredAndLinearInTanReductionWithoutWrittenDivisors.conditions rubi04_03_10Rule009OneOverProductOfLinearSquaredAndLinearInTanReductionWithoutWrittenDivisors.body rubi04_03_10Rule009OneOverProductOfLinearSquaredAndLinearInTanReductionWithoutWrittenDivisors.result rubi04_03_10Rule009OneOverProductOfLinearSquaredAndLinearInTanReductionWithoutWrittenDivisors.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  angle_values [rubi04_03_10Rule009OneOverProductOfLinearSquaredAndLinearInTanReductionWithoutWrittenDivisors, isotropicDoubleAngleReduction, rubi04_03_10Rule009OneOverProductOfLinearSquaredAndLinearInTanReduction] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" + env "d" * x = R, env "e" + env "f" * x = u at *
  have ha : a ≠ 0 := by
    intro h0
    have h1 : b = 0 := by simpa [h0] using hc
    simp [h0, h1] at hF
  have hb : b ≠ 0 := by
    intro h0
    exact ha (by simpa [h0] using hc)
  refine ⟨⟨left_ne_zero_of_mul hF.2, left_ne_zero_of_mul hF.2⟩,
    ⟨mul_ne_zero two_ne_zero ha, mul_ne_zero two_ne_zero hb⟩, ?_⟩
  have H := isotropic_reciprocal_double_angle (L.fn.tan_ne _ hF.1) (by simpa [div_eq_mul_inv] using L.fn.tan_eq u) hc
    (right_ne_zero_of_mul hF.2) (L.fn.sq u) (L.fn.cos_two u) (L.fn.sin_two u)
  rw [mul_inv_rev (R ^ 2) (a + b * I.tan u), ← H, mul_inv_rev (2 : K) a]
  ring

theorem rubi04_03_10Rule009OneOverProductOfLinearSquaredAndLinearInTanReductionWithoutWrittenDivisors_holds_complex : rubi04_03_10Rule009OneOverProductOfLinearSquaredAndLinearInTanReductionWithoutWrittenDivisors.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) (rubi04_03_10Rule009OneOverProductOfLinearSquaredAndLinearInTanReductionWithoutWrittenDivisors_holds_of_laws InterpretationLaws.complex)

def rubi04_03_10Rule012OneOverProductOfLinearAndLinearInTanReductionWithoutWrittenDivisors : CalculusRule := isotropicDoubleAngleReduction rubi04_03_10Rule012OneOverProductOfLinearAndLinearInTanReduction (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))

private theorem rubi04_03_10Rule012OneOverProductOfLinearAndLinearInTanReductionWithoutWrittenDivisors_holds_of_laws (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_10Rule012OneOverProductOfLinearAndLinearInTanReductionWithoutWrittenDivisors.conditions rubi04_03_10Rule012OneOverProductOfLinearAndLinearInTanReductionWithoutWrittenDivisors.body rubi04_03_10Rule012OneOverProductOfLinearAndLinearInTanReductionWithoutWrittenDivisors.result rubi04_03_10Rule012OneOverProductOfLinearAndLinearInTanReductionWithoutWrittenDivisors.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  angle_values [rubi04_03_10Rule012OneOverProductOfLinearAndLinearInTanReductionWithoutWrittenDivisors, isotropicDoubleAngleReduction, rubi04_03_10Rule012OneOverProductOfLinearAndLinearInTanReduction] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" + env "d" * x = R, env "e" + env "f" * x = u at *
  have ha : a ≠ 0 := by
    intro h0
    have h1 : b = 0 := by simpa [h0] using hc
    simp [h0, h1] at hF
  have hb : b ≠ 0 := by
    intro h0
    exact ha (by simpa [h0] using hc)
  refine ⟨⟨left_ne_zero_of_mul hF.2, left_ne_zero_of_mul hF.2⟩,
    ⟨mul_ne_zero two_ne_zero ha, mul_ne_zero two_ne_zero hb⟩, ?_⟩
  have H := isotropic_reciprocal_double_angle (L.fn.tan_ne _ hF.1) (by simpa [div_eq_mul_inv] using L.fn.tan_eq u) hc
    (right_ne_zero_of_mul hF.2) (L.fn.sq u) (L.fn.cos_two u) (L.fn.sin_two u)
  rw [mul_inv_rev R (a + b * I.tan u), ← H, mul_inv_rev (2 : K) a]
  ring

theorem rubi04_03_10Rule012OneOverProductOfLinearAndLinearInTanReductionWithoutWrittenDivisors_holds_complex : rubi04_03_10Rule012OneOverProductOfLinearAndLinearInTanReductionWithoutWrittenDivisors.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) (rubi04_03_10Rule012OneOverProductOfLinearAndLinearInTanReductionWithoutWrittenDivisors_holds_of_laws InterpretationLaws.complex)

end

def rubi04_03_10Rule009OneOverProductOfLinearSquaredAndLinearInTanReductionAsPrinted : CalculusRule := { rubi04_03_10Rule009OneOverProductOfLinearSquaredAndLinearInTanReduction with id := rubi04_03_10Rule009OneOverProductOfLinearSquaredAndLinearInTanReduction.id ++ "AsPrinted" }

/-- With `a=c=1`, `b=i`, and `d=e=f=x=0`, the source equals 1 while the displayed result divides by zero. -/
theorem rubi04_03_10Rule009OneOverProductOfLinearSquaredAndLinearInTanReductionAsPrinted_not_holds_complex : ¬ rubi04_03_10Rule009OneOverProductOfLinearSquaredAndLinearInTanReductionAsPrinted.HoldsForAllExponents .complex := by
  intro h
  refine not_holdsOnDomain_of_reduction_result_undefined (r := rubi04_03_10Rule009OneOverProductOfLinearSquaredAndLinearInTanReductionAsPrinted) rfl (by decide)
    Section04_03_10.sampleWithBImaginaryUnit 0 ?_ ?_ ?_ h
  · intro c hc
    simp only [rubi04_03_10Rule009OneOverProductOfLinearSquaredAndLinearInTanReductionAsPrinted, rubi04_03_10Rule009OneOverProductOfLinearSquaredAndLinearInTanReduction, List.mem_singleton] at hc
    subst c
    complex_defined [Toolkit.sumExpression, Toolkit.productExpression, powerExpression, variableExpression,
      integerExpression, Section04_03_10.sampleWithBImaginaryUnit, Complex.I_sq]
  · refine .of_forall fun v => ?_
    complex_defined [rubi04_03_10Rule009OneOverProductOfLinearSquaredAndLinearInTanReductionAsPrinted, rubi04_03_10Rule009OneOverProductOfLinearSquaredAndLinearInTanReduction, Toolkit.sumExpression, Toolkit.productExpression,
      powerExpression, variableExpression, integerExpression, Section04_03_10.sampleWithBImaginaryUnit,
      Complex.tan, Complex.mem_slitPlane_iff]
  · intro Φ
    complex_defined [rubi04_03_10Rule009OneOverProductOfLinearSquaredAndLinearInTanReductionAsPrinted, rubi04_03_10Rule009OneOverProductOfLinearSquaredAndLinearInTanReduction, Toolkit.sumExpression, Toolkit.productExpression,
      powerExpression, variableExpression, integerExpression, Section04_03_10.sampleWithBImaginaryUnit,
      Complex.tan, Complex.mem_slitPlane_iff]

def rubi04_03_10Rule012OneOverProductOfLinearAndLinearInTanReductionAsPrinted : CalculusRule := { rubi04_03_10Rule012OneOverProductOfLinearAndLinearInTanReduction with id := rubi04_03_10Rule012OneOverProductOfLinearAndLinearInTanReduction.id ++ "AsPrinted" }

/-- With `a=c=1`, `b=i`, and `d=e=f=x=0`, the source equals 1 while the displayed result divides by zero. -/
theorem rubi04_03_10Rule012OneOverProductOfLinearAndLinearInTanReductionAsPrinted_not_holds_complex : ¬ rubi04_03_10Rule012OneOverProductOfLinearAndLinearInTanReductionAsPrinted.HoldsForAllExponents .complex := by
  intro h
  refine not_holdsOnDomain_of_reduction_result_undefined (r := rubi04_03_10Rule012OneOverProductOfLinearAndLinearInTanReductionAsPrinted) rfl (by decide)
    Section04_03_10.sampleWithBImaginaryUnit 0 ?_ ?_ ?_ h
  · intro c hc
    simp only [rubi04_03_10Rule012OneOverProductOfLinearAndLinearInTanReductionAsPrinted, rubi04_03_10Rule012OneOverProductOfLinearAndLinearInTanReduction, List.mem_singleton] at hc
    subst c
    complex_defined [Toolkit.sumExpression, Toolkit.productExpression, powerExpression, variableExpression,
      integerExpression, Section04_03_10.sampleWithBImaginaryUnit, Complex.I_sq]
  · refine .of_forall fun v => ?_
    complex_defined [rubi04_03_10Rule012OneOverProductOfLinearAndLinearInTanReductionAsPrinted, rubi04_03_10Rule012OneOverProductOfLinearAndLinearInTanReduction, Toolkit.sumExpression, Toolkit.productExpression,
      powerExpression, variableExpression, integerExpression, Section04_03_10.sampleWithBImaginaryUnit,
      Complex.tan, Complex.mem_slitPlane_iff]
  · intro Φ
    complex_defined [rubi04_03_10Rule012OneOverProductOfLinearAndLinearInTanReductionAsPrinted, rubi04_03_10Rule012OneOverProductOfLinearAndLinearInTanReduction, Toolkit.sumExpression, Toolkit.productExpression,
      powerExpression, variableExpression, integerExpression, Section04_03_10.sampleWithBImaginaryUnit,
      Complex.tan, Complex.mem_slitPlane_iff]

end OSR.Rubi
