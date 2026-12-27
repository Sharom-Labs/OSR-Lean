module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Semantics
public import OSR.Rubi.Chapter01.Section01_02_01_03.StatedRules001To024WithPowersOfLinearAndQuadratic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.AffineSubstitution
import OSR.Toolkit.ConstantFactor
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-!
# Normalize the first affine power without taking a square root

Use `y = d + e x` directly. The other two powered bases retain their values under the
inverse coordinate `(y - d)/e`, including at points where the original power of `d + e x`
is defined but its square root is not.
-/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

namespace TwoAffinesAndQuadraticInAffineCoordinate

abbrev v := Expr.var
abbrev add := Expr.app2 .add
abbrev mul := Expr.app2 .mul
abbrev slopeInv := Expr.pow (v "e") (.int (-1))
abbrev inverse := mul (add (v "x") (mul (.int (-1)) (v "d"))) slopeInv
abbrev affine (a b : String) (x : Expr) := add (v a) (mul (v b) x)
abbrev quadratic (x : Expr) := add (affine "a" "b" x) (mul (v "c") (.pow x (.int 2)))

def residual : Expr :=
  mul (mul (.pow (v "x") (v "m")) (.pow (affine "f" "g" inverse) (v "n"))) (.pow (quadratic inverse) (v "p"))

end TwoAffinesAndQuadraticInAffineCoordinate

open TwoAffinesAndQuadraticInAffineCoordinate

/-- The affine coordinate works for every exponent at every point where the integrand has a value. -/
def rubi01_02_01_03Rule012TwoLinearPowersTimesQuadraticPowerSubstitutionAffineCoordinate : CalculusRule where
  id := "integration.rubi01_02_01_03Rule012TwoLinearPowersTimesQuadraticPowerSubstitutionAffineCoordinate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:88"
  shape := .antiderivSubst; x := "x"
  body := rubi01_02_01_03Rule012TwoLinearPowersTimesQuadraticPowerSubstitution.body
  result := mul (mul (.int 1) slopeInv) (v "I1")
  integrals := [("I1", residual)]
  substs := [("I1", affine "d" "e" (v "x"))]
  independent := rubi01_02_01_03Rule012TwoLinearPowersTimesQuadraticPowerSubstitution.independent
  conditions := [.ne (.var "e") (.int 0)]
  priority := rubi01_02_01_03Rule012TwoLinearPowersTimesQuadraticPowerSubstitution.priority
  description := "RUBI 1.2.1.3 #88: affine coordinate without a square-root branch"
  provenance := rubi01_02_01_03Rule012TwoLinearPowersTimesQuadraticPowerSubstitution.provenance

private theorem affine_coordinate_holds {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
    (L : InterpretationLaws I P) :
    let r := rubi01_02_01_03Rule012TwoLinearPowersTimesQuadraticPowerSubstitutionAffineCoordinate
    SubstitutionHoldsForAllExponents I P "x" r.conditions r.body r.result r.integrals r.substs := by
  refine substitutionHoldsForAllExponents_affine L.pow "d" "e" ?_ ?_
  · intro env hc
    have he := hc (.ne (.var "e") (.int 0)) (by simp [rubi01_02_01_03Rule012TwoLinearPowersTimesQuadraticPowerSubstitutionAffineCoordinate])
    simpa [ConditionHoldsWithPowers, evalWithPowers] using he.2.2
  · intro env _ he t hF
    simp only [rubi01_02_01_03Rule012TwoLinearPowersTimesQuadraticPowerSubstitutionAffineCoordinate,
      rubi01_02_01_03Rule012TwoLinearPowersTimesQuadraticPowerSubstitution, TwoAffinesAndQuadraticInAffineCoordinate.residual, mul, add, v, affine, inverse, slopeInv, quadratic] at hF ⊢
    simp only [DefinedWithPowers, evalWithPowers, DefinedArgumentsWithPowers, Function.update_self,
      Function.update_of_ne, String.reduceEq, Expr.closed, Bool.and_false, Bool.false_and, Bool.false_eq_true,
      not_false_eq_true, true_and, false_and, false_or, L.pow.pow_neg_one,
      Int.cast_ofNat, Int.cast_neg, Int.cast_one] at hF ⊢
    have hback : env "e" * t * (env "e")⁻¹ = t := by field_simp
    simp [Function.update_of_ne] at hF ⊢
    simpa [hback, he] using hF

theorem rubi01_02_01_03Rule012TwoLinearPowersTimesQuadraticPowerSubstitutionAffineCoordinate_holds_real :
    rubi01_02_01_03Rule012TwoLinearPowersTimesQuadraticPowerSubstitutionAffineCoordinate.HoldsForAllExponents .real := affine_coordinate_holds InterpretationLaws.real

example :
    let env : String → ℝ := fun k => if k = "d" then -1 else if k = "n" ∨ k = "p" then 1/2
      else if k = "m" ∨ k = "e" ∨ k = "a" ∨ k = "f" then 1 else 0
    AllConditionsHold .real .real env rubi01_02_01_03Rule012TwoLinearPowersTimesQuadraticPowerSubstitutionAffineCoordinate.conditions ∧
      TermIsDefined .real .real env rubi01_02_01_03Rule012TwoLinearPowersTimesQuadraticPowerSubstitutionAffineCoordinate.body := by
  norm_num [rubi01_02_01_03Rule012TwoLinearPowersTimesQuadraticPowerSubstitutionAffineCoordinate, rubi01_02_01_03Rule012TwoLinearPowersTimesQuadraticPowerSubstitution, AllConditionsHold, ConditionHolds, TermIsDefined, DefinedWithPowers, evalWithPowers, exprValue,
    FieldInterpretation.real, PowerExtension.real, Complex.mem_slitPlane_iff, intValue?_eq_some_iff,
    Complex.div_re, Complex.div_im]
  exact ⟨1, by norm_num⟩

theorem rubi01_02_01_03Rule012TwoLinearPowersTimesQuadraticPowerSubstitutionAffineCoordinate_holds_complex :
    rubi01_02_01_03Rule012TwoLinearPowersTimesQuadraticPowerSubstitutionAffineCoordinate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| affine_coordinate_holds InterpretationLaws.complex

example :
    let env : String → ℂ := fun k => if k = "d" then -1 else if k = "n" ∨ k = "p" then 1/2
      else if k = "m" ∨ k = "e" ∨ k = "a" ∨ k = "f" then 1 else 0
    AllConditionsHold .complex .complex env rubi01_02_01_03Rule012TwoLinearPowersTimesQuadraticPowerSubstitutionAffineCoordinate.conditions ∧
      TermIsDefined .complex .complex env rubi01_02_01_03Rule012TwoLinearPowersTimesQuadraticPowerSubstitutionAffineCoordinate.body := by
  norm_num [rubi01_02_01_03Rule012TwoLinearPowersTimesQuadraticPowerSubstitutionAffineCoordinate, rubi01_02_01_03Rule012TwoLinearPowersTimesQuadraticPowerSubstitution, AllConditionsHold, ConditionHolds, TermIsDefined, DefinedWithPowers, evalWithPowers, exprValue,
    FieldInterpretation.complex, PowerExtension.complex, Complex.mem_slitPlane_iff, intValue?_eq_some_iff,
    Complex.div_re, Complex.div_im]
  exact ⟨1, by norm_num⟩

example : ¬ FieldInterpretation.real.rootDefined (-1) 2 := by
  norm_num [FieldInterpretation.real, intValue?_eq_some_iff]

example : ¬ FieldInterpretation.complex.rootDefined (-1) 2 := by
  norm_num [FieldInterpretation.complex, intValue?_eq_some_iff, Complex.mem_slitPlane_iff]

/-- At zero slope the first power is already constant, so take it out of the integral. -/
def rubi01_02_01_03Rule012TwoLinearPowersTimesQuadraticPowerReductionConstantBase : CalculusRule where
  id := "integration.rubi01_02_01_03Rule012TwoLinearPowersTimesQuadraticPowerReductionConstantBase"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:88"
  shape := .antiderivRec; x := "x"
  body := rubi01_02_01_03Rule012TwoLinearPowersTimesQuadraticPowerSubstitution.body
  result := mul (.pow (v "d") (v "m")) (v "I1")
  integrals := [("I1", mul (.pow (affine "f" "g" (v "x")) (v "n")) (.pow (quadratic (v "x")) (v "p")))]
  independent := rubi01_02_01_03Rule012TwoLinearPowersTimesQuadraticPowerSubstitution.independent
  conditions := [.eq (.var "e") (.int 0)]
  priority := rubi01_02_01_03Rule012TwoLinearPowersTimesQuadraticPowerSubstitution.priority
  description := "RUBI 1.2.1.3 #88: take out the constant first affine power"
  provenance := rubi01_02_01_03Rule012TwoLinearPowersTimesQuadraticPowerSubstitution.provenance

private theorem constant_base_holds {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
    (L : InterpretationLaws I P) :
    let r := rubi01_02_01_03Rule012TwoLinearPowersTimesQuadraticPowerReductionConstantBase
    ReductionHoldsForAllExponents I P "x" r.conditions r.body r.result r.integrals := by
  refine L.reduction_holds_of_constant_quotient (by decide) ?_ ?_
  · intro env hc t hF
    simp only [rubi01_02_01_03Rule012TwoLinearPowersTimesQuadraticPowerReductionConstantBase,
      rubi01_02_01_03Rule012TwoLinearPowersTimesQuadraticPowerSubstitution] at hc hF ⊢
    read_rule at hc hF ⊢
    simp only [hc, zero_mul, add_zero] at hF ⊢
    exact ⟨⟨hF.1.2, hF.2⟩, hF.1.1, by rw [mul_assoc]⟩
  · intro env _ _ _ _ _
    simp [exprValue, evalWithPowers, Function.update_of_ne]

theorem rubi01_02_01_03Rule012TwoLinearPowersTimesQuadraticPowerReductionConstantBase_holds_real :
    rubi01_02_01_03Rule012TwoLinearPowersTimesQuadraticPowerReductionConstantBase.HoldsForAllExponents .real := constant_base_holds InterpretationLaws.real

example :
    let env : String → ℝ := fun k => if k = "d" ∨ k = "f" ∨ k = "a" then 1 else if k = "m" then 1/2 else 0
    AllConditionsHold .real .real env rubi01_02_01_03Rule012TwoLinearPowersTimesQuadraticPowerReductionConstantBase.conditions ∧
      TermIsDefined .real .real env rubi01_02_01_03Rule012TwoLinearPowersTimesQuadraticPowerReductionConstantBase.body := by
  norm_num [rubi01_02_01_03Rule012TwoLinearPowersTimesQuadraticPowerReductionConstantBase, rubi01_02_01_03Rule012TwoLinearPowersTimesQuadraticPowerSubstitution, AllConditionsHold, ConditionHolds, TermIsDefined, DefinedWithPowers, evalWithPowers, exprValue,
    FieldInterpretation.real, PowerExtension.real, Complex.mem_slitPlane_iff, intValue?_eq_some_iff,
    Complex.div_re, Complex.div_im]

theorem rubi01_02_01_03Rule012TwoLinearPowersTimesQuadraticPowerReductionConstantBase_holds_complex :
    rubi01_02_01_03Rule012TwoLinearPowersTimesQuadraticPowerReductionConstantBase.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| constant_base_holds InterpretationLaws.complex

example :
    let env : String → ℂ := fun k => if k = "d" ∨ k = "f" ∨ k = "a" then 1 else if k = "m" then 1/2 else 0
    AllConditionsHold .complex .complex env rubi01_02_01_03Rule012TwoLinearPowersTimesQuadraticPowerReductionConstantBase.conditions ∧
      TermIsDefined .complex .complex env rubi01_02_01_03Rule012TwoLinearPowersTimesQuadraticPowerReductionConstantBase.body := by
  norm_num [rubi01_02_01_03Rule012TwoLinearPowersTimesQuadraticPowerReductionConstantBase, rubi01_02_01_03Rule012TwoLinearPowersTimesQuadraticPowerSubstitution, AllConditionsHold, ConditionHolds, TermIsDefined, DefinedWithPowers, evalWithPowers, exprValue,
    FieldInterpretation.complex, PowerExtension.complex, Complex.mem_slitPlane_iff, intValue?_eq_some_iff,
    Complex.div_re, Complex.div_im]

end OSR.Rubi
