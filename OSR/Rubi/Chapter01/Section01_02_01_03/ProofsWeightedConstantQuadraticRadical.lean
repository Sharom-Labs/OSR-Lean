module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_03.ProofsWeightedQuadraticRadicalParts
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ExponentialPowerQuadratic
import OSR.Toolkit.ReductionFormula
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-! # Extracting a constant inverse three-halves factor -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

namespace ConstantQuadraticRadical
open WeightedQuadraticRadical (add mul v i inv first second quad source)

def residual (affine : Bool) : Expr := mul (.pow first (v "m")) (.pow (second affine) (v "n"))

def result : Expr := mul (inv (mul (v "a") (.app2 .root (v "a") (i 2)))) (v "I1")

def rewrite (affine : Bool) : CalculusRule := { source affine with
  result := result
  integrals := [("I1", residual affine)]
  conditions := [.eq (.var "b") (.int 0), .eq (.var "c") (.int 0)] }

private theorem rewrite_holds {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (affine : Bool) :
    ReductionHoldsForAllExponents I P "x" (rewrite affine).conditions (rewrite affine).body
      (rewrite affine).result (rewrite affine).integrals := by
  cases affine
  · refine L.reduction_holds (derivative% (rewrite false)) rfl (by decide) fun env hc x hF => ?_
    simp only [rewrite, source, ite_false, Bool.false_eq_true,
      rubi01_02_01_03Rule032XPowerTimesLinearPowerOverQuadraticToThreeHalvesReduction,
      result, residual, first, second, quad] at hc hF ⊢
    read_rule at hc hF ⊢
    simp only [assignmentWithIntegrals, String.reduceEq, ite_true, ite_false,
      Function.update_of_ne, Function.update_self, residual,
      first, second, quad, IsDifferentiableTerm, List.map_cons, List.map_nil,
      List.mem_cons, List.not_mem_nil, or_false, or_true, true_or, not_false_eq_true,
      true_and, and_true, zpow_neg_one] at ⊢
    read_rule
    simp only [hc.1, hc.2, zero_mul, add_zero] at hF ⊢
    obtain ⟨⟨hv, hu⟩, hq, -⟩ := hF
    replace hq := hq.resolve_left (InterpretationLaws.not_exists_int_and_of_not_dvd 3 2 (by decide) (by norm_num))
    obtain ⟨hr, hq0, he⟩ := L.pow_three_halves hq
    refine ⟨⟨hu, hv⟩, ⟨⟨hr, mul_ne_zero hq0 (L.root_ne_zero hr hq0)⟩, fun _ => hq0⟩, ?_⟩
    rw [he]
    ring
  · refine L.reduction_holds (derivative% (rewrite true)) rfl (by decide) fun env hc x hF => ?_
    simp only [rewrite, source, ite_true, rubi01_02_01_03Rule031TwoLinearPowersOverQuadraticToThreeHalvesReduction,
      result, residual, first, second, quad] at hc hF ⊢
    read_rule at hc hF ⊢
    simp only [assignmentWithIntegrals, String.reduceEq, ite_true, ite_false,
      Function.update_of_ne, Function.update_self, residual,
      first, second, quad, IsDifferentiableTerm, List.map_cons, List.map_nil,
      List.mem_cons, List.not_mem_nil, or_false, or_true, true_or, not_false_eq_true,
      true_and, and_true, zpow_neg_one] at ⊢
    read_rule
    simp only [hc.1, hc.2, zero_mul, add_zero] at hF ⊢
    obtain ⟨⟨hu, hv⟩, hq, -⟩ := hF
    replace hq := hq.resolve_left (InterpretationLaws.not_exists_int_and_of_not_dvd 3 2 (by decide) (by norm_num))
    obtain ⟨hr, hq0, he⟩ := L.pow_three_halves hq
    refine ⟨⟨hu, hv⟩, ⟨⟨hr, mul_ne_zero hq0 (L.root_ne_zero hr hq0)⟩, fun _ => hq0⟩, ?_⟩
    rw [he]
    ring

end ConstantQuadraticRadical

open ConstantQuadraticRadical

open ConstantQuadraticRadical

/-- Extract `1 / (a √a)` from the integral when the quadratic is constant. -/
def rubi01_02_01_03Rule031TwoLinearPowersOverQuadraticToThreeHalvesReductionAtConstantQuadratic : CalculusRule where
  id := "integration.rubi01_02_01_03Rule031TwoLinearPowersOverQuadraticToThreeHalvesReductionAtConstantQuadratic"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:105"
  shape := .antiderivRec; x := "x"
  body := rubi01_02_01_03Rule031TwoLinearPowersOverQuadraticToThreeHalvesReduction.body
  result := result
  integrals := [("I1", residual true)]
  independent := rubi01_02_01_03Rule031TwoLinearPowersOverQuadraticToThreeHalvesReduction.independent
  conditions := [.eq (.var "b") (.int 0), .eq (.var "c") (.int 0)]
  priority := rubi01_02_01_03Rule031TwoLinearPowersOverQuadraticToThreeHalvesReduction.priority
  description := "RUBI 1.2.1.3 #105: integration by parts for arbitrary power exponents and a constant quadratic"
  provenance := rubi01_02_01_03Rule031TwoLinearPowersOverQuadraticToThreeHalvesReduction.provenance

theorem rubi01_02_01_03Rule031TwoLinearPowersOverQuadraticToThreeHalvesReductionAtConstantQuadratic_holds_real :
    rubi01_02_01_03Rule031TwoLinearPowersOverQuadraticToThreeHalvesReductionAtConstantQuadratic.HoldsForAllExponents .real :=
  rewrite_holds InterpretationLaws.real true

theorem rubi01_02_01_03Rule031TwoLinearPowersOverQuadraticToThreeHalvesReductionAtConstantQuadratic_holds_complex :
    rubi01_02_01_03Rule031TwoLinearPowersOverQuadraticToThreeHalvesReductionAtConstantQuadratic.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rewrite_holds InterpretationLaws.complex true

example :
    let env : String → ℝ := fun k => if k = "m" ∨ k = "n" then 1 / 2 else if k = "b" ∨ k = "c" then 0 else 1
    AllConditionsHold .real .real env rubi01_02_01_03Rule031TwoLinearPowersOverQuadraticToThreeHalvesReductionAtConstantQuadratic.conditions ∧
      TermIsDefined .real .real env rubi01_02_01_03Rule031TwoLinearPowersOverQuadraticToThreeHalvesReductionAtConstantQuadratic.body := by
  norm_num [rubi01_02_01_03Rule031TwoLinearPowersOverQuadraticToThreeHalvesReductionAtConstantQuadratic, rewrite, WeightedQuadraticRadical.source, rubi01_02_01_03Rule031TwoLinearPowersOverQuadraticToThreeHalvesReduction,
    AllConditionsHold, ConditionHolds, TermIsDefined, DefinedWithPowers, evalWithPowers, exprValue,
    FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff,
    Real.rpow_natCast, Real.rpow_ne_zero,
    Complex.cpow_natCast, Complex.cpow_ne_zero_iff, Complex.mem_slitPlane_iff, Complex.div_re,
    Complex.div_im, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]

example :
    let env : String → ℂ := fun k => if k = "m" ∨ k = "n" then 1 / 2 else if k = "b" ∨ k = "c" then 0 else 1
    AllConditionsHold .complex .complex env rubi01_02_01_03Rule031TwoLinearPowersOverQuadraticToThreeHalvesReductionAtConstantQuadratic.conditions ∧
      TermIsDefined .complex .complex env rubi01_02_01_03Rule031TwoLinearPowersOverQuadraticToThreeHalvesReductionAtConstantQuadratic.body := by
  norm_num [rubi01_02_01_03Rule031TwoLinearPowersOverQuadraticToThreeHalvesReductionAtConstantQuadratic, rewrite, WeightedQuadraticRadical.source, rubi01_02_01_03Rule031TwoLinearPowersOverQuadraticToThreeHalvesReduction,
    AllConditionsHold, ConditionHolds, TermIsDefined, DefinedWithPowers, evalWithPowers, exprValue,
    FieldInterpretation.complex, PowerExtension.complex, intValue?_eq_some_iff,
    Real.rpow_natCast, Real.rpow_ne_zero,
    Complex.cpow_natCast, Complex.cpow_ne_zero_iff, Complex.mem_slitPlane_iff, Complex.div_re,
    Complex.div_im, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]


/-- Extract `1 / (a √a)` from the integral when the quadratic is constant. -/
def rubi01_02_01_03Rule032XPowerTimesLinearPowerOverQuadraticToThreeHalvesReductionAtConstantQuadratic : CalculusRule where
  id := "integration.rubi01_02_01_03Rule032XPowerTimesLinearPowerOverQuadraticToThreeHalvesReductionAtConstantQuadratic"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:106"
  shape := .antiderivRec; x := "x"
  body := rubi01_02_01_03Rule032XPowerTimesLinearPowerOverQuadraticToThreeHalvesReduction.body
  result := result
  integrals := [("I1", residual false)]
  independent := rubi01_02_01_03Rule032XPowerTimesLinearPowerOverQuadraticToThreeHalvesReduction.independent
  conditions := [.eq (.var "b") (.int 0), .eq (.var "c") (.int 0)]
  priority := rubi01_02_01_03Rule032XPowerTimesLinearPowerOverQuadraticToThreeHalvesReduction.priority
  description := "RUBI 1.2.1.3 #106: integration by parts for arbitrary power exponents and a constant quadratic"
  provenance := rubi01_02_01_03Rule032XPowerTimesLinearPowerOverQuadraticToThreeHalvesReduction.provenance

theorem rubi01_02_01_03Rule032XPowerTimesLinearPowerOverQuadraticToThreeHalvesReductionAtConstantQuadratic_holds_real :
    rubi01_02_01_03Rule032XPowerTimesLinearPowerOverQuadraticToThreeHalvesReductionAtConstantQuadratic.HoldsForAllExponents .real :=
  rewrite_holds InterpretationLaws.real false

theorem rubi01_02_01_03Rule032XPowerTimesLinearPowerOverQuadraticToThreeHalvesReductionAtConstantQuadratic_holds_complex :
    rubi01_02_01_03Rule032XPowerTimesLinearPowerOverQuadraticToThreeHalvesReductionAtConstantQuadratic.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rewrite_holds InterpretationLaws.complex false

example :
    let env : String → ℝ := fun k => if k = "m" ∨ k = "n" then 1 / 2 else if k = "b" ∨ k = "c" then 0 else 1
    AllConditionsHold .real .real env rubi01_02_01_03Rule032XPowerTimesLinearPowerOverQuadraticToThreeHalvesReductionAtConstantQuadratic.conditions ∧
      TermIsDefined .real .real env rubi01_02_01_03Rule032XPowerTimesLinearPowerOverQuadraticToThreeHalvesReductionAtConstantQuadratic.body := by
  norm_num [rubi01_02_01_03Rule032XPowerTimesLinearPowerOverQuadraticToThreeHalvesReductionAtConstantQuadratic, rewrite, WeightedQuadraticRadical.source, rubi01_02_01_03Rule032XPowerTimesLinearPowerOverQuadraticToThreeHalvesReduction,
    AllConditionsHold, ConditionHolds, TermIsDefined, DefinedWithPowers, evalWithPowers, exprValue,
    FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff,
    Real.rpow_natCast, Real.rpow_ne_zero,
    Complex.cpow_natCast, Complex.cpow_ne_zero_iff, Complex.mem_slitPlane_iff, Complex.div_re,
    Complex.div_im, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]

example :
    let env : String → ℂ := fun k => if k = "m" ∨ k = "n" then 1 / 2 else if k = "b" ∨ k = "c" then 0 else 1
    AllConditionsHold .complex .complex env rubi01_02_01_03Rule032XPowerTimesLinearPowerOverQuadraticToThreeHalvesReductionAtConstantQuadratic.conditions ∧
      TermIsDefined .complex .complex env rubi01_02_01_03Rule032XPowerTimesLinearPowerOverQuadraticToThreeHalvesReductionAtConstantQuadratic.body := by
  norm_num [rubi01_02_01_03Rule032XPowerTimesLinearPowerOverQuadraticToThreeHalvesReductionAtConstantQuadratic, rewrite, WeightedQuadraticRadical.source, rubi01_02_01_03Rule032XPowerTimesLinearPowerOverQuadraticToThreeHalvesReduction,
    AllConditionsHold, ConditionHolds, TermIsDefined, DefinedWithPowers, evalWithPowers, exprValue,
    FieldInterpretation.complex, PowerExtension.complex, intValue?_eq_some_iff,
    Real.rpow_natCast, Real.rpow_ne_zero,
    Complex.cpow_natCast, Complex.cpow_ne_zero_iff, Complex.mem_slitPlane_iff, Complex.div_re,
    Complex.div_im, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]

end OSR.Rubi
