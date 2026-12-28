module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_01_03.StatedRules007To080AndUnreleasedRules071To073AndVersion4_16Rules007To068
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public noncomputable section

/-! # Expanding an affine factor whose source order is one higher

The source power supplies the nonzero affine base and admits a shift by one.
The source `(f*x)^p` likewise supplies `f ≠ 0` for the written coefficient.
The two other affine factors need no coefficient balance.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

def rubi01_01_01_03Rule011TwoLinearPowersTimesXPowerExpansionAtOrderDifferenceOne : CalculusRule :=
  { rubi01_01_01_03Rule011TwoLinearPowersTimesXPowerExpansion with
    id := "integration.rubi01_01_01_03Rule011TwoLinearPowersTimesXPowerExpansionAtOrderDifferenceOne"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m:11"
    conditions := [.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.app2 .mul (.int (-1)) (.int 1))) (.int 0)] }

theorem rubi01_01_01_03Rule011TwoLinearPowersTimesXPowerExpansionAtOrderDifferenceOne_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_03Rule011TwoLinearPowersTimesXPowerExpansionAtOrderDifferenceOne.conditions rubi01_01_01_03Rule011TwoLinearPowersTimesXPowerExpansionAtOrderDifferenceOne.body rubi01_01_01_03Rule011TwoLinearPowersTimesXPowerExpansionAtOrderDifferenceOne.result rubi01_01_01_03Rule011TwoLinearPowersTimesXPowerExpansionAtOrderDifferenceOne.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_01_03Rule011TwoLinearPowersTimesXPowerExpansionAtOrderDifferenceOne, rubi01_01_01_03Rule011TwoLinearPowersTimesXPowerExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "c" = c, env "d" = d, env "n" = n,
      env "f" = f, env "p" = p at *
  have hq2 := hc
  obtain rfl : m = n + 1 := by linear_combination hq2
  obtain ⟨⟨H7, H8⟩, H9⟩ := hF
  have hp1 := L.shift (v := a + b * x) (e := n) (r := P.pow (a + b
      * x) (n + 1) * (a + b * x)⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := f * x) (e := p + 1) (r := P.pow (f * x) p * (f * x)) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have H6 : f ≠ 0 := fun h => L.pow.ne_zero _ _ H9 (by simp [h])
  simp only [hp1.2, hp2.2]
  refine ⟨⟨⟨⟨hp1.1, H8⟩, H9⟩, ⟨hp1.1, H8⟩, hp2.1⟩, H6, ?_⟩
  have hx1 : a + b * x ≠ 0 := (L.pow.ne_zero _ _ H7)
  generalize P.pow (c + d * x) n = X1 at *
  generalize P.pow (f * x) p = X2 at *
  generalize P.pow (a + b * x) (n + 1) = X3 at *
  field_simp [hx1, H6]

theorem rubi01_01_01_03Rule011TwoLinearPowersTimesXPowerExpansionAtOrderDifferenceOne_holds_real : rubi01_01_01_03Rule011TwoLinearPowersTimesXPowerExpansionAtOrderDifferenceOne.HoldsForAllExponents .real :=
  rubi01_01_01_03Rule011TwoLinearPowersTimesXPowerExpansionAtOrderDifferenceOne_holds_of_laws InterpretationLaws.real

theorem rubi01_01_01_03Rule011TwoLinearPowersTimesXPowerExpansionAtOrderDifferenceOne_instance_real :
    let env : String → ℝ := fun s => if s = "n" then 0 else 1
    (∀ c ∈ rubi01_01_01_03Rule011TwoLinearPowersTimesXPowerExpansionAtOrderDifferenceOne.conditions, ConditionHoldsWithPowers .real .real env c) ∧
      DefinedWithPowers .real .real (Function.update env "x" 1) rubi01_01_01_03Rule011TwoLinearPowersTimesXPowerExpansionAtOrderDifferenceOne.body := by
  norm_num [rubi01_01_01_03Rule011TwoLinearPowersTimesXPowerExpansionAtOrderDifferenceOne, rubi01_01_01_03Rule011TwoLinearPowersTimesXPowerExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.real, PowerExtension.real, Function.update, Complex.mem_slitPlane_iff]

theorem rubi01_01_01_03Rule011TwoLinearPowersTimesXPowerExpansionAtOrderDifferenceOne_holds_complex : rubi01_01_01_03Rule011TwoLinearPowersTimesXPowerExpansionAtOrderDifferenceOne.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| rubi01_01_01_03Rule011TwoLinearPowersTimesXPowerExpansionAtOrderDifferenceOne_holds_of_laws InterpretationLaws.complex

theorem rubi01_01_01_03Rule011TwoLinearPowersTimesXPowerExpansionAtOrderDifferenceOne_instance_complex :
    let env : String → ℂ := fun s => if s = "n" then 0 else 1
    (∀ c ∈ rubi01_01_01_03Rule011TwoLinearPowersTimesXPowerExpansionAtOrderDifferenceOne.conditions, ConditionHoldsWithPowers .complex .complex env c) ∧
      DefinedWithPowers .complex .complex (Function.update env "x" 1) rubi01_01_01_03Rule011TwoLinearPowersTimesXPowerExpansionAtOrderDifferenceOne.body := by
  norm_num [rubi01_01_01_03Rule011TwoLinearPowersTimesXPowerExpansionAtOrderDifferenceOne, rubi01_01_01_03Rule011TwoLinearPowersTimesXPowerExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.complex, PowerExtension.complex, Function.update, Complex.mem_slitPlane_iff]

def rubi01_01_01_03Version4_16Rule010TwoLinearPowersTimesXPowerExpansionAtOrderDifferenceOne : CalculusRule :=
  { rubi01_01_01_03Version4_16Rule010TwoLinearPowersTimesXPowerExpansion with
    id := "integration.rubi01_01_01_03Version4_16Rule010TwoLinearPowersTimesXPowerExpansionAtOrderDifferenceOne"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:10"
    conditions := [.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.app2 .mul (.int (-1)) (.int 1))) (.int 0)] }

theorem rubi01_01_01_03Version4_16Rule010TwoLinearPowersTimesXPowerExpansionAtOrderDifferenceOne_holds_real : rubi01_01_01_03Version4_16Rule010TwoLinearPowersTimesXPowerExpansionAtOrderDifferenceOne.HoldsForAllExponents .real :=
  rubi01_01_01_03Rule011TwoLinearPowersTimesXPowerExpansionAtOrderDifferenceOne_holds_real

theorem rubi01_01_01_03Version4_16Rule010TwoLinearPowersTimesXPowerExpansionAtOrderDifferenceOne_instance_real :
    let env : String → ℝ := fun s => if s = "n" then 0 else 1
    (∀ c ∈ rubi01_01_01_03Version4_16Rule010TwoLinearPowersTimesXPowerExpansionAtOrderDifferenceOne.conditions, ConditionHoldsWithPowers .real .real env c) ∧
      DefinedWithPowers .real .real (Function.update env "x" 1) rubi01_01_01_03Version4_16Rule010TwoLinearPowersTimesXPowerExpansionAtOrderDifferenceOne.body := by
  norm_num [rubi01_01_01_03Version4_16Rule010TwoLinearPowersTimesXPowerExpansionAtOrderDifferenceOne, rubi01_01_01_03Version4_16Rule010TwoLinearPowersTimesXPowerExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.real, PowerExtension.real, Function.update, Complex.mem_slitPlane_iff]

theorem rubi01_01_01_03Version4_16Rule010TwoLinearPowersTimesXPowerExpansionAtOrderDifferenceOne_holds_complex : rubi01_01_01_03Version4_16Rule010TwoLinearPowersTimesXPowerExpansionAtOrderDifferenceOne.HoldsForAllExponents .complex :=
  rubi01_01_01_03Rule011TwoLinearPowersTimesXPowerExpansionAtOrderDifferenceOne_holds_complex

theorem rubi01_01_01_03Version4_16Rule010TwoLinearPowersTimesXPowerExpansionAtOrderDifferenceOne_instance_complex :
    let env : String → ℂ := fun s => if s = "n" then 0 else 1
    (∀ c ∈ rubi01_01_01_03Version4_16Rule010TwoLinearPowersTimesXPowerExpansionAtOrderDifferenceOne.conditions, ConditionHoldsWithPowers .complex .complex env c) ∧
      DefinedWithPowers .complex .complex (Function.update env "x" 1) rubi01_01_01_03Version4_16Rule010TwoLinearPowersTimesXPowerExpansionAtOrderDifferenceOne.body := by
  norm_num [rubi01_01_01_03Version4_16Rule010TwoLinearPowersTimesXPowerExpansionAtOrderDifferenceOne, rubi01_01_01_03Version4_16Rule010TwoLinearPowersTimesXPowerExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.complex, PowerExtension.complex, Function.update, Complex.mem_slitPlane_iff]

end OSR.Rubi
