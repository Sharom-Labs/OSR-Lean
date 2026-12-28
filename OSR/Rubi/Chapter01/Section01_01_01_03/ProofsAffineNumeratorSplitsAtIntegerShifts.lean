module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_01_03.StatedRules058To081AndUnreleasedRules070To072AndVersion4_16Rules001To004WithPowersOfLinear
public import OSR.Rubi.Chapter01.Section01_01_01_03.StatedVersion4_16Rules030To069WithPowersOfLinear
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public noncomputable section

/-! # Affine numerator splits with any integral combined exponent -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

def rubi01_01_01_03Rule066TwoLinearPowersOverLinearExpansionAtAnyIntegerShift : CalculusRule :=
  { rubi01_01_01_03Rule066TwoLinearPowersOverLinearExpansion with
    id := "integration.rubi01_01_01_03Rule066TwoLinearPowersOverLinearExpansionAtAnyIntegerShift"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m:66"
    conditions := [.int (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1)),
      .ne (.var "f") (.int 0),
      .ne (.app2 .add (.app2 .mul (.var "c") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "e"))) (.int 0)] }

theorem rubi01_01_01_03Rule066TwoLinearPowersOverLinearExpansionAtAnyIntegerShift_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_03Rule066TwoLinearPowersOverLinearExpansionAtAnyIntegerShift.conditions rubi01_01_01_03Rule066TwoLinearPowersOverLinearExpansionAtAnyIntegerShift.body rubi01_01_01_03Rule066TwoLinearPowersOverLinearExpansionAtAnyIntegerShift.result rubi01_01_01_03Rule066TwoLinearPowersOverLinearExpansionAtAnyIntegerShift.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_01_03Rule066TwoLinearPowersOverLinearExpansionAtAnyIntegerShift, rubi01_01_01_03Rule066TwoLinearPowersOverLinearExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "c" = c, env "d" = d, env "n" = n,
      env "e" = e, env "f" = f at *
  obtain ⟨⟨k1, hi1⟩, H5, H6⟩ := hc
  obtain rfl : m = -n + (k1 : 𝕜) - 1 := by linear_combination hi1
  obtain ⟨⟨H7, H8⟩, H9⟩ := hF
  have hn1 : c * f - d * e ≠ 0 := fun h => H6 (by linear_combination h)
  have hp1 := L.pow_eq_of_zpow_eq (v := c * f + -1 * d * e) (e := -n + (k1 : 𝕜) - 1 + n + 1) (r := (c
      * f - d * e) ^ k1) k1 (H6)
      (by ring) (by
      rw [show c * f + -1 * d * e = (c * f - d * e) by ring, ])
  have hp2 := L.pow_eq_of_zpow_eq (v := f) (e := -n + (k1 : 𝕜) - 1 + n + 1) (r := f ^ k1) k1 (H5)
      (by ring) (rfl)
  have hb1 : (c + d * x) ^ k1 = (c + d * x) ^ k1 := rfl
  have hp3 := L.shift (v := c + d * x) (e := -n + (k1 : 𝕜) - 1 + 1) (r := (P.pow (c + d * x) n)⁻¹
      * (c + d * x) ^ k1) (-1) k1 H8 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := c + d * x) (e := -n + (k1 : 𝕜) - 1 + n + 1) (r := (c + d
      * x) ^ k1) k1 ((L.pow.ne_zero _ _ H8))
      (by ring) (rfl)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  refine ⟨⟨⟨H7, hp3.1, mul_ne_zero (mul_ne_zero (inv_ne_zero ((L.pow_ne H8))) ((zpow_ne_zero k1 (L.pow.ne_zero _ _ H8)))) (H9)⟩, ⟨H7, hp3.1, mul_ne_zero (inv_ne_zero ((L.pow_ne H8))) ((zpow_ne_zero k1 (L.pow.ne_zero _ _ H8)))⟩, ⟨⟨hp2.1, hp4.1⟩, hp1.1⟩, H9⟩, ⟨⟨hp1.1, hp2.1, (zpow_ne_zero k1 H5)⟩, hp2.1, (zpow_ne_zero k1 H5)⟩, ?_⟩
  have hx1 : P.pow (c + d * x) n ≠ 0 := (L.pow_ne H8)
  have hx2 : (c + d * x) ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H8))
  have hx3 : f ^ k1 ≠ 0 := (zpow_ne_zero k1 H5)
  generalize P.pow (c + d * x) n = X1 at *
  generalize P.pow (a + b * x) (-n + (k1 : 𝕜) - 1) = X2 at *
  generalize (c * f - d * e) ^ k1 = X3 at *
  generalize f ^ k1 = X4 at *
  generalize (c + d * x) ^ k1 = X5 at *
  generalize eD1 : e + f * x = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_01_01_03Rule066TwoLinearPowersOverLinearExpansionAtAnyIntegerShift_holds_real : rubi01_01_01_03Rule066TwoLinearPowersOverLinearExpansionAtAnyIntegerShift.HoldsForAllExponents .real :=
  rubi01_01_01_03Rule066TwoLinearPowersOverLinearExpansionAtAnyIntegerShift_holds_of_laws InterpretationLaws.real

theorem rubi01_01_01_03Rule066TwoLinearPowersOverLinearExpansionAtAnyIntegerShift_instance_real :
    let env : String → ℝ := fun s => if s = "m" then -2 else if s = "n" ∨ s = "d" then 0 else 1
    (∀ c ∈ rubi01_01_01_03Rule066TwoLinearPowersOverLinearExpansionAtAnyIntegerShift.conditions, ConditionHoldsWithPowers .real .real env c) ∧
      DefinedWithPowers .real .real (Function.update env "x" 1) rubi01_01_01_03Rule066TwoLinearPowersOverLinearExpansionAtAnyIntegerShift.body := by
  norm_num [rubi01_01_01_03Rule066TwoLinearPowersOverLinearExpansionAtAnyIntegerShift, rubi01_01_01_03Rule066TwoLinearPowersOverLinearExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.real, PowerExtension.real, Function.update, Complex.mem_slitPlane_iff]

theorem rubi01_01_01_03Rule066TwoLinearPowersOverLinearExpansionAtAnyIntegerShift_holds_complex : rubi01_01_01_03Rule066TwoLinearPowersOverLinearExpansionAtAnyIntegerShift.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| rubi01_01_01_03Rule066TwoLinearPowersOverLinearExpansionAtAnyIntegerShift_holds_of_laws InterpretationLaws.complex

theorem rubi01_01_01_03Rule066TwoLinearPowersOverLinearExpansionAtAnyIntegerShift_instance_complex :
    let env : String → ℂ := fun s => if s = "m" then -2 else if s = "n" ∨ s = "d" then 0 else 1
    (∀ c ∈ rubi01_01_01_03Rule066TwoLinearPowersOverLinearExpansionAtAnyIntegerShift.conditions, ConditionHoldsWithPowers .complex .complex env c) ∧
      DefinedWithPowers .complex .complex (Function.update env "x" 1) rubi01_01_01_03Rule066TwoLinearPowersOverLinearExpansionAtAnyIntegerShift.body := by
  norm_num [rubi01_01_01_03Rule066TwoLinearPowersOverLinearExpansionAtAnyIntegerShift, rubi01_01_01_03Rule066TwoLinearPowersOverLinearExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.complex, PowerExtension.complex, Function.update, Complex.mem_slitPlane_iff]

def rubi01_01_01_03Version4_16Rule058TwoLinearPowersOverLinearExpansionAtAnyIntegerShift : CalculusRule :=
  { rubi01_01_01_03Version4_16Rule058TwoLinearPowersOverLinearExpansion with
    id := "integration.rubi01_01_01_03Version4_16Rule058TwoLinearPowersOverLinearExpansionAtAnyIntegerShift"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:58"
    conditions := [.int (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1)),
      .ne (.var "f") (.int 0),
      .ne (.app2 .add (.app2 .mul (.var "c") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "e"))) (.int 0)] }

theorem rubi01_01_01_03Version4_16Rule058TwoLinearPowersOverLinearExpansionAtAnyIntegerShift_holds_real : rubi01_01_01_03Version4_16Rule058TwoLinearPowersOverLinearExpansionAtAnyIntegerShift.HoldsForAllExponents .real :=
  rubi01_01_01_03Rule066TwoLinearPowersOverLinearExpansionAtAnyIntegerShift_holds_real

theorem rubi01_01_01_03Version4_16Rule058TwoLinearPowersOverLinearExpansionAtAnyIntegerShift_instance_real :
    let env : String → ℝ := fun s => if s = "m" then -2 else if s = "n" ∨ s = "d" then 0 else 1
    (∀ c ∈ rubi01_01_01_03Version4_16Rule058TwoLinearPowersOverLinearExpansionAtAnyIntegerShift.conditions, ConditionHoldsWithPowers .real .real env c) ∧
      DefinedWithPowers .real .real (Function.update env "x" 1) rubi01_01_01_03Version4_16Rule058TwoLinearPowersOverLinearExpansionAtAnyIntegerShift.body := by
  norm_num [rubi01_01_01_03Version4_16Rule058TwoLinearPowersOverLinearExpansionAtAnyIntegerShift, rubi01_01_01_03Version4_16Rule058TwoLinearPowersOverLinearExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.real, PowerExtension.real, Function.update, Complex.mem_slitPlane_iff]

theorem rubi01_01_01_03Version4_16Rule058TwoLinearPowersOverLinearExpansionAtAnyIntegerShift_holds_complex : rubi01_01_01_03Version4_16Rule058TwoLinearPowersOverLinearExpansionAtAnyIntegerShift.HoldsForAllExponents .complex :=
  rubi01_01_01_03Rule066TwoLinearPowersOverLinearExpansionAtAnyIntegerShift_holds_complex

theorem rubi01_01_01_03Version4_16Rule058TwoLinearPowersOverLinearExpansionAtAnyIntegerShift_instance_complex :
    let env : String → ℂ := fun s => if s = "m" then -2 else if s = "n" ∨ s = "d" then 0 else 1
    (∀ c ∈ rubi01_01_01_03Version4_16Rule058TwoLinearPowersOverLinearExpansionAtAnyIntegerShift.conditions, ConditionHoldsWithPowers .complex .complex env c) ∧
      DefinedWithPowers .complex .complex (Function.update env "x" 1) rubi01_01_01_03Version4_16Rule058TwoLinearPowersOverLinearExpansionAtAnyIntegerShift.body := by
  norm_num [rubi01_01_01_03Version4_16Rule058TwoLinearPowersOverLinearExpansionAtAnyIntegerShift, rubi01_01_01_03Version4_16Rule058TwoLinearPowersOverLinearExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.complex, PowerExtension.complex, Function.update, Complex.mem_slitPlane_iff]

end OSR.Rubi
