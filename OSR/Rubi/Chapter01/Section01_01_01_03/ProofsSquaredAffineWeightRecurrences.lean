module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_01_03.StatedRules001To024WithPowersOfLinear
public import OSR.Rubi.Chapter01.Section01_01_01_03.StatedVersion4_16Rules006To021WithPowersOfLinear
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionFormula

@[expose] public noncomputable section

/-! # Squared affine weights with only their written divisors -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

def rubi01_01_01_03Rule019LinearSquaredTimesTwoLinearPowersReductionWithWrittenDivisors : CalculusRule :=
  { rubi01_01_01_03Rule019LinearSquaredTimesTwoLinearPowersReduction with
    id := "integration.rubi01_01_01_03Rule019LinearSquaredTimesTwoLinearPowersReductionWithWrittenDivisors"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m:19"
    conditions := [.ne (.var "d") (.int 0),
      .ne (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "c") (.var "f")))) (.int 0),
      .ne (.app2 .add (.var "n") (.int 1)) (.int 0)] }

theorem rubi01_01_01_03Rule019LinearSquaredTimesTwoLinearPowersReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_03Rule019LinearSquaredTimesTwoLinearPowersReductionWithWrittenDivisors.conditions rubi01_01_01_03Rule019LinearSquaredTimesTwoLinearPowersReductionWithWrittenDivisors.body
        rubi01_01_01_03Rule019LinearSquaredTimesTwoLinearPowersReductionWithWrittenDivisors.result rubi01_01_01_03Rule019LinearSquaredTimesTwoLinearPowersReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_01_03Rule019LinearSquaredTimesTwoLinearPowersReductionWithWrittenDivisors) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_01_03Rule019LinearSquaredTimesTwoLinearPowersReductionWithWrittenDivisors, rubi01_01_01_03Rule019LinearSquaredTimesTwoLinearPowersReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined,
    TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "e" = e,
      env "f" = f, env "p" = p at *
  obtain ⟨H2, H6, hn1⟩ := hc
  obtain ⟨H7, H8⟩ := hF
  have hp1 := L.shift (v := c + d * x) (e := n + 1) (r := P.pow (c + d * x) n * (c + d
      * x)) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := e + f * x) (e := p + 1) (r := P.pow (e + f * x) p * (e + f
      * x)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := c + d * x) (e := n + 1 + -1) (r := P.pow (c + d * x) n) 1 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := e + f * x) (e := p + 1 + -1) (r := P.pow (e + f * x) p) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn2 : c * f - d * e ≠ 0 := fun h => H6 (by linear_combination -h)
  have hn3 : d ^ 2 * (d * e + -1 * c * f) * (n + 1) ≠ 0 := by
    rw [show d ^ 2 * (d * e + -1 * c * f) * (n + 1) = (-1) * (n + 1) * d ^ 2 * (c * f - d
        * e) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (pow_ne_zero _ H2)) (hn2)
  refine ⟨⟨hp1.1, H8⟩, ⟨⟨⟨hp1.1, hp2.1⟩, hn3⟩, hn3⟩, ?_⟩
  have hn4 : d * e + -1 * c * f ≠ 0 := fun h => hn2 (by linear_combination -h)
  have hn5 : n + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (c + d * x) n = X1 at *
  generalize P.pow (e + f * x) p = X2 at *
  generalize eD1 : d * e + -1 * c * f = D1 at *
  generalize eD2 : n + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_01_01_03Rule019LinearSquaredTimesTwoLinearPowersReductionWithWrittenDivisors_holds_real : rubi01_01_01_03Rule019LinearSquaredTimesTwoLinearPowersReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi01_01_01_03Rule019LinearSquaredTimesTwoLinearPowersReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.real

theorem rubi01_01_01_03Rule019LinearSquaredTimesTwoLinearPowersReductionWithWrittenDivisors_holds_complex : rubi01_01_01_03Rule019LinearSquaredTimesTwoLinearPowersReductionWithWrittenDivisors.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| rubi01_01_01_03Rule019LinearSquaredTimesTwoLinearPowersReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex

theorem rubi01_01_01_03Rule019LinearSquaredTimesTwoLinearPowersReductionWithWrittenDivisors_instance_real :
    let env : String → ℝ := fun s => if s = "p" ∨ s = "n" ∨ s = "f" then 0 else 1
    (∀ c ∈ rubi01_01_01_03Rule019LinearSquaredTimesTwoLinearPowersReductionWithWrittenDivisors.conditions, ConditionHoldsWithPowers .real .real env c) ∧
      DefinedWithPowers .real .real (Function.update env "x" 1) rubi01_01_01_03Rule019LinearSquaredTimesTwoLinearPowersReductionWithWrittenDivisors.body := by
  norm_num [rubi01_01_01_03Rule019LinearSquaredTimesTwoLinearPowersReductionWithWrittenDivisors, rubi01_01_01_03Rule019LinearSquaredTimesTwoLinearPowersReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.real, PowerExtension.real, Function.update, Complex.mem_slitPlane_iff]

theorem rubi01_01_01_03Rule019LinearSquaredTimesTwoLinearPowersReductionWithWrittenDivisors_instance_complex :
    let env : String → ℂ := fun s => if s = "p" ∨ s = "n" ∨ s = "f" then 0 else 1
    (∀ c ∈ rubi01_01_01_03Rule019LinearSquaredTimesTwoLinearPowersReductionWithWrittenDivisors.conditions, ConditionHoldsWithPowers .complex .complex env c) ∧
      DefinedWithPowers .complex .complex (Function.update env "x" 1) rubi01_01_01_03Rule019LinearSquaredTimesTwoLinearPowersReductionWithWrittenDivisors.body := by
  norm_num [rubi01_01_01_03Rule019LinearSquaredTimesTwoLinearPowersReductionWithWrittenDivisors, rubi01_01_01_03Rule019LinearSquaredTimesTwoLinearPowersReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.complex, PowerExtension.complex, Function.update, Complex.mem_slitPlane_iff]

def rubi01_01_01_03Version4_16Rule018LinearSquaredTimesTwoLinearPowersReductionWithWrittenDivisors : CalculusRule :=
  { rubi01_01_01_03Version4_16Rule018LinearSquaredTimesTwoLinearPowersReduction with
    id := "integration.rubi01_01_01_03Version4_16Rule018LinearSquaredTimesTwoLinearPowersReductionWithWrittenDivisors"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:18"
    conditions := [.ne (.var "d") (.int 0),
      .ne (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "c") (.var "f")))) (.int 0),
      .ne (.app2 .add (.var "n") (.int 1)) (.int 0)] }

theorem rubi01_01_01_03Version4_16Rule018LinearSquaredTimesTwoLinearPowersReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_03Version4_16Rule018LinearSquaredTimesTwoLinearPowersReductionWithWrittenDivisors.conditions rubi01_01_01_03Version4_16Rule018LinearSquaredTimesTwoLinearPowersReductionWithWrittenDivisors.body
        rubi01_01_01_03Version4_16Rule018LinearSquaredTimesTwoLinearPowersReductionWithWrittenDivisors.result rubi01_01_01_03Version4_16Rule018LinearSquaredTimesTwoLinearPowersReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_01_03Version4_16Rule018LinearSquaredTimesTwoLinearPowersReductionWithWrittenDivisors) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_01_03Version4_16Rule018LinearSquaredTimesTwoLinearPowersReductionWithWrittenDivisors, rubi01_01_01_03Version4_16Rule018LinearSquaredTimesTwoLinearPowersReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined,
    TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "e" = e,
      env "f" = f, env "p" = p at *
  obtain ⟨H2, H6, hn1⟩ := hc
  obtain ⟨H7, H8⟩ := hF
  have hp1 := L.shift (v := c + d * x) (e := n + 1) (r := P.pow (c + d * x) n * (c + d
      * x)) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := e + f * x) (e := p + 1) (r := P.pow (e + f * x) p * (e + f
      * x)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := c + d * x) (e := n + 1 + -1) (r := P.pow (c + d * x) n) 1 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := e + f * x) (e := p + 1 + -1) (r := P.pow (e + f * x) p) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn2 : c * f - d * e ≠ 0 := fun h => H6 (by linear_combination -h)
  have hn3 : d ^ 2 * (d * e + -1 * c * f) * (n + 1) ≠ 0 := by
    rw [show d ^ 2 * (d * e + -1 * c * f) * (n + 1) = (-1) * (n + 1) * d ^ 2 * (c * f - d
        * e) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (pow_ne_zero _ H2)) (hn2)
  refine ⟨⟨hp1.1, H8⟩, ⟨⟨⟨hp1.1, hp2.1⟩, hn3⟩, hn3⟩, ?_⟩
  have hn4 : d * e + -1 * c * f ≠ 0 := fun h => hn2 (by linear_combination -h)
  have hn5 : n + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (c + d * x) n = X1 at *
  generalize P.pow (e + f * x) p = X2 at *
  generalize eD1 : d * e + -1 * c * f = D1 at *
  generalize eD2 : n + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_01_01_03Version4_16Rule018LinearSquaredTimesTwoLinearPowersReductionWithWrittenDivisors_holds_real : rubi01_01_01_03Version4_16Rule018LinearSquaredTimesTwoLinearPowersReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi01_01_01_03Version4_16Rule018LinearSquaredTimesTwoLinearPowersReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.real

theorem rubi01_01_01_03Version4_16Rule018LinearSquaredTimesTwoLinearPowersReductionWithWrittenDivisors_instance_real :
    let env : String → ℝ := fun s => if s = "p" ∨ s = "n" ∨ s = "f" then 0 else 1
    (∀ c ∈ rubi01_01_01_03Version4_16Rule018LinearSquaredTimesTwoLinearPowersReductionWithWrittenDivisors.conditions, ConditionHoldsWithPowers .real .real env c) ∧
      DefinedWithPowers .real .real (Function.update env "x" 1) rubi01_01_01_03Version4_16Rule018LinearSquaredTimesTwoLinearPowersReductionWithWrittenDivisors.body := by
  norm_num [rubi01_01_01_03Version4_16Rule018LinearSquaredTimesTwoLinearPowersReductionWithWrittenDivisors, rubi01_01_01_03Version4_16Rule018LinearSquaredTimesTwoLinearPowersReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.real, PowerExtension.real, Function.update, Complex.mem_slitPlane_iff]

theorem rubi01_01_01_03Version4_16Rule018LinearSquaredTimesTwoLinearPowersReductionWithWrittenDivisors_holds_complex : rubi01_01_01_03Version4_16Rule018LinearSquaredTimesTwoLinearPowersReductionWithWrittenDivisors.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| rubi01_01_01_03Version4_16Rule018LinearSquaredTimesTwoLinearPowersReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex

theorem rubi01_01_01_03Version4_16Rule018LinearSquaredTimesTwoLinearPowersReductionWithWrittenDivisors_instance_complex :
    let env : String → ℂ := fun s => if s = "p" ∨ s = "n" ∨ s = "f" then 0 else 1
    (∀ c ∈ rubi01_01_01_03Version4_16Rule018LinearSquaredTimesTwoLinearPowersReductionWithWrittenDivisors.conditions, ConditionHoldsWithPowers .complex .complex env c) ∧
      DefinedWithPowers .complex .complex (Function.update env "x" 1) rubi01_01_01_03Version4_16Rule018LinearSquaredTimesTwoLinearPowersReductionWithWrittenDivisors.body := by
  norm_num [rubi01_01_01_03Version4_16Rule018LinearSquaredTimesTwoLinearPowersReductionWithWrittenDivisors, rubi01_01_01_03Version4_16Rule018LinearSquaredTimesTwoLinearPowersReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.complex, PowerExtension.complex, Function.update, Complex.mem_slitPlane_iff]

end OSR.Rubi
