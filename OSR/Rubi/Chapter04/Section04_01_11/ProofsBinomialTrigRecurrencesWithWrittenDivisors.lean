module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_11.StatedRules001To022
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionFormula

@[expose] public noncomputable section

/-! # Binomial powers times sine or cosine -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The three nonzero factors in the written integration-by-parts divisor. -/
def rubi04_01_11Rule003BinomialPowerTimesSinReductionWithWrittenDivisors : CalculusRule := { rubi04_01_11Rule003BinomialPowerTimesSinReduction with
  id := "integration.rubi04_01_11Rule003BinomialPowerTimesSinReductionWithWrittenDivisors"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.11 (e x)^m (a+b x^n)^p sin.m:3"
  conditions := [.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0)] }

set_option maxHeartbeats 500000 in
theorem rubi04_01_11Rule003BinomialPowerTimesSinReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_11Rule003BinomialPowerTimesSinReductionWithWrittenDivisors.conditions rubi04_01_11Rule003BinomialPowerTimesSinReductionWithWrittenDivisors.body rubi04_01_11Rule003BinomialPowerTimesSinReductionWithWrittenDivisors.result rubi04_01_11Rule003BinomialPowerTimesSinReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_11Rule003BinomialPowerTimesSinReductionWithWrittenDivisors) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_11Rule003BinomialPowerTimesSinReductionWithWrittenDivisors, rubi04_01_11Rule003BinomialPowerTimesSinReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "p" = p, env "c" = c, env "d" = d at *
  obtain ⟨hbn, hp⟩ := mul_ne_zero_iff.mp hc
  obtain ⟨hb, hn⟩ := mul_ne_zero_iff.mp hbn

  obtain ⟨H4, H5⟩ := hF
  have hn4 := hc
  have hx2 := L.pow.ne_zero _ _ H4
  have hx1 := L.pow_ne H4
  have hp1 := And.intro H4 (rfl : P.pow x n = P.pow x n)
  have hp4 := L.shift (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H4 rfl
    (by push_cast; ring) (by rw [zpow_one, zpow_neg_one])
  have hp7 := L.shift (e := p + 1) (r := P.pow (a + b * P.pow x n) p * (a + b * P.pow x n))
    1 1 H5 rfl (by push_cast; ring) (by rw [zpow_one, zpow_one])
  have hneg := L.pow_neg_defined H4
  have hnegv := L.pow_neg H4
  have ep : -1 * n = -n := by ring
  have ep' : -n + 1 + -1 = -n := by ring
  have ep'' : p + 1 + -1 = p := by ring
  have hp5 := And.intro hneg hnegv

  have hp2 := L.shift (e := -n + 1) (r := (P.pow x n)⁻¹ * x) 1 1 hneg rfl
    (by push_cast; ring) (by rw [zpow_one, zpow_one, hnegv])
  simp only [ep, ep', ep'', hp2.2, hnegv, hp4.2, hp7.2]
  refine ⟨⟨⟨hp5.1, hp1.1, hp7.1⟩, hp2.1, hp1.1, hp7.1⟩, ⟨⟨⟨⟨hp2.1, hp1.1, hp7.1⟩, hn4⟩, hn4⟩, hn4⟩,
      ?_⟩

  generalize P.pow x n = X1 at *
  generalize P.pow (a + b * X1) p = X2 at *
  generalize I.sin (c + d * x) = X3 at *
  generalize I.cos (c + d * x) = X4 at *
  generalize eD1 : p + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_01_11Rule003BinomialPowerTimesSinReductionWithWrittenDivisors_holds_real : rubi04_01_11Rule003BinomialPowerTimesSinReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_01_11Rule003BinomialPowerTimesSinReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.real

theorem rubi04_01_11Rule003BinomialPowerTimesSinReductionWithWrittenDivisors_instance_real :
    let r := rubi04_01_11Rule003BinomialPowerTimesSinReductionWithWrittenDivisors
    let env : String → ℝ := fun s => if s = "n" then 1 / 2 else if s = "p" then 0 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real env c) ∧
      DefinedWithPowers FieldInterpretation.real PowerExtension.real env r.body := by
  norm_num [rubi04_01_11Rule003BinomialPowerTimesSinReductionWithWrittenDivisors, rubi04_01_11Rule003BinomialPowerTimesSinReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]

theorem rubi04_01_11Rule003BinomialPowerTimesSinReductionWithWrittenDivisors_holds_complex : rubi04_01_11Rule003BinomialPowerTimesSinReductionWithWrittenDivisors.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| rubi04_01_11Rule003BinomialPowerTimesSinReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex

theorem rubi04_01_11Rule003BinomialPowerTimesSinReductionWithWrittenDivisors_instance_complex :
    let r := rubi04_01_11Rule003BinomialPowerTimesSinReductionWithWrittenDivisors
    let env : String → ℂ := fun s => if s = "n" then 1 / 2 else if s = "p" then 0 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex env c) ∧
      DefinedWithPowers FieldInterpretation.complex PowerExtension.complex env r.body := by
  norm_num [rubi04_01_11Rule003BinomialPowerTimesSinReductionWithWrittenDivisors, rubi04_01_11Rule003BinomialPowerTimesSinReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, FieldInterpretation.complex, PowerExtension.complex, intValue?_eq_some_iff]

/-- The three nonzero factors in the written integration-by-parts divisor. -/
def rubi04_01_11Rule003BinomialPowerTimesSinReductionListCopyWithWrittenDivisors : CalculusRule := { rubi04_01_11Rule003BinomialPowerTimesSinReductionListCopy with
  id := "integration.rubi04_01_11Rule003BinomialPowerTimesSinReductionListCopyWithWrittenDivisors"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.11 (e x)^m (a+b x^n)^p sin:3"
  conditions := [.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0)] }

set_option maxHeartbeats 500000 in
theorem rubi04_01_11Rule003BinomialPowerTimesSinReductionListCopyWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_11Rule003BinomialPowerTimesSinReductionListCopyWithWrittenDivisors.conditions rubi04_01_11Rule003BinomialPowerTimesSinReductionListCopyWithWrittenDivisors.body
        rubi04_01_11Rule003BinomialPowerTimesSinReductionListCopyWithWrittenDivisors.result rubi04_01_11Rule003BinomialPowerTimesSinReductionListCopyWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_11Rule003BinomialPowerTimesSinReductionListCopyWithWrittenDivisors) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_11Rule003BinomialPowerTimesSinReductionListCopyWithWrittenDivisors, rubi04_01_11Rule003BinomialPowerTimesSinReductionListCopy, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "p" = p, env "c" = c, env "d" = d at *
  obtain ⟨hbn, hp⟩ := mul_ne_zero_iff.mp hc
  obtain ⟨hb, hn⟩ := mul_ne_zero_iff.mp hbn

  obtain ⟨H4, H5⟩ := hF
  have hn4 := hc
  have hx2 := L.pow.ne_zero _ _ H4
  have hx1 := L.pow_ne H4
  have hp1 := And.intro H4 (rfl : P.pow x n = P.pow x n)
  have hp4 := L.shift (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H4 rfl
    (by push_cast; ring) (by rw [zpow_one, zpow_neg_one])
  have hp7 := L.shift (e := p + 1) (r := P.pow (a + b * P.pow x n) p * (a + b * P.pow x n))
    1 1 H5 rfl (by push_cast; ring) (by rw [zpow_one, zpow_one])
  have hneg := L.pow_neg_defined H4
  have hnegv := L.pow_neg H4
  have ep : -1 * n = -n := by ring
  have ep' : -n + 1 + -1 = -n := by ring
  have ep'' : p + 1 + -1 = p := by ring
  have hp5 := And.intro hneg hnegv

  have hp2 := L.shift (e := -n + 1) (r := (P.pow x n)⁻¹ * x) 1 1 hneg rfl
    (by push_cast; ring) (by rw [zpow_one, zpow_one, hnegv])
  simp only [ep, ep', ep'', hp2.2, hnegv, hp4.2, hp7.2]
  refine ⟨⟨⟨hp5.1, hp1.1, hp7.1⟩, hp2.1, hp1.1, hp7.1⟩, ⟨⟨⟨⟨hp2.1, hp1.1, hp7.1⟩, hn4⟩, hn4⟩, hn4⟩,
      ?_⟩

  generalize P.pow x n = X1 at *
  generalize P.pow (a + b * X1) p = X2 at *
  generalize I.sin (c + d * x) = X3 at *
  generalize I.cos (c + d * x) = X4 at *
  generalize eD1 : p + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_01_11Rule003BinomialPowerTimesSinReductionListCopyWithWrittenDivisors_holds_real : rubi04_01_11Rule003BinomialPowerTimesSinReductionListCopyWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_01_11Rule003BinomialPowerTimesSinReductionListCopyWithWrittenDivisors_holds_of_laws InterpretationLaws.real

theorem rubi04_01_11Rule003BinomialPowerTimesSinReductionListCopyWithWrittenDivisors_instance_real :
    let r := rubi04_01_11Rule003BinomialPowerTimesSinReductionListCopyWithWrittenDivisors
    let env : String → ℝ := fun s => if s = "n" then 1 / 2 else if s = "p" then 0 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real env c) ∧
      DefinedWithPowers FieldInterpretation.real PowerExtension.real env r.body := by
  norm_num [rubi04_01_11Rule003BinomialPowerTimesSinReductionListCopyWithWrittenDivisors, rubi04_01_11Rule003BinomialPowerTimesSinReductionListCopy, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]

theorem rubi04_01_11Rule003BinomialPowerTimesSinReductionListCopyWithWrittenDivisors_holds_complex : rubi04_01_11Rule003BinomialPowerTimesSinReductionListCopyWithWrittenDivisors.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| rubi04_01_11Rule003BinomialPowerTimesSinReductionListCopyWithWrittenDivisors_holds_of_laws InterpretationLaws.complex

theorem rubi04_01_11Rule003BinomialPowerTimesSinReductionListCopyWithWrittenDivisors_instance_complex :
    let r := rubi04_01_11Rule003BinomialPowerTimesSinReductionListCopyWithWrittenDivisors
    let env : String → ℂ := fun s => if s = "n" then 1 / 2 else if s = "p" then 0 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex env c) ∧
      DefinedWithPowers FieldInterpretation.complex PowerExtension.complex env r.body := by
  norm_num [rubi04_01_11Rule003BinomialPowerTimesSinReductionListCopyWithWrittenDivisors, rubi04_01_11Rule003BinomialPowerTimesSinReductionListCopy, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, FieldInterpretation.complex, PowerExtension.complex, intValue?_eq_some_iff]

/-- The three nonzero factors in the written integration-by-parts divisor. -/
def rubi04_01_11Rule004BinomialPowerTimesCosReductionWithWrittenDivisors : CalculusRule := { rubi04_01_11Rule004BinomialPowerTimesCosReduction with
  id := "integration.rubi04_01_11Rule004BinomialPowerTimesCosReductionWithWrittenDivisors"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.11 (e x)^m (a+b x^n)^p sin.m:4"
  conditions := [.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0)] }

set_option maxHeartbeats 500000 in
theorem rubi04_01_11Rule004BinomialPowerTimesCosReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_11Rule004BinomialPowerTimesCosReductionWithWrittenDivisors.conditions rubi04_01_11Rule004BinomialPowerTimesCosReductionWithWrittenDivisors.body rubi04_01_11Rule004BinomialPowerTimesCosReductionWithWrittenDivisors.result rubi04_01_11Rule004BinomialPowerTimesCosReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_11Rule004BinomialPowerTimesCosReductionWithWrittenDivisors) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_11Rule004BinomialPowerTimesCosReductionWithWrittenDivisors, rubi04_01_11Rule004BinomialPowerTimesCosReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "p" = p, env "c" = c, env "d" = d at *
  obtain ⟨hbn, hp⟩ := mul_ne_zero_iff.mp hc
  obtain ⟨hb, hn⟩ := mul_ne_zero_iff.mp hbn

  obtain ⟨H4, H5⟩ := hF
  have hn4 := hc
  have hx2 := L.pow.ne_zero _ _ H4
  have hx1 := L.pow_ne H4
  have hp1 := And.intro H4 (rfl : P.pow x n = P.pow x n)
  have hp4 := L.shift (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H4 rfl
    (by push_cast; ring) (by rw [zpow_one, zpow_neg_one])
  have hp7 := L.shift (e := p + 1) (r := P.pow (a + b * P.pow x n) p * (a + b * P.pow x n))
    1 1 H5 rfl (by push_cast; ring) (by rw [zpow_one, zpow_one])
  have hneg := L.pow_neg_defined H4
  have hnegv := L.pow_neg H4
  have ep : -1 * n = -n := by ring
  have ep' : -n + 1 + -1 = -n := by ring
  have ep'' : p + 1 + -1 = p := by ring
  have hp5 := And.intro hneg hnegv

  have hp2 := L.shift (e := -n + 1) (r := (P.pow x n)⁻¹ * x) 1 1 hneg rfl
    (by push_cast; ring) (by rw [zpow_one, zpow_one, hnegv])
  simp only [ep, ep', ep'', hp2.2, hnegv, hp4.2, hp7.2]
  refine ⟨⟨⟨hp5.1, hp1.1, hp7.1⟩, hp2.1, hp1.1, hp7.1⟩, ⟨⟨⟨⟨hp2.1, hp1.1, hp7.1⟩, hn4⟩, hn4⟩, hn4⟩,
      ?_⟩

  generalize P.pow x n = X1 at *
  generalize P.pow (a + b * X1) p = X2 at *
  generalize I.cos (c + d * x) = X3 at *
  generalize I.sin (c + d * x) = X4 at *
  generalize eD1 : p + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_01_11Rule004BinomialPowerTimesCosReductionWithWrittenDivisors_holds_real : rubi04_01_11Rule004BinomialPowerTimesCosReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_01_11Rule004BinomialPowerTimesCosReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.real

theorem rubi04_01_11Rule004BinomialPowerTimesCosReductionWithWrittenDivisors_instance_real :
    let r := rubi04_01_11Rule004BinomialPowerTimesCosReductionWithWrittenDivisors
    let env : String → ℝ := fun s => if s = "n" then 1 / 2 else if s = "p" then 0 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real env c) ∧
      DefinedWithPowers FieldInterpretation.real PowerExtension.real env r.body := by
  norm_num [rubi04_01_11Rule004BinomialPowerTimesCosReductionWithWrittenDivisors, rubi04_01_11Rule004BinomialPowerTimesCosReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]

theorem rubi04_01_11Rule004BinomialPowerTimesCosReductionWithWrittenDivisors_holds_complex : rubi04_01_11Rule004BinomialPowerTimesCosReductionWithWrittenDivisors.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| rubi04_01_11Rule004BinomialPowerTimesCosReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex

theorem rubi04_01_11Rule004BinomialPowerTimesCosReductionWithWrittenDivisors_instance_complex :
    let r := rubi04_01_11Rule004BinomialPowerTimesCosReductionWithWrittenDivisors
    let env : String → ℂ := fun s => if s = "n" then 1 / 2 else if s = "p" then 0 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex env c) ∧
      DefinedWithPowers FieldInterpretation.complex PowerExtension.complex env r.body := by
  norm_num [rubi04_01_11Rule004BinomialPowerTimesCosReductionWithWrittenDivisors, rubi04_01_11Rule004BinomialPowerTimesCosReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, FieldInterpretation.complex, PowerExtension.complex, intValue?_eq_some_iff]

/-- The three nonzero factors in the written integration-by-parts divisor. -/
def rubi04_01_11Rule004BinomialPowerTimesCosReductionListCopyWithWrittenDivisors : CalculusRule := { rubi04_01_11Rule004BinomialPowerTimesCosReductionListCopy with
  id := "integration.rubi04_01_11Rule004BinomialPowerTimesCosReductionListCopyWithWrittenDivisors"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.11 (e x)^m (a+b x^n)^p sin:4"
  conditions := [.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0)] }

set_option maxHeartbeats 500000 in
theorem rubi04_01_11Rule004BinomialPowerTimesCosReductionListCopyWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_11Rule004BinomialPowerTimesCosReductionListCopyWithWrittenDivisors.conditions rubi04_01_11Rule004BinomialPowerTimesCosReductionListCopyWithWrittenDivisors.body
        rubi04_01_11Rule004BinomialPowerTimesCosReductionListCopyWithWrittenDivisors.result rubi04_01_11Rule004BinomialPowerTimesCosReductionListCopyWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_11Rule004BinomialPowerTimesCosReductionListCopyWithWrittenDivisors) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_11Rule004BinomialPowerTimesCosReductionListCopyWithWrittenDivisors, rubi04_01_11Rule004BinomialPowerTimesCosReductionListCopy, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "p" = p, env "c" = c, env "d" = d at *
  obtain ⟨hbn, hp⟩ := mul_ne_zero_iff.mp hc
  obtain ⟨hb, hn⟩ := mul_ne_zero_iff.mp hbn

  obtain ⟨H4, H5⟩ := hF
  have hn4 := hc
  have hx2 := L.pow.ne_zero _ _ H4
  have hx1 := L.pow_ne H4
  have hp1 := And.intro H4 (rfl : P.pow x n = P.pow x n)
  have hp4 := L.shift (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H4 rfl
    (by push_cast; ring) (by rw [zpow_one, zpow_neg_one])
  have hp7 := L.shift (e := p + 1) (r := P.pow (a + b * P.pow x n) p * (a + b * P.pow x n))
    1 1 H5 rfl (by push_cast; ring) (by rw [zpow_one, zpow_one])
  have hneg := L.pow_neg_defined H4
  have hnegv := L.pow_neg H4
  have ep : -1 * n = -n := by ring
  have ep' : -n + 1 + -1 = -n := by ring
  have ep'' : p + 1 + -1 = p := by ring
  have hp5 := And.intro hneg hnegv

  have hp2 := L.shift (e := -n + 1) (r := (P.pow x n)⁻¹ * x) 1 1 hneg rfl
    (by push_cast; ring) (by rw [zpow_one, zpow_one, hnegv])
  simp only [ep, ep', ep'', hp2.2, hnegv, hp4.2, hp7.2]
  refine ⟨⟨⟨hp5.1, hp1.1, hp7.1⟩, hp2.1, hp1.1, hp7.1⟩, ⟨⟨⟨⟨hp2.1, hp1.1, hp7.1⟩, hn4⟩, hn4⟩, hn4⟩,
      ?_⟩

  generalize P.pow x n = X1 at *
  generalize P.pow (a + b * X1) p = X2 at *
  generalize I.cos (c + d * x) = X3 at *
  generalize I.sin (c + d * x) = X4 at *
  generalize eD1 : p + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_01_11Rule004BinomialPowerTimesCosReductionListCopyWithWrittenDivisors_holds_real : rubi04_01_11Rule004BinomialPowerTimesCosReductionListCopyWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_01_11Rule004BinomialPowerTimesCosReductionListCopyWithWrittenDivisors_holds_of_laws InterpretationLaws.real

theorem rubi04_01_11Rule004BinomialPowerTimesCosReductionListCopyWithWrittenDivisors_instance_real :
    let r := rubi04_01_11Rule004BinomialPowerTimesCosReductionListCopyWithWrittenDivisors
    let env : String → ℝ := fun s => if s = "n" then 1 / 2 else if s = "p" then 0 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real env c) ∧
      DefinedWithPowers FieldInterpretation.real PowerExtension.real env r.body := by
  norm_num [rubi04_01_11Rule004BinomialPowerTimesCosReductionListCopyWithWrittenDivisors, rubi04_01_11Rule004BinomialPowerTimesCosReductionListCopy, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]

theorem rubi04_01_11Rule004BinomialPowerTimesCosReductionListCopyWithWrittenDivisors_holds_complex : rubi04_01_11Rule004BinomialPowerTimesCosReductionListCopyWithWrittenDivisors.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| rubi04_01_11Rule004BinomialPowerTimesCosReductionListCopyWithWrittenDivisors_holds_of_laws InterpretationLaws.complex

theorem rubi04_01_11Rule004BinomialPowerTimesCosReductionListCopyWithWrittenDivisors_instance_complex :
    let r := rubi04_01_11Rule004BinomialPowerTimesCosReductionListCopyWithWrittenDivisors
    let env : String → ℂ := fun s => if s = "n" then 1 / 2 else if s = "p" then 0 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex env c) ∧
      DefinedWithPowers FieldInterpretation.complex PowerExtension.complex env r.body := by
  norm_num [rubi04_01_11Rule004BinomialPowerTimesCosReductionListCopyWithWrittenDivisors, rubi04_01_11Rule004BinomialPowerTimesCosReductionListCopy, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, FieldInterpretation.complex, PowerExtension.complex, intValue?_eq_some_iff]

end OSR.Rubi
