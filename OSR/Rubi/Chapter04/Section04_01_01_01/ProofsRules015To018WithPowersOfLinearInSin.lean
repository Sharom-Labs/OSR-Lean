module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_01_01.StatedRules001To036
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Toolkit.CarriedIntegrand
import OSR.Toolkit.ConstantFactorSubstitution
import OSR.Toolkit.Sine
import OSR.Toolkit.SubstitutionRule
import OSR.Toolkit.SummandsAndFactors
import OSR.Toolkit.TrigReduction
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.1.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_01_01_01Rule018OneOverSqrtOfLinearInSinSubstitution with non-degeneracy conditions (numerically checked) -/
def rubi04_01_01_01Rule018OneOverSqrtOfLinearInSinSubstitutionNondegenerate : CalculusRule where
  id := "integration.rubi04_01_01_01Rule018OneOverSqrtOfLinearInSinSubstitutionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n:16"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int 2)) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.int (-2)) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.int (-1)) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b", "c", "d"]
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 19359
  description := "RUBI 4.1.1.1 #16"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n:16" "4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n.m#16"

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology
open OSR.Toolkit
open Lean.Parser.Tactic
local syntax "rnorm" simpArgs (location)? : tactic
macro_rules
  | `(tactic| rnorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem rubi04_01_01_01Rule018OneOverSqrtOfLinearInSinSubstitutionNondegenerate_holds_real_integer_exponents : rubi04_01_01_01Rule018OneOverSqrtOfLinearInSinSubstitutionNondegenerate.Holds .real := by
  apply substitution_holds_with_constant_factor rubi04_01_01_01Rule018OneOverSqrtOfLinearInSinSubstitutionNondegenerate.body (rubi04_01_01_01Rule018OneOverSqrtOfLinearInSinSubstitutionNondegenerate.integrals[0]!).2 (rubi04_01_01_01Rule018OneOverSqrtOfLinearInSinSubstitutionNondegenerate.substs[0]!).2
    (leftFactorOrSelf rubi04_01_01_01Rule018OneOverSqrtOfLinearInSinSubstitutionNondegenerate.result) (by decide) (by decide)
  intro env hc t hF
  have im : intValue? (-1:ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have g0 := hc _ (show rubi04_01_01_01Rule018OneOverSqrtOfLinearInSinSubstitutionNondegenerate.conditions[0]! ∈ rubi04_01_01_01Rule018OneOverSqrtOfLinearInSinSubstitutionNondegenerate.conditions by simp [rubi04_01_01_01Rule018OneOverSqrtOfLinearInSinSubstitutionNondegenerate])
  rnorm [rubi04_01_01_01Rule018OneOverSqrtOfLinearInSinSubstitutionNondegenerate,Condition.Holds,Defined,eval,FieldInterpretation.real,im,i2] at g0
  have g1 := hc _ (show rubi04_01_01_01Rule018OneOverSqrtOfLinearInSinSubstitutionNondegenerate.conditions[1]! ∈ rubi04_01_01_01Rule018OneOverSqrtOfLinearInSinSubstitutionNondegenerate.conditions by simp [rubi04_01_01_01Rule018OneOverSqrtOfLinearInSinSubstitutionNondegenerate])
  rnorm [rubi04_01_01_01Rule018OneOverSqrtOfLinearInSinSubstitutionNondegenerate,Condition.Holds,Defined,eval,FieldInterpretation.real,im,i2] at g1
  have pt := hF.self_of_nhds
  rnorm [rubi04_01_01_01Rule018OneOverSqrtOfLinearInSinSubstitutionNondegenerate,leftFactorOrSelf,Defined,eval,FieldInterpretation.real,im,i2] at pt hF ⊢
  let a := env "a"
  let b := env "b"
  let c := env "c"
  let d := env "d"
  change d≠0 at g1
  let θ := c+d*t
  let P := linearInSineValue a b θ
  let S := Real.sqrt P
  have hab : a^2=b^2 := by change a^2+ -b^2=0 at g0; linarith
  have sn : S≠0 := pt.2
  have hp : 0<P := Real.sqrt_pos.mp (lt_of_le_of_ne (Real.sqrt_nonneg _) sn.symm)
  have sq : S^2=P := Real.sq_sqrt hp.le
  let U := bTimesCosineOverSqrtOfLinearInSineValue a b θ
  obtain ⟨uu,du⟩ := hasDerivAt_cosine_over_sqrt_linear_in_sine (e:=c) (f:=d) (t:=t) hab hp
  change U^2=a-b*Real.sin θ at uu
  let H (u : ℝ) := 2*a+ -u^2
  have idH : H U=P := by dsimp only [H, P, linearInSineValue]; linarith
  have hn : H U ≠ 0 := by rw [idH]; exact hp.ne'
  have hu := (show Continuous H by dsimp [H]; fun_prop).continuousAt.eventually_ne hn
  refine ⟨g1,hF,hu,_,du,?_⟩
  change S⁻¹ = -(2*d⁻¹*(H U)⁻¹*(-(d*S/2)))
  rw [idH,← sq]
  field_simp [g1,sn]

end

/-! Integrands that are monomials in two functions of the argument. -/

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_01_01_01Rule016PowerOfLinearInSinReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_01_01Rule016PowerOfLinearInSinReduction.conditions rubi04_01_01_01Rule016PowerOfLinearInSinReduction.body rubi04_01_01_01Rule016PowerOfLinearInSinReduction.result rubi04_01_01_01Rule016PowerOfLinearInSinReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_01_01Rule016PowerOfLinearInSinReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_01_01Rule016PowerOfLinearInSinReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  obtain ⟨hq1, ⟨k1, hi1⟩, Hg1, H1, H2, H3, H4⟩ := hc
  obtain rfl : n = (k1 : 𝕜) + 1 / 2 := by linear_combination hi1
  have hr1 := L.root_of_half _ _ (k1 + 1) hF (by push_cast; ring)
  have hb1 : (a + b * I.sin (c + d * x)) ^ k1 = (a + b * I.sin (c + d * x)) ^ k1 := rfl
  have hp1 := L.pow_eq_of_half_integer_exponent (v := a + b * I.sin (c + d * x)) (e := (k1 : 𝕜) + 1 / 2) (r := I.root
      (a + b * I.sin (c + d * x)) 2 * (a + b * I.sin (c + d * x)) ^ k1) k1 hF
      (by push_cast; ring) (by
          rw [hb1] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hz1 : (a + b * I.sin (c + d * x)) ^ (k1 - 1) = (a + b * I.sin (c + d * x)) ^ k1 *
      (a + b * I.sin (c + d * x))⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ hF) 1 (-1) (by ring)
      (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb2 : (a + b * I.sin (c + d * x)) ^ (k1 - 1) = (a + b * I.sin (c + d * x)) ^ k1 *
      (a + b * I.sin (c + d * x))⁻¹ := hz1
  have hp2 := L.pow_eq_of_half_integer_exponent (v := a + b * I.sin (c + d * x)) (e := (k1 : 𝕜) + 1 / 2 + -1 * 1) (r :=
      I.root (a + b * I.sin (c + d * x)) 2 * ((a + b * I.sin (c + d * x)) ^ k1 * (a + b * I.sin
      (c + d * x))⁻¹)) (k1 - 1) (L.root_pow _ _ hr1 (L.pow.ne_zero _ _ hF))
      (by push_cast; ring) (by
          rw [hb2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hz2 : (a + b * I.sin (c + d * x)) ^ (k1 - 2) = (a + b * I.sin (c + d * x)) ^ k1 *
      ((a + b * I.sin (c + d * x)) ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ hF) 1 (-2)
      (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb3 : (a + b * I.sin (c + d * x)) ^ (k1 - 2) = (a + b * I.sin (c + d * x)) ^ k1 *
      ((a + b * I.sin (c + d * x)) ^ 2)⁻¹ := hz2
  have hp3 := L.pow_eq_of_half_integer_exponent (v := a + b * I.sin (c + d * x)) (e := (k1 : 𝕜) + 1 / 2 + -1 * 1 + -1)
      (r := I.root (a + b * I.sin (c + d * x)) 2 * ((a + b * I.sin (c + d * x)) ^ k1 *
      ((a + b * I.sin (c + d * x)) ^ 2)⁻¹)) (k1 - 2) (L.root_pow _ _ hr1 (L.pow.ne_zero _ _ hF))
      (by push_cast; ring) (by
          rw [hb3] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, and_true]
  refine ⟨hp2.1, ⟨⟨hp2.1, mul_ne_zero (H3) (H4)⟩, H4⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-((a + b * I.sin (c + d * x)) ^ k1 * b ^ 2 * I.root (a + b * I.sin
      (c + d * x)) 2 * (2 * (k1 : 𝕜) - 1))) / ((2 * (k1 : 𝕜) + 1) * (a + b * I.sin
      (c + d * x)) ^ 2)) (L.fn.cos_sq_eq (c + d * x)) ?_
  refine eq_of_eq_add_mul_sub (((a + b * I.sin (c + d * x)) ^ k1 * I.root (a + b * I.sin (c + d * x)) 2 *
      (2 * (k1 : 𝕜) - 1)) / ((2 * (k1 : 𝕜) + 1) * (a + b * I.sin (c + d * x)) ^ 2)) hq1 ?_
  have hx1 : a + b * I.sin (c + d * x) ≠ 0 := (L.pow.ne_zero _ _ hF)
  rw [show 2 * (k1 : 𝕜) + 1 = 2 * ((k1 : 𝕜) + 1 / 2) by ring]
  generalize I.sin (c + d * x) = X1 at *
  generalize I.root (a + b * X1) 2 = X2 at *
  generalize (a + b * X1) ^ k1 = X3 at *
  generalize I.cos (c + d * x) = X4 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : (k1 : 𝕜) + 1 / 2 = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rubi04_01_01_01Rule016PowerOfLinearInSinReduction_holds_real : rubi04_01_01_01Rule016PowerOfLinearInSinReduction.HoldsForAllExponents .real := rubi04_01_01_01Rule016PowerOfLinearInSinReduction_holds_of_laws InterpretationLaws.real

theorem rubi04_01_01_01Rule016PowerOfLinearInSinReduction_holds_complex : rubi04_01_01_01Rule016PowerOfLinearInSinReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_01_01_01Rule016PowerOfLinearInSinReduction_holds_of_laws InterpretationLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_01_01_01Rule015SqrtOfLinearInSinClosedForm_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_01_01Rule015SqrtOfLinearInSinClosedForm.conditions
      (.app2 .add (.app2 .mul (.int 0) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b")
          (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int
          (-1)))) rubi04_01_01_01Rule015SqrtOfLinearInSinClosedForm.body)
      rubi04_01_01_01Rule015SqrtOfLinearInSinClosedForm.result rubi04_01_01_01Rule015SqrtOfLinearInSinClosedForm.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_01_01Rule015SqrtOfLinearInSinClosedForm) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_01_01Rule015SqrtOfLinearInSinClosedForm, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨hq1, H1, H2, H3⟩ := hc
  obtain ⟨H4, H5⟩ := hF
  have hn1 : d * I.root (a + b * I.sin (c + d * x)) 2 ≠ 0 := by
    rw [show d * I.root (a + b * I.sin (c + d * x)) 2 = d * I.root (a + b * I.sin
        (c + d * x)) 2 by ring]
    exact mul_ne_zero (H3) ((L.root_ne_zero H5 H4))
  refine ⟨⟨⟨H5, hn1⟩, fun _ => H4⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((b ^ 2) / (I.root (a + b * I.sin (c + d * x)) 2 * (a + b * I.sin
      (c + d * x)))) (L.fn.cos_sq_eq (c + d * x)) ?_
  have hs1 := L.root_sq _ H5
  refine eq_of_eq_add_mul_sub ((-1) / I.root (a + b * I.sin (c + d * x)) 2) hs1 ?_
  refine eq_of_eq_add_mul_sub ((-1) / (I.root (a + b * I.sin (c + d * x)) 2 * (a + b * I.sin
      (c + d * x)))) hq1 ?_
  have hx1 : I.root (a + b * I.sin (c + d * x)) 2 ≠ 0 := (L.root_ne_zero H5 H4)
  generalize I.sin (c + d * x) = X1 at *
  generalize I.root (a + b * X1) 2 = X2 at *
  generalize I.cos (c + d * x) = X3 at *
  generalize eD1 : a + b * X1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_01_01_01Rule015SqrtOfLinearInSinClosedForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_01_01Rule015SqrtOfLinearInSinClosedForm.heads rubi04_01_01_01Rule015SqrtOfLinearInSinClosedForm .real :=
  ⟨by
      simp [AllHeadsHaveMeaning, rubi04_01_01_01Rule015SqrtOfLinearInSinClosedForm.heads], fun E _ => ⟨excludedPointsAreIsolatedForAllExponents_const_add_mul_sin (TrigAndExpLaws.realWithHeads E)
        (by decide) (by decide) (by decide)
    (by decide) fun _ hc => ⟨env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 2) rfl)),
      env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 3) rfl))⟩,
    ((rubi04_01_01_01Rule015SqrtOfLinearInSinClosedForm_holds_of_laws (InterpretationLaws.realWithHeads E)).holds_away_from_excluded_expression _).antiderivative_holds_of_no_integrals⟩⟩

theorem rubi04_01_01_01Rule015SqrtOfLinearInSinClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_01_01Rule015SqrtOfLinearInSinClosedForm.heads rubi04_01_01_01Rule015SqrtOfLinearInSinClosedForm .complex := .of_off_all_cuts (by decide) <|
  ⟨by
      simp [AllHeadsHaveMeaning, rubi04_01_01_01Rule015SqrtOfLinearInSinClosedForm.heads], fun E _ => ⟨excludedPointsAreIsolatedForAllExponents_const_add_mul_sin
        (TrigAndExpLaws.complexWithHeads E) (by decide) (by decide) (by decide)
    (by decide) fun _ hc => ⟨env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 2) rfl)),
      env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 3) rfl))⟩,
    ((rubi04_01_01_01Rule015SqrtOfLinearInSinClosedForm_holds_of_laws (InterpretationLaws.complexWithHeads E)).holds_away_from_excluded_expression _).antiderivative_holds_of_no_integrals⟩⟩

theorem rubi04_01_01_01Rule017OneOverLinearInSinClosedForm_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_01_01Rule017OneOverLinearInSinClosedForm.conditions rubi04_01_01_01Rule017OneOverLinearInSinClosedForm.body rubi04_01_01_01Rule017OneOverLinearInSinClosedForm.result rubi04_01_01_01Rule017OneOverLinearInSinClosedForm.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_01_01Rule017OneOverLinearInSinClosedForm) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_01_01Rule017OneOverLinearInSinClosedForm, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨hq1, H1, H2, H3⟩ := hc
  have hn1 : d * (b + a * I.sin (c + d * x)) ≠ 0 := by
    rw [show d * (b + a * I.sin (c + d * x)) = d * (a * I.sin (c + d * x) + b) by ring]
    exact mul_ne_zero (H3) ((fun h => mul_ne_zero H1 hF (by
        linear_combination (1) * b * h + 1 * hq1)))
  refine ⟨hn1, ?_⟩
  refine eq_of_eq_add_mul_sub ((a) / (a * I.sin (c + d * x) + b) ^ 2) (L.fn.cos_sq_eq (c + d * x)) ?_
  refine eq_of_eq_add_mul_sub ((-((I.sin (c + d * x) - 1) * (I.sin (c + d * x) + 1))) / ((a + b * I.sin
      (c + d * x)) * (a * I.sin (c + d * x) + b) ^ 2)) hq1 ?_
  have hn2 : b + a * I.sin (c + d * x) ≠ 0 := fun h => (fun h => mul_ne_zero H1 hF
      (by linear_combination (1) * b * h + 1 * hq1))
    (show a * I.sin (c + d * x) + b = 0 by linear_combination h)
  rw [show a * I.sin (c + d * x) + b = b + a * I.sin (c + d * x) by ring]
  generalize I.sin (c + d * x) = X1 at *
  generalize I.cos (c + d * x) = X2 at *
  generalize eD1 : b + a * X1 = D1 at *
  generalize eD2 : a + b * X1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi04_01_01_01Rule017OneOverLinearInSinClosedForm_holds_real : rubi04_01_01_01Rule017OneOverLinearInSinClosedForm.HoldsForAllExponents .real := (rubi04_01_01_01Rule017OneOverLinearInSinClosedForm_holds_of_laws InterpretationLaws.real).antiderivative_holds_of_no_integrals

theorem rubi04_01_01_01Rule017OneOverLinearInSinClosedForm_holds_complex : rubi04_01_01_01Rule017OneOverLinearInSinClosedForm.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    (rubi04_01_01_01Rule017OneOverLinearInSinClosedForm_holds_of_laws InterpretationLaws.complex).antiderivative_holds_of_no_integrals

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_01_01_01Rule018OneOverSqrtOfLinearInSinSubstitution_holds_real_integer_exponents : rubi04_01_01_01Rule018OneOverSqrtOfLinearInSinSubstitution.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_01_01Rule018OneOverSqrtOfLinearInSinSubstitutionNondegenerate) rfl []
    (by simp [rubi04_01_01_01Rule018OneOverSqrtOfLinearInSinSubstitution, rubi04_01_01_01Rule018OneOverSqrtOfLinearInSinSubstitutionNondegenerate]) (by simp)
    rubi04_01_01_01Rule018OneOverSqrtOfLinearInSinSubstitutionNondegenerate_holds_real_integer_exponents
