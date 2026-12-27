module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_02_01.StatedRules002To046
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.LinearCombinationOfIntegrals
import OSR.Toolkit.ReductionFormula
import OSR.Toolkit.Secant
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.5.2.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR.Toolkit
open OSR OSR.Calculus OSR.IntegrationFindings

def rubi04_05_02_01Rule024SqrtOfLinearInCscOverLinearInCscExpansionNondegenerate : CalculusRule where
  id := "integration.rubi04_05_02_01Rule024SqrtOfLinearInCscOverLinearInCscExpansionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.2.1 (a+b sec)^m (c+d sec)^n:24"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2)) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.pow (.var "c") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.pow (.var "c") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2)) (.int (-1))))),
    ("I2", (.app2 .mul (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2)) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2)))) (.int 0),
    .ne (.var "c") (.int 0),
    .or (.ne (.var "f") (.int 0)) (.ne (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.var "e")))) (.int 0))]
  priority := 13717
  description := "RUBI 4.5.2.1 #24"
  provenance := _root_.OSR.Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.5 Secant/4.5.2.1 (a+b sec)^m (c+d sec)^n:24" "4 Trig functions/4.5 Secant/4.5.2.1 (a+b sec)^m (c+d sec)^n.m#24"

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

theorem rubi04_05_02_01Rule024SqrtOfLinearInCscOverLinearInCscExpansionNondegenerate_holds_real_integer_exponents_second_proof : rubi04_05_02_01Rule024SqrtOfLinearInCscOverLinearInCscExpansionNondegenerate.Holds .real := by
  refine two_integral_expansion_holds_with_definedness rubi04_05_02_01Rule024SqrtOfLinearInCscOverLinearInCscExpansionNondegenerate.body (rubi04_05_02_01Rule024SqrtOfLinearInCscOverLinearInCscExpansionNondegenerate.integrals[0]!).2 (rubi04_05_02_01Rule024SqrtOfLinearInCscOverLinearInCscExpansionNondegenerate.integrals[1]!).2 (.app2 .mul (.var "a") (.pow (.var "c") (.int (-1)))) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.pow (.var "c") (.int (-1)))) (by decide) (by decide) ?_
  intro env hc t hF
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have im : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have g1 := hc _ (show rubi04_05_02_01Rule024SqrtOfLinearInCscOverLinearInCscExpansionNondegenerate.conditions[1]! ∈ rubi04_05_02_01Rule024SqrtOfLinearInCscOverLinearInCscExpansionNondegenerate.conditions by simp [rubi04_05_02_01Rule024SqrtOfLinearInCscOverLinearInCscExpansionNondegenerate])
  norm_num [rubi04_05_02_01Rule024SqrtOfLinearInCscOverLinearInCscExpansionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, i2, im] at g1
  have g3 := hc _ (show rubi04_05_02_01Rule024SqrtOfLinearInCscOverLinearInCscExpansionNondegenerate.conditions[3]! ∈ rubi04_05_02_01Rule024SqrtOfLinearInCscOverLinearInCscExpansionNondegenerate.conditions by simp [rubi04_05_02_01Rule024SqrtOfLinearInCscOverLinearInCscExpansionNondegenerate])
  norm_num [rubi04_05_02_01Rule024SqrtOfLinearInCscOverLinearInCscExpansionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, i2, im] at g3
  have g4 := hc _ (show rubi04_05_02_01Rule024SqrtOfLinearInCscOverLinearInCscExpansionNondegenerate.conditions[4]! ∈ rubi04_05_02_01Rule024SqrtOfLinearInCscOverLinearInCscExpansionNondegenerate.conditions by simp [rubi04_05_02_01Rule024SqrtOfLinearInCscOverLinearInCscExpansionNondegenerate])
  norm_num [rubi04_05_02_01Rule024SqrtOfLinearInCscOverLinearInCscExpansionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, i2, im] at g4
  have nonneg : ∀ᶠ v in 𝓝 t, 0 ≤ env "a" + env "b"*RealFunctions.csc (env "e"+env "f"*v) := by
    filter_upwards [hF] with v hv
    norm_num [rubi04_05_02_01Rule024SqrtOfLinearInCscOverLinearInCscExpansionNondegenerate, Defined, eval, FieldInterpretation.real, im] at hv
    tauto
  have hsin : Real.sin (env "e"+env "f"*t) ≠ 0 := by
    have H := hF.self_of_nhds
    norm_num [rubi04_05_02_01Rule024SqrtOfLinearInCscOverLinearInCscExpansionNondegenerate, Defined, eval, FieldInterpretation.real, im] at H
    tauto
  have guard : env "f" ≠ 0 ∨ env "a"+env "b"*RealFunctions.csc (env "e") ≠ 0 := by tauto
  have pos := Toolkit.csc_radicand_pos g1 guard hsin nonneg
  have hpos : ∀ᶠ v in 𝓝 t, 0 < env "a" + env "b"*RealFunctions.csc (env "e"+env "f"*v) := by
    have hr : ContinuousAt (fun v : ℝ => env "a" + env "b"*RealFunctions.csc (env "e"+env "f"*v)) t := by
      simp only [RealFunctions.csc, one_div]
      fun_prop (disch := assumption)
    exact hr.tendsto.eventually (eventually_gt_nhds pos)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · norm_num [Defined, eval, FieldInterpretation.real, im]; assumption
  · norm_num [Defined, eval, FieldInterpretation.real, im]; assumption
  · filter_upwards [hF, hpos] with v hv hp
    have hroot := (Real.sqrt_pos.2 hp).ne'
    norm_num [rubi04_05_02_01Rule024SqrtOfLinearInCscOverLinearInCscExpansionNondegenerate, Defined, eval, FieldInterpretation.real, im] at hv ⊢
    tauto
  · filter_upwards [hF, hpos] with v hv hp
    have hroot := (Real.sqrt_pos.2 hp).ne'
    norm_num [rubi04_05_02_01Rule024SqrtOfLinearInCscOverLinearInCscExpansionNondegenerate, Defined, eval, FieldInterpretation.real, im] at hv ⊢
    tauto
  · have hd := hF.self_of_nhds
    norm_num [rubi04_05_02_01Rule024SqrtOfLinearInCscOverLinearInCscExpansionNondegenerate, Defined, eval, FieldInterpretation.real, im] at hd
    repeat' casesm* _ ∧ _
    have hroot := (Real.sqrt_pos.2 pos).ne'
    have hsquare := Real.sq_sqrt pos.le
    norm_num [rubi04_05_02_01Rule024SqrtOfLinearInCscOverLinearInCscExpansionNondegenerate, eval, FieldInterpretation.real, im]
    generalize RealFunctions.csc (env "e"+env "f"*t) = S at *
    generalize Real.sqrt (env "a"+env "b"*S) = R at *
    field_simp [*]
    grobner

end

section
open OSR OSR.Toolkit

theorem rubi04_05_02_01Rule024SqrtOfLinearInCscOverLinearInCscExpansionNondegenerate_holds_real_integer_exponents : rubi04_05_02_01Rule024SqrtOfLinearInCscOverLinearInCscExpansionNondegenerate.Holds .real := by
  show rubi04_05_02_01Rule024SqrtOfLinearInCscOverLinearInCscExpansionNondegenerateCopy.Holds .real
  exact rubi04_05_02_01Rule024SqrtOfLinearInCscOverLinearInCscExpansionNondegenerate_holds_real_integer_exponents_second_proof

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 4.5.2.1 #22: splitting into two integrals. -/
theorem rubi04_05_02_01Rule022PowerOfLinearInCscTimesLinearInCscExpansion_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_02_01Rule022PowerOfLinearInCscTimesLinearInCscExpansion.conditions
      rubi04_05_02_01Rule022PowerOfLinearInCscTimesLinearInCscExpansion.body rubi04_05_02_01Rule022PowerOfLinearInCscTimesLinearInCscExpansion.result
      rubi04_05_02_01Rule022PowerOfLinearInCscTimesLinearInCscExpansion.integrals := by
  intro env hcs t hF
  simp [rubi04_05_02_01Rule022PowerOfLinearInCscTimesLinearInCscExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨hn1, -⟩ := hcs
  have hba0 := fc.csc_ne _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := fc.csc_ne _ hbc.self_of_nhds
  refine ⟨by tauto, fun Φ h1 h2 => ?_⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  clear hba hbb hbc h1 h2
  simp only [fc.csc_eq] at *
  generalize P.pow (a + b * (I.sin (e + f * t))⁻¹) m = W1 at *
  have hsc1 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  generalize hz2 : a + b * sn1⁻¹ = z2 at *
  generalize hw1 : b * c + -(a * d) = w1 at *
  field_simp

theorem rubi04_05_02_01Rule022PowerOfLinearInCscTimesLinearInCscExpansion_holds_real : rubi04_05_02_01Rule022PowerOfLinearInCscTimesLinearInCscExpansion.HoldsForAllExponents .real :=
  rubi04_05_02_01Rule022PowerOfLinearInCscTimesLinearInCscExpansion_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_05_02_01Rule022PowerOfLinearInCscTimesLinearInCscExpansion_holds_complex : rubi04_05_02_01Rule022PowerOfLinearInCscTimesLinearInCscExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_05_02_01Rule022PowerOfLinearInCscTimesLinearInCscExpansion_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_05_02_01Rule025ThreeHalvesPowerOfLinearInCscOverLinearInCscExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_02_01Rule025ThreeHalvesPowerOfLinearInCscOverLinearInCscExpansion.conditions rubi04_05_02_01Rule025ThreeHalvesPowerOfLinearInCscOverLinearInCscExpansion.body rubi04_05_02_01Rule025ThreeHalvesPowerOfLinearInCscOverLinearInCscExpansion.result rubi04_05_02_01Rule025ThreeHalvesPowerOfLinearInCscOverLinearInCscExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_02_01Rule025ThreeHalvesPowerOfLinearInCscOverLinearInCscExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "c" = c, env "d" = d at *
  obtain ⟨H1, -, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨⟨H7, H8⟩, H9, H10⟩ := hF
  replace H8 := H8.resolve_left (InterpretationLaws.not_exists_int_and_of_not_dvd 3 2 (by decide) (by norm_num))
  have hr1 := L.root_of_half _ _ 2 H8 (by push_cast; ring)
  have hp1 := L.pow_eq_of_half_integer_exponent (v := a + b * I.fn .csc (e + f * x)) (e := 3 * 2⁻¹) (r := I.root
      (a + b * I.fn .csc (e + f * x)) 2 * (a + b * I.fn .csc (e + f * x))) 1 H8
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, and_true]
  refine ⟨⟨⟨H9, hr1⟩, ⟨H9, H9, hr1⟩, H9, H10⟩, ⟨H5, H5⟩, ?_⟩
  generalize I.fn .csc (e + f * x) = X1 at *
  generalize I.root (a + b * X1) 2 = X2 at *
  generalize eD1 : c + d * X1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_05_02_01Rule025ThreeHalvesPowerOfLinearInCscOverLinearInCscExpansion_holds_real : rubi04_05_02_01Rule025ThreeHalvesPowerOfLinearInCscOverLinearInCscExpansion.HoldsForAllExponents .real := rubi04_05_02_01Rule025ThreeHalvesPowerOfLinearInCscOverLinearInCscExpansion_holds_of_laws InterpretationLaws.real

theorem rubi04_05_02_01Rule025ThreeHalvesPowerOfLinearInCscOverLinearInCscExpansion_holds_complex : rubi04_05_02_01Rule025ThreeHalvesPowerOfLinearInCscOverLinearInCscExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_05_02_01Rule025ThreeHalvesPowerOfLinearInCscOverLinearInCscExpansion_holds_of_laws InterpretationLaws.complex

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_05_02_01Rule023SqrtOfLinearInCscOverLinearInCscExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_02_01Rule023SqrtOfLinearInCscOverLinearInCscExpansion.conditions rubi04_05_02_01Rule023SqrtOfLinearInCscOverLinearInCscExpansion.body rubi04_05_02_01Rule023SqrtOfLinearInCscOverLinearInCscExpansion.result rubi04_05_02_01Rule023SqrtOfLinearInCscOverLinearInCscExpansion.integrals := by
  refine L.reduction_holds (derivative% rubi04_05_02_01Rule023SqrtOfLinearInCscOverLinearInCscExpansion) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_02_01Rule023SqrtOfLinearInCscOverLinearInCscExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "c" = c, env "d" = d at *
  have H5 := hc
  obtain ⟨⟨H7, H8⟩, H9, H10⟩ := hF
  refine ⟨⟨⟨H9, H8⟩, ⟨H9, H9, H8⟩, H9, H10⟩, ⟨H5, H5⟩, ?_⟩
  generalize I.fn .csc (e + f * x) = X1 at *
  generalize I.root (a + b * X1) 2 = X2 at *
  generalize eD1 : c + d * X1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_05_02_01Rule023SqrtOfLinearInCscOverLinearInCscExpansion_holds_real : rubi04_05_02_01Rule023SqrtOfLinearInCscOverLinearInCscExpansion.HoldsForAllExponents .real := rubi04_05_02_01Rule023SqrtOfLinearInCscOverLinearInCscExpansion_holds_of_laws InterpretationLaws.real

theorem rubi04_05_02_01Rule023SqrtOfLinearInCscOverLinearInCscExpansion_holds_complex : rubi04_05_02_01Rule023SqrtOfLinearInCscOverLinearInCscExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_05_02_01Rule023SqrtOfLinearInCscOverLinearInCscExpansion_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_05_02_01Rule024SqrtOfLinearInCscOverLinearInCscExpansion_holds_real_integer_exponents : rubi04_05_02_01Rule024SqrtOfLinearInCscOverLinearInCscExpansion.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_05_02_01Rule024SqrtOfLinearInCscOverLinearInCscExpansionNondegenerate) rfl [(.or (.ne (.var "f") (.int 0)) (.ne (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.var "e")))) (.int 0)))]
    (by simp [rubi04_05_02_01Rule024SqrtOfLinearInCscOverLinearInCscExpansion, rubi04_05_02_01Rule024SqrtOfLinearInCscOverLinearInCscExpansionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi04_05_02_01Rule024SqrtOfLinearInCscOverLinearInCscExpansion])
      have h1 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_05_02_01Rule024SqrtOfLinearInCscOverLinearInCscExpansion])
      have h2 := h (.ne (.var "a") (.int 0)) (by simp [rubi04_05_02_01Rule024SqrtOfLinearInCscOverLinearInCscExpansion])
      have h3 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_05_02_01Rule024SqrtOfLinearInCscOverLinearInCscExpansion])
      have h4 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_05_02_01Rule024SqrtOfLinearInCscOverLinearInCscExpansion])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_05_02_01Rule024SqrtOfLinearInCscOverLinearInCscExpansionNondegenerate_holds_real_integer_exponents
