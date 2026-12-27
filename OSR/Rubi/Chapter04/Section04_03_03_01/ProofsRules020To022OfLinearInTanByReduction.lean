module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_03_03_01.StatedRules001To031
public import OSR.Toolkit.ReductionFormula
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.Tangent
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.3.3.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_03_03_01Rule020SquareOfLinearInTanTimesLinearInTanOverLinearInTanReduction with non-degeneracy conditions (numerically checked) -/
def rubi04_03_03_01Rule020SquareOfLinearInTanTimesLinearInTanOverLinearInTanReductionNondegenerate : CalculusRule where
  id := "integration.rubi04_03_03_01Rule020SquareOfLinearInTanTimesLinearInTanOverLinearInTanReductionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.3.1 (a+b tan)^m (c+d tan)^n (A+B tan):19"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2)) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "B")) (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .mul (.var "d") (.var "f")) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "d") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "a") (.int 2)) (.var "A")) (.var "d")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.var "B")) (.var "c"))) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "A")) (.var "b")) (.app2 .mul (.var "B") (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))))) (.var "d")) (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.var "A") (.pow (.var "b") (.int 2))) (.var "d")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "B")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "d"))))) (.pow (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "A", "B"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0),
    .ne (.app2 .add (.pow (.var "c") (.int 2)) (.pow (.var "d") (.int 2))) (.int 0),
    .ne (.app2 .mul (.var "d") (.var "f")) (.int 0)]
  priority := 12683
  description := "RUBI 4.3.3.1 #19"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.3 Tangent/4.3.3.1 (a+b tan)^m (c+d tan)^n (A+B tan):19" "4 Trig functions/4.3 Tangent/4.3.3.1 (a+b tan)^m (c+d tan)^n (A+B tan).m#19"

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi04_03_03_01Rule020SquareOfLinearInTanTimesLinearInTanOverLinearInTanReductionNondegenerate_holds_real_integer_exponents : rubi04_03_03_01Rule020SquareOfLinearInTanTimesLinearInTanOverLinearInTanReductionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_03_03_01Rule020SquareOfLinearInTanTimesLinearInTanOverLinearInTanReductionNondegenerate.conditions rubi04_03_03_01Rule020SquareOfLinearInTanTimesLinearInTanOverLinearInTanReductionNondegenerate.body
    rubi04_03_03_01Rule020SquareOfLinearInTanTimesLinearInTanOverLinearInTanReductionNondegenerate.result rubi04_03_03_01Rule020SquareOfLinearInTanTimesLinearInTanOverLinearInTanReductionNondegenerate.integrals
  intro env hc t hF
  have hdf := hc (.ne (.app2 .mul (.var "d") (.var "f")) (.int 0)) (by simp [rubi04_03_03_01Rule020SquareOfLinearInTanTimesLinearInTanOverLinearInTanReductionNondegenerate])
  have hd : env "d" ≠ 0 := by intro h0; simp [Condition.Holds, Defined, eval, h0] at hdf
  have hf : env "f" ≠ 0 := by intro h0; simp [Condition.Holds, Defined, eval, h0] at hdf
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_03_03_01Rule020SquareOfLinearInTanTimesLinearInTanOverLinearInTanReductionNondegenerate.body →
      Real.cos (env "e" + env "f" * w) ≠ 0 ∧ env "c" + env "d" *
          Real.tan (env "e" + env "f" * w) ≠ 0 := by
    intro w h
    simp [rubi04_03_03_01Rule020SquareOfLinearInTanTimesLinearInTanOverLinearInTanReductionNondegenerate, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two] at h ⊢
    try tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_03_03_01Rule020SquareOfLinearInTanTimesLinearInTanOverLinearInTanReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two] at h ⊢
    try tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi04_03_03_01Rule020SquareOfLinearInTanTimesLinearInTanOverLinearInTanReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two] at h ⊢
    try tauto
  · simp only [rubi04_03_03_01Rule020SquareOfLinearInTanTimesLinearInTanOverLinearInTanReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ1 := hΦ
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_03_03_01Rule020SquareOfLinearInTanTimesLinearInTanOverLinearInTanReductionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_03_03_01Rule020SquareOfLinearInTanTimesLinearInTanOverLinearInTanReductionNondegenerate.result) = fun w => env "b" ^ 2 * env "B" *
            Real.tan (env "e" + env "f" * w) * (env "d" * env "f")⁻¹ + (env "d")⁻¹ * Φ "I1" w := by
      funext w
      simp [rubi04_03_03_01Rule020SquareOfLinearInTanTimesLinearInTanOverLinearInTanReductionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    rw [hfun]
    have h0 := hD t hF.self_of_nhds
    have hT := Toolkit.hasDerivAt_real_tan_linear (env "e") (env "f") t h0.1
    refine (((hT.const_mul _).mul_const _).add (hΦ1.const_mul _)).congr_deriv ?_
    simp [rubi04_03_03_01Rule020SquareOfLinearInTanTimesLinearInTanOverLinearInTanReductionNondegenerate, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, -mul_eq_mul_left_iff,
        -mul_eq_mul_right_iff]
    obtain ⟨-, hD0⟩ := h0
    generalize Real.tan (env "e" + env "f" * t) = T at hD0 ⊢
    generalize hE : env "c" + env "d" * T = Dz at hD0 ⊢
    field_simp
    rw [← hE]
    ring

theorem rubi04_03_03_01Rule020SquareOfLinearInTanTimesLinearInTanOverLinearInTanReductionNondegenerate_holds_complex_integer_exponents : rubi04_03_03_01Rule020SquareOfLinearInTanTimesLinearInTanOverLinearInTanReductionNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi04_03_03_01Rule020SquareOfLinearInTanTimesLinearInTanOverLinearInTanReductionNondegenerate.conditions rubi04_03_03_01Rule020SquareOfLinearInTanTimesLinearInTanOverLinearInTanReductionNondegenerate.body
    rubi04_03_03_01Rule020SquareOfLinearInTanTimesLinearInTanOverLinearInTanReductionNondegenerate.result rubi04_03_03_01Rule020SquareOfLinearInTanTimesLinearInTanOverLinearInTanReductionNondegenerate.integrals
  intro env hc t hF
  have hdf := hc (.ne (.app2 .mul (.var "d") (.var "f")) (.int 0)) (by simp [rubi04_03_03_01Rule020SquareOfLinearInTanTimesLinearInTanOverLinearInTanReductionNondegenerate])
  have hd : env "d" ≠ 0 := by intro h0; simp [Condition.Holds, Defined, eval, h0] at hdf
  have hf : env "f" ≠ 0 := by intro h0; simp [Condition.Holds, Defined, eval, h0] at hdf
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi04_03_03_01Rule020SquareOfLinearInTanTimesLinearInTanOverLinearInTanReductionNondegenerate.body →
      Complex.cos (env "e" + env "f" * w) ≠ 0 ∧ env "c" + env "d" *
          Complex.tan (env "e" + env "f" * w) ≠ 0 := by
    intro w h
    simp [rubi04_03_03_01Rule020SquareOfLinearInTanTimesLinearInTanOverLinearInTanReductionNondegenerate, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two] at h ⊢
    try tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_03_03_01Rule020SquareOfLinearInTanTimesLinearInTanOverLinearInTanReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two] at h ⊢
    try tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi04_03_03_01Rule020SquareOfLinearInTanTimesLinearInTanOverLinearInTanReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two] at h ⊢
    try tauto
  · simp only [rubi04_03_03_01Rule020SquareOfLinearInTanTimesLinearInTanOverLinearInTanReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ1 := hΦ
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi04_03_03_01Rule020SquareOfLinearInTanTimesLinearInTanOverLinearInTanReductionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_03_03_01Rule020SquareOfLinearInTanTimesLinearInTanOverLinearInTanReductionNondegenerate.result) = fun w => env "b" ^ 2 * env "B" *
            Complex.tan (env "e" + env "f" * w) * (env "d" * env "f")⁻¹ + (env "d")⁻¹ * Φ "I1" w :=
            by
      funext w
      simp [rubi04_03_03_01Rule020SquareOfLinearInTanTimesLinearInTanOverLinearInTanReductionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    rw [hfun]
    have h0 := hD t hF.self_of_nhds
    have hT := Toolkit.hasDerivAt_complex_tan_linear (env "e") (env "f") t h0.1
    refine (((hT.const_mul _).mul_const _).add (hΦ1.const_mul _)).congr_deriv ?_
    simp [rubi04_03_03_01Rule020SquareOfLinearInTanTimesLinearInTanOverLinearInTanReductionNondegenerate, eval, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two, -mul_eq_mul_left_iff,
        -mul_eq_mul_right_iff]
    obtain ⟨-, hD0⟩ := h0
    generalize Complex.tan (env "e" + env "f" * t) = T at hD0 ⊢
    generalize hE : env "c" + env "d" * T = Dz at hD0 ⊢
    field_simp
    rw [← hE]
    ring

end

/-! Integrands that are monomials in two functions of the argument. -/

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- `rubi04_03_03_01Rule021TwoPowersOfLinearInTanTimesLinearInTanReduction` where the denominators of the result are not zero. -/
def rubi04_03_03_01Rule021TwoPowersOfLinearInTanTimesLinearInTanReductionNondegenerate : CalculusRule := {rubi04_03_03_01Rule021TwoPowersOfLinearInTanTimesLinearInTanReduction with
  id := rubi04_03_03_01Rule021TwoPowersOfLinearInTanTimesLinearInTanReduction.id ++ "Nondegenerate"
  conditions := rubi04_03_03_01Rule021TwoPowersOfLinearInTanTimesLinearInTanReduction.conditions ++ [.ne (.app2 .add (.var "m") (.var "n")) (.int 0)]}

theorem rubi04_03_03_01Rule021TwoPowersOfLinearInTanTimesLinearInTanReductionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_03_01Rule021TwoPowersOfLinearInTanTimesLinearInTanReductionNondegenerate.conditions rubi04_03_03_01Rule021TwoPowersOfLinearInTanTimesLinearInTanReductionNondegenerate.body
        rubi04_03_03_01Rule021TwoPowersOfLinearInTanTimesLinearInTanReductionNondegenerate.result rubi04_03_03_01Rule021TwoPowersOfLinearInTanTimesLinearInTanReductionNondegenerate.integrals := by
  refine L.reduction_holds (derivative% rubi04_03_03_01Rule021TwoPowersOfLinearInTanTimesLinearInTanReductionNondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_03_03_01Rule021TwoPowersOfLinearInTanTimesLinearInTanReductionNondegenerate, rubi04_03_03_01Rule021TwoPowersOfLinearInTanTimesLinearInTanReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined,
      TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "c" = c,
      env "d" = d, env "n" = n, env "A" = A, env "B" = B at *
  obtain ⟨H1, H2, H3, Ho1, -, -, -, -, H4, H5, H6, H7, H8, H9⟩ := hc
  obtain ⟨⟨⟨H10, H11⟩, H12, H13⟩, H14⟩ := hF
  have hp1 := L.shift (v := a + b * I.tan (e + f * x)) (e := m + -1 * 1) (r := P.pow (a + b * I.tan
      (e + f * x)) m * (a + b * I.tan (e + f * x))⁻¹) 1 (-1) H11 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + 1) (r := P.pow (c + d * I.tan
      (e + f * x)) n * (c + d * I.tan (e + f * x))) 1 1 H13 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := a + b * I.tan (e + f * x)) (e := m + -1 * 1 + -1) (r := P.pow
      (a + b * I.tan (e + f * x)) m * ((a + b * I.tan (e + f * x)) ^ 2)⁻¹) 1 (-2) H11 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + 1 + -1) (r := P.pow (c + d * I.tan
      (e + f * x)) n) 1 0 H13 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp5 := L.shift (v := a + b * I.tan (e + f * x)) (e := m + -1 * 2) (r := P.pow (a + b * I.tan
      (e + f * x)) m * ((a + b * I.tan (e + f * x)) ^ 2)⁻¹) 1 (-2) H11 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, and_true]
  refine ⟨⟨⟨⟨H14, hp5.1⟩, H14, H13⟩, H14, H14⟩, ⟨⟨⟨⟨⟨H14, hp1.1⟩, H14, hp2.1⟩, mul_ne_zero
      (mul_ne_zero (H6) (H5)) (H9)⟩, mul_ne_zero (H6) (H9)⟩, fun _ => FunctionHasDerivativeAt.tan L.fn H14 rfl,
      fun _ => FunctionHasDerivativeAt.tan L.fn H14 rfl⟩, ?_⟩
  have hx1 : a + b * I.tan (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H11)
  generalize I.tan (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize P.pow (c + d * X1) n = X3 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : m + n = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi04_03_03_01Rule021TwoPowersOfLinearInTanTimesLinearInTanReductionNondegenerate_holds_real : rubi04_03_03_01Rule021TwoPowersOfLinearInTanTimesLinearInTanReductionNondegenerate.HoldsForAllExponents .real :=
    rubi04_03_03_01Rule021TwoPowersOfLinearInTanTimesLinearInTanReductionNondegenerate_holds_of_laws InterpretationLaws.real

theorem rubi04_03_03_01Rule021TwoPowersOfLinearInTanTimesLinearInTanReductionNondegenerate_holds_complex : rubi04_03_03_01Rule021TwoPowersOfLinearInTanTimesLinearInTanReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi04_03_03_01Rule021TwoPowersOfLinearInTanTimesLinearInTanReductionNondegenerate_holds_of_laws InterpretationLaws.complex

theorem rubi04_03_03_01Rule022TwoPowersOfLinearInTanTimesLinearInTanReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_03_01Rule022TwoPowersOfLinearInTanTimesLinearInTanReduction.conditions rubi04_03_03_01Rule022TwoPowersOfLinearInTanTimesLinearInTanReduction.body rubi04_03_03_01Rule022TwoPowersOfLinearInTanTimesLinearInTanReduction.result rubi04_03_03_01Rule022TwoPowersOfLinearInTanTimesLinearInTanReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_03_03_01Rule022TwoPowersOfLinearInTanTimesLinearInTanReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_03_03_01Rule022TwoPowersOfLinearInTanTimesLinearInTanReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "c" = c,
      env "d" = d, env "n" = n, env "A" = A, env "B" = B at *
  obtain ⟨H1, H2, H3, Ho1, Hg1, Ho2, -, -, H4, H5, H6, H7, H8⟩ := hc
  obtain ⟨⟨⟨H9, H10⟩, H11, H12⟩, H13⟩ := hF
  have hp1 := L.shift (v := a + b * I.tan (e + f * x)) (e := m + 1) (r := P.pow (a + b * I.tan
      (e + f * x)) m * (a + b * I.tan (e + f * x))) 1 1 H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := a + b * I.tan (e + f * x)) (e := m + 1 + -1) (r := P.pow (a + b * I.tan
      (e + f * x)) m) 1 0 H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + -1) (r := P.pow (c + d * I.tan
      (e + f * x)) n * (c + d * I.tan (e + f * x))⁻¹) 1 (-1) H12 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + -1 * 1) (r := P.pow (c + d * I.tan
      (e + f * x)) n * (c + d * I.tan (e + f * x))⁻¹) 1 (-1) H12 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  have hn1 : m + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : f * (m + 1) * (a ^ 2 + b ^ 2) ≠ 0 := by
    rw [show f * (m + 1) * (a ^ 2 + b ^ 2) = (m + 1) * f * (a ^ 2 + b ^ 2) by ring]
    exact mul_ne_zero (mul_ne_zero (hn1) (H5)) (H2)
  have hn3 : b * (m + 1) * (a ^ 2 + b ^ 2) ≠ 0 := by
    rw [show b * (m + 1) * (a ^ 2 + b ^ 2) = (m + 1) * b * (a ^ 2 + b ^ 2) by ring]
    exact mul_ne_zero (mul_ne_zero (hn1) (H4)) (H2)
  refine ⟨⟨⟨⟨H13, hp1.1⟩, H13, hp4.1⟩, H13, H13⟩, ⟨⟨⟨⟨⟨H13, hp1.1⟩, H13, H12⟩, hn2⟩, hn3⟩,
      fun _ => FunctionHasDerivativeAt.tan L.fn H13 rfl, fun _ => FunctionHasDerivativeAt.tan L.fn H13 rfl⟩, ?_⟩
  have hx1 : c + d * I.tan (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H12)
  have hn4 : m + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize I.tan (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize P.pow (c + d * X1) n = X3 at *
  generalize eD1 : c + d * X1 = D1 at *
  generalize eD2 : m + 1 = D2 at *
  generalize eD3 : a ^ 2 + b ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi04_03_03_01Rule022TwoPowersOfLinearInTanTimesLinearInTanReduction_holds_real : rubi04_03_03_01Rule022TwoPowersOfLinearInTanTimesLinearInTanReduction.HoldsForAllExponents .real := rubi04_03_03_01Rule022TwoPowersOfLinearInTanTimesLinearInTanReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi04_03_03_01Rule022TwoPowersOfLinearInTanTimesLinearInTanReduction_holds_complex : rubi04_03_03_01Rule022TwoPowersOfLinearInTanTimesLinearInTanReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_03_03_01Rule022TwoPowersOfLinearInTanTimesLinearInTanReduction_holds_of_laws InterpretationLaws.complex .complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_03_03_01Rule020SquareOfLinearInTanTimesLinearInTanOverLinearInTanReduction_holds_complex_integer_exponents : rubi04_03_03_01Rule020SquareOfLinearInTanTimesLinearInTanOverLinearInTanReduction.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_03_03_01Rule020SquareOfLinearInTanTimesLinearInTanOverLinearInTanReductionNondegenerate) rfl [(.ne (.app2 .mul (.var "d") (.var "f")) (.int 0))]
    (by simp [rubi04_03_03_01Rule020SquareOfLinearInTanTimesLinearInTanOverLinearInTanReduction, rubi04_03_03_01Rule020SquareOfLinearInTanTimesLinearInTanOverLinearInTanReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi04_03_03_01Rule020SquareOfLinearInTanTimesLinearInTanOverLinearInTanReduction])
      have h1 := h (.ne (.app2 .add (.pow (.var "c") (.int 2)) (.pow (.var "d") (.int 2))) (.int 0)) (by simp [rubi04_03_03_01Rule020SquareOfLinearInTanTimesLinearInTanOverLinearInTanReduction])
      have h2 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_03_03_01Rule020SquareOfLinearInTanTimesLinearInTanOverLinearInTanReduction])
      have h3 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_03_03_01Rule020SquareOfLinearInTanTimesLinearInTanOverLinearInTanReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_03_03_01Rule020SquareOfLinearInTanTimesLinearInTanOverLinearInTanReductionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_03_03_01Rule020SquareOfLinearInTanTimesLinearInTanOverLinearInTanReduction_holds_real_integer_exponents : rubi04_03_03_01Rule020SquareOfLinearInTanTimesLinearInTanOverLinearInTanReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_03_03_01Rule020SquareOfLinearInTanTimesLinearInTanOverLinearInTanReductionNondegenerate) rfl [(.ne (.app2 .mul (.var "d") (.var "f")) (.int 0))]
    (by simp [rubi04_03_03_01Rule020SquareOfLinearInTanTimesLinearInTanOverLinearInTanReduction, rubi04_03_03_01Rule020SquareOfLinearInTanTimesLinearInTanOverLinearInTanReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi04_03_03_01Rule020SquareOfLinearInTanTimesLinearInTanOverLinearInTanReduction])
      have h1 := h (.ne (.app2 .add (.pow (.var "c") (.int 2)) (.pow (.var "d") (.int 2))) (.int 0)) (by simp [rubi04_03_03_01Rule020SquareOfLinearInTanTimesLinearInTanOverLinearInTanReduction])
      have h2 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_03_03_01Rule020SquareOfLinearInTanTimesLinearInTanOverLinearInTanReduction])
      have h3 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_03_03_01Rule020SquareOfLinearInTanTimesLinearInTanOverLinearInTanReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_03_03_01Rule020SquareOfLinearInTanTimesLinearInTanOverLinearInTanReductionNondegenerate_holds_real_integer_exponents
