module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_03_02_01.StatedRules001To021WithProductsOfPowerAndLinearInTan
public import OSR.Rubi.Chapter04.Section04_03_02_01.StatedRules022To042WithTwoPowersOfLinearInTan
public import OSR.Toolkit.ReductionFormula
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Rubi.Chapter04.Section04_03.Lemmas
import OSR.Rubi.Chapter04.Section04_03_02_01.Lemmas
import OSR.Rubi.Chapter04.Section04_03_02_01.StatedRules043To058WithExpansionsInTanOrCot
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.Tangent
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.3.2.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_03_02_01Rule022SquareOfLinearInTanOverLinearInTanReduction with non-degeneracy conditions (numerically checked) -/
def rubi04_03_02_01Rule022SquareOfLinearInTanOverLinearInTanReductionNondegenerate : CalculusRule where
  id := "integration.rubi04_03_02_01Rule022SquareOfLinearInTanOverLinearInTanReductionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.2.1 (a+b tan)^m (c+d tan)^n:19"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2)) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.var "x")) (.pow (.pow (.var "b") (.int 2)) (.int (-1)))) (.app2 .mul (.app2 .mul (.pow (.var "d") (.int 2)) (.pow (.var "b") (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 2)) (.pow (.pow (.var "b") (.int 2)) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))),
    ("I2", (.app2 .mul (.int 1) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0),
    .ne (.pow (.var "b") (.int 2)) (.int 0)]
  priority := 12831
  description := "RUBI 4.3.2.1 #19"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.3 Tangent/4.3.2.1 (a+b tan)^m (c+d tan)^n:19" "4 Trig functions/4.3 Tangent/4.3.2.1 (a+b tan)^m (c+d tan)^n.m#19"

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi04_03_02_01Rule022SquareOfLinearInTanOverLinearInTanReductionNondegenerate_holds_real_integer_exponents : rubi04_03_02_01Rule022SquareOfLinearInTanOverLinearInTanReductionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_03_02_01Rule022SquareOfLinearInTanOverLinearInTanReductionNondegenerate.conditions rubi04_03_02_01Rule022SquareOfLinearInTanOverLinearInTanReductionNondegenerate.body
    rubi04_03_02_01Rule022SquareOfLinearInTanOverLinearInTanReductionNondegenerate.result rubi04_03_02_01Rule022SquareOfLinearInTanOverLinearInTanReductionNondegenerate.integrals
  intro env hc t hF
  have hb : env "b" ≠ 0 := by
    have h := hc (.ne (.pow (.var "b") (.int 2)) (.int 0)) (by simp [rubi04_03_02_01Rule022SquareOfLinearInTanOverLinearInTanReductionNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two] using h
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_03_02_01Rule022SquareOfLinearInTanOverLinearInTanReductionNondegenerate.body →
      Real.cos (env "e" + env "f" * w) ≠ 0 ∧ env "a" + env "b" *
          Real.tan (env "e" + env "f" * w) ≠ 0 := by
    intro w h
    simp [rubi04_03_02_01Rule022SquareOfLinearInTanOverLinearInTanReductionNondegenerate, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two] at h ⊢
    try tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_03_02_01Rule022SquareOfLinearInTanOverLinearInTanReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;>
    · filter_upwards [hF] with w hw
      have h := hD w hw
      simp [Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one] at h ⊢
      try tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi04_03_02_01Rule022SquareOfLinearInTanOverLinearInTanReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two] at h ⊢
    try tauto
  · simp only [rubi04_03_02_01Rule022SquareOfLinearInTanOverLinearInTanReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_03_02_01Rule022SquareOfLinearInTanOverLinearInTanReductionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_03_02_01Rule022SquareOfLinearInTanOverLinearInTanReductionNondegenerate.result) = fun w => env "d" *
            (2 * env "b" * env "c" - env "a" * env "d") * w * (env "b" ^ 2)⁻¹ + env "d" ^ 2 *
            (env "b")⁻¹ * Φ "I1" w + (env "b" * env "c" - env "a" * env "d") ^ 2 *
            (env "b" ^ 2)⁻¹ * Φ "I2" w := by
      funext w
      simp [rubi04_03_02_01Rule022SquareOfLinearInTanOverLinearInTanReductionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
      try ring
    rw [hfun]
    have h0 := hD t hF.self_of_nhds
    refine (((((hasDerivAt_id t).const_mul _).mul_const _).add (hΦ1.const_mul _)).add (hΦ2.const_mul _)).congr_deriv ?_
    simp [rubi04_03_02_01Rule022SquareOfLinearInTanOverLinearInTanReductionNondegenerate, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, -mul_eq_mul_left_iff,
        -mul_eq_mul_right_iff]
    obtain ⟨-, hD0⟩ := h0
    generalize Real.tan (env "e" + env "f" * t) = T at hD0 ⊢
    generalize hE : env "a" + env "b" * T = Dz at hD0 ⊢
    field_simp
    rw [← hE]
    ring

theorem rubi04_03_02_01Rule022SquareOfLinearInTanOverLinearInTanReductionNondegenerate_holds_complex_integer_exponents : rubi04_03_02_01Rule022SquareOfLinearInTanOverLinearInTanReductionNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi04_03_02_01Rule022SquareOfLinearInTanOverLinearInTanReductionNondegenerate.conditions rubi04_03_02_01Rule022SquareOfLinearInTanOverLinearInTanReductionNondegenerate.body
    rubi04_03_02_01Rule022SquareOfLinearInTanOverLinearInTanReductionNondegenerate.result rubi04_03_02_01Rule022SquareOfLinearInTanOverLinearInTanReductionNondegenerate.integrals
  intro env hc t hF
  have hb : env "b" ≠ 0 := by
    have h := hc (.ne (.pow (.var "b") (.int 2)) (.int 0)) (by simp [rubi04_03_02_01Rule022SquareOfLinearInTanOverLinearInTanReductionNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two] using h
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi04_03_02_01Rule022SquareOfLinearInTanOverLinearInTanReductionNondegenerate.body →
      Complex.cos (env "e" + env "f" * w) ≠ 0 ∧ env "a" + env "b" *
          Complex.tan (env "e" + env "f" * w) ≠ 0 := by
    intro w h
    simp [rubi04_03_02_01Rule022SquareOfLinearInTanOverLinearInTanReductionNondegenerate, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two] at h ⊢
    try tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_03_02_01Rule022SquareOfLinearInTanOverLinearInTanReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;>
    · filter_upwards [hF] with w hw
      have h := hD w hw
      simp [Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one] at h ⊢
      try tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi04_03_02_01Rule022SquareOfLinearInTanOverLinearInTanReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two] at h ⊢
    try tauto
  · simp only [rubi04_03_02_01Rule022SquareOfLinearInTanOverLinearInTanReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi04_03_02_01Rule022SquareOfLinearInTanOverLinearInTanReductionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_03_02_01Rule022SquareOfLinearInTanOverLinearInTanReductionNondegenerate.result) = fun w => env "d" *
            (2 * env "b" * env "c" - env "a" * env "d") * w * (env "b" ^ 2)⁻¹ + env "d" ^ 2 *
            (env "b")⁻¹ * Φ "I1" w + (env "b" * env "c" - env "a" * env "d") ^ 2 *
            (env "b" ^ 2)⁻¹ * Φ "I2" w := by
      funext w
      simp [rubi04_03_02_01Rule022SquareOfLinearInTanOverLinearInTanReductionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
      try ring
    rw [hfun]
    have h0 := hD t hF.self_of_nhds
    refine (((((hasDerivAt_id t).const_mul _).mul_const _).add (hΦ1.const_mul _)).add (hΦ2.const_mul _)).congr_deriv ?_
    simp [rubi04_03_02_01Rule022SquareOfLinearInTanOverLinearInTanReductionNondegenerate, eval, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two, -mul_eq_mul_left_iff,
        -mul_eq_mul_right_iff]
    obtain ⟨-, hD0⟩ := h0
    generalize Complex.tan (env "e" + env "f" * t) = T at hD0 ⊢
    generalize hE : env "a" + env "b" * T = Dz at hD0 ⊢
    field_simp
    rw [← hE]
    ring

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp]
  _root_.OSR.Rubi.rubi04_03_02_01Rule008PowerOfLinearInTanTimesLinearInTanReduction
  _root_.OSR.Rubi.rubi04_03_02_01Rule023PowerOfLinearInTanTimesSquareOfLinearInTanReduction
  _root_.OSR.Rubi.rubi04_03_02_01Rule007PowerOfLinearInTanTimesLinearInTanReduction
  _root_.OSR.Rubi.rubi04_03_02_01Rule024PowerOfLinearInTanTimesSquareOfLinearInTanReduction
  _root_.OSR.Toolkit.conditionBCPlusADNonzero
  _root_.OSR.Rubi.rubi04_03_02_01Rule046TwoPowersOfLinearInTanReduction
  _root_.OSR.Rubi.rubi04_03_02_01Rule049TwoPowersOfLinearInTanReduction
  _root_.OSR.Rubi.rubi04_03_02_01Rule051TwoPowersOfLinearInTanReduction
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.3.2.1 #21 fails over `ℂ`: at `a = c = 1`, `b = i`, `d = e = f = 0`, the integrand is constant
  and the result divides by `f`. -/
theorem rubi04_03_02_01Rule021PowerOfLinearInTanTimesSquareOfLinearInTanReduction_not_holds_complex :
    ¬rubi04_03_02_01Rule021PowerOfLinearInTanTimesSquareOfLinearInTanReduction.HoldsForAllExponents .complex := OSR.Calculus.CalculusRule.HoldsForAllExponents.not_of_off_all_cuts (by decide) <| by
  intro h
  let env : String → ℂ := fun s => if s = "a" then 1 else if s = "b" then Complex.I else if s = "c"
    then 1 else if s = "m" then -2 else 0
  have hcs : ∀ c ∈ rubi04_03_02_01Rule021PowerOfLinearInTanTimesSquareOfLinearInTanReduction.conditions, ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex env c := by
    simp [rubi04_03_02_01Rule021PowerOfLinearInTanTimesSquareOfLinearInTanReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.complex, FieldInterpretation.complex, env,
      Section04_03.exists_intValue_two]
    try norm_num [Complex.cpow_neg_one]
  have hF : ∀ᶠ v in 𝓝 (0 : ℂ), DefinedWithPowers FieldInterpretation.complex PowerExtension.complex
      (Function.update env "x" v) rubi04_03_02_01Rule021PowerOfLinearInTanTimesSquareOfLinearInTanReduction.body := by
    simp [rubi04_03_02_01Rule021PowerOfLinearInTanTimesSquareOfLinearInTanReduction, DefinedWithPowers, evalWithPowers, PowerExtension.complex, FieldInterpretation.complex, env, Function.update]
  have hG := ((h env hcs 0 hF).2 (fun s v => evalWithPowers FieldInterpretation.complex PowerExtension.complex
      (Function.update env "x" 0) ((rubi04_03_02_01Rule021PowerOfLinearInTanTimesSquareOfLinearInTanReduction.integrals.lookup s).getD rubi04_03_02_01Rule021PowerOfLinearInTanTimesSquareOfLinearInTanReduction.body)
        * v)
    (fun i hi => by
      have hJ : ((rubi04_03_02_01Rule021PowerOfLinearInTanTimesSquareOfLinearInTanReduction.integrals.lookup i.1).getD rubi04_03_02_01Rule021PowerOfLinearInTanTimesSquareOfLinearInTanReduction.body) = i.2 := by
        simp [rubi04_03_02_01Rule021PowerOfLinearInTanTimesSquareOfLinearInTanReduction] at hi
        rcases hi with rfl <;> rfl
      rw [hJ]
      exact ((hasDerivAt_id' (0 : ℂ)).const_mul _).congr_deriv (mul_one _))).1.self_of_nhds
  simp [rubi04_03_02_01Rule021PowerOfLinearInTanTimesSquareOfLinearInTanReduction, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, PowerExtension.complex, FieldInterpretation.complex, env,
    Function.update,
    Section04_03.exists_intValue_two, Section04_03_02_01.exists_intValue_neg_two, Section04_03.neg_one_not_nonneg_integer] at hG

end

/-! Integrands that are monomials in two functions of the argument. -/

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- `rubi04_03_02_01Rule021PowerOfLinearInTanTimesSquareOfLinearInTanReduction` where the denominators of the result are not zero. -/
def rubi04_03_02_01Rule021PowerOfLinearInTanTimesSquareOfLinearInTanReductionNondegenerate : CalculusRule := {rubi04_03_02_01Rule021PowerOfLinearInTanTimesSquareOfLinearInTanReduction with
  id := rubi04_03_02_01Rule021PowerOfLinearInTanTimesSquareOfLinearInTanReduction.id ++ "Nondegenerate"
  conditions := rubi04_03_02_01Rule021PowerOfLinearInTanTimesSquareOfLinearInTanReduction.conditions ++ [.ne (.var "f") (.int 0)]}

theorem rubi04_03_02_01Rule021PowerOfLinearInTanTimesSquareOfLinearInTanReductionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_02_01Rule021PowerOfLinearInTanTimesSquareOfLinearInTanReductionNondegenerate.conditions rubi04_03_02_01Rule021PowerOfLinearInTanTimesSquareOfLinearInTanReductionNondegenerate.body
        rubi04_03_02_01Rule021PowerOfLinearInTanTimesSquareOfLinearInTanReductionNondegenerate.result rubi04_03_02_01Rule021PowerOfLinearInTanTimesSquareOfLinearInTanReductionNondegenerate.integrals := by
  refine L.reduction_holds (derivative% rubi04_03_02_01Rule021PowerOfLinearInTanTimesSquareOfLinearInTanReductionNondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_03_02_01Rule021PowerOfLinearInTanTimesSquareOfLinearInTanReductionNondegenerate, rubi04_03_02_01Rule021PowerOfLinearInTanTimesSquareOfLinearInTanReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined,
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
      env "d" = d at *
  obtain ⟨H1, Ho1, hq1, H2⟩ := hc
  have hv1 : a ≠ 0 := fun h => H1 (by
      rw [h, (pow_eq_zero_iff two_ne_zero).1 (show b ^ 2 = 0 by
        linear_combination 1 * (hq1 - a * h))]; ring)
  obtain ⟨⟨H3, H4⟩, H5⟩ := hF
  have hp1 := L.shift (v := a + b * I.tan (e + f * x)) (e := m + -1) (r := P.pow (a + b * I.tan
      (e + f * x)) m * (a + b * I.tan (e + f * x))⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := a + b * I.tan (e + f * x)) (e := m + 1) (r := P.pow (a + b * I.tan
      (e + f * x)) m * (a + b * I.tan (e + f * x))) 1 1 H4 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  have hn1 : m ≠ 0 := fun h0 => Ho1.elim (fun Ho1' => O.combination _ _ _ _ 1 0 1
      (by decide) Ho1' Ho1' (by push_cast; linear_combination (-1) * h0)) (fun Ho1' =>
      (by norm_num : (-1 : 𝕜) ≠ 0) (by linear_combination h0 - (-1) * Ho1'))
  have hn2 : 2 * a ^ 3 * f * m ≠ 0 := by
    rw [show 2 * a ^ 3 * f * m = 2 * f * m * a ^ 3 by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H2)) (hn1)) (pow_ne_zero _ hv1)
  refine ⟨⟨⟨H5, hp2.1⟩, H5⟩, ⟨⟨⟨⟨H5, H4⟩, hn2⟩, mul_ne_zero (by norm_num) (pow_ne_zero _ (hv1))⟩,
      fun _ => FunctionHasDerivativeAt.tan L.fn H5 rfl⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (a + b * I.tan (e + f * x)) m *
      (a ^ 2 * c ^ 2 + 4 * a ^ 2 * c * d * I.tan (e + f * x) + 2 * a ^ 2 * d ^ 2 * I.tan
      (e + f * x) ^ 2 - a ^ 2 * d ^ 2 + 4 * a * b * c * d * I.tan
      (e + f * x) ^ 2 + 2 * a * b * c * d + 2 * a * b * d ^ 2 * I.tan
      (e + f * x) ^ 3 + b ^ 2 * d ^ 2 * I.tan (e + f * x) ^ 2 + b ^ 2 * d ^ 2))) / (2 * a ^ 3 *
      (a + b * I.tan (e + f * x)))) hq1 ?_
  have hx1 : a + b * I.tan (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H4)
  generalize I.tan (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize eD1 : a + b * X1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_03_02_01Rule021PowerOfLinearInTanTimesSquareOfLinearInTanReductionNondegenerate_holds_complex : rubi04_03_02_01Rule021PowerOfLinearInTanTimesSquareOfLinearInTanReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi04_03_02_01Rule021PowerOfLinearInTanTimesSquareOfLinearInTanReductionNondegenerate_holds_of_laws InterpretationLaws.complex .complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_03_02_01Rule022SquareOfLinearInTanOverLinearInTanReduction_holds_complex_integer_exponents : rubi04_03_02_01Rule022SquareOfLinearInTanOverLinearInTanReduction.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_03_02_01Rule022SquareOfLinearInTanOverLinearInTanReductionNondegenerate) rfl [(.ne (.pow (.var "b") (.int 2)) (.int 0))]
    (by simp [rubi04_03_02_01Rule022SquareOfLinearInTanOverLinearInTanReduction, rubi04_03_02_01Rule022SquareOfLinearInTanOverLinearInTanReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi04_03_02_01Rule022SquareOfLinearInTanOverLinearInTanReduction])
      have h1 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0)) (by simp [rubi04_03_02_01Rule022SquareOfLinearInTanOverLinearInTanReduction])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_03_02_01Rule022SquareOfLinearInTanOverLinearInTanReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_03_02_01Rule022SquareOfLinearInTanOverLinearInTanReductionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_03_02_01Rule022SquareOfLinearInTanOverLinearInTanReduction_holds_real_integer_exponents : rubi04_03_02_01Rule022SquareOfLinearInTanOverLinearInTanReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_03_02_01Rule022SquareOfLinearInTanOverLinearInTanReductionNondegenerate) rfl [(.ne (.pow (.var "b") (.int 2)) (.int 0))]
    (by simp [rubi04_03_02_01Rule022SquareOfLinearInTanOverLinearInTanReduction, rubi04_03_02_01Rule022SquareOfLinearInTanOverLinearInTanReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi04_03_02_01Rule022SquareOfLinearInTanOverLinearInTanReduction])
      have h1 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0)) (by simp [rubi04_03_02_01Rule022SquareOfLinearInTanOverLinearInTanReduction])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_03_02_01Rule022SquareOfLinearInTanOverLinearInTanReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_03_02_01Rule022SquareOfLinearInTanOverLinearInTanReductionNondegenerate_holds_real_integer_exponents
