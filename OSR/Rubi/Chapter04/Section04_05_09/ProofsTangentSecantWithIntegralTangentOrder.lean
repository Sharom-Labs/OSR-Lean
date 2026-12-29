module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_09.StatedRules019To020
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.SubstitutionRule
import OSR.Toolkit.TanCarry

@[expose] public section
noncomputable section

/-! # Rubi section 4.5.9: tangent substitution at integral tangent order -/

namespace OSR.Rubi

/-! The coordinate `y = tan(d+ex)/f(d,e)` needs both written divisors.
The source tangent power separates at integer order, and the secant
powers descend through `sec² = 1 + tan²` at even order. The affine
trinomial is unchanged as a value; no nonzero tests on its coefficients
or its exponent are used. -/

section

open OSR OSR.Calculus OSR.FractionalPower

/-- Integral tangent order, even secant order and the written divisors suffice. -/
def rubi04_05_09Rule019TanPowerTimesPowerOfTrinomialInSecSubstitutionAtIntegralTangentOrder : CalculusRule := { rubi04_05_09Rule019TanPowerTimesPowerOfTrinomialInSecSubstitution with
  id := "integration.rubi04_05_09Rule019TanPowerTimesPowerOfTrinomialInSecSubstitutionAtIntegralTangentOrder"
  legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.9 trig^m (a+b sec^n+c sec^(2 n))^p:25"
  conditions := [.ne (.fn "f" (.args [(.var "d"), (.var "e")])) (.int 0),
    .eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .int (.var "m"),
    .int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))),
    .ne (.var "e") (.int 0)] }

noncomputable def rubi04_05_09Rule019TanPowerTimesPowerOfTrinomialInSecSubstitutionAtIntegralTangentOrder.heads : List HeadSemantics := []

theorem rubi04_05_09Rule019TanPowerTimesPowerOfTrinomialInSecSubstitutionAtIntegralTangentOrder_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P rubi04_05_09Rule019TanPowerTimesPowerOfTrinomialInSecSubstitutionAtIntegralTangentOrder.x rubi04_05_09Rule019TanPowerTimesPowerOfTrinomialInSecSubstitutionAtIntegralTangentOrder.conditions rubi04_05_09Rule019TanPowerTimesPowerOfTrinomialInSecSubstitutionAtIntegralTangentOrder.body rubi04_05_09Rule019TanPowerTimesPowerOfTrinomialInSecSubstitutionAtIntegralTangentOrder.result
      rubi04_05_09Rule019TanPowerTimesPowerOfTrinomialInSecSubstitutionAtIntegralTangentOrder.integrals rubi04_05_09Rule019TanPowerTimesPowerOfTrinomialInSecSubstitutionAtIntegralTangentOrder.substs :=
  substitutionHoldsForAllExponents_const_mul_apply_linear (fun _ _ => rfl) (by decide) fun env hc => by
    obtain ⟨_, jm, hm⟩ := hc _ (List.mem_of_getElem? (i := 2) rfl)
    have hm := (I.toInt?_eq _ _).1 hm
    obtain ⟨jn, hn⟩ := exists_even_int_eq_parameter K (n := "n") (hc _ (List.mem_of_getElem? (i := 3) rfl))
    have hn2 := eq_two_mul_even_of_condition (hc _ (List.mem_of_getElem? (i := 1) rfl)) hn
    have hb0 : env "e" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 4) rfl))
    have hδ := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have s := ConstantValue.function_of_two_parameters (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 0) rfl)).1 ⟨by
      decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := TrigSubstitutionFrame.of_linear_argument (e := "d") ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ hb0 hδ s (.mul
      (.pow_succ K s hδ (by decide) (by decide) hm) (.inv K (.var (m := "e") (by decide) (by decide))
      hb0))
    refine ⟨_, _, _, _, fr.trig_function_over_delta K _, fr.exists_strict_deriv_and_equalValues_of_quadratic_derivative (C := I.cos) (evalWithPowers I P env (.fn "f" (.args
      [.var "d", .var "e"])) ^ jm) (.tan A) (by field_simp) (fun _ h => A.tan_of _ h) (fun
      _ _ h h₁ => ⟨h, h₁⟩) fun v hF => ?_⟩
    have hC0 : I.cos _ ≠ 0 := fr.cos_ne_zero_of_tan_occurs A (by decide) hF
    refine ⟨hC0, fun S hφ hq1 => ?_⟩
    have hT : evalWithPowers I P _ (.app1 .tan _) = _ := congrArg (I.tan) hφ
    have hE : evalWithPowers I P _ (.app1 .sec _) = _ := (congrArg (I.fn .sec) hφ).trans (A.sec_eq _)
    have hq2 := A.cos_sq_eq_inv_one_add_tan_sq _ hC0
    exact EqualValuesUpToFactor.congr (by simp only [mul_one]) (EqualValuesUpToPowerQuotient.equalValuesUpToFactor_div_base K hq1 (S.one_add_sq_mul_sq_defined_and_eq K rfl) (.mul
      hq1 (S.trig_pow_up_to_power_quotient K hT hm (by decide)) (EqualValues.equalValuesUpToPowerQuotient (.pow (.app2 _ (.app2 _ (S.var (by decide))
      (.app2 _ (S.var (by decide)) (S.sec_even_pow_eq_one_add_sq_pow K rfl hq1 hq2 hE hn (.half K (S.hasIntegerValue_variable (m := "n") hn
      (by decide)) (jn) (by ring)) (by ring)))) (.app2 _ (S.var (by decide)) (S.sec_even_pow_eq_one_add_sq_pow K rfl hq1
      hq2 hE hn2 (S.hasIntegerValue_variable (m := "n") hn (by decide)) (by ring)))) (S.var (by decide)) (by
      decide)))) (by simp))

theorem rubi04_05_09Rule019TanPowerTimesPowerOfTrinomialInSecSubstitutionAtIntegralTangentOrder_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_09Rule019TanPowerTimesPowerOfTrinomialInSecSubstitutionAtIntegralTangentOrder.heads rubi04_05_09Rule019TanPowerTimesPowerOfTrinomialInSecSubstitutionAtIntegralTangentOrder .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_05_09Rule019TanPowerTimesPowerOfTrinomialInSecSubstitutionAtIntegralTangentOrder.heads], fun E _ =>
    rubi04_05_09Rule019TanPowerTimesPowerOfTrinomialInSecSubstitutionAtIntegralTangentOrder_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)⟩

theorem rubi04_05_09Rule019TanPowerTimesPowerOfTrinomialInSecSubstitutionAtIntegralTangentOrder_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_09Rule019TanPowerTimesPowerOfTrinomialInSecSubstitutionAtIntegralTangentOrder.heads rubi04_05_09Rule019TanPowerTimesPowerOfTrinomialInSecSubstitutionAtIntegralTangentOrder .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_05_09Rule019TanPowerTimesPowerOfTrinomialInSecSubstitutionAtIntegralTangentOrder.heads], fun E _ =>
    rubi04_05_09Rule019TanPowerTimesPowerOfTrinomialInSecSubstitutionAtIntegralTangentOrder_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)⟩

/-- At odd tangent order the printed `a`, `b`, and `p` selectors can fail. -/
noncomputable def evenTangentSecantSample (v : String) : ℝ :=
  if v = "d" then Real.pi / 4 else if v = "c" ∨ v = "e" ∨ v = "m" then 1 else 0

/-- Interpret the opaque stationary scale as 1 for the instance. -/
noncomputable def evenTangentSecantInstanceHeads : HeadInterpretation ℝ :=
  { HeadInterpretation.none with fn := fun _ _ => 1, fnDefined := fun _ _ => True }


theorem rubi04_05_09Rule019TanPowerTimesPowerOfTrinomialInSecSubstitutionAtIntegralTangentOrder_instance :
    let r := rubi04_05_09Rule019TanPowerTimesPowerOfTrinomialInSecSubstitutionAtIntegralTangentOrder
    let I := FieldInterpretation.real.withHeadInterpretation evenTangentSecantInstanceHeads
    let P := PowerExtension.realWithHeads evenTangentSecantInstanceHeads
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P
      evenTangentSecantSample c) ∧
    DefinedWithPowers I P
      (Function.update evenTangentSecantSample "x" 0) r.body := by
  have h2 : (Real.sqrt 2 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.2 (by norm_num)
  norm_num [rubi04_05_09Rule019TanPowerTimesPowerOfTrinomialInSecSubstitutionAtIntegralTangentOrder, rubi04_05_09Rule019TanPowerTimesPowerOfTrinomialInSecSubstitution, evenTangentSecantSample,
    evenTangentSecantInstanceHeads, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    DefinedArgumentsWithPowers, evalArgumentsWithPowers, Real.tan_pi_div_four,
    FieldInterpretation.real, PowerExtension.real, Function.update, RealFunctions.sec,
    h2, Toolkit.intValue_real_zero, Toolkit.intValue_real_one]

end
end OSR.Rubi
