module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_00_02.StatedRules001To025
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.MonomialCarry
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- The square-coordinate conversion uses the odd-power identity, not the interval of exponents chosen by Rubi. -/
def rubi04_01_00_02Rule018SecPowerTimesTanPowerSubstitutionWithoutSelectionTests : CalculusRule :=
  { rubi04_01_00_02Rule018SecPowerTimesTanPowerSubstitution with
    id := "integration.rubi04_01_00_02Rule018SecPowerTimesTanPowerSubstitutionWithoutSelectionTests"
    legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.0.2 (a trg)^m (b tan)^n:16"
    conditions := [.int (.app2 .mul (.app2 .add (.var "n") (.int (-1))) (.pow (.int 2) (.int (-1)))),
    .ne (.var "a") (.int 0),
    .ne (.var "f") (.int 0),
    .eq (.var "b") (.int 1)] }

theorem rubi04_01_00_02Rule018SecPowerTimesTanPowerSubstitutionWithoutSelectionTests_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P rubi04_01_00_02Rule018SecPowerTimesTanPowerSubstitutionWithoutSelectionTests.x rubi04_01_00_02Rule018SecPowerTimesTanPowerSubstitutionWithoutSelectionTests.conditions rubi04_01_00_02Rule018SecPowerTimesTanPowerSubstitutionWithoutSelectionTests.body rubi04_01_00_02Rule018SecPowerTimesTanPowerSubstitutionWithoutSelectionTests.result
      rubi04_01_00_02Rule018SecPowerTimesTanPowerSubstitutionWithoutSelectionTests.integrals rubi04_01_00_02Rule018SecPowerTimesTanPowerSubstitutionWithoutSelectionTests.substs :=
  substitutionHoldsForAllExponents_of_trig_pair (by decide) (.sec A) fun env hc => by
    have h0f : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have h0a : env "a" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have h0A : env "a" ≠ 0 := h0a
    obtain ⟨jn, hn⟩ := exists_odd_int_eq_parameter K (m := "n") (by
      have h := hc _ (List.mem_of_getElem? (i := 0) (by rfl))
      simpa only [ConditionHoldsWithPowers, halfPred, DefinedWithPowers, evalWithPowers, Int.cast_neg,
        Int.cast_one, mul_one, and_true, true_and] using h)
    have fr := TrigSubstitutionFrame.of_linear_argument (x := "x") (N := "I1") (e := "e") ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ h0f one_ne_zero .one (.mul (.var (m := "a") (by decide) (by decide)) (.inv K (.var (m
      := "f") (by decide) (by decide)) h0f))
    refine ⟨_, _, _, _, fr.trig_function_unscaled _, fun v hF => ?_⟩
    set u := env "e" + env "f" * v
    have hcos : I.cos u ≠ 0 := fr.cos_ne_zero_of_sec_occurs A (by decide) hF
    have hsin : I.sin u ≠ 0 := left_ne_zero_of_mul (A.tan_eq u ▸ fun h => right_ne_zero_of_mul
      (K.base_ne_zero_of_pow_defined (m := "n") (e := (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2
      .mul (.var "f") (.var "x")))))) (by decide) hF) ((congrArg I.tan ((fr.arg _ (.update
      v)).2.trans (congrArg (fun w => env "e" + env "f" * w) (Function.update_self ..)))).trans h))
    have hφ0 := (fr.arg _ (.update v)).2.trans (congrArg (fun w => env "e" + env "f" * w)
      (Function.update_self ..))
    have hq0 := (TrigPair.sec (P := P) A).square u hcos
    have hr0 : env "a" ≠ 0 := h0A
    refine ⟨hcos, (A.tan_eq u ▸ mul_ne_zero hsin (inv_ne_zero hcos)), (env "a"), (1), (I.fn .sec)
      u, hr0, one_ne_zero, (A.sec_eq u ▸ inv_ne_zero hcos), rfl, fun N ha hb hc' ht hφ => ⟨1, 0, ?_,
      ?_⟩⟩
    · rw [ha, hb]; field_simp
    have S := fr.substitutedVariableValue_of_eq v (1 * (I.fn .sec) u) ((I.fn .sec) u) (by rw [one_mul, one_mul])
    have hy : Function.update env "x" (1 * (I.fn .sec) u) "x" = (I.fn .sec) u :=
      (Function.update_self ..).trans (one_mul _)
    have hT : evalWithPowers I P (Function.update env "x" v) (.app1 .sec (.app2 .add (.var "e") (.app2 .mul
      (.var "f") (.var "x")))) = (I.fn .sec) u := congrArg ((I.fn .sec)) hφ
    have hq := (TrigPair.sec (P := P) A).square u hcos
    rw [← hc'] at hq
    have q1 : (-1) + (I.fn .sec) u ^ 2 = N.monomial 0 0 2 0 := N.eq_monomial_of_exponents (by
          simp only [zpow_ofNat]
          ring)
      hq
    have g1 : (env "a" * (I.fn .sec) u) = N.monomial 1 0 0 1 := by simp [MonomialBases.monomial, ha, ht]
    have vg1 : evalWithPowers I P (Function.update env "x" v) (.app2 .mul (.var "a") (.app1 .sec (.app2 .add
      (.var "e") (.app2 .mul (.var "f") (.var "x"))))) = _ := (congrArg (fun w => (env "a" * (I.fn
      .sec) w)) hφ).trans g1
    have vtan : evalWithPowers I P (Function.update env "x" v) (.app1 .tan (.app2 .add (.var "e") (.app2
      .mul (.var "f") (.var "x")))) = N.monomial 0 0 1 0 := (congrArg I.tan hφ).trans (by simp [MonomialBases.monomial,
      hc', mul_comm])
    exact MonomialQuotientValue.congr (.div_factor_right (.mul_power_right (m := "n") K (evalWithPowers_mul_of_parameter_eq_one (hc _ (List.mem_of_getElem?
      (i := 3) rfl)) (by decide) vtan) hn (.shift_exponent (m := "m") (z := -1) K (.app2 _ (S.var (by decide))
      (.expression_to_variable (hT.trans hy.symm))) vg1 ⟨trivial, ⟨trivial, trivial⟩⟩ (show (env "m" + (((-1 : ℤ) :
      𝕜) * ((1 : ℤ) : 𝕜))) = env "m" + ((-1 : ℤ) : 𝕜) from (by
          push_cast
          ring))))
      (.pow K (.add_square_var K hy ⟨trivial, by simp only [evalWithPowers, Int.cast_neg, Int.cast_one]⟩ q1)
      (.half K (.add (S.hasIntegerValue_variable (m := "n") hn (by decide)) (.mul (.lit (-1)) (.lit 1))) (jn) (by
      ring)))) (by ring) (by ring) (by ring) (by ring)


theorem rubi04_01_00_02Rule018SecPowerTimesTanPowerSubstitutionWithoutSelectionTests_holds_real : CalculusRule.HoldsForAllExponents rubi04_01_00_02Rule018SecPowerTimesTanPowerSubstitutionWithoutSelectionTests .real :=
  rubi04_01_00_02Rule018SecPowerTimesTanPowerSubstitutionWithoutSelectionTests_holds_of_laws PowerDerivativeLaws.real TrigAndExpLaws.real


theorem rubi04_01_00_02Rule018SecPowerTimesTanPowerSubstitutionWithoutSelectionTests_holds_complex : CalculusRule.HoldsForAllExponents rubi04_01_00_02Rule018SecPowerTimesTanPowerSubstitutionWithoutSelectionTests .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_00_02Rule018SecPowerTimesTanPowerSubstitutionWithoutSelectionTests_holds_of_laws PowerDerivativeLaws.complex TrigAndExpLaws.complex


section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The power rewrite keeps its branch condition, but no selector on the other orders. -/
def rubi04_01_00_02Rule012SinPowerTimesTanPowerRewritingWithoutSelectionTests : CalculusRule :=
  { rubi04_01_00_02Rule012SinPowerTimesTanPowerRewriting with
    id := "integration.rubi04_01_00_02Rule012SinPowerTimesTanPowerRewritingWithoutSelectionTests"
    legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.0.2 (a trg)^m (b tan)^n:10"
    conditions := [.int (.var "n")] }

theorem rubi04_01_00_02Rule012SinPowerTimesTanPowerRewritingWithoutSelectionTests_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_00_02Rule012SinPowerTimesTanPowerRewritingWithoutSelectionTests.conditions rubi04_01_00_02Rule012SinPowerTimesTanPowerRewritingWithoutSelectionTests.body rubi04_01_00_02Rule012SinPowerTimesTanPowerRewritingWithoutSelectionTests.result rubi04_01_00_02Rule012SinPowerTimesTanPowerRewritingWithoutSelectionTests.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_00_02Rule012SinPowerTimesTanPowerRewritingWithoutSelectionTests, rubi04_01_00_02Rule012SinPowerTimesTanPowerRewriting, undefinedAtZerosOf, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, zero_div, add_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  obtain ⟨N, rfl⟩ := hc
  obtain ⟨h1, h2, h3⟩ := hF
  have q1 := L.pow.ne_zero _ _ h1
  have t0 := L.pow.ne_zero _ _ h3
  obtain ⟨a0, s0⟩ := mul_ne_zero_iff.1 q1
  have c0 := L.fn.tan_ne _ h2
  have d1 : P.powDefined (a * I.sin (e + f * x)) (m + N) := L.pow.shift_defined _ _ N h1
  have y0 := zpow_ne_zero N a0
  have z0 := zpow_ne_zero N c0
  rw [L.pow.pow_add_int _ _ _ q1, L.pow.pow_int, L.pow.pow_int, L.pow.pow_int, L.fn.tan_eq]
  refine ⟨⟨d1, L.pow.int_defined _ N c0, z0⟩, ⟨L.pow.int_defined _ N a0, y0⟩, ?_⟩
  rw [mul_zpow, mul_zpow, inv_zpow]
  generalize P.pow (a * I.sin (e + f * x)) m = X
  generalize a ^ N = Y at *
  generalize I.cos (e + f * x) ^ N = Z at *
  field_simp


theorem rubi04_01_00_02Rule012SinPowerTimesTanPowerRewritingWithoutSelectionTests_holds_real : rubi04_01_00_02Rule012SinPowerTimesTanPowerRewritingWithoutSelectionTests.HoldsForAllExponents .real :=
  rubi04_01_00_02Rule012SinPowerTimesTanPowerRewritingWithoutSelectionTests_holds_of_laws InterpretationLaws.real

theorem rubi04_01_00_02Rule012SinPowerTimesTanPowerRewritingWithoutSelectionTests_holds_complex : rubi04_01_00_02Rule012SinPowerTimesTanPowerRewritingWithoutSelectionTests.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_01_00_02Rule012SinPowerTimesTanPowerRewritingWithoutSelectionTests_holds_of_laws InterpretationLaws.complex


end

end OSR.Rubi
