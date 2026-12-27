module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_01_01.StatedRules001To036
public import OSR.Toolkit.BasePowers
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.MonomialCarry
import OSR.Toolkit.SubstitutionRule
import OSR.Toolkit.WeightedIntegral

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- The square-coordinate conversion uses the odd-power identity, not the interval of exponents chosen by Rubi. -/
def rubi04_01_01_01Rule001SinPowerSubstitutionWithoutSelectionTests : CalculusRule :=
  { rubi04_01_01_01Rule001SinPowerSubstitution with
    id := "integration.rubi04_01_01_01Rule001SinPowerSubstitutionWithoutSelectionTests"
    legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n:1"
    conditions := [.int (.app2 .mul (.app2 .add (.var "n") (.int (-1))) (.pow (.int 2) (.int (-1)))),
    .ne (.var "d") (.int 0)] }

theorem rubi04_01_01_01Rule001SinPowerSubstitutionWithoutSelectionTests_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P rubi04_01_01_01Rule001SinPowerSubstitutionWithoutSelectionTests.x rubi04_01_01_01Rule001SinPowerSubstitutionWithoutSelectionTests.conditions rubi04_01_01_01Rule001SinPowerSubstitutionWithoutSelectionTests.body rubi04_01_01_01Rule001SinPowerSubstitutionWithoutSelectionTests.result
      rubi04_01_01_01Rule001SinPowerSubstitutionWithoutSelectionTests.integrals rubi04_01_01_01Rule001SinPowerSubstitutionWithoutSelectionTests.substs :=
  substitutionHoldsForAllExponents_of_trig_pair (by decide) (.cos A) fun env hc => by
    have h0d : env "d" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 1) rfl))
    obtain ⟨jn, hn⟩ := exists_odd_int_eq_parameter K (m := "n") (by
      have h := hc _ (List.mem_of_getElem? (i := 0) (by rfl))
      simpa only [ConditionHoldsWithPowers, halfPred, DefinedWithPowers, evalWithPowers, Int.cast_neg,
        Int.cast_one, mul_one, and_true, true_and] using h)
    have fr := TrigSubstitutionFrame.of_linear_argument (x := "x") (N := "I1") (e := "c") ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ h0d one_ne_zero .one (.mul (.int (-1)) (.inv K (.var (m := "d") (by decide) (by
      decide)) h0d))
    refine ⟨_, _, _, _, fr.trig_function_unscaled _, fun v hF => ?_⟩
    set u := env "c" + env "d" * v
    have hsin : I.sin u ≠ 0 := fr.ne_zero_of_trig_pow_occurs K (o₂ := .sin) (fun _ _ => rfl) "n" (by decide) hF
    refine ⟨trivial, hsin, 1, 1, 1, one_ne_zero, one_ne_zero, one_ne_zero, by rw [zpow_zero,
      zpow_zero], fun N ha hb hc' ht hφ => ⟨0, 0, ?_, ?_⟩⟩
    · rw [ha, hb]; push_cast; field_simp
    have S := fr.substitutedVariableValue_of_eq v (1 * I.cos u) (I.cos u) (by rw [one_mul, one_mul])
    have hy : Function.update env "x" (1 * I.cos u) "x" = I.cos u := (Function.update_self
      ..).trans (one_mul _)
    have hq := (TrigPair.cos (P := P) A).square u trivial
    rw [← hc'] at hq
    have q1 : 1 - I.cos u ^ 2 = N.monomial 0 0 2 0 := N.eq_monomial_of_exponents (by
          simp only [zpow_ofNat]
          ring)
      hq
    have vsin : evalWithPowers I P (Function.update env "x" v) (.app1 .sin (.app2 .add (.var "c") (.app2
      .mul (.var "d") (.var "x")))) = N.monomial 0 0 1 0 := (congrArg I.sin hφ).trans (by simp [MonomialBases.monomial,
      hc', mul_comm])
    exact MonomialQuotientValue.congr (.monomial_pow_div_factor (m := "n") K vsin hn (.pow K (.sub_square_var K hy ⟨trivial,
      Int.cast_one⟩ q1) (.half K (.add (S.hasIntegerValue_variable (m := "n") hn (by decide)) (.mul (.lit (-1)) (.lit
      1))) (jn) (by ring)))) (by ring) (by ring) (by ring) (by ring)


theorem rubi04_01_01_01Rule001SinPowerSubstitutionWithoutSelectionTests_holds_real : CalculusRule.HoldsForAllExponents rubi04_01_01_01Rule001SinPowerSubstitutionWithoutSelectionTests .real :=
  rubi04_01_01_01Rule001SinPowerSubstitutionWithoutSelectionTests_holds_of_laws PowerDerivativeLaws.real TrigAndExpLaws.real


theorem rubi04_01_01_01Rule001SinPowerSubstitutionWithoutSelectionTests_holds_complex : CalculusRule.HoldsForAllExponents rubi04_01_01_01Rule001SinPowerSubstitutionWithoutSelectionTests .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_01_01Rule001SinPowerSubstitutionWithoutSelectionTests_holds_of_laws PowerDerivativeLaws.complex TrigAndExpLaws.complex


section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The power rewrite keeps its branch condition, but no selector on the other orders. -/
def rubi04_01_01_01Rule010SinPowerRewritingWithoutSelectionTests : CalculusRule :=
  { rubi04_01_01_01Rule010SinPowerRewriting with
    id := "integration.rubi04_01_01_01Rule010SinPowerRewritingWithoutSelectionTests"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n.m:10"
    conditions := [.or (.int (.var "n")) (.gt (.var "b") (.int 0))] }

theorem rubi04_01_01_01Rule010SinPowerRewritingWithoutSelectionTests_holds_of_laws (L : InterpretationLaws I P) (U : PowerDefinedOfPositiveScaleLaw I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_01_01Rule010SinPowerRewritingWithoutSelectionTests.conditions rubi04_01_01_01Rule010SinPowerRewritingWithoutSelectionTests.body
        rubi04_01_01_01Rule010SinPowerRewritingWithoutSelectionTests.result rubi04_01_01_01Rule010SinPowerRewritingWithoutSelectionTests.integrals := by
  refine reductionHoldsForAllExponents_of_locally_constant_weight (by decide) (by decide) fun env hc x hF => ?_
  have hb := (L.conditionHoldsWithPowers_iff_conditionHolds env _).1 (hc (.or (.int (.var "n")) (.gt (.var "b") (.int 0))) (by
      simp [rubi04_01_01_01Rule010SinPowerRewritingWithoutSelectionTests]))
  simp only [rubi04_01_01_01Rule010SinPowerRewritingWithoutSelectionTests, rubi04_01_01_01Rule010SinPowerRewriting, L.evalWithPowers_eq_exprValue_and_defined_iff] at hF ⊢
  simp [TermIsDefined, exprValue, ConditionHolds, Expr.closed] at hb hF ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  obtain ⟨h1, h2⟩ := U.mul_pow_of_int_or_pos L.alg hb hF
  have h3 := L.alg.ne_zero _ _ h1
  refine ⟨⟨hF, h1, h3⟩, h1, by field_simp, ?_⟩
  exact U.hasDerivAt_zero_scaled_pow_ratio L.pow L.alg hb ((L.fn.sin _).continuousAt.comp
    (hasStrictDerivAt_affine c d x).hasDerivAt.continuousAt) hF


theorem rubi04_01_01_01Rule010SinPowerRewritingWithoutSelectionTests_holds_real : rubi04_01_01_01Rule010SinPowerRewritingWithoutSelectionTests.HoldsForAllExponents .real :=
  rubi04_01_01_01Rule010SinPowerRewritingWithoutSelectionTests_holds_of_laws InterpretationLaws.real PowerDefinedOfPositiveScaleLaw.real


theorem rubi04_01_01_01Rule010SinPowerRewritingWithoutSelectionTests_holds_complex : rubi04_01_01_01Rule010SinPowerRewritingWithoutSelectionTests.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_01_01Rule010SinPowerRewritingWithoutSelectionTests_holds_of_laws InterpretationLaws.complex PowerDefinedOfPositiveScaleLaw.complex


end

end OSR.Rubi
