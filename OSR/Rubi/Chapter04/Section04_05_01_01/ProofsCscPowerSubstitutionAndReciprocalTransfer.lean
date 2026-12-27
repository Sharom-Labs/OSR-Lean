module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.HeadSemantics
public import OSR.Rubi.Chapter04.Section04_05_01_01.StatedRules001To021
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter04.Section04.Lemmas
import OSR.Rubi.Chapter04.Section04_05_01_01.ProofsReciprocalTrigFullDomain
import OSR.Rubi.Chapter04.Section04_05_01_01.ProofsRules004To007WithPowersOfCsc
import OSR.Toolkit.MonomialCarry

@[expose] public section
noncomputable section

/-! Cosecant powers: cotangent substitution and reciprocal transfer. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

def rubi04_05_01_01Rule001CscPowerSubstitutionAtEvenOrders : CalculusRule := { rubi04_05_01_01Rule001CscPowerSubstitution with
  id := "integration.rubi04_05_01_01Rule001CscPowerSubstitutionAtEvenOrders"
  conditions := [.int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))),
    .ne (.var "d") (.int 0)] }

theorem rubi04_05_01_01Rule001CscPowerSubstitutionAtEvenOrders_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P rubi04_05_01_01Rule001CscPowerSubstitutionAtEvenOrders.x rubi04_05_01_01Rule001CscPowerSubstitutionAtEvenOrders.conditions rubi04_05_01_01Rule001CscPowerSubstitutionAtEvenOrders.body rubi04_05_01_01Rule001CscPowerSubstitutionAtEvenOrders.result
      rubi04_05_01_01Rule001CscPowerSubstitutionAtEvenOrders.integrals rubi04_05_01_01Rule001CscPowerSubstitutionAtEvenOrders.substs :=
  substitutionHoldsForAllExponents_of_trig_pair (by decide) (.cot A) fun env hc => by
    have h0d : env "d" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 1) rfl))
    obtain ⟨jn, hn⟩ := exists_even_int_eq_parameter K (n := "n") (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have fr := TrigSubstitutionFrame.of_linear_argument (x := "x") (N := "I1") (e := "c") ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ h0d one_ne_zero .one (.mul (.int (-1)) (.inv K (.var (m := "d") (by decide) (by
      decide)) h0d))
    refine ⟨_, _, _, _, fr.trig_function_unscaled _, fun v hF => ?_⟩
    set u := env "c" + env "d" * v
    have hsin : I.sin u ≠ 0 := fr.sin_ne_zero_of_csc_occurs A (by decide) hF
    refine ⟨hsin, hsin, 1, 1, 1, one_ne_zero, one_ne_zero, one_ne_zero, by rw [zpow_zero,
      zpow_zero], fun N ha hb hc' ht hφ => ⟨0, 0, ?_, ?_⟩⟩
    · rw [ha, hb]; push_cast; field_simp
    have S := fr.substitutedVariableValue_of_eq v (1 * (I.fn .cot) u) ((I.fn .cot) u) (by rw [one_mul, one_mul])
    have hy : Function.update env "x" (1 * (I.fn .cot) u) "x" = (I.fn .cot) u :=
      (Function.update_self ..).trans (one_mul _)
    have hq := (TrigPair.cot (P := P) A).square u hsin
    rw [← hc'] at hq
    have q1 : 1 + (I.fn .cot) u ^ 2 = N.monomial 0 0 (-2) 0 := N.eq_monomial_of_exponents (by
          simp only [zpow_ofNat]
          ring)
      hq
    have vcsc : evalWithPowers I P (Function.update env "x" v) (.app1 .csc (.app2 .add (.var "c") (.app2
      .mul (.var "d") (.var "x")))) = N.monomial 0 0 (-1) 0 := (congrArg (I.fn .csc) hφ).trans (by
          rw [A.csc_eq]
          simp [MonomialBases.monomial, hc', mul_comm])
    exact MonomialQuotientValue.congr (.monomial_pow_div_factor (m := "n") K vcsc hn (.pow K (.add_square_var K hy ⟨trivial,
      Int.cast_one⟩ q1) (.add (.half K (S.hasIntegerValue_variable (m := "n") hn (by decide)) (jn) (by ring)) (.mul
      (.lit (-1)) (.lit 1))))) (by ring) (by ring) (by ring) (by ring)

theorem rubi04_05_01_01Rule001CscPowerSubstitutionAtEvenOrders_holds_real : CalculusRule.HoldsForAllExponents rubi04_05_01_01Rule001CscPowerSubstitutionAtEvenOrders .real :=
  rubi04_05_01_01Rule001CscPowerSubstitutionAtEvenOrders_holds_of_laws PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_05_01_01Rule001CscPowerSubstitutionAtEvenOrders_holds_complex : CalculusRule.HoldsForAllExponents rubi04_05_01_01Rule001CscPowerSubstitutionAtEvenOrders .complex := .of_off_all_cuts (by decide) <|
  rubi04_05_01_01Rule001CscPowerSubstitutionAtEvenOrders_holds_of_laws PowerDerivativeLaws.complex TrigAndExpLaws.complex

def rubi04_05_01_01Rule007CscPowerRewritingWithoutOrderTest : CalculusRule := { rubi04_05_01_01Rule007CscPowerRewriting with
  id := "integration.rubi04_05_01_01Rule007CscPowerRewritingWithoutOrderTest"
  conditions := [] }

theorem rubi04_05_01_01Rule007CscPowerRewritingWithoutOrderTest_holds_real : rubi04_05_01_01Rule007CscPowerRewritingWithoutOrderTest.HoldsForAllExponents .real := by
  have K := PowerDerivativeLaws.real
  have A := PowerAlgebraLaws.real
  have fc := TrigAndExpLaws.real
  change ReductionHoldsForAllExponents FieldInterpretation.real PowerExtension.real "x" rubi04_05_01_01Rule007CscPowerRewritingWithoutOrderTest.conditions
    rubi04_05_01_01Rule007CscPowerRewritingWithoutOrderTest.body rubi04_05_01_01Rule007CscPowerRewritingWithoutOrderTest.result
      rubi04_05_01_01Rule007CscPowerRewritingWithoutOrderTest.integrals
  intro env _ t hF
  simp [rubi04_05_01_01Rule007CscPowerRewritingWithoutOrderTest, rubi04_05_01_01Rule007CscPowerRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨h1, h2⟩ := hF
  simp only [fc.csc_eq] at *
  have b0 : b ≠ 0 := left_ne_zero_of_mul (K.ne_zero _ _ h2.self_of_nhds)
  have h3 : ∀ᶠ x in 𝓝 t, PowerExtension.real.powDefined (b⁻¹ * FieldInterpretation.real.sin (c + d * x)) n :=
    h2.mono fun x h => by
      have h := Section04_05_01_01.real_powDefined_inv h
      rwa [mul_inv, inv_inv] at h
  simp only [mul_comm (FieldInterpretation.real.sin _) b⁻¹]
  have h4 : ∀ᶠ x in 𝓝 t, PowerExtension.real.powDefined (b⁻¹ * FieldInterpretation.real.sin (c + d * x)) (n + -1) :=
    h3.mono fun x h => K.defined_add_neg_one h
  have h5 : ∀ᶠ x in 𝓝 t, PowerExtension.real.powDefined (b * (FieldInterpretation.real.sin (c + d * x))⁻¹) (n + -1) :=
    h2.mono fun x h => K.defined_add_neg_one h
  refine ⟨⟨⟨Or.inl b0, h3⟩, h3.mono fun x h => Or.inl (A.ne_zero _ _ h)⟩,
    fun Φ h => ⟨⟨⟨h1, h5⟩, Or.inl b0, h4⟩, ?_⟩⟩
  have hp := Section04.hasDerivAt_real_pow_mul_pow_inv_zero (u := fun v => FieldInterpretation.real.sin (c + d * v))
    (hasDerivAt_fun_comp (f := fun v => c + d * v) (fc.sin _) (((hasDerivAt_id' t).const_mul d).const_add c))
    h4.self_of_nhds h5.self_of_nhds
  simp only [mul_comm (PowerExtension.real.pow (b⁻¹ * _) (n + -1))] at hp
  refine Section04.hasDerivAt_mul_of_hasDerivAt_zero hp h ?_
  have n1 := A.ne_zero _ _ h3.self_of_nhds
  have n2 := K.ne_zero _ _ h2.self_of_nhds
  have n3 := K.ne_zero _ _ h3.self_of_nhds
  have s0 : FieldInterpretation.real.sin (c + d * t) ≠ 0 := right_ne_zero_of_mul n3
  rw [K.pow_add_neg_one _ n2, K.pow_add_neg_one _ n3]
  generalize PowerExtension.real.pow (b⁻¹ * FieldInterpretation.real.sin (c + d * t)) n = W at n1 ⊢
  generalize PowerExtension.real.pow (b * (FieldInterpretation.real.sin (c + d * t))⁻¹) n = V
  field_simp

def rubi04_05_01_01Rule007CscPowerRewritingWithoutOrderTest.heads : List HeadSemantics := []

theorem rubi04_05_01_01Rule007CscPowerRewritingWithoutOrderTest_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_01_01Rule007CscPowerRewritingWithoutOrderTest.heads rubi04_05_01_01Rule007CscPowerRewritingWithoutOrderTest .complex := .of_off_all_cuts (by decide) <|
  rubi04_05_01_01Rule007CscPowerRewritingFullSourceDomain_holds_off_all_cuts

end OSR.Rubi
