module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_03_01_01.ProofsRule001TanPowerReduction
public import OSR.Rubi.Chapter04.Section04_03_01_01.ProofsRules002To005OfTanPower
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.MonomialCarry
import OSR.Toolkit.Trigonometric

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
variable {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- #1: keep only written divisors and the identity used by the formula, if any. -/
def rubi04_03_01_01Rule001TanPowerReductionListCopyWithWrittenDivisors : CalculusRule :=
  { rubi04_03_01_01Rule001TanPowerReductionListCopyNondegenerate with
    id := "integration.rubi04_03_01_01Rule001TanPowerReductionListCopyWithWrittenDivisors"
    conditions := [.ne (.var "d") (.int 0),
      .ne (.app2 .add (.var "n") (.int (-1))) (.int 0)] }

theorem rubi04_03_01_01Rule001TanPowerReductionListCopyWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (tand : ∀ a b t, I.tanDefined (a + b * t) →
      HasDerivAt (fun v => I.tan (a + b * v)) ((1 + I.tan (a + b * t) ^ 2) * b) t) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_01_01Rule001TanPowerReductionListCopyWithWrittenDivisors.conditions
      rubi04_03_01_01Rule001TanPowerReductionListCopyWithWrittenDivisors.body
      rubi04_03_01_01Rule001TanPowerReductionListCopyWithWrittenDivisors.result rubi04_03_01_01Rule001TanPowerReductionListCopyWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_03_01_01Rule001TanPowerReductionListCopyWithWrittenDivisors, rubi04_03_01_01Rule001TanPowerReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hn1, hn2⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb2n := hb2.mono fun x h => K.defined_add_neg_two h
  have hb2m := hb2.mono fun x h => K.defined_add_neg_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have ht := tand c d t hb1.self_of_nhds
  refine ((((K.hasDerivAt_comp_div (f := fun v => b * I.tan (c + d * v)) hb2m.self_of_nhds
    (ht.const_mul _)).const_mul _).mul_const _).add ((h1.const_mul _).neg)).congr_deriv ?_
  rw [K.pow_add_neg_one _ hb20, K.pow_add_neg_two _ hb20]
  generalize P.pow (b * I.tan (c + d * t)) n = V
  generalize I.tan (c + d * t) = tn at *
  generalize hz2 : b * tn = z2 at *
  generalize hw1 : n + -1 = w1 at *
  field_simp
  subst hw1 hz2
  clear hn1 hn2 hb20
  grind


theorem rubi04_03_01_01Rule001TanPowerReductionListCopyWithWrittenDivisors_holds_real : rubi04_03_01_01Rule001TanPowerReductionListCopyWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_03_01_01Rule001TanPowerReductionListCopyWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.hasDerivAt_real_fieldInterpretation_tan_linear


theorem rubi04_03_01_01Rule001TanPowerReductionListCopyWithWrittenDivisors_holds_complex : rubi04_03_01_01Rule001TanPowerReductionListCopyWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_03_01_01Rule001TanPowerReductionListCopyWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.hasDerivAt_complex_fieldInterpretation_tan_linear


/-- #2: keep only written divisors and the identity used by the formula, if any. -/
def rubi04_03_01_01Rule002TanPowerReductionWithWrittenDivisors : CalculusRule :=
  { rubi04_03_01_01Rule002TanPowerReductionNondegenerate with
    id := "integration.rubi04_03_01_01Rule002TanPowerReductionWithWrittenDivisors"
    conditions := [.ne (.var "d") (.int 0),
      .ne (.app2 .add (.var "n") (.int 1)) (.int 0)] }

theorem rubi04_03_01_01Rule002TanPowerReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_01_01Rule002TanPowerReductionWithWrittenDivisors.conditions
      rubi04_03_01_01Rule002TanPowerReductionWithWrittenDivisors.body
        rubi04_03_01_01Rule002TanPowerReductionWithWrittenDivisors.result
      rubi04_03_01_01Rule002TanPowerReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_03_01_01Rule002TanPowerReductionWithWrittenDivisors, rubi04_03_01_01Rule002TanPowerReductionNondegenerate, rubi04_03_01_01Rule002TanPowerReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hg2⟩ := hcs
  have hba0 := fc.tan_ne _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (b * I.tan (c + d * x)) (n + 2) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (b * I.tan (c + d * x)) (n + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : b ≠ 0 := fun h => hbb0 (by simp [h])
  have hg3 : ¬b ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((K.hasDerivAt_comp_div (f := fun v => b * I.tan (c + d * v)) hd2.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => c + d * v) (Toolkit.hasDerivAt_fieldInterpretation_tan fc hba0) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _)).mul_const _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (b * I.tan (c + d * t)) (n + 1) = P.pow (b * I.tan (c + d * t)) n *
    (b * I.tan (c + d * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (b * I.tan (c + d * t)) (n + 2) = P.pow (b * I.tan (c + d * t)) n *
    (b * I.tan (c + d * t)) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  simp only [fc.tan_eq] at *
  generalize P.pow (b * (I.sin (c + d * t) * (I.cos (c + d * t))⁻¹)) (n + 1) = W1 at *
  generalize P.pow (b * (I.sin (c + d * t) * (I.cos (c + d * t))⁻¹)) (n + 2) = W2 at *
  generalize P.pow (b * (I.sin (c + d * t) * (I.cos (c + d * t))⁻¹)) n = W3 at *
  have hsc3 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn1 at *
  generalize I.cos (c + d * t) = cs1 at *
  have hbb_b : b ≠ 0 := by
    rintro rfl
    simp at hbb0
  have hbb_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hbb0
  have hbb_cs1 : cs1 ≠ 0 := by
    rintro rfl
    simp at hbb0
  generalize hw1 : n + 1 = w1 at *
  field_simp
  subst hw1
  grind


theorem rubi04_03_01_01Rule002TanPowerReductionWithWrittenDivisors_holds_real : rubi04_03_01_01Rule002TanPowerReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_03_01_01Rule002TanPowerReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real


theorem rubi04_03_01_01Rule002TanPowerReductionWithWrittenDivisors_holds_complex : rubi04_03_01_01Rule002TanPowerReductionWithWrittenDivisors.HoldsForAllExponents
  .complex := .of_off_all_cuts (by decide) <|
  rubi04_03_01_01Rule002TanPowerReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex



/-- #5: keep only written divisors and the identity used by the formula, if any. -/
def rubi04_03_01_01Rule005TanPowerSubstitutionWithWrittenDivisors : CalculusRule :=
  { rubi04_03_01_01Rule005TanPowerSubstitution with
    id := "integration.rubi04_03_01_01Rule005TanPowerSubstitutionWithWrittenDivisors"
    conditions := [.ne (.var "b") (.int 0),
      .ne (.var "d") (.int 0)] }

theorem rubi04_03_01_01Rule005TanPowerSubstitutionWithWrittenDivisors_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P rubi04_03_01_01Rule005TanPowerSubstitutionWithWrittenDivisors.x rubi04_03_01_01Rule005TanPowerSubstitutionWithWrittenDivisors.conditions rubi04_03_01_01Rule005TanPowerSubstitutionWithWrittenDivisors.body rubi04_03_01_01Rule005TanPowerSubstitutionWithWrittenDivisors.result
      rubi04_03_01_01Rule005TanPowerSubstitutionWithWrittenDivisors.integrals rubi04_03_01_01Rule005TanPowerSubstitutionWithWrittenDivisors.substs :=
  substitutionHoldsForAllExponents_of_trig_pair (by decide) (.tan A) fun env hc => by
    have h0d : env "d" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have h0b : env "b" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have fr := TrigSubstitutionFrame.of_linear_argument (x := "x") (N := "I1") (e := "c") ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ h0d one_ne_zero .one (.mul (.var (m := "b") (by decide) (by decide)) (.inv K (.var (m
      := "d") (by decide) (by decide)) h0d))
    refine ⟨_, _, _, _, fr.scaled_trig_function (.var (m := "b") (by decide) (by decide)) h0b _, fun v hF =>
      ?_⟩
    set u := env "c" + env "d" * v
    have hcos : I.cos u ≠ 0 := fr.cos_ne_zero_of_tan_occurs A (by decide) hF
    refine ⟨hcos, hcos, 1, env "b", 1, one_ne_zero, h0b, one_ne_zero, by rw [zpow_zero, zpow_zero],
      fun N ha hb hc' ht hφ => ⟨0, 2, ?_, ?_⟩⟩
    · rw [ha, hb]; field_simp
    have S := fr.substitutedVariableValue_of_eq v (env "b" * I.tan u) (env "b" * I.tan u) (one_mul _)
    have hy : Function.update env "x" (env "b" * I.tan u) "x" = env "b" * I.tan u :=
      Function.update_self ..
    have hT : evalWithPowers I P (Function.update env "x" v) (.app2 .mul (.var "b") (.app1 .tan (.app2 .add
      (.var "c") (.app2 .mul (.var "d") (.var "x"))))) = env "b" * I.tan u := congrArg (fun w => env
      "b" * I.tan w) hφ
    have hq := (TrigPair.tan (P := P) A).square u hcos
    rw [← hc'] at hq
    have q1 : env "b" ^ 2 + (env "b" * I.tan u) ^ 2 = N.monomial 0 2 (-2) 0 := N.eq_monomial_of_exponents (by
          rw [hb]
          simp only [zpow_ofNat]
          ring)
      hq
    exact MonomialQuotientValue.congr (.div_factor_right (.of_equalValues (.pow (.expression_to_variable (hT.trans hy.symm)) (S.var (by decide)) (by
      decide))) (.pow K (.add_square_var K hy (S.square (m := "b") K (by decide)) q1) (.lit (-1))))
      (by ring) (by ring) (by ring) (by ring)


theorem rubi04_03_01_01Rule005TanPowerSubstitutionWithWrittenDivisors_holds_real : CalculusRule.HoldsForAllExponents rubi04_03_01_01Rule005TanPowerSubstitutionWithWrittenDivisors .real :=
  rubi04_03_01_01Rule005TanPowerSubstitutionWithWrittenDivisors_holds_of_laws PowerDerivativeLaws.real TrigAndExpLaws.real


theorem rubi04_03_01_01Rule005TanPowerSubstitutionWithWrittenDivisors_holds_complex : CalculusRule.HoldsForAllExponents rubi04_03_01_01Rule005TanPowerSubstitutionWithWrittenDivisors .complex := .of_off_all_cuts (by decide) <|
  rubi04_03_01_01Rule005TanPowerSubstitutionWithWrittenDivisors_holds_of_laws PowerDerivativeLaws.complex TrigAndExpLaws.complex


end OSR.Rubi
