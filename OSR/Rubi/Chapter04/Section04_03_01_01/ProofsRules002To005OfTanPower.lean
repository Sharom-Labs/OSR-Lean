module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_03_01_01.StatedRules001To015
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.MonomialCarry
import OSR.Toolkit.NonzeroLinears
import OSR.Toolkit.Trigonometric
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.3.1.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus

/-- `rubi4311r2` with the condition `d ≠ 0`. -/
def rubi04_03_01_01Rule002TanPowerReductionNondegenerate : CalculusRule :=
  { rubi04_03_01_01Rule002TanPowerReduction with
    id := rubi04_03_01_01Rule002TanPowerReduction.id ++ "Nondegenerate"
    conditions := [.gt (.int (-1)) (.var "n")] ++ [.ne (.var "d") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.3.1.1 #2: raising `n` by 2. -/
theorem rubi04_03_01_01Rule002TanPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_01_01Rule002TanPowerReductionNondegenerate.conditions
      rubi04_03_01_01Rule002TanPowerReductionNondegenerate.body
        rubi04_03_01_01Rule002TanPowerReductionNondegenerate.result
      rubi04_03_01_01Rule002TanPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_03_01_01Rule002TanPowerReductionNondegenerate, rubi04_03_01_01Rule002TanPowerReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hl1, hn1⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hba0 := fc.tan_ne _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (b * I.tan (c + d * x)) (n + 2) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (b * I.tan (c + d * x)) (n + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬b = 0 := by grind
  have hg2 : ¬n + 1 = 0 := by grind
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

theorem rubi04_03_01_01Rule002TanPowerReductionNondegenerate_holds_real : rubi04_03_01_01Rule002TanPowerReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_03_01_01Rule002TanPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_03_01_01Rule002TanPowerReductionNondegenerate_holds_off_all_cuts : rubi04_03_01_01Rule002TanPowerReductionNondegenerate.HoldsOffAllCuts
  .complex :=
  rubi04_03_01_01Rule002TanPowerReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_03_01_01Rule002TanPowerReductionNondegenerate_holds_complex : rubi04_03_01_01Rule002TanPowerReductionNondegenerate.HoldsForAllExponents
  .complex := .of_off_all_cuts (by decide) rubi04_03_01_01Rule002TanPowerReductionNondegenerate_holds_off_all_cuts

end

/-! Integrands that are monomials in two functions of the argument. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi04_03_01_01Rule005TanPowerSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P rubi04_03_01_01Rule005TanPowerSubstitution.x rubi04_03_01_01Rule005TanPowerSubstitution.conditions rubi04_03_01_01Rule005TanPowerSubstitution.body rubi04_03_01_01Rule005TanPowerSubstitution.result
      rubi04_03_01_01Rule005TanPowerSubstitution.integrals rubi04_03_01_01Rule005TanPowerSubstitution.substs :=
  substitutionHoldsForAllExponents_of_trig_pair (by decide) (.tan A) fun env hc => by
    have h0d : env "d" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have h0b : env "b" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 1) rfl))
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

theorem rubi04_03_01_01Rule005TanPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi04_03_01_01Rule005TanPowerSubstitution .real :=
  rubi04_03_01_01Rule005TanPowerSubstitution_holds_of_laws PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_03_01_01Rule005TanPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi04_03_01_01Rule005TanPowerSubstitution .complex := .of_off_all_cuts (by decide) <|
  rubi04_03_01_01Rule005TanPowerSubstitution_holds_of_laws PowerDerivativeLaws.complex TrigAndExpLaws.complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_03_01_01Rule002TanPowerReduction_holds_complex : rubi04_03_01_01Rule002TanPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_03_01_01Rule002TanPowerReductionNondegenerate) rfl []
    (by simp [rubi04_03_01_01Rule002TanPowerReduction, rubi04_03_01_01Rule002TanPowerReductionNondegenerate]) (by simp)
    rubi04_03_01_01Rule002TanPowerReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi04_03_01_01Rule002TanPowerReduction_holds_real : rubi04_03_01_01Rule002TanPowerReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi04_03_01_01Rule002TanPowerReductionNondegenerate) rfl []
    (by simp [rubi04_03_01_01Rule002TanPowerReduction, rubi04_03_01_01Rule002TanPowerReductionNondegenerate]) (by simp)
    rubi04_03_01_01Rule002TanPowerReductionNondegenerate_holds_real.off_all_cuts_real
