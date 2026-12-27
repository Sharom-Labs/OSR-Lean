module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_00_03.StatedRules001To014
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Lemma
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Toolkit.ConstantFactorSubstitution
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.MonomialCarry
import OSR.Toolkit.SummandsAndFactors
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.0.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_intCast
open OSR OSR.Calculus OSR.Toolkit Filter Topology
open Lean.Parser.Tactic
local syntax "rn" simpArgs (location)? : tactic
macro_rules
| `(tactic| rn [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

lemma Section04_01_00_03.reciprocal_square_power (c:ℝ) (k:ℤ) (hc:c≠0) :
    (c⁻¹^2)^(k-1)*(c⁻¹^2)=(c^(2*k))⁻¹ := by
  rw [← zpow_add_one₀ (pow_ne_zero 2 (inv_ne_zero hc)), show k-1+1=k by omega, zpow_mul]
  simp

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_01_00_03Rule002CscPowerTimesSecPowerSubstitution with non-degeneracy conditions (numerically checked) -/
def rubi04_01_00_03Rule002CscPowerTimesSecPowerSubstitutionNondegenerate : CalculusRule where
  id := "integration.rubi04_01_00_03Rule002CscPowerTimesSecPowerSubstitutionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.0.3 (a csc)^m (b sec)^n:2"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.var "m")) (.pow (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "f") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.int 1) (.pow (.var "x") (.int 2))) (.app2 .add (.app2 .mul (.app2 .add (.var "m") (.var "n")) (.pow (.int 2) (.int (-1)))) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.pow (.var "x") (.var "m")) (.int (-1)))))]
  substs := [("I1", (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))]
  independent := ["e", "f", "m", "n"]
  conditions := [.int (.var "m"),
    .int (.var "n"),
    .int (.app2 .mul (.app2 .add (.var "m") (.var "n")) (.pow (.int 2) (.int (-1)))),
    .ne (.var "f") (.int 0)]
  priority := 19674
  description := "RUBI 4.1.0.3 #2"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.0.3 (a csc)^m (b sec)^n:2" "4 Trig functions/4.1 Sine/4.1.0.3 (a csc)^m (b sec)^n.m#2"

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_intCast
open OSR OSR.Calculus OSR.Toolkit Filter Topology
open Lean.Parser.Tactic
local syntax "rn" simpArgs (location)? : tactic
macro_rules
| `(tactic| rn [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem rubi04_01_00_03Rule002CscPowerTimesSecPowerSubstitutionNondegenerate_holds_real_integer_exponents : rubi04_01_00_03Rule002CscPowerTimesSecPowerSubstitutionNondegenerate.Holds .real := by
  apply substitution_holds_with_constant_factor rubi04_01_00_03Rule002CscPowerTimesSecPowerSubstitutionNondegenerate.body (rubi04_01_00_03Rule002CscPowerTimesSecPowerSubstitutionNondegenerate.integrals[0]!).2 (rubi04_01_00_03Rule002CscPowerTimesSecPowerSubstitutionNondegenerate.substs[0]!).2 (leftFactorOrSelf rubi04_01_00_03Rule002CscPowerTimesSecPowerSubstitutionNondegenerate.result) (by decide) (by decide)
  intro env hc t hF
  rcases hm : intValue? (env "m") with _|km
  · have ht := hF.self_of_nhds
    rn [rubi04_01_00_03Rule002CscPowerTimesSecPowerSubstitutionNondegenerate,Defined,eval,FieldInterpretation.real,RealFunctions.sec,RealFunctions.csc,hm] at ht
  have em := (intValue?_eq_some_iff _ _).1 hm
  rcases hn : intValue? (env "n") with _|kn
  · have ht := hF.self_of_nhds
    rn [rubi04_01_00_03Rule002CscPowerTimesSecPowerSubstitutionNondegenerate,Defined,eval,FieldInterpretation.real,RealFunctions.sec,RealFunctions.csc,hn] at ht
  have en := (intValue?_eq_some_iff _ _).1 hn
  have g2 := hc _ (show rubi04_01_00_03Rule002CscPowerTimesSecPowerSubstitutionNondegenerate.conditions[2]! ∈ rubi04_01_00_03Rule002CscPowerTimesSecPowerSubstitutionNondegenerate.conditions by simp [rubi04_01_00_03Rule002CscPowerTimesSecPowerSubstitutionNondegenerate])
  rn [rubi04_01_00_03Rule002CscPowerTimesSecPowerSubstitutionNondegenerate,Defined,eval,FieldInterpretation.real,RealFunctions.sec,RealFunctions.csc,Condition.Holds,em,en] at g2
  have g3 := hc _ (show rubi04_01_00_03Rule002CscPowerTimesSecPowerSubstitutionNondegenerate.conditions[3]! ∈ rubi04_01_00_03Rule002CscPowerTimesSecPowerSubstitutionNondegenerate.conditions by simp [rubi04_01_00_03Rule002CscPowerTimesSecPowerSubstitutionNondegenerate])
  rn [rubi04_01_00_03Rule002CscPowerTimesSecPowerSubstitutionNondegenerate,Defined,eval,FieldInterpretation.real,RealFunctions.sec,RealFunctions.csc,Condition.Holds,em,en] at g3
  obtain ⟨k,hk⟩ := g2
  have ek := (intValue?_eq_some_iff _ _).1 hk
  have hmrel : km+kn=2*k := by
    have eq : (km:ℝ)+kn = 2*(k:ℝ) := by linarith only [ek]
    exact_mod_cast eq
  have hkpred : intValue? ((((km:ℝ)+kn)*(1/2:ℝ)) + -1) = some (k-1) := (intValue?_eq_some_iff _ _).2 (by rw [ek]; push_cast; ring)
  let z := env "e"+env "f"*t
  have ht := hF.self_of_nhds
  rn [rubi04_01_00_03Rule002CscPowerTimesSecPowerSubstitutionNondegenerate,Defined,eval,FieldInterpretation.real,RealFunctions.sec,RealFunctions.csc,em,en] at ht
  have dz := ((hasDerivAt_id' t).const_mul (env "f")).const_add (env "e")
  have co : Real.cos z≠0 := by tauto
  have Q : 1+Real.tan z^2=(Real.cos z)⁻¹^2 := by
    rw [Real.tan_eq_sin_div_cos]; field_simp [co]; linear_combination Real.sin_sq_add_cos_sq z
  have dzT := (Real.hasDerivAt_tan co).comp t dz
  have si : Real.sin z≠0 := by tauto
  have tn : Real.tan z≠0 := by rw [Real.tan_eq_sin_div_cos]; exact div_ne_zero si co
  have nearT := eventually_ne_nhds tn
  have nearZ : ∀ᶠ w in 𝓝 t, Real.cos (env "e"+env "f"*w)≠0 := by
    filter_upwards [hF] with w hw
    rn [rubi04_01_00_03Rule002CscPowerTimesSecPowerSubstitutionNondegenerate,Defined,eval,FieldInterpretation.real,RealFunctions.sec,RealFunctions.csc,em,en] at hw
    tauto
  rn [rubi04_01_00_03Rule002CscPowerTimesSecPowerSubstitutionNondegenerate,Defined,eval,FieldInterpretation.real,RealFunctions.sec,RealFunctions.csc,leftFactorOrSelf,em,en,hk,hkpred]
  refine ⟨g3,nearZ,⟨fun _ => Eventually.of_forall fun x => by positivity,fun _ => nearT, nearT.mono fun _ h => zpow_ne_zero _ h⟩,_,dzT,?_⟩
  change (Real.sin z^km)⁻¹*(Real.cos z^kn)⁻¹ =
    (env "f")⁻¹*((1+Real.tan z^2)^(k-1)*(Real.tan z^km)⁻¹)*(1/Real.cos z^2*(env "f"*1))
  have eq := Section04_01_00_03.reciprocal_square_power (Real.cos z) k co
  rw [← hmrel, zpow_add₀ co] at eq
  have pa := zpow_ne_zero km co
  have pb := zpow_ne_zero kn co
  have ps := zpow_ne_zero km si
  rw [Q,Real.tan_eq_sin_div_cos,div_zpow]
  field_simp [g3,co,pa,pb,ps] at eq ⊢
  linear_combination -eq

end

/-! Integrands that are monomials in two functions of the argument. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi04_01_00_03Rule003CscPowerTimesSecPowerSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P rubi04_01_00_03Rule003CscPowerTimesSecPowerSubstitution.x rubi04_01_00_03Rule003CscPowerTimesSecPowerSubstitution.conditions rubi04_01_00_03Rule003CscPowerTimesSecPowerSubstitution.body rubi04_01_00_03Rule003CscPowerTimesSecPowerSubstitution.result
      rubi04_01_00_03Rule003CscPowerTimesSecPowerSubstitution.integrals rubi04_01_00_03Rule003CscPowerTimesSecPowerSubstitution.substs :=
  substitutionHoldsForAllExponents_of_trig_pair (by decide) (.csc A) fun env hc => by
    have h0f : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 3) rfl))
    have h0a : env "a" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 2) rfl))
    obtain ⟨jn, hn⟩ := exists_eq_two_mul_sub_one_of_half_succ_int K (m := "n") (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have h0n : env "n" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 5) rfl))
    have fr := TrigSubstitutionFrame.of_linear_argument (x := "x") (N := "I1") (e := "e") ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ h0f one_ne_zero .one (.mul (.int (-1)) (.inv K (.mul (.var (m := "f") (by decide) (by
      decide)) (.pow_int (z := 2 * jn - 1) K (.var (m := "a") (by decide) (by decide)) h0a (.var (m
      := "n") (by decide) (by decide)) hn)) (mul_ne_zero h0f (zpow_ne_zero _ h0a))))
    refine ⟨_, _, _, _, fr.scaled_trig_function (.var (m := "a") (by decide) (by decide)) h0a _, fun v hF =>
      ?_⟩
    set u := env "e" + env "f" * v
    have hcos : I.cos u ≠ 0 := fr.cos_ne_zero_of_sec_occurs A (by decide) hF
    have hsin : I.sin u ≠ 0 := fr.sin_ne_zero_of_csc_occurs A (by decide) hF
    refine ⟨hsin, (A.cot_eq u ▸ mul_ne_zero hcos (inv_ne_zero hsin)), 1, env "a", (I.fn .csc) u,
      one_ne_zero, h0a, (A.csc_eq u ▸ inv_ne_zero hsin), rfl, fun N ha hb hc' ht hφ => ⟨0, -2 * jn +
      2, ?_, ?_⟩⟩
    · rw [ha, show N.b ^ (-2 * jn + 2 : ℤ) = (env "a" ^ (2 * jn - 1 : ℤ))⁻¹ * env "a" ^ (1 : ℤ)
      from (by
          rw [hb, ← zpow_neg, ← zpow_add₀ h0a]
          congr 1
          ring)
      ]; push_cast; field_simp
    have S := fr.substitutedVariableValue_of_eq v (env "a" * (I.fn .csc) u) (env "a" * (I.fn .csc) u) (one_mul _)
    have hy : Function.update env "x" (env "a" * (I.fn .csc) u) "x" = env "a" * (I.fn .csc) u :=
      Function.update_self ..
    have hT : evalWithPowers I P (Function.update env "x" v) (.app2 .mul (.var "a") (.app1 .csc (.app2 .add
      (.var "e") (.app2 .mul (.var "f") (.var "x"))))) = env "a" * (I.fn .csc) u := congrArg (fun w
      => env "a" * (I.fn .csc) w) hφ
    have hs : evalWithPowers I P (Function.update env "x" v) (.app2 .mul (.var "a") (.app1 .csc (.app2 .add
      (.var "e") (.app2 .mul (.var "f") (.var "x"))))) = N.monomial 0 1 0 1 := hT.trans (by simp
      [MonomialBases.monomial, hb, ht])
    have hq := (TrigPair.csc (P := P) A).square u hsin
    rw [← hc'] at hq
    have q1 : (-1) + (env "a" * (I.fn .csc) u / env "a") ^ 2 = N.monomial 0 0 2 0 := N.eq_monomial_of_exponents (by
          rw [mul_div_cancel_left₀ _ h0a]
          simp only [zpow_ofNat]
          ring)
      hq
    have vsec : evalWithPowers I P (Function.update env "x" v) (.app1 .sec (.app2 .add (.var "e") (.app2
      .mul (.var "f") (.var "x")))) = N.monomial 0 0 (-1) 1 := (congrArg (I.fn .sec) hφ).trans (by
          rw [A.sec_eq, A.cos_eq_cot_mul_sin _ hsin]
          simp [MonomialBases.monomial, hc', ht, A.csc_eq, mul_comm])
    exact MonomialQuotientValue.congr (.div_factor_right (.mul_power_right (m := "n") K vsec hn (.shift_exponent (m := "m") (z := 2 * jn -
      2) K (.expression_to_variable (hT.trans hy.symm)) hs ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩ (show ((env "m" +
      env "n") + (((-1 : ℤ) : 𝕜) * ((1 : ℤ) : 𝕜))) = env "m" + ((2 * jn - 2 : ℤ) : 𝕜) from (by
          rw [hn]
          push_cast
          ring))))
      (.pow K (.pow K (.add_square_div K hy h0a ⟨trivial, by simp only [evalWithPowers, Int.cast_neg,
      Int.cast_one]⟩ q1) (.half K (.add (S.hasIntegerValue_variable (m := "n") hn (by decide)) (.lit 1)) (jn) (by
      ring))) (.lit (-1)))) (by ring) (by ring) (by ring) (by ring)

theorem rubi04_01_00_03Rule003CscPowerTimesSecPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi04_01_00_03Rule003CscPowerTimesSecPowerSubstitution .real :=
  rubi04_01_00_03Rule003CscPowerTimesSecPowerSubstitution_holds_of_laws PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_01_00_03Rule003CscPowerTimesSecPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi04_01_00_03Rule003CscPowerTimesSecPowerSubstitution .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_00_03Rule003CscPowerTimesSecPowerSubstitution_holds_of_laws PowerDerivativeLaws.complex TrigAndExpLaws.complex

theorem rubi04_01_00_03Rule004SecPowerTimesCscPowerSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P rubi04_01_00_03Rule004SecPowerTimesCscPowerSubstitution.x rubi04_01_00_03Rule004SecPowerTimesCscPowerSubstitution.conditions rubi04_01_00_03Rule004SecPowerTimesCscPowerSubstitution.body rubi04_01_00_03Rule004SecPowerTimesCscPowerSubstitution.result
      rubi04_01_00_03Rule004SecPowerTimesCscPowerSubstitution.integrals rubi04_01_00_03Rule004SecPowerTimesCscPowerSubstitution.substs :=
  substitutionHoldsForAllExponents_of_trig_pair (by decide) (.sec A) fun env hc => by
    have h0f : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 3) rfl))
    have h0a : env "a" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 2) rfl))
    obtain ⟨jn, hn⟩ := exists_eq_two_mul_sub_one_of_half_succ_int K (m := "n") (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have h0n : env "n" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 5) rfl))
    have fr := TrigSubstitutionFrame.of_linear_argument (x := "x") (N := "I1") (e := "e") ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ h0f one_ne_zero .one (.mul (.int 1) (.inv K (.mul (.var (m := "f") (by decide) (by
      decide)) (.pow_int (z := 2 * jn - 1) K (.var (m := "a") (by decide) (by decide)) h0a (.var (m
      := "n") (by decide) (by decide)) hn)) (mul_ne_zero h0f (zpow_ne_zero _ h0a))))
    refine ⟨_, _, _, _, fr.scaled_trig_function (.var (m := "a") (by decide) (by decide)) h0a _, fun v hF =>
      ?_⟩
    set u := env "e" + env "f" * v
    have hcos : I.cos u ≠ 0 := fr.cos_ne_zero_of_sec_occurs A (by decide) hF
    have hsin : I.sin u ≠ 0 := fr.sin_ne_zero_of_csc_occurs A (by decide) hF
    refine ⟨hcos, (A.tan_eq u ▸ mul_ne_zero hsin (inv_ne_zero hcos)), 1, env "a", (I.fn .sec) u,
      one_ne_zero, h0a, (A.sec_eq u ▸ inv_ne_zero hcos), rfl, fun N ha hb hc' ht hφ => ⟨0, -2 * jn +
      2, ?_, ?_⟩⟩
    · rw [ha, show N.b ^ (-2 * jn + 2 : ℤ) = (env "a" ^ (2 * jn - 1 : ℤ))⁻¹ * env "a" ^ (1 : ℤ)
      from (by
          rw [hb, ← zpow_neg, ← zpow_add₀ h0a]
          congr 1
          ring)
      ]; push_cast; field_simp
    have S := fr.substitutedVariableValue_of_eq v (env "a" * (I.fn .sec) u) (env "a" * (I.fn .sec) u) (one_mul _)
    have hy : Function.update env "x" (env "a" * (I.fn .sec) u) "x" = env "a" * (I.fn .sec) u :=
      Function.update_self ..
    have hT : evalWithPowers I P (Function.update env "x" v) (.app2 .mul (.var "a") (.app1 .sec (.app2 .add
      (.var "e") (.app2 .mul (.var "f") (.var "x"))))) = env "a" * (I.fn .sec) u := congrArg (fun w
      => env "a" * (I.fn .sec) w) hφ
    have hs : evalWithPowers I P (Function.update env "x" v) (.app2 .mul (.var "a") (.app1 .sec (.app2 .add
      (.var "e") (.app2 .mul (.var "f") (.var "x"))))) = N.monomial 0 1 0 1 := hT.trans (by simp
      [MonomialBases.monomial, hb, ht])
    have hq := (TrigPair.sec (P := P) A).square u hcos
    rw [← hc'] at hq
    have q1 : (-1) + (env "a" * (I.fn .sec) u / env "a") ^ 2 = N.monomial 0 0 2 0 := N.eq_monomial_of_exponents (by
          rw [mul_div_cancel_left₀ _ h0a]
          simp only [zpow_ofNat]
          ring)
      hq
    have vcsc : evalWithPowers I P (Function.update env "x" v) (.app1 .csc (.app2 .add (.var "e") (.app2
      .mul (.var "f") (.var "x")))) = N.monomial 0 0 (-1) 1 := (congrArg (I.fn .csc) hφ).trans (by
          rw [A.csc_eq, A.sin_eq_tan_mul_cos _ hcos]
          simp [MonomialBases.monomial, hc', ht, A.sec_eq, mul_comm])
    exact MonomialQuotientValue.congr (.div_factor_right (.mul_power_right (m := "n") K vcsc hn (.shift_exponent (m := "m") (z := 2 * jn -
      2) K (.expression_to_variable (hT.trans hy.symm)) hs ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩ (show ((env "m" +
      env "n") + (((-1 : ℤ) : 𝕜) * ((1 : ℤ) : 𝕜))) = env "m" + ((2 * jn - 2 : ℤ) : 𝕜) from (by
          rw [hn]
          push_cast
          ring))))
      (.pow K (.pow K (.add_square_div K hy h0a ⟨trivial, by simp only [evalWithPowers, Int.cast_neg,
      Int.cast_one]⟩ q1) (.half K (.add (S.hasIntegerValue_variable (m := "n") hn (by decide)) (.lit 1)) (jn) (by
      ring))) (.lit (-1)))) (by ring) (by ring) (by ring) (by ring)

theorem rubi04_01_00_03Rule004SecPowerTimesCscPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi04_01_00_03Rule004SecPowerTimesCscPowerSubstitution .real :=
  rubi04_01_00_03Rule004SecPowerTimesCscPowerSubstitution_holds_of_laws PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_01_00_03Rule004SecPowerTimesCscPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi04_01_00_03Rule004SecPowerTimesCscPowerSubstitution .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_00_03Rule004SecPowerTimesCscPowerSubstitution_holds_of_laws PowerDerivativeLaws.complex TrigAndExpLaws.complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_01_00_03Rule002CscPowerTimesSecPowerSubstitution_holds_real_integer_exponents : rubi04_01_00_03Rule002CscPowerTimesSecPowerSubstitution.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_00_03Rule002CscPowerTimesSecPowerSubstitutionNondegenerate) rfl []
    (by simp [rubi04_01_00_03Rule002CscPowerTimesSecPowerSubstitution, rubi04_01_00_03Rule002CscPowerTimesSecPowerSubstitutionNondegenerate]) (by simp)
    rubi04_01_00_03Rule002CscPowerTimesSecPowerSubstitutionNondegenerate_holds_real_integer_exponents
