module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_03_07.StatedRules002To023
public import OSR.Toolkit.SubstitutionRule
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.MonomialCarry

@[expose] public section
noncomputable section

/-! # Binomial tangent substitutions without order selectors -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
/-- The written substitution, keeping only the divisors and power identities it uses. -/
def rubi04_03_07Rule005PowerOfBinomialInTanSubstitutionWithoutOrderSelectors : CalculusRule := { rubi04_03_07Rule005PowerOfBinomialInTanSubstitution with
  id := "integration.rubi04_03_07Rule005PowerOfBinomialInTanSubstitutionWithoutOrderSelectors"
  legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.7 (d trig)^m (a+b (c tan)^n)^p:16"
  conditions := [.ne (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "f") (.int 0)] }

noncomputable def rubi04_03_07Rule005PowerOfBinomialInTanSubstitutionWithoutOrderSelectors.heads : List HeadSemantics := []

theorem rubi04_03_07Rule005PowerOfBinomialInTanSubstitutionWithoutOrderSelectors_holds_of_laws (K : PowerDerivativeLaws I P) (A : TrigAndExpLaws I) (T : TrigStrictDerivativeLaws I) :
    SubstitutionHoldsForAllExponents I P "x" rubi04_03_07Rule005PowerOfBinomialInTanSubstitutionWithoutOrderSelectors.conditions rubi04_03_07Rule005PowerOfBinomialInTanSubstitutionWithoutOrderSelectors.body
      rubi04_03_07Rule005PowerOfBinomialInTanSubstitutionWithoutOrderSelectors.result rubi04_03_07Rule005PowerOfBinomialInTanSubstitutionWithoutOrderSelectors.integrals rubi04_03_07Rule005PowerOfBinomialInTanSubstitutionWithoutOrderSelectors.substs := by
  refine substitutionHoldsForAllExponents_of_local fun env hcs t hF =>
    ⟨env "c" * I.ext.fn "ff" [env "e", env "f"] * (env "f")⁻¹,
      env "c" * (env "f" * (1 + I.tan (env "e" + env "f" * t) ^ 2)) * (I.ext.fn "ff" [env "e", env "f"])⁻¹, ?_⟩
  obtain ⟨hd, hc, h, hf⟩ : (I.ext.fnDefined "ff" [env "e", env "f"] ∧ I.ext.fn "ff" [env "e", env "f"] ≠ 0 ∧ env "c" ≠ 0 ∧
      env "f" ≠ 0) := by
    have h1 := hcs (.ne (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 0)) (by simp [rubi04_03_07Rule005PowerOfBinomialInTanSubstitutionWithoutOrderSelectors, rubi04_03_07Rule005PowerOfBinomialInTanSubstitution])
    have h2 := hcs (.ne (.var "c") (.int 0)) (by simp [rubi04_03_07Rule005PowerOfBinomialInTanSubstitutionWithoutOrderSelectors, rubi04_03_07Rule005PowerOfBinomialInTanSubstitution])
    have h3 := hcs (.ne (.var "f") (.int 0)) (by simp [rubi04_03_07Rule005PowerOfBinomialInTanSubstitutionWithoutOrderSelectors, rubi04_03_07Rule005PowerOfBinomialInTanSubstitution])
    simp [ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers] at h1 h2 h3
    exact ⟨h1.1, h1.2, h2, h3⟩
  clear hcs
  simp [rubi04_03_07Rule005PowerOfBinomialInTanSubstitutionWithoutOrderSelectors, rubi04_03_07Rule005PowerOfBinomialInTanSubstitution, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers,
    substitutedValueAtWithPowers, K.pow_neg_one, K.pow_ofNat] at hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f,
    env "p" = p, env "c" = c, env "n" = n at *
  generalize I.ext.fn "ff" [e, f] = d at *
  obtain ⟨⟨ht, hn⟩, hp⟩ := hF
  have h1 : ∀ v, d * (c * I.tan (e + f * v) * d⁻¹) = c * I.tan (e + f * v) :=
    fun v => by field_simp
  have h2 : ∀ v, c ^ 2 + d ^ 2 * (c * I.tan (e + f * v) * d⁻¹) ^ 2 =
      c ^ 2 * (1 + I.tan (e + f * v) ^ 2) := fun v => by field_simp
  have h3 := A.one_add_tan_sq_ne_zero ht.self_of_nhds
  simp only [h1, h2]
  refine ⟨⟨ht, hd, .inl hc⟩, ((T.hasStrictDerivAt_tan_linear A ht.self_of_nhds).const_mul c).mul_const _,
    ⟨⟨h, hf, h3⟩, hc⟩, ⟨⟨⟨hd, hn⟩, hp⟩, hd, ?_⟩, ?_, hd, .inl hf⟩
  · filter_upwards [ht] with v h4
    exact .inl (mul_ne_zero (pow_ne_zero 2 h) (A.one_add_tan_sq_ne_zero h4))
  · field_simp

theorem rubi04_03_07Rule005PowerOfBinomialInTanSubstitutionWithoutOrderSelectors_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_03_07Rule005PowerOfBinomialInTanSubstitutionWithoutOrderSelectors.heads rubi04_03_07Rule005PowerOfBinomialInTanSubstitutionWithoutOrderSelectors .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_03_07Rule005PowerOfBinomialInTanSubstitutionWithoutOrderSelectors.heads], fun E _ => rubi04_03_07Rule005PowerOfBinomialInTanSubstitutionWithoutOrderSelectors_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E) (TrigStrictDerivativeLaws.realWithHeads E)⟩

theorem rubi04_03_07Rule005PowerOfBinomialInTanSubstitutionWithoutOrderSelectors_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_03_07Rule005PowerOfBinomialInTanSubstitutionWithoutOrderSelectors.heads rubi04_03_07Rule005PowerOfBinomialInTanSubstitutionWithoutOrderSelectors .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_03_07Rule005PowerOfBinomialInTanSubstitutionWithoutOrderSelectors.heads], fun E _ => rubi04_03_07Rule005PowerOfBinomialInTanSubstitutionWithoutOrderSelectors_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E) (TrigStrictDerivativeLaws.complexWithHeads E)⟩

end

open OSR OSR.Calculus OSR.FractionalPower

/-- The written substitution, keeping only the divisors and power identities it uses. -/
def rubi04_03_07Rule014TanPowerTimesPowerOfBinomialInTanSubstitutionWithoutOrderSelectors : CalculusRule := { rubi04_03_07Rule014TanPowerTimesPowerOfBinomialInTanSubstitution with
  id := "integration.rubi04_03_07Rule014TanPowerTimesPowerOfBinomialInTanSubstitutionWithoutOrderSelectors"
  legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.7 (d trig)^m (a+b (c tan)^n)^p:21"
  conditions := [.ne (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "c") (.int 0)] }

noncomputable def rubi04_03_07Rule014TanPowerTimesPowerOfBinomialInTanSubstitutionWithoutOrderSelectors.heads : List HeadSemantics := []

theorem rubi04_03_07Rule014TanPowerTimesPowerOfBinomialInTanSubstitutionWithoutOrderSelectors_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P rubi04_03_07Rule014TanPowerTimesPowerOfBinomialInTanSubstitutionWithoutOrderSelectors.x rubi04_03_07Rule014TanPowerTimesPowerOfBinomialInTanSubstitutionWithoutOrderSelectors.conditions rubi04_03_07Rule014TanPowerTimesPowerOfBinomialInTanSubstitutionWithoutOrderSelectors.body rubi04_03_07Rule014TanPowerTimesPowerOfBinomialInTanSubstitutionWithoutOrderSelectors.result
      rubi04_03_07Rule014TanPowerTimesPowerOfBinomialInTanSubstitutionWithoutOrderSelectors.integrals rubi04_03_07Rule014TanPowerTimesPowerOfBinomialInTanSubstitutionWithoutOrderSelectors.substs :=
  substitutionHoldsForAllExponents_of_trig_pair (by decide) (.tan A) fun env hc => by
    have h0f : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have h0c : env "c" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have hδ := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have s := ConstantValue.function_of_two_parameters (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 0) rfl)).1 ⟨by
      decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := TrigSubstitutionFrame.of_linear_argument (x := "x") (N := "I1") (e := "e") ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ h0f hδ s (.mul (.mul (.var (m := "c") (by decide) (by decide)) s) (.inv K (.var (m :=
      "f") (by decide) (by decide)) h0f))
    refine ⟨_, _, _, _, fr.scaled_trig_function_over_delta K (.var (m := "c") (by decide) (by decide)) h0c _, fun v hF =>
      ?_⟩
    set u := env "e" + env "f" * v
    have hcos : I.cos u ≠ 0 := fr.cos_ne_zero_of_tan_occurs A (by decide) hF
    refine ⟨hcos, hcos, evalWithPowers I P env (.fn "ff" (.args [.var "e", .var "f"])), env "c", 1, hδ, h0c,
      one_ne_zero, by rw [zpow_zero, zpow_zero], fun N ha hb hc' ht hφ => ⟨0, 2, ?_, ?_⟩⟩
    · rw [ha, hb]; field_simp
    have S := fr.substitutedVariableValue_of_eq v (env "c" * (evalWithPowers I P env (.fn "ff" (.args [.var "e", .var "f"])))⁻¹ *
      I.tan u) (env "c" * I.tan u) (by field_simp)
    have hT : evalWithPowers I P (Function.update env "x" v) (.app2 .mul (.var "c") (.app1 .tan (.app2 .add
      (.var "e") (.app2 .mul (.var "f") (.var "x"))))) = env "c" * I.tan u := congrArg (fun w => env
      "c" * I.tan w) hφ
    have hq := (TrigPair.tan (P := P) A).square u hcos
    rw [← hc'] at hq
    have q1 : env "c" ^ 2 + (env "c" * I.tan u) ^ 2 = N.monomial 0 2 (-2) 0 := N.eq_monomial_of_exponents (by
          rw [hb]
          simp only [zpow_ofNat]
          ring)
      hq
    exact MonomialQuotientValue.congr (.div_factor_right (.of_equalValues (.app2 _ (.pow (.of_value ⟨⟨⟨trivial, (s _ (.update _)).1⟩,
      trivial⟩, ((ConstantValue.inv K (.var (m := "c") (by decide) (by decide)) h0c) _ (.update (x := "x") (N
      := "I1") _)).1⟩ (.trans (show (((env "d" * evalWithPowers I P (Function.update env "x" (env "c" * (evalWithPowers
      I P env (.fn "ff" (.args [.var "e", .var "f"])))⁻¹ * I.tan u)) (.fn "ff" (.args [.var "e", .var
      "f"]))) * (env "c" * (evalWithPowers I P env (.fn "ff" (.args [.var "e", .var "f"])))⁻¹ * I.tan u)) *
      P.pow (env "c") ((-1 : ℤ) : 𝕜)) = (env "d" * I.tan u) from (by
          rw [S.scale.2]
          push_cast
          rw [K.pow_neg_one]
          field_simp))
      (congrArg (fun w => (env "d" * I.tan w)) hφ).symm)) (S.var (by decide)) (by decide)) (.pow
      (.app2 _ (S.var (by decide)) (.app2 _ (S.var (by decide)) (.pow (S.trig_eq_scaled_variable hT) (S.var (by decide))
      (by decide)))) (S.var (by decide)) (by decide)))) (.pow K (.add_square S K (S.square (m := "c")
      K (by decide)) q1) (.lit (-1)))) (by ring) (by ring) (by ring) (by ring)

theorem rubi04_03_07Rule014TanPowerTimesPowerOfBinomialInTanSubstitutionWithoutOrderSelectors_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_03_07Rule014TanPowerTimesPowerOfBinomialInTanSubstitutionWithoutOrderSelectors.heads rubi04_03_07Rule014TanPowerTimesPowerOfBinomialInTanSubstitutionWithoutOrderSelectors .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_03_07Rule014TanPowerTimesPowerOfBinomialInTanSubstitutionWithoutOrderSelectors.heads], fun E _ =>
    rubi04_03_07Rule014TanPowerTimesPowerOfBinomialInTanSubstitutionWithoutOrderSelectors_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)⟩

theorem rubi04_03_07Rule014TanPowerTimesPowerOfBinomialInTanSubstitutionWithoutOrderSelectors_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_03_07Rule014TanPowerTimesPowerOfBinomialInTanSubstitutionWithoutOrderSelectors.heads rubi04_03_07Rule014TanPowerTimesPowerOfBinomialInTanSubstitutionWithoutOrderSelectors .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_03_07Rule014TanPowerTimesPowerOfBinomialInTanSubstitutionWithoutOrderSelectors.heads], fun E _ =>
    rubi04_03_07Rule014TanPowerTimesPowerOfBinomialInTanSubstitutionWithoutOrderSelectors_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)⟩

/-- The written substitution, keeping only the divisors and power identities it uses. -/
def rubi04_03_07Rule019SecPowerTimesPowerOfBinomialInTanSubstitutionWithoutOrderSelectors : CalculusRule := { rubi04_03_07Rule019SecPowerTimesPowerOfBinomialInTanSubstitution with
  id := "integration.rubi04_03_07Rule019SecPowerTimesPowerOfBinomialInTanSubstitutionWithoutOrderSelectors"
  legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.7 (d trig)^m (a+b (c tan)^n)^p:22"
  conditions := [.ne (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 0),
    .int (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))),
    .ne (.var "f") (.int 0),
    .ne (.var "c") (.int 0)] }

noncomputable def rubi04_03_07Rule019SecPowerTimesPowerOfBinomialInTanSubstitutionWithoutOrderSelectors.heads : List HeadSemantics := []

theorem rubi04_03_07Rule019SecPowerTimesPowerOfBinomialInTanSubstitutionWithoutOrderSelectors_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P rubi04_03_07Rule019SecPowerTimesPowerOfBinomialInTanSubstitutionWithoutOrderSelectors.x rubi04_03_07Rule019SecPowerTimesPowerOfBinomialInTanSubstitutionWithoutOrderSelectors.conditions rubi04_03_07Rule019SecPowerTimesPowerOfBinomialInTanSubstitutionWithoutOrderSelectors.body rubi04_03_07Rule019SecPowerTimesPowerOfBinomialInTanSubstitutionWithoutOrderSelectors.result
      rubi04_03_07Rule019SecPowerTimesPowerOfBinomialInTanSubstitutionWithoutOrderSelectors.integrals rubi04_03_07Rule019SecPowerTimesPowerOfBinomialInTanSubstitutionWithoutOrderSelectors.substs :=
  substitutionHoldsForAllExponents_of_trig_pair (by decide) (.tan A) fun env hc => by
    have h0f : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have h0c : env "c" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 3) rfl))
    obtain ⟨jm, hm⟩ := exists_even_int_eq_parameter K (n := "m") (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have hδ := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have s := ConstantValue.function_of_two_parameters (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 0) rfl)).1 ⟨by
      decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := TrigSubstitutionFrame.of_linear_argument (x := "x") (N := "I1") (e := "e") ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ h0f hδ s (.mul s (.inv K (.mul (.pow_int (z := 2 * jm - 1) K (.var (m := "c") (by
      decide) (by decide)) h0c (.add (.var (m := "m") (by decide) (by decide)) (.mul (.int (-1))
      (.int 1))) (by
          rw [hm]
          push_cast
          ring))
      (.var (m := "f") (by decide) (by decide))) (mul_ne_zero (zpow_ne_zero _ h0c) h0f)))
    refine ⟨_, _, _, _, fr.scaled_trig_function_over_delta K (.var (m := "c") (by decide) (by decide)) h0c _, fun v hF =>
      ?_⟩
    set u := env "e" + env "f" * v
    have hcos : I.cos u ≠ 0 := fr.cos_ne_zero_of_sec_occurs A (by decide) hF
    refine ⟨hcos, hcos, evalWithPowers I P env (.fn "ff" (.args [.var "e", .var "f"])), env "c", 1, hδ, h0c,
      one_ne_zero, by rw [zpow_zero, zpow_zero], fun N ha hb hc' ht hφ => ⟨0, -2 * jm + 2, ?_, ?_⟩⟩
    · rw [ha, show N.b ^ (-2 * jm + 2 : ℤ) = (env "c" ^ (2 * jm - 1 : ℤ))⁻¹ * env "c" ^ (1 : ℤ)
      from (by
          rw [hb, ← zpow_neg, ← zpow_add₀ h0c]
          congr 1
          ring)
      ]; field_simp
    have S := fr.substitutedVariableValue_of_eq v (env "c" * (evalWithPowers I P env (.fn "ff" (.args [.var "e", .var "f"])))⁻¹ *
      I.tan u) (env "c" * I.tan u) (by field_simp)
    have hT : evalWithPowers I P (Function.update env "x" v) (.app2 .mul (.var "c") (.app1 .tan (.app2 .add
      (.var "e") (.app2 .mul (.var "f") (.var "x"))))) = env "c" * I.tan u := congrArg (fun w => env
      "c" * I.tan w) hφ
    have hq := (TrigPair.tan (P := P) A).square u hcos
    rw [← hc'] at hq
    have q1 : env "c" ^ 2 + (env "c" * I.tan u) ^ 2 = N.monomial 0 2 (-2) 0 := N.eq_monomial_of_exponents (by
          rw [hb]
          simp only [zpow_ofNat]
          ring)
      hq
    have vsec : evalWithPowers I P (Function.update env "x" v) (.app1 .sec (.app2 .add (.var "e") (.app2
      .mul (.var "f") (.var "x")))) = N.monomial 0 0 (-1) 0 := (congrArg (I.fn .sec) hφ).trans (by
          rw [A.sec_eq]
          simp [MonomialBases.monomial, hc', mul_comm])
    exact MonomialQuotientValue.congr (.div_factor_left (.mul_power_left (m := "m") K vsec hm (.of_equalValues (.pow (.app2 _ (S.var (by
      decide)) (.app2 _ (S.var (by decide)) (.pow (S.trig_eq_scaled_variable hT) (S.var (by decide)) (by decide))))
      (S.var (by decide)) (by decide)))) (.pow K (.add_square S K (S.square (m := "c") K (by decide))
      q1) (.add (.half K (S.hasIntegerValue_variable (m := "m") hm (by decide)) (jm) (by ring)) (.mul (.lit (-1))
      (.lit 1))))) (by ring) (by ring) (by ring) (by ring)

theorem rubi04_03_07Rule019SecPowerTimesPowerOfBinomialInTanSubstitutionWithoutOrderSelectors_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_03_07Rule019SecPowerTimesPowerOfBinomialInTanSubstitutionWithoutOrderSelectors.heads rubi04_03_07Rule019SecPowerTimesPowerOfBinomialInTanSubstitutionWithoutOrderSelectors .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_03_07Rule019SecPowerTimesPowerOfBinomialInTanSubstitutionWithoutOrderSelectors.heads], fun E _ =>
    rubi04_03_07Rule019SecPowerTimesPowerOfBinomialInTanSubstitutionWithoutOrderSelectors_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)⟩

theorem rubi04_03_07Rule019SecPowerTimesPowerOfBinomialInTanSubstitutionWithoutOrderSelectors_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_03_07Rule019SecPowerTimesPowerOfBinomialInTanSubstitutionWithoutOrderSelectors.heads rubi04_03_07Rule019SecPowerTimesPowerOfBinomialInTanSubstitutionWithoutOrderSelectors .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_03_07Rule019SecPowerTimesPowerOfBinomialInTanSubstitutionWithoutOrderSelectors.heads], fun E _ =>
    rubi04_03_07Rule019SecPowerTimesPowerOfBinomialInTanSubstitutionWithoutOrderSelectors_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)⟩

/-- The written substitution, keeping only the divisors and power identities it uses. -/
def rubi04_03_07Rule021SecPowerTimesPowerOfBinomialInTanSubstitutionWithoutOrderSelectors : CalculusRule := { rubi04_03_07Rule021SecPowerTimesPowerOfBinomialInTanSubstitution with
  id := "integration.rubi04_03_07Rule021SecPowerTimesPowerOfBinomialInTanSubstitutionWithoutOrderSelectors"
  legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.7 (d trig)^m (a+b (c tan)^n)^p:24"
  conditions := [.ne (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 0),
    .int (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))),
    .int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))),
    .ne (.var "f") (.int 0)] }

noncomputable def rubi04_03_07Rule021SecPowerTimesPowerOfBinomialInTanSubstitutionWithoutOrderSelectors.heads : List HeadSemantics := []

theorem rubi04_03_07Rule021SecPowerTimesPowerOfBinomialInTanSubstitutionWithoutOrderSelectors_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P rubi04_03_07Rule021SecPowerTimesPowerOfBinomialInTanSubstitutionWithoutOrderSelectors.x rubi04_03_07Rule021SecPowerTimesPowerOfBinomialInTanSubstitutionWithoutOrderSelectors.conditions rubi04_03_07Rule021SecPowerTimesPowerOfBinomialInTanSubstitutionWithoutOrderSelectors.body rubi04_03_07Rule021SecPowerTimesPowerOfBinomialInTanSubstitutionWithoutOrderSelectors.result
      rubi04_03_07Rule021SecPowerTimesPowerOfBinomialInTanSubstitutionWithoutOrderSelectors.integrals rubi04_03_07Rule021SecPowerTimesPowerOfBinomialInTanSubstitutionWithoutOrderSelectors.substs :=
  substitutionHoldsForAllExponents_of_trig_pair (by decide) (.sin A) fun env hc => by
    have h0f : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 3) rfl))
    obtain ⟨jm, hm⟩ := exists_odd_int_eq_parameter K (m := "m") (hc _ (List.mem_of_getElem? (i := 1) rfl))
    obtain ⟨jn, hn⟩ := exists_even_int_eq_parameter K (n := "n") (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have hδ := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have s := ConstantValue.function_of_two_parameters (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 0) rfl)).1 ⟨by
      decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := TrigSubstitutionFrame.of_linear_argument (x := "x") (N := "I1") (e := "e") ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ h0f hδ s (.mul s (.inv K (.var (m := "f") (by decide) (by decide)) h0f))
    refine ⟨_, _, _, _, fr.trig_function_over_delta K _, fun v hF => ?_⟩
    set u := env "e" + env "f" * v
    have hcos : I.cos u ≠ 0 := fr.cos_ne_zero_of_sec_occurs A (by decide) hF
    have hsin : I.sin u ≠ 0 := left_ne_zero_of_mul (A.tan_eq _ ▸ fr.ne_zero_of_trig_pow_occurs K (o₂ := .tan) (G :=
      I.tan) (fun _ _ => rfl) "n" (by decide) hF)
    refine ⟨trivial, hcos, evalWithPowers I P env (.fn "ff" (.args [.var "e", .var "f"])), 1, I.sin u, hδ,
      one_ne_zero, hsin, rfl, fun N ha hb hc' ht hφ => ⟨0, 0, ?_, ?_⟩⟩
    · rw [ha, hb]; field_simp
    have S := fr.substitutedVariableValue_of_eq v ((evalWithPowers I P env (.fn "ff" (.args [.var "e", .var "f"])))⁻¹ * I.sin u)
      (I.sin u) (by field_simp)
    have fs : I.sin u = N.monomial 0 0 0 1 := by simp [MonomialBases.monomial, hb, ht]
    have hq := (TrigPair.sin (P := P) A).square u trivial
    rw [← hc'] at hq
    have q1 : 1 - I.sin u ^ 2 = N.monomial 0 0 2 0 := N.eq_monomial_of_exponents (by
          simp only [zpow_ofNat]
          ring)
      hq
    have vtan : evalWithPowers I P (Function.update env "x" v) (.app1 .tan (.app2 .add (.var "e") (.app2
      .mul (.var "f") (.var "x")))) = N.monomial 0 0 (-1) 1 := (congrArg I.tan hφ).trans (by
          rw [A.tan_eq]
          simp [MonomialBases.monomial, hc', ht, mul_comm])
    have vsec : evalWithPowers I P (Function.update env "x" v) (.app1 .sec (.app2 .add (.var "e") (.app2
      .mul (.var "f") (.var "x")))) = N.monomial 0 0 (-1) 0 := (congrArg (I.fn .sec) hφ).trans (by
          rw [A.sec_eq]
          simp [MonomialBases.monomial, hc', mul_comm])
    exact MonomialQuotientValue.congr (.div_factor_left (.mul_power_left (m := "m") K vsec hm (.of_equalValues (.pow (MonomialQuotientValue.equalValues (.div_factor_right
      (.add_rev (.div_factor_right (.of_equalValues (S.var (by decide))) (.pow K (.sub_delta_sq_mul_x_sq S K ⟨trivial,
      Int.cast_one⟩ q1) (.half K (S.hasIntegerValue_variable (m := "n") hn (by decide)) (jn) (by ring)))) (.div_factor_right
      (.mul_power_right (m := "n") K vtan hn (.of_equalValues (S.var (by decide)))) (.pow K (.scaled S fs)
      (S.hasIntegerValue_variable (m := "n") hn (by decide)))) (by ring) (by ring) (by ring) (by ring)) (.pow K (.pow
      K (.sub_delta_sq_mul_x_sq S K ⟨trivial, Int.cast_one⟩ q1) (.half K (S.hasIntegerValue_variable (m := "n") hn (by decide))
      (jn) (by ring))) (.lit (-1)))) (by ring) (by ring) (by ring) (by ring)) (S.var (by decide)) (by
      decide)))) (.mul .one (.pow K (.pow K (.sub_delta_sq_mul_x_sq S K ⟨trivial, Int.cast_one⟩ q1) (.half K
      (.add (S.hasIntegerValue_variable (m := "m") hm (by decide)) (.lit 1)) (jm + 1) (by ring))) (.lit (-1))))) (by
      ring) (by ring) (by ring) (by ring)

theorem rubi04_03_07Rule021SecPowerTimesPowerOfBinomialInTanSubstitutionWithoutOrderSelectors_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_03_07Rule021SecPowerTimesPowerOfBinomialInTanSubstitutionWithoutOrderSelectors.heads rubi04_03_07Rule021SecPowerTimesPowerOfBinomialInTanSubstitutionWithoutOrderSelectors .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_03_07Rule021SecPowerTimesPowerOfBinomialInTanSubstitutionWithoutOrderSelectors.heads], fun E _ =>
    rubi04_03_07Rule021SecPowerTimesPowerOfBinomialInTanSubstitutionWithoutOrderSelectors_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)⟩

theorem rubi04_03_07Rule021SecPowerTimesPowerOfBinomialInTanSubstitutionWithoutOrderSelectors_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_03_07Rule021SecPowerTimesPowerOfBinomialInTanSubstitutionWithoutOrderSelectors.heads rubi04_03_07Rule021SecPowerTimesPowerOfBinomialInTanSubstitutionWithoutOrderSelectors .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_03_07Rule021SecPowerTimesPowerOfBinomialInTanSubstitutionWithoutOrderSelectors.heads], fun E _ =>
    rubi04_03_07Rule021SecPowerTimesPowerOfBinomialInTanSubstitutionWithoutOrderSelectors_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)⟩

private theorem complex_binomial_instance_angle :
    Complex.cos (↑Real.pi / 4) ≠ 0 ∧ Complex.tan (↑Real.pi / 4) = 1 := by
  have hcos : Real.cos (Real.pi / 4) ≠ 0 := by rw [Real.cos_pi_div_four]; positivity
  have hc := Complex.ofReal_ne_zero.mpr hcos
  have ht := congrArg Complex.ofReal Real.tan_pi_div_four
  push_cast at hc ht
  exact ⟨hc, ht⟩

theorem rubi04_03_07Rule005PowerOfBinomialInTanSubstitutionWithoutOrderSelectors_instance_real :
    let r := rubi04_03_07Rule005PowerOfBinomialInTanSubstitutionWithoutOrderSelectors
    let E : HeadInterpretation ℝ := { HeadInterpretation.none with fn := fun _ _ => 1, fnDefined := fun _ _ => True }
    let env : String → ℝ := fun s => if s = "e" then Real.pi / 4 else if s = "x" then 0
      else if s = "m" then 1 else if s = "n" then 1 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) env c) ∧
      DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) env r.body := by
  have hcos : Real.cos (Real.pi / 4) ≠ 0 := by rw [Real.cos_pi_div_four]; positivity
  norm_num [rubi04_03_07Rule005PowerOfBinomialInTanSubstitutionWithoutOrderSelectors, rubi04_03_07Rule005PowerOfBinomialInTanSubstitution, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
    PowerExtension.realWithHeads, PowerExtension.real, DefinedArgumentsWithPowers, evalArgumentsWithPowers,
    RealFunctions.sec, hcos, Real.tan_pi_div_four,
    intValue?]

theorem rubi04_03_07Rule005PowerOfBinomialInTanSubstitutionWithoutOrderSelectors_instance_complex :
    let r := rubi04_03_07Rule005PowerOfBinomialInTanSubstitutionWithoutOrderSelectors
    let E : HeadInterpretation ℂ := { HeadInterpretation.none with fn := fun _ _ => 1, fnDefined := fun _ _ => True }
    let env : String → ℂ := fun s => if s = "e" then ((Real.pi / 4 : ℝ) : ℂ) else if s = "x" then 0
      else if s = "m" then 1 else if s = "n" then 1 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env c) ∧
      DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env r.body := by
  obtain ⟨hC, hT⟩ := complex_binomial_instance_angle
  norm_num [rubi04_03_07Rule005PowerOfBinomialInTanSubstitutionWithoutOrderSelectors, rubi04_03_07Rule005PowerOfBinomialInTanSubstitution, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
    PowerExtension.complexWithHeads, PowerExtension.complex, DefinedArgumentsWithPowers, evalArgumentsWithPowers,
    RealFunctions.sec, ComplexFunctions.sec, intValue?, Complex.one_mem_slitPlane, hC, hT, Complex.cpow_neg_one]

theorem rubi04_03_07Rule014TanPowerTimesPowerOfBinomialInTanSubstitutionWithoutOrderSelectors_instance_real :
    let r := rubi04_03_07Rule014TanPowerTimesPowerOfBinomialInTanSubstitutionWithoutOrderSelectors
    let E : HeadInterpretation ℝ := { HeadInterpretation.none with fn := fun _ _ => 1, fnDefined := fun _ _ => True }
    let env : String → ℝ := fun s => if s = "e" then Real.pi / 4 else if s = "x" then 0
      else if s = "m" then 1 else if s = "n" then 1 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) env c) ∧
      DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) env r.body := by
  have hcos : Real.cos (Real.pi / 4) ≠ 0 := by rw [Real.cos_pi_div_four]; positivity
  norm_num [rubi04_03_07Rule014TanPowerTimesPowerOfBinomialInTanSubstitutionWithoutOrderSelectors, rubi04_03_07Rule014TanPowerTimesPowerOfBinomialInTanSubstitution, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
    PowerExtension.realWithHeads, PowerExtension.real, DefinedArgumentsWithPowers, evalArgumentsWithPowers,
    RealFunctions.sec, hcos, Real.tan_pi_div_four,
    intValue?]

theorem rubi04_03_07Rule014TanPowerTimesPowerOfBinomialInTanSubstitutionWithoutOrderSelectors_instance_complex :
    let r := rubi04_03_07Rule014TanPowerTimesPowerOfBinomialInTanSubstitutionWithoutOrderSelectors
    let E : HeadInterpretation ℂ := { HeadInterpretation.none with fn := fun _ _ => 1, fnDefined := fun _ _ => True }
    let env : String → ℂ := fun s => if s = "e" then ((Real.pi / 4 : ℝ) : ℂ) else if s = "x" then 0
      else if s = "m" then 1 else if s = "n" then 1 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env c) ∧
      DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env r.body := by
  obtain ⟨hC, hT⟩ := complex_binomial_instance_angle
  norm_num [rubi04_03_07Rule014TanPowerTimesPowerOfBinomialInTanSubstitutionWithoutOrderSelectors, rubi04_03_07Rule014TanPowerTimesPowerOfBinomialInTanSubstitution, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
    PowerExtension.complexWithHeads, PowerExtension.complex, DefinedArgumentsWithPowers, evalArgumentsWithPowers,
    RealFunctions.sec, ComplexFunctions.sec, intValue?, Complex.one_mem_slitPlane, hC, hT, Complex.cpow_neg_one]

theorem rubi04_03_07Rule019SecPowerTimesPowerOfBinomialInTanSubstitutionWithoutOrderSelectors_instance_real :
    let r := rubi04_03_07Rule019SecPowerTimesPowerOfBinomialInTanSubstitutionWithoutOrderSelectors
    let E : HeadInterpretation ℝ := { HeadInterpretation.none with fn := fun _ _ => 1, fnDefined := fun _ _ => True }
    let env : String → ℝ := fun s => if s = "e" then Real.pi / 4 else if s = "x" then 0
      else if s = "m" then 0 else if s = "n" then 1 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) env c) ∧
      DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) env r.body := by
  have hcos : Real.cos (Real.pi / 4) ≠ 0 := by rw [Real.cos_pi_div_four]; positivity
  norm_num [rubi04_03_07Rule019SecPowerTimesPowerOfBinomialInTanSubstitutionWithoutOrderSelectors, rubi04_03_07Rule019SecPowerTimesPowerOfBinomialInTanSubstitution, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
    PowerExtension.realWithHeads, PowerExtension.real, DefinedArgumentsWithPowers, evalArgumentsWithPowers,
    RealFunctions.sec, hcos, Real.tan_pi_div_four,
    intValue?]

theorem rubi04_03_07Rule019SecPowerTimesPowerOfBinomialInTanSubstitutionWithoutOrderSelectors_instance_complex :
    let r := rubi04_03_07Rule019SecPowerTimesPowerOfBinomialInTanSubstitutionWithoutOrderSelectors
    let E : HeadInterpretation ℂ := { HeadInterpretation.none with fn := fun _ _ => 1, fnDefined := fun _ _ => True }
    let env : String → ℂ := fun s => if s = "e" then ((Real.pi / 4 : ℝ) : ℂ) else if s = "x" then 0
      else if s = "m" then 0 else if s = "n" then 1 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env c) ∧
      DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env r.body := by
  obtain ⟨hC, hT⟩ := complex_binomial_instance_angle
  norm_num [rubi04_03_07Rule019SecPowerTimesPowerOfBinomialInTanSubstitutionWithoutOrderSelectors, rubi04_03_07Rule019SecPowerTimesPowerOfBinomialInTanSubstitution, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
    PowerExtension.complexWithHeads, PowerExtension.complex, DefinedArgumentsWithPowers, evalArgumentsWithPowers,
    RealFunctions.sec, ComplexFunctions.sec, intValue?, Complex.one_mem_slitPlane, hC, hT, Complex.cpow_neg_one]
  exact Or.inr ⟨0, by norm_num⟩

theorem rubi04_03_07Rule021SecPowerTimesPowerOfBinomialInTanSubstitutionWithoutOrderSelectors_instance_real :
    let r := rubi04_03_07Rule021SecPowerTimesPowerOfBinomialInTanSubstitutionWithoutOrderSelectors
    let E : HeadInterpretation ℝ := { HeadInterpretation.none with fn := fun _ _ => 1, fnDefined := fun _ _ => True }
    let env : String → ℝ := fun s => if s = "e" then Real.pi / 4 else if s = "x" then 0
      else if s = "m" then 1 else if s = "n" then 2 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) env c) ∧
      DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) env r.body := by
  have hcos : Real.cos (Real.pi / 4) ≠ 0 := by rw [Real.cos_pi_div_four]; positivity
  norm_num [rubi04_03_07Rule021SecPowerTimesPowerOfBinomialInTanSubstitutionWithoutOrderSelectors, rubi04_03_07Rule021SecPowerTimesPowerOfBinomialInTanSubstitution, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
    PowerExtension.realWithHeads, PowerExtension.real, DefinedArgumentsWithPowers, evalArgumentsWithPowers,
    RealFunctions.sec, hcos, Real.tan_pi_div_four,
    intValue?]

theorem rubi04_03_07Rule021SecPowerTimesPowerOfBinomialInTanSubstitutionWithoutOrderSelectors_instance_complex :
    let r := rubi04_03_07Rule021SecPowerTimesPowerOfBinomialInTanSubstitutionWithoutOrderSelectors
    let E : HeadInterpretation ℂ := { HeadInterpretation.none with fn := fun _ _ => 1, fnDefined := fun _ _ => True }
    let env : String → ℂ := fun s => if s = "e" then ((Real.pi / 4 : ℝ) : ℂ) else if s = "x" then 0
      else if s = "m" then 1 else if s = "n" then 2 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env c) ∧
      DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env r.body := by
  obtain ⟨hC, hT⟩ := complex_binomial_instance_angle
  norm_num [rubi04_03_07Rule021SecPowerTimesPowerOfBinomialInTanSubstitutionWithoutOrderSelectors, rubi04_03_07Rule021SecPowerTimesPowerOfBinomialInTanSubstitution, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
    PowerExtension.complexWithHeads, PowerExtension.complex, DefinedArgumentsWithPowers, evalArgumentsWithPowers,
    RealFunctions.sec, ComplexFunctions.sec, intValue?, Complex.one_mem_slitPlane, hC, hT, Complex.cpow_neg_one]
  exact Or.inr ⟨1, by norm_num⟩

end OSR.Rubi
