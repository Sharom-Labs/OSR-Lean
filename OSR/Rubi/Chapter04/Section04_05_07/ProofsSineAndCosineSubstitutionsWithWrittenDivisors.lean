module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_07.StatedRules003To029
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.MonomialCarry
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

/-- #14: remove the selector tests not used in the substitution. -/
def rubi04_05_07Rule014SinPowerTimesPowerOfBinomialInSecSubstitutionWithWrittenDivisors : CalculusRule :=
  { rubi04_05_07Rule014SinPowerTimesPowerOfBinomialInSecSubstitution with
    id := "integration.rubi04_05_07Rule014SinPowerTimesPowerOfBinomialInSecSubstitutionWithWrittenDivisors"
    conditions := [.int (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))),
      .int (.var "n"),
      .int (.var "p"),
      .ne (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 0),
      .ne (.var "f") (.int 0)] }

noncomputable def rubi04_05_07Rule014SinPowerTimesPowerOfBinomialInSecSubstitutionWithWrittenDivisors.heads : List HeadSemantics := []

theorem rubi04_05_07Rule014SinPowerTimesPowerOfBinomialInSecSubstitutionWithWrittenDivisors_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P rubi04_05_07Rule014SinPowerTimesPowerOfBinomialInSecSubstitutionWithWrittenDivisors.x rubi04_05_07Rule014SinPowerTimesPowerOfBinomialInSecSubstitutionWithWrittenDivisors.conditions rubi04_05_07Rule014SinPowerTimesPowerOfBinomialInSecSubstitutionWithWrittenDivisors.body rubi04_05_07Rule014SinPowerTimesPowerOfBinomialInSecSubstitutionWithWrittenDivisors.result
      rubi04_05_07Rule014SinPowerTimesPowerOfBinomialInSecSubstitutionWithWrittenDivisors.integrals rubi04_05_07Rule014SinPowerTimesPowerOfBinomialInSecSubstitutionWithWrittenDivisors.substs :=
  substitutionHoldsForAllExponents_of_trig_pair (by decide) (.cos A) fun env hc => by
    have h0f : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 4) rfl))
    obtain ⟨jn, hn⟩ : ∃ j : ℤ, env "n" = j := (hc _ (List.mem_of_getElem? (i := 1) rfl)).2.imp fun
      _ => (I.toInt?_eq _ _).1
    obtain ⟨jp, hp⟩ : ∃ j : ℤ, env "p" = j := (hc _ (List.mem_of_getElem? (i := 2) rfl)).2.imp fun
      _ => (I.toInt?_eq _ _).1
    obtain ⟨jm, hm⟩ := exists_odd_int_eq_parameter K (m := "m") (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have hδ := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 3) rfl))
    have s := ConstantValue.function_of_two_parameters (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 3) rfl)).1 ⟨by
      decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := TrigSubstitutionFrame.of_linear_argument (x := "x") (N := "I1") (e := "e") ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ h0f hδ s (.mul (.mul (.int (-1)) s) (.inv K (.var (m := "f") (by decide) (by decide))
      h0f))
    refine ⟨_, _, _, _, fr.trig_function_over_delta K _, fun v hF => ?_⟩
    set u := env "e" + env "f" * v
    have hcos : I.cos u ≠ 0 := fr.cos_ne_zero_of_sec_occurs A (by decide) hF
    have hsin : I.sin u ≠ 0 := fr.ne_zero_of_trig_pow_occurs K (o₂ := .sin) (fun _ _ => rfl) "m" (by decide) hF
    refine ⟨trivial, hsin, evalWithPowers I P env (.fn "ff" (.args [.var "e", .var "f"])), 1, I.cos u, hδ,
      one_ne_zero, hcos, rfl, fun N ha hb hc' ht hφ => ⟨0, 0, ?_, ?_⟩⟩
    · rw [ha, hb]; push_cast; field_simp
    have S := fr.substitutedVariableValue_of_eq v ((evalWithPowers I P env (.fn "ff" (.args [.var "e", .var "f"])))⁻¹ * I.cos u)
      (I.cos u) (by field_simp)
    have fs : I.cos u = N.monomial 0 0 0 1 := by simp [MonomialBases.monomial, hb, ht]
    have hq := (TrigPair.cos (P := P) A).square u trivial
    rw [← hc'] at hq
    have q1 : 1 - I.cos u ^ 2 = N.monomial 0 0 2 0 := N.eq_monomial_of_exponents (by
          simp only [zpow_ofNat]
          ring)
      hq
    have vsin : evalWithPowers I P (Function.update env "x" v) (.app1 .sin (.app2 .add (.var "e") (.app2
      .mul (.var "f") (.var "x")))) = N.monomial 0 0 1 0 := (congrArg I.sin hφ).trans (by simp [MonomialBases.monomial,
      hc', mul_comm])
    have vsec : evalWithPowers I P (Function.update env "x" v) (.app1 .sec (.app2 .add (.var "e") (.app2
      .mul (.var "f") (.var "x")))) = N.monomial 0 0 0 (-1) := (congrArg (I.fn .sec) hφ).trans (by
          rw [A.sec_eq]
          simp [MonomialBases.monomial, hc', ht])
    exact MonomialQuotientValue.congr (.div_factor_right (.div_factor_left (.mul_power_left (m := "m") K vsin hm (.pow (l := "p") K (.add_rev
      (.div_factor_right (.of_equalValues (S.var (by decide))) (.pow K (.scaled S fs) (S.hasIntegerValue_variable (m := "n") hn (by
      decide)))) (.mul_power_right (m := "n") K vsec hn (.of_equalValues (S.var (by decide)))) (by ring) (by
      ring) (by ring) (by ring)) hp (S.off "p" (by decide)))) (.pow K (.sub_delta_sq_mul_x_sq S K ⟨trivial,
      Int.cast_one⟩ q1) (.half K (.add (S.hasIntegerValue_variable (m := "m") hm (by decide)) (.mul (.lit (-1)) (.lit
      1))) (jm) (by ring)))) (.pow K (.pow K (.scaled S fs) (.mul (S.hasIntegerValue_variable (m := "n") hn (by
      decide)) (S.hasIntegerValue_variable (m := "p") hp (by decide)))) (.lit (-1)))) (by ring) (by ring) (by ring)
      (by ring)


theorem rubi04_05_07Rule014SinPowerTimesPowerOfBinomialInSecSubstitutionWithWrittenDivisors_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_07Rule014SinPowerTimesPowerOfBinomialInSecSubstitutionWithWrittenDivisors.heads rubi04_05_07Rule014SinPowerTimesPowerOfBinomialInSecSubstitutionWithWrittenDivisors .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_05_07Rule014SinPowerTimesPowerOfBinomialInSecSubstitutionWithWrittenDivisors.heads], fun E _ =>
    rubi04_05_07Rule014SinPowerTimesPowerOfBinomialInSecSubstitutionWithWrittenDivisors_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)⟩


theorem rubi04_05_07Rule014SinPowerTimesPowerOfBinomialInSecSubstitutionWithWrittenDivisors_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_07Rule014SinPowerTimesPowerOfBinomialInSecSubstitutionWithWrittenDivisors.heads rubi04_05_07Rule014SinPowerTimesPowerOfBinomialInSecSubstitutionWithWrittenDivisors .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_05_07Rule014SinPowerTimesPowerOfBinomialInSecSubstitutionWithWrittenDivisors.heads], fun E _ =>
    rubi04_05_07Rule014SinPowerTimesPowerOfBinomialInSecSubstitutionWithWrittenDivisors_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)⟩


/-- #19: remove the selector tests not used in the substitution. -/
def rubi04_05_07Rule019TanPowerTimesPowerOfBinomialInSecSubstitutionWithWrittenDivisors : CalculusRule :=
  { rubi04_05_07Rule019TanPowerTimesPowerOfBinomialInSecSubstitution with
    id := "integration.rubi04_05_07Rule019TanPowerTimesPowerOfBinomialInSecSubstitutionWithWrittenDivisors"
    conditions := [.int (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))),
      .int (.var "n"),
      .int (.var "p"),
      .ne (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 0),
      .ne (.var "f") (.int 0)] }

noncomputable def rubi04_05_07Rule019TanPowerTimesPowerOfBinomialInSecSubstitutionWithWrittenDivisors.heads : List HeadSemantics := []

theorem rubi04_05_07Rule019TanPowerTimesPowerOfBinomialInSecSubstitutionWithWrittenDivisors_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P rubi04_05_07Rule019TanPowerTimesPowerOfBinomialInSecSubstitutionWithWrittenDivisors.x rubi04_05_07Rule019TanPowerTimesPowerOfBinomialInSecSubstitutionWithWrittenDivisors.conditions rubi04_05_07Rule019TanPowerTimesPowerOfBinomialInSecSubstitutionWithWrittenDivisors.body rubi04_05_07Rule019TanPowerTimesPowerOfBinomialInSecSubstitutionWithWrittenDivisors.result
      rubi04_05_07Rule019TanPowerTimesPowerOfBinomialInSecSubstitutionWithWrittenDivisors.integrals rubi04_05_07Rule019TanPowerTimesPowerOfBinomialInSecSubstitutionWithWrittenDivisors.substs :=
  substitutionHoldsForAllExponents_of_trig_pair (by decide) (.cos A) fun env hc => by
    have h0f : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 4) rfl))
    obtain ⟨jm, hm⟩ := exists_odd_int_eq_parameter K (m := "m") (hc _ (List.mem_of_getElem? (i := 0) rfl))
    obtain ⟨jn, hn⟩ : ∃ j : ℤ, env "n" = j := (hc _ (List.mem_of_getElem? (i := 1) rfl)).2.imp fun
      _ => (I.toInt?_eq _ _).1
    obtain ⟨jp, hp⟩ : ∃ j : ℤ, env "p" = j := (hc _ (List.mem_of_getElem? (i := 2) rfl)).2.imp fun
      _ => (I.toInt?_eq _ _).1
    have hδ := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 3) rfl))
    have s := ConstantValue.function_of_two_parameters (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 3) rfl)).1 ⟨by
      decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := TrigSubstitutionFrame.of_linear_argument (x := "x") (N := "I1") (e := "e") ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ h0f hδ s (.mul (.int (-1)) (.inv K (.mul (.var (m := "f") (by decide) (by decide))
      (.pow_int (z := jn * jp + 2 * jm) K s hδ (.add (.add (.var (m := "m") (by decide) (by decide))
      (.mul (.var (m := "n") (by decide) (by decide)) (.var (m := "p") (by decide) (by decide))))
      (.mul (.int (-1)) (.int 1))) (by
          rw [hm, hn, hp]
          push_cast
          ring)))
      (mul_ne_zero h0f (zpow_ne_zero _ hδ))))
    refine ⟨_, _, _, _, fr.trig_function_over_delta K _, fun v hF => ?_⟩
    set u := env "e" + env "f" * v
    have hcos : I.cos u ≠ 0 := fr.cos_ne_zero_of_sec_occurs A (by decide) hF
    have hsin : I.sin u ≠ 0 := left_ne_zero_of_mul (A.tan_eq _ ▸ fr.ne_zero_of_trig_pow_occurs K (o₂ := .tan) (G :=
      I.tan) (fun _ _ => rfl) "m" (by decide) hF)
    refine ⟨trivial, hsin, evalWithPowers I P env (.fn "ff" (.args [.var "e", .var "f"])), 1, I.cos u, hδ,
      one_ne_zero, hcos, rfl, fun N ha hb hc' ht hφ => ⟨-jn * jp - 2 * jm - 1, 0, ?_, ?_⟩⟩
    · rw [show N.a ^ (-jn * jp - 2 * jm - 1 : ℤ) = (evalWithPowers I P env (.fn "ff" (.args [.var "e", .var
      "f"])) ^ (jn * jp + 2 * jm : ℤ))⁻¹ * evalWithPowers I P env (.fn "ff" (.args [.var "e", .var "f"])) ^
      (-1 : ℤ) from (by
          rw [ha, ← zpow_neg, ← zpow_add₀ hδ]
          congr 1
          ring)
      , hb]; push_cast; field_simp
    have S := fr.substitutedVariableValue_of_eq v ((evalWithPowers I P env (.fn "ff" (.args [.var "e", .var "f"])))⁻¹ * I.cos u)
      (I.cos u) (by field_simp)
    have fs : I.cos u = N.monomial 0 0 0 1 := by simp [MonomialBases.monomial, hb, ht]
    have fx : Function.update env "x" ((evalWithPowers I P env (.fn "ff" (.args [.var "e", .var "f"])))⁻¹ *
      I.cos u) "x" = N.monomial (-1) 0 0 1 := (Function.update_self ..).trans (by simp [MonomialBases.monomial, ha, hb,
      ht, mul_comm])
    have hq := (TrigPair.cos (P := P) A).square u trivial
    rw [← hc'] at hq
    have q1 : 1 - I.cos u ^ 2 = N.monomial 0 0 2 0 := N.eq_monomial_of_exponents (by
          simp only [zpow_ofNat]
          ring)
      hq
    have vtan : evalWithPowers I P (Function.update env "x" v) (.app1 .tan (.app2 .add (.var "e") (.app2
      .mul (.var "f") (.var "x")))) = N.monomial 0 0 1 (-1) := (congrArg I.tan hφ).trans (by
          rw [A.tan_eq]
          simp [MonomialBases.monomial, hc', ht])
    have vsec : evalWithPowers I P (Function.update env "x" v) (.app1 .sec (.app2 .add (.var "e") (.app2
      .mul (.var "f") (.var "x")))) = N.monomial 0 0 0 (-1) := (congrArg (I.fn .sec) hφ).trans (by
          rw [A.sec_eq]
          simp [MonomialBases.monomial, hc', ht])
    exact MonomialQuotientValue.congr (.div_factor_right (.div_factor_left (.mul_power_left (m := "m") K vtan hm (.pow (l := "p") K (.add_rev
      (.div_factor_right (.of_equalValues (S.var (by decide))) (.pow K (.scaled S fs) (S.hasIntegerValue_variable (m := "n") hn (by
      decide)))) (.mul_power_right (m := "n") K vsec hn (.of_equalValues (S.var (by decide)))) (by ring) (by
      ring) (by ring) (by ring)) hp (S.off "p" (by decide)))) (.pow K (.sub_delta_sq_mul_x_sq S K ⟨trivial,
      Int.cast_one⟩ q1) (.half K (.add (S.hasIntegerValue_variable (m := "m") hm (by decide)) (.mul (.lit (-1)) (.lit
      1))) (jm) (by ring)))) (.pow K (.pow K (.var fx) (.add (S.hasIntegerValue_variable (m := "m") hm (by decide))
      (.mul (S.hasIntegerValue_variable (m := "n") hn (by decide)) (S.hasIntegerValue_variable (m := "p") hp (by decide))))) (.lit
      (-1)))) (by ring) (by ring) (by ring) (by ring)


theorem rubi04_05_07Rule019TanPowerTimesPowerOfBinomialInSecSubstitutionWithWrittenDivisors_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_07Rule019TanPowerTimesPowerOfBinomialInSecSubstitutionWithWrittenDivisors.heads rubi04_05_07Rule019TanPowerTimesPowerOfBinomialInSecSubstitutionWithWrittenDivisors .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_05_07Rule019TanPowerTimesPowerOfBinomialInSecSubstitutionWithWrittenDivisors.heads], fun E _ =>
    rubi04_05_07Rule019TanPowerTimesPowerOfBinomialInSecSubstitutionWithWrittenDivisors_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)⟩


theorem rubi04_05_07Rule019TanPowerTimesPowerOfBinomialInSecSubstitutionWithWrittenDivisors_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_07Rule019TanPowerTimesPowerOfBinomialInSecSubstitutionWithWrittenDivisors.heads rubi04_05_07Rule019TanPowerTimesPowerOfBinomialInSecSubstitutionWithWrittenDivisors .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_05_07Rule019TanPowerTimesPowerOfBinomialInSecSubstitutionWithWrittenDivisors.heads], fun E _ =>
    rubi04_05_07Rule019TanPowerTimesPowerOfBinomialInSecSubstitutionWithWrittenDivisors_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)⟩


/-- #28: remove the selector tests not used in the substitution. -/
def rubi04_05_07Rule028SecPowerTimesPowerOfBinomialInSecSubstitutionWithWrittenDivisors : CalculusRule :=
  { rubi04_05_07Rule028SecPowerTimesPowerOfBinomialInSecSubstitution with
    id := "integration.rubi04_05_07Rule028SecPowerTimesPowerOfBinomialInSecSubstitutionWithWrittenDivisors"
    conditions := [.int (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))),
      .int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))),
      .int (.var "p"),
      .ne (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 0),
      .ne (.var "f") (.int 0)] }

noncomputable def rubi04_05_07Rule028SecPowerTimesPowerOfBinomialInSecSubstitutionWithWrittenDivisors.heads : List HeadSemantics := []

theorem rubi04_05_07Rule028SecPowerTimesPowerOfBinomialInSecSubstitutionWithWrittenDivisors_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P rubi04_05_07Rule028SecPowerTimesPowerOfBinomialInSecSubstitutionWithWrittenDivisors.x rubi04_05_07Rule028SecPowerTimesPowerOfBinomialInSecSubstitutionWithWrittenDivisors.conditions rubi04_05_07Rule028SecPowerTimesPowerOfBinomialInSecSubstitutionWithWrittenDivisors.body rubi04_05_07Rule028SecPowerTimesPowerOfBinomialInSecSubstitutionWithWrittenDivisors.result
      rubi04_05_07Rule028SecPowerTimesPowerOfBinomialInSecSubstitutionWithWrittenDivisors.integrals rubi04_05_07Rule028SecPowerTimesPowerOfBinomialInSecSubstitutionWithWrittenDivisors.substs :=
  substitutionHoldsForAllExponents_of_trig_pair (by decide) (.sin A) fun env hc => by
    have h0f : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 4) rfl))
    obtain ⟨jm, hm⟩ := exists_odd_int_eq_parameter K (m := "m") (hc _ (List.mem_of_getElem? (i := 0) rfl))
    obtain ⟨jn, hn⟩ := exists_even_int_eq_parameter K (n := "n") (hc _ (List.mem_of_getElem? (i := 1) rfl))
    obtain ⟨jp, hp⟩ : ∃ j : ℤ, env "p" = j := (hc _ (List.mem_of_getElem? (i := 2) rfl)).2.imp fun
      _ => (I.toInt?_eq _ _).1
    have hδ := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 3) rfl))
    have s := ConstantValue.function_of_two_parameters (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 3) rfl)).1 ⟨by
      decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := TrigSubstitutionFrame.of_linear_argument (x := "x") (N := "I1") (e := "e") ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ h0f hδ s (.mul s (.inv K (.var (m := "f") (by decide) (by decide)) h0f))
    refine ⟨_, _, _, _, fr.trig_function_over_delta K _, fun v hF => ?_⟩
    set u := env "e" + env "f" * v
    have hcos : I.cos u ≠ 0 := fr.cos_ne_zero_of_sec_occurs A (by decide) hF
    refine ⟨trivial, hcos, evalWithPowers I P env (.fn "ff" (.args [.var "e", .var "f"])), 1, 1, hδ,
      one_ne_zero, one_ne_zero, by rw [zpow_zero, zpow_zero], fun N ha hb hc' ht hφ => ⟨0, 0, ?_,
      ?_⟩⟩
    · rw [ha, hb]; field_simp
    have S := fr.substitutedVariableValue_of_eq v ((evalWithPowers I P env (.fn "ff" (.args [.var "e", .var "f"])))⁻¹ * I.sin u)
      (I.sin u) (by field_simp)
    have hq := (TrigPair.sin (P := P) A).square u trivial
    rw [← hc'] at hq
    have q1 : 1 - I.sin u ^ 2 = N.monomial 0 0 2 0 := N.eq_monomial_of_exponents (by
          simp only [zpow_ofNat]
          ring)
      hq
    have vsec : evalWithPowers I P (Function.update env "x" v) (.app1 .sec (.app2 .add (.var "e") (.app2
      .mul (.var "f") (.var "x")))) = N.monomial 0 0 (-1) 0 := (congrArg (I.fn .sec) hφ).trans (by
          rw [A.sec_eq]
          simp [MonomialBases.monomial, hc', mul_comm])
    exact MonomialQuotientValue.congr (.div_factor_right (.mul_power_left (m := "m") K vsec hm (.pow (l := "p") K (.add_rev (.div_factor_right
      (.of_equalValues (S.var (by decide))) (.pow K (.sub_delta_sq_mul_x_sq S K ⟨trivial, Int.cast_one⟩ q1) (.half K
      (S.hasIntegerValue_variable (m := "n") hn (by decide)) (jn) (by ring)))) (.mul_power_right (m := "n") K vsec hn
      (.of_equalValues (S.var (by decide)))) (by ring) (by ring) (by ring) (by ring)) hp (S.off "p" (by
      decide)))) (.pow K (.pow K (.sub_delta_sq_mul_x_sq S K ⟨trivial, Int.cast_one⟩ q1) (.half K (.add (.add
      (S.hasIntegerValue_variable (m := "m") hm (by decide)) (.mul (S.hasIntegerValue_variable (m := "n") hn (by decide)) (S.hasIntegerValue_variable (m
      := "p") hp (by decide)))) (.lit 1)) (jn * jp + jm + 1) (by ring))) (.lit (-1)))) (by ring) (by
      ring) (by ring) (by ring)


theorem rubi04_05_07Rule028SecPowerTimesPowerOfBinomialInSecSubstitutionWithWrittenDivisors_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_07Rule028SecPowerTimesPowerOfBinomialInSecSubstitutionWithWrittenDivisors.heads rubi04_05_07Rule028SecPowerTimesPowerOfBinomialInSecSubstitutionWithWrittenDivisors .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_05_07Rule028SecPowerTimesPowerOfBinomialInSecSubstitutionWithWrittenDivisors.heads], fun E _ =>
    rubi04_05_07Rule028SecPowerTimesPowerOfBinomialInSecSubstitutionWithWrittenDivisors_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)⟩


theorem rubi04_05_07Rule028SecPowerTimesPowerOfBinomialInSecSubstitutionWithWrittenDivisors_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_07Rule028SecPowerTimesPowerOfBinomialInSecSubstitutionWithWrittenDivisors.heads rubi04_05_07Rule028SecPowerTimesPowerOfBinomialInSecSubstitutionWithWrittenDivisors .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_05_07Rule028SecPowerTimesPowerOfBinomialInSecSubstitutionWithWrittenDivisors.heads], fun E _ =>
    rubi04_05_07Rule028SecPowerTimesPowerOfBinomialInSecSubstitutionWithWrittenDivisors_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)⟩


/-- #29: remove the selector tests not used in the substitution. -/
def rubi04_05_07Rule029SecPowerTimesPowerOfBinomialInSecSubstitutionWithWrittenDivisors : CalculusRule :=
  { rubi04_05_07Rule029SecPowerTimesPowerOfBinomialInSecSubstitution with
    id := "integration.rubi04_05_07Rule029SecPowerTimesPowerOfBinomialInSecSubstitutionWithWrittenDivisors"
    conditions := [.int (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))),
      .int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))),
      .ne (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 0),
      .ne (.var "f") (.int 0)] }

noncomputable def rubi04_05_07Rule029SecPowerTimesPowerOfBinomialInSecSubstitutionWithWrittenDivisors.heads : List HeadSemantics := []

theorem rubi04_05_07Rule029SecPowerTimesPowerOfBinomialInSecSubstitutionWithWrittenDivisors_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P rubi04_05_07Rule029SecPowerTimesPowerOfBinomialInSecSubstitutionWithWrittenDivisors.x rubi04_05_07Rule029SecPowerTimesPowerOfBinomialInSecSubstitutionWithWrittenDivisors.conditions rubi04_05_07Rule029SecPowerTimesPowerOfBinomialInSecSubstitutionWithWrittenDivisors.body rubi04_05_07Rule029SecPowerTimesPowerOfBinomialInSecSubstitutionWithWrittenDivisors.result
      rubi04_05_07Rule029SecPowerTimesPowerOfBinomialInSecSubstitutionWithWrittenDivisors.integrals rubi04_05_07Rule029SecPowerTimesPowerOfBinomialInSecSubstitutionWithWrittenDivisors.substs :=
  substitutionHoldsForAllExponents_of_trig_pair (by decide) (.sin A) fun env hc => by
    have h0f : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 3) rfl))
    obtain ⟨jm, hm⟩ := exists_odd_int_eq_parameter K (m := "m") (hc _ (List.mem_of_getElem? (i := 0) rfl))
    obtain ⟨jn, hn⟩ := exists_even_int_eq_parameter K (n := "n") (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have hδ := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have s := ConstantValue.function_of_two_parameters (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 2) rfl)).1 ⟨by
      decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := TrigSubstitutionFrame.of_linear_argument (x := "x") (N := "I1") (e := "e") ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ h0f hδ s (.mul s (.inv K (.var (m := "f") (by decide) (by decide)) h0f))
    refine ⟨_, _, _, _, fr.trig_function_over_delta K _, fun v hF => ?_⟩
    set u := env "e" + env "f" * v
    have hcos : I.cos u ≠ 0 := fr.cos_ne_zero_of_sec_occurs A (by decide) hF
    refine ⟨trivial, hcos, evalWithPowers I P env (.fn "ff" (.args [.var "e", .var "f"])), 1, 1, hδ,
      one_ne_zero, one_ne_zero, by rw [zpow_zero, zpow_zero], fun N ha hb hc' ht hφ => ⟨0, 0, ?_,
      ?_⟩⟩
    · rw [ha, hb]; field_simp
    have S := fr.substitutedVariableValue_of_eq v ((evalWithPowers I P env (.fn "ff" (.args [.var "e", .var "f"])))⁻¹ * I.sin u)
      (I.sin u) (by field_simp)
    have hq := (TrigPair.sin (P := P) A).square u trivial
    rw [← hc'] at hq
    have q1 : 1 - I.sin u ^ 2 = N.monomial 0 0 2 0 := N.eq_monomial_of_exponents (by
          simp only [zpow_ofNat]
          ring)
      hq
    have vsec : evalWithPowers I P (Function.update env "x" v) (.app1 .sec (.app2 .add (.var "e") (.app2
      .mul (.var "f") (.var "x")))) = N.monomial 0 0 (-1) 0 := (congrArg (I.fn .sec) hφ).trans (by
          rw [A.sec_eq]
          simp [MonomialBases.monomial, hc', mul_comm])
    exact MonomialQuotientValue.congr (.div_factor_right (.mul_power_left (m := "m") K vsec hm (.of_equalValues (.pow (MonomialQuotientValue.equalValues (.add
      (.of_equalValues (S.var (by decide))) (.div_factor_right (.mul_power_right (m := "n") K vsec hn (.of_equalValues (S.var
      (by decide)))) (.pow K (.pow K (.sub_delta_sq_mul_x_sq S K ⟨trivial, Int.cast_one⟩ q1) (.half K (S.hasIntegerValue_variable
      (m := "n") hn (by decide)) (jn) (by ring))) (.lit (-1)))) (by ring) (by ring) (by ring) (by
      ring)) (by ring) (by ring) (by ring) (by ring)) (S.var (by decide)) (by decide)))) (.pow K
      (.pow K (.sub_delta_sq_mul_x_sq S K ⟨trivial, Int.cast_one⟩ q1) (.half K (.add (S.hasIntegerValue_variable (m := "m") hm
      (by decide)) (.lit 1)) (jm + 1) (by ring))) (.lit (-1)))) (by ring) (by ring) (by ring) (by
      ring)


theorem rubi04_05_07Rule029SecPowerTimesPowerOfBinomialInSecSubstitutionWithWrittenDivisors_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_07Rule029SecPowerTimesPowerOfBinomialInSecSubstitutionWithWrittenDivisors.heads rubi04_05_07Rule029SecPowerTimesPowerOfBinomialInSecSubstitutionWithWrittenDivisors .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_05_07Rule029SecPowerTimesPowerOfBinomialInSecSubstitutionWithWrittenDivisors.heads], fun E _ =>
    rubi04_05_07Rule029SecPowerTimesPowerOfBinomialInSecSubstitutionWithWrittenDivisors_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)⟩


theorem rubi04_05_07Rule029SecPowerTimesPowerOfBinomialInSecSubstitutionWithWrittenDivisors_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_07Rule029SecPowerTimesPowerOfBinomialInSecSubstitutionWithWrittenDivisors.heads rubi04_05_07Rule029SecPowerTimesPowerOfBinomialInSecSubstitutionWithWrittenDivisors .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_05_07Rule029SecPowerTimesPowerOfBinomialInSecSubstitutionWithWrittenDivisors.heads], fun E _ =>
    rubi04_05_07Rule029SecPowerTimesPowerOfBinomialInSecSubstitutionWithWrittenDivisors_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)⟩


end OSR.Rubi
