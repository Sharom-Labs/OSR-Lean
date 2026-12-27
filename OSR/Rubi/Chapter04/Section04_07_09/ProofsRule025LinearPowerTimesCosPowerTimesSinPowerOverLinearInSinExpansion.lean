module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_07_09.StatedRules019To031OfLinearPowerByExpansion
public import OSR.Toolkit.LinearCombination
import OSR.Decide
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.7.9: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- rubi04_07_09Rule025LinearPowerTimesCosPowerTimesSinPowerOverLinearInSinExpansionListCopy with NeQ[b, 0] (numerically checked) -/
def rubi04_07_09Rule025LinearPowerTimesCosPowerTimesSinPowerOverLinearInSinExpansionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi04_07_09Rule025LinearPowerTimesCosPowerTimesSinPowerOverLinearInSinExpansionListCopyNondegenerate"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:25"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "p"))) (.pow (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "b") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "p"))) (.pow (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))))),
    ("I2", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "p"))) (.pow (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n", "p"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .int (.var "p"),
    .gt (.var "p") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 9027
  description := "rubi04_07_09Rule025LinearPowerTimesCosPowerTimesSinPowerOverLinearInSinExpansionListCopy with NeQ[b, 0] (numerically checked)"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:25" "4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m#25"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **4.7.9 #25** with `b ≠ 0`, `m > 0` and `n > 0`: `sin / (a + b sin) = 1/b - (a/b) / (a + b sin)`. -/
theorem rubi04_07_09Rule025LinearPowerTimesCosPowerTimesSinPowerOverLinearInSinExpansionListCopyNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) :
    ReductionHolds I "x" rubi04_07_09Rule025LinearPowerTimesCosPowerTimesSinPowerOverLinearInSinExpansionListCopyNondegenerate.conditions rubi04_07_09Rule025LinearPowerTimesCosPowerTimesSinPowerOverLinearInSinExpansionListCopyNondegenerate.body rubi04_07_09Rule025LinearPowerTimesCosPowerTimesSinPowerOverLinearInSinExpansionListCopyNondegenerate.result rubi04_07_09Rule025LinearPowerTimesCosPowerTimesSinPowerOverLinearInSinExpansionListCopyNondegenerate.integrals := by
  intro env hc t hF
  have hb0 : env "b" ≠ 0 := by
    have h := hc (.ne (.var "b") (.int 0)) (by simp [rubi04_07_09Rule025LinearPowerTimesCosPowerTimesSinPowerOverLinearInSinExpansionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hg_n := hc (.gt (.var "n") (.int 0)) (by simp [rubi04_07_09Rule025LinearPowerTimesCosPowerTimesSinPowerOverLinearInSinExpansionListCopyNondegenerate])
  rcases hk_m : I.toInt? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_07_09Rule025LinearPowerTimesCosPowerTimesSinPowerOverLinearInSinExpansionListCopyNondegenerate, Defined, eval, hk_m] at h
  have h_m : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hk_m
  rcases hk_n : I.toInt? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_07_09Rule025LinearPowerTimesCosPowerTimesSinPowerOverLinearInSinExpansionListCopyNondegenerate, Defined, eval, hk_m, hk_n] at h
  have h_n : env "n" = (j : 𝕜) := (I.toInt?_eq _ _).1 hk_n
  rcases hk_p : I.toInt? (env "p") with _ | l
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_07_09Rule025LinearPowerTimesCosPowerTimesSinPowerOverLinearInSinExpansionListCopyNondegenerate, Defined, eval, hk_m, hk_n, hk_p] at h
  have h_p : env "p" = (l : 𝕜) := (I.toInt?_eq _ _).1 hk_p
  have hj : 0 < j := by
    simp only [Condition.Holds, Defined, eval, true_and] at hg_n
    rw [h_n] at hg_n
    have h' : I.lt ((((0 : ℤ)) : ℚ) : 𝕜) ((j : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_intCast]; simpa using hg_n
    exact_mod_cast (hlt _ _).1 h'
  have e1 : I.toInt? (env "n" + -1 * 1) = some (j - 1) := (I.toInt?_eq _ _).2 (by rw [h_n]; push_cast; ring)
  have e1' : I.toInt? (env "n" + -1) = some (j - 1) := (I.toInt?_eq _ _).2 (by rw [h_n]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) rubi04_07_09Rule025LinearPowerTimesCosPowerTimesSinPowerOverLinearInSinExpansionListCopyNondegenerate.body → (env "a" + env "b" * I.sin (env "c" + env "d" * w)) ≠ 0 := by
    intro w h
    simp [rubi04_07_09Rule025LinearPowerTimesCosPowerTimesSinPowerOverLinearInSinExpansionListCopyNondegenerate, Defined, eval, hk_m, hk_n, hk_p, Toolkit.toInt_neg_one] at h
    tauto
  have hD' : ∀ w, Defined I (Function.update env "x" w) rubi04_07_09Rule025LinearPowerTimesCosPowerTimesSinPowerOverLinearInSinExpansionListCopyNondegenerate.body →
      Defined I (Function.update env "x" w) rubi04_07_09Rule025LinearPowerTimesCosPowerTimesSinPowerOverLinearInSinExpansionListCopyNondegenerate.body := fun _ h => h
  have ht := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_07_09Rule025LinearPowerTimesCosPowerTimesSinPowerOverLinearInSinExpansionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · filter_upwards [hF] with w hw
      have hA := hD w hw
      have hw' := hw
      simp [rubi04_07_09Rule025LinearPowerTimesCosPowerTimesSinPowerOverLinearInSinExpansionListCopyNondegenerate, Defined, eval, hk_m, hk_n, hk_p, Toolkit.toInt_neg_one] at hw'
      simp [Defined, eval, hk_m, hk_n, hk_p, e1, e1', Toolkit.toInt_neg_one, hA]
      exact ⟨hw'.1.1, fun h => absurd h (by omega)⟩
    · filter_upwards [hF] with w hw
      have hA := hD w hw
      have hw' := hw
      simp [rubi04_07_09Rule025LinearPowerTimesCosPowerTimesSinPowerOverLinearInSinExpansionListCopyNondegenerate, Defined, eval, hk_m, hk_n, hk_p, Toolkit.toInt_neg_one] at hw'
      simp [Defined, eval, hk_m, hk_n, hk_p, e1, e1', Toolkit.toInt_neg_one, hA]
      exact ⟨hw'.1.1, fun h => absurd h (by omega)⟩
  · exact Eventually.of_forall fun w => by
      simp [rubi04_07_09Rule025LinearPowerTimesCosPowerTimesSinPowerOverLinearInSinExpansionListCopyNondegenerate, Defined, eval, assignmentWithIntegralValues, Toolkit.toInt_neg_one, hb0]
  · simp only [rubi04_07_09Rule025LinearPowerTimesCosPowerTimesSinPowerOverLinearInSinExpansionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "e" + env "f" * t) ^ k * I.cos (env "c" + env "d" * t) ^ l * I.sin (env "c" + env "d" * t) ^ (j - 1)) t := by
      convert hΦ1 using 1
      simp [eval, hk_m, hk_n, hk_p, e1, e1']
    have hΦ2' : HasDerivAt (Φ "I2") ((env "e" + env "f" * t) ^ k * I.cos (env "c" + env "d" * t) ^ l * I.sin (env "c" + env "d" * t) ^ (j - 1) * (env "a" + env "b" * I.sin (env "c" + env "d" * t))⁻¹) t := by
      convert hΦ2 using 1
      simp [eval, hk_m, hk_n, hk_p, e1, e1', Toolkit.toInt_neg_one]
    have hEF : eval I (Function.update env "x" t) rubi04_07_09Rule025LinearPowerTimesCosPowerTimesSinPowerOverLinearInSinExpansionListCopyNondegenerate.body = (env "e" + env "f" * t) ^ k * I.cos (env "c" + env "d" * t) ^ l * I.sin (env "c" + env "d" * t) ^ j * (env "a" + env "b" * I.sin (env "c" + env "d" * t))⁻¹ := by
      simp [rubi04_07_09Rule025LinearPowerTimesCosPowerTimesSinPowerOverLinearInSinExpansionListCopyNondegenerate, eval, hk_m, hk_n, hk_p, Toolkit.toInt_neg_one]
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi04_07_09Rule025LinearPowerTimesCosPowerTimesSinPowerOverLinearInSinExpansionListCopyNondegenerate.integrals.map (·.1)) Φ "x" w) rubi04_07_09Rule025LinearPowerTimesCosPowerTimesSinPowerOverLinearInSinExpansionListCopyNondegenerate.result) =
        fun w => 1 * (env "b")⁻¹ * Φ "I1" w + -1 * env "a" * (env "b")⁻¹ * Φ "I2" w := by
      funext w
      simp [rubi04_07_09Rule025LinearPowerTimesCosPowerTimesSinPowerOverLinearInSinExpansionListCopyNondegenerate, eval, assignmentWithIntegralValues, Toolkit.toInt_neg_one]
      try first | ring1 | simp
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    have hS : I.sin (env "c" + env "d" * t) ^ j = I.sin (env "c" + env "d" * t) ^ (j - 1) * I.sin (env "c" + env "d" * t) := by
      rw [← Toolkit.zpow_add_one_of _ _ (Or.inr (by omega)), sub_add_cancel]
    rw [hS]
    have hAA : (env "a" + env "b" * I.sin (env "c" + env "d" * t)) * (env "a" + env "b" * I.sin (env "c" + env "d" * t))⁻¹ = 1 := mul_inv_cancel₀ ht
    have hbb : env "b" * (env "b")⁻¹ = 1 := mul_inv_cancel₀ hb0
    generalize (env "e" + env "f" * t) ^ k = P
    generalize I.sin (env "c" + env "d" * t) ^ (j - 1) = R
    generalize I.cos (env "c" + env "d" * t) ^ l = Q
    generalize (env "a" + env "b" * I.sin (env "c" + env "d" * t))⁻¹ = Ai at hAA ⊢
    generalize (env "b")⁻¹ = bi at hbb ⊢
    linear_combination (-((P * Q * R) * bi)) * hAA + ((P * Q * R) * I.sin (env "c" + env "d" * t) * Ai) * hbb

theorem rubi04_07_09Rule025LinearPowerTimesCosPowerTimesSinPowerOverLinearInSinExpansionListCopyNondegenerate_holds_real_integer_exponents : rubi04_07_09Rule025LinearPowerTimesCosPowerTimesSinPowerOverLinearInSinExpansionListCopyNondegenerate.Holds .real :=
  rubi04_07_09Rule025LinearPowerTimesCosPowerTimesSinPowerOverLinearInSinExpansionListCopyNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real FieldInterpretation.real_lt_ratCast_iff

theorem rubi04_07_09Rule025LinearPowerTimesCosPowerTimesSinPowerOverLinearInSinExpansionListCopyNondegenerate_holds_complex_integer_exponents : rubi04_07_09Rule025LinearPowerTimesCosPowerTimesSinPowerOverLinearInSinExpansionListCopyNondegenerate.Holds .complex :=
  rubi04_07_09Rule025LinearPowerTimesCosPowerTimesSinPowerOverLinearInSinExpansionListCopyNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex FieldInterpretation.complex_lt_ratCast_iff

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_07_09Rule025LinearPowerTimesCosPowerTimesSinPowerOverLinearInSinExpansionListCopy_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_09Rule025LinearPowerTimesCosPowerTimesSinPowerOverLinearInSinExpansionListCopy.conditions rubi04_07_09Rule025LinearPowerTimesCosPowerTimesSinPowerOverLinearInSinExpansionListCopy.body
        rubi04_07_09Rule025LinearPowerTimesCosPowerTimesSinPowerOverLinearInSinExpansionListCopy.result rubi04_07_09Rule025LinearPowerTimesCosPowerTimesSinPowerOverLinearInSinExpansionListCopy.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_09Rule025LinearPowerTimesCosPowerTimesSinPowerOverLinearInSinExpansionListCopy, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
      evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "c" = c, env "d" = d, env "p" = p,
      env "n" = n, env "a" = a, env "b" = b at *
  obtain ⟨⟨k1, rfl⟩, Hg1, ⟨k2, rfl⟩, Hg2, ⟨k3, rfl⟩, Hg3, H1, H2, H3, H4⟩ := hc
  obtain ⟨⟨⟨H5, H6⟩, H7⟩, H8⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := e + f * x) (e := (k1 : 𝕜)) (r := (e + f * x) ^ k1) k1
      (L.pow.ne_zero _ _ H5)
      (by push_cast; ring) (rfl)
  have hp2 := L.pow_eq_of_zpow_eq (v := I.cos (c + d * x)) (e := (k3 : 𝕜)) (r := I.cos (c + d * x) ^ k3) k3
      (L.pow.ne_zero _ _ H6)
      (by push_cast; ring) (rfl)
  have hp3 := L.pow_eq_of_zpow_eq (v := I.sin (c + d * x)) (e := (k2 : 𝕜)) (r := I.sin (c + d * x) ^ k2) k2
      (L.pow.ne_zero _ _ H7)
      (by push_cast; ring) (rfl)
  have hz1 : I.sin (c + d * x) ^ (k2 - 1) = I.sin (c + d * x) ^ k2 * (I.sin (c + d * x))⁻¹ :=
      zpow_eq_of_exponent_shift (n := k2) (L.pow.ne_zero _ _ H7) 1 (-1) (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := I.sin (c + d * x)) (e := (k2 : 𝕜) + -1 * 1) (r := I.sin
      (c + d * x) ^ k2 * (I.sin (c + d * x))⁻¹) (k2 - 1) ((L.pow.ne_zero _ _ H7))
      (by push_cast; ring) (hz1)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  refine ⟨⟨⟨⟨hp1.1, hp2.1⟩, hp4.1⟩, ⟨⟨hp1.1, hp2.1⟩, hp4.1⟩, H8⟩, ⟨H4, H4⟩, ?_⟩
  have hx1 : I.sin (c + d * x) ≠ 0 := (L.pow.ne_zero _ _ H7)
  generalize I.cos (c + d * x) = X1 at *
  generalize I.sin (c + d * x) = X2 at *
  generalize (e + f * x) ^ k1 = X3 at *
  generalize X1 ^ k3 = X4 at *
  generalize X2 ^ k2 = X5 at *
  generalize eD1 : a + b * X2 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_07_09Rule025LinearPowerTimesCosPowerTimesSinPowerOverLinearInSinExpansionListCopy_holds_real : rubi04_07_09Rule025LinearPowerTimesCosPowerTimesSinPowerOverLinearInSinExpansionListCopy.HoldsForAllExponents .real :=
    rubi04_07_09Rule025LinearPowerTimesCosPowerTimesSinPowerOverLinearInSinExpansionListCopy_holds_of_laws InterpretationLaws.real

theorem rubi04_07_09Rule025LinearPowerTimesCosPowerTimesSinPowerOverLinearInSinExpansionListCopy_holds_complex : rubi04_07_09Rule025LinearPowerTimesCosPowerTimesSinPowerOverLinearInSinExpansionListCopy.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi04_07_09Rule025LinearPowerTimesCosPowerTimesSinPowerOverLinearInSinExpansionListCopy_holds_of_laws InterpretationLaws.complex

end

/-! ### The rules where a power with an integer exponent has its usual value at base 0 -/

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_07_09Rule025LinearPowerTimesCosPowerTimesSinPowerOverLinearInSinExpansionListCopy_holds_complex_integer_exponents : rubi04_07_09Rule025LinearPowerTimesCosPowerTimesSinPowerOverLinearInSinExpansionListCopy.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_07_09Rule025LinearPowerTimesCosPowerTimesSinPowerOverLinearInSinExpansionListCopyNondegenerate) rfl []
    (by simp [rubi04_07_09Rule025LinearPowerTimesCosPowerTimesSinPowerOverLinearInSinExpansionListCopy, rubi04_07_09Rule025LinearPowerTimesCosPowerTimesSinPowerOverLinearInSinExpansionListCopyNondegenerate]) (by simp)
    rubi04_07_09Rule025LinearPowerTimesCosPowerTimesSinPowerOverLinearInSinExpansionListCopyNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_07_09Rule025LinearPowerTimesCosPowerTimesSinPowerOverLinearInSinExpansionListCopy_holds_real_integer_exponents : rubi04_07_09Rule025LinearPowerTimesCosPowerTimesSinPowerOverLinearInSinExpansionListCopy.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_07_09Rule025LinearPowerTimesCosPowerTimesSinPowerOverLinearInSinExpansionListCopyNondegenerate) rfl []
    (by simp [rubi04_07_09Rule025LinearPowerTimesCosPowerTimesSinPowerOverLinearInSinExpansionListCopy, rubi04_07_09Rule025LinearPowerTimesCosPowerTimesSinPowerOverLinearInSinExpansionListCopyNondegenerate]) (by simp)
    rubi04_07_09Rule025LinearPowerTimesCosPowerTimesSinPowerOverLinearInSinExpansionListCopyNondegenerate_holds_real_integer_exponents
