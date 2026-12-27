module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_07_09.StatedRules001To018OfLinearPowerByExpansion
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.Decide
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.TrigReduction
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.7.9: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- rubi04_07_09Rule012LinearPowerTimesSinPowerOverLinearInCosExpansionListCopy with NeQ[Power[b, 2], 0]; NeQ[b, 0] (numerically checked) -/
def rubi04_07_09Rule012LinearPowerTimesSinPowerOverLinearInCosExpansionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi04_07_09Rule012LinearPowerTimesSinPowerOverLinearInCosExpansionListCopyNondegenerate"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:12"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.pow (.pow (.var "b") (.int 2)) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.var "b") (.int (-1)))) (.var "I2"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.pow (.pow (.var "b") (.int 2)) (.int (-1)))) (.var "I3")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2)))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2))))) (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))),
    ("I3", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int 1),
    .ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .int (.var "m"),
    .gt (.var "m") (.int 0),
    .ne (.pow (.var "b") (.int 2)) (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 9073
  description := "rubi04_07_09Rule012LinearPowerTimesSinPowerOverLinearInCosExpansionListCopy with NeQ[Power[b, 2], 0]; NeQ[b, 0] (numerically checked)"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:12" "4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m#12"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **4.7.9 #12** with `b ≠ 0`, `a² - b² ≠ 0`, `m > 0` and `n > 1`: `sin² = 1 - cos²` splits `sin² / (a + b cos)`. -/
theorem rubi04_07_09Rule012LinearPowerTimesSinPowerOverLinearInCosExpansionListCopyNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r)
    (hp : ∀ u : 𝕜, I.sin u ^ 2 + I.cos u ^ 2 = 1) :
    ReductionHolds I "x" rubi04_07_09Rule012LinearPowerTimesSinPowerOverLinearInCosExpansionListCopyNondegenerate.conditions rubi04_07_09Rule012LinearPowerTimesSinPowerOverLinearInCosExpansionListCopyNondegenerate.body rubi04_07_09Rule012LinearPowerTimesSinPowerOverLinearInCosExpansionListCopyNondegenerate.result rubi04_07_09Rule012LinearPowerTimesSinPowerOverLinearInCosExpansionListCopyNondegenerate.integrals := by
  intro env hc t hF
  have hb0 : env "b" ≠ 0 := by
    have h := hc (.ne (.var "b") (.int 0)) (by simp [rubi04_07_09Rule012LinearPowerTimesSinPowerOverLinearInCosExpansionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hg_n := hc (.gt (.var "n") (.int 1)) (by simp [rubi04_07_09Rule012LinearPowerTimesSinPowerOverLinearInCosExpansionListCopyNondegenerate])
  rcases hk_m : I.toInt? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_07_09Rule012LinearPowerTimesSinPowerOverLinearInCosExpansionListCopyNondegenerate, Defined, eval, hk_m] at h
  rcases hk_n : I.toInt? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_07_09Rule012LinearPowerTimesSinPowerOverLinearInCosExpansionListCopyNondegenerate, Defined, eval, hk_m, hk_n] at h
  have h_n : env "n" = (j : 𝕜) := (I.toInt?_eq _ _).1 hk_n
  have hj : 1 < j := by
    simp only [Condition.Holds, Defined, eval, true_and] at hg_n
    rw [h_n] at hg_n
    have h' : I.lt ((((1 : ℤ)) : ℚ) : 𝕜) ((j : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_intCast]; simpa using hg_n
    exact_mod_cast (hlt _ _).1 h'
  have e1 : I.toInt? (env "n" + -1 * 2) = some (j - 2) := (I.toInt?_eq _ _).2 (by rw [h_n]; push_cast; ring)
  have e1' : I.toInt? (env "n" + -2) = some (j - 2) := (I.toInt?_eq _ _).2 (by rw [h_n]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) rubi04_07_09Rule012LinearPowerTimesSinPowerOverLinearInCosExpansionListCopyNondegenerate.body → (env "a" + env "b" * I.cos (env "c" + env "d" * w)) ≠ 0 := by
    intro w h
    simp [rubi04_07_09Rule012LinearPowerTimesSinPowerOverLinearInCosExpansionListCopyNondegenerate, Defined, eval, hk_m, hk_n, Toolkit.toInt_neg_one] at h
    tauto
  have ht := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_07_09Rule012LinearPowerTimesSinPowerOverLinearInCosExpansionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl
    all_goals
      filter_upwards [hF] with w hw
      have hA := hD w hw
      have hw' := hw
      simp [rubi04_07_09Rule012LinearPowerTimesSinPowerOverLinearInCosExpansionListCopyNondegenerate, Defined, eval, hk_m, hk_n, Toolkit.toInt_neg_one] at hw'
      simp [Defined, eval, hk_m, e1, e1', Toolkit.toInt_neg_one, hA]
      first | done | exact ⟨hw'.1.1, fun h => absurd h (by omega)⟩ | exact fun h => absurd h (by omega)
  · exact Eventually.of_forall fun w => by
      simp [rubi04_07_09Rule012LinearPowerTimesSinPowerOverLinearInCosExpansionListCopyNondegenerate, Defined, eval, assignmentWithIntegralValues, Toolkit.toInt_two, Toolkit.toInt_neg_one, hb0]
  · simp only [rubi04_07_09Rule012LinearPowerTimesSinPowerOverLinearInCosExpansionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2, hΦ3⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "e" + env "f" * t) ^ k * I.sin (env "c" + env "d" * t) ^ (j - 2)) t := by
      convert hΦ1 using 1
      simp [eval, hk_m, e1, e1']
    have hΦ2' : HasDerivAt (Φ "I2") ((env "e" + env "f" * t) ^ k * I.sin (env "c" + env "d" * t) ^ (j - 2) * I.cos (env "c" + env "d" * t)) t := by
      convert hΦ2 using 1
      simp [eval, hk_m, e1, e1']
    have hΦ3' : HasDerivAt (Φ "I3") ((env "e" + env "f" * t) ^ k * I.sin (env "c" + env "d" * t) ^ (j - 2) * (env "a" + env "b" * I.cos (env "c" + env "d" * t))⁻¹) t := by
      convert hΦ3 using 1
      simp [eval, hk_m, e1, e1', Toolkit.toInt_neg_one]
    have hEF : eval I (Function.update env "x" t) rubi04_07_09Rule012LinearPowerTimesSinPowerOverLinearInCosExpansionListCopyNondegenerate.body = (env "e" + env "f" * t) ^ k * I.sin (env "c" + env "d" * t) ^ j * (env "a" + env "b" * I.cos (env "c" + env "d" * t))⁻¹ := by
      simp [rubi04_07_09Rule012LinearPowerTimesSinPowerOverLinearInCosExpansionListCopyNondegenerate, eval, hk_m, hk_n, Toolkit.toInt_neg_one]
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi04_07_09Rule012LinearPowerTimesSinPowerOverLinearInCosExpansionListCopyNondegenerate.integrals.map (·.1)) Φ "x" w) rubi04_07_09Rule012LinearPowerTimesSinPowerOverLinearInCosExpansionListCopyNondegenerate.result) =
        fun w => env "a" * (env "b" ^ 2)⁻¹ * Φ "I1" w + -1 * 1 * (env "b")⁻¹ * Φ "I2" w +
          -1 * (env "a" ^ 2 + -1 * env "b" ^ 2) * (env "b" ^ 2)⁻¹ * Φ "I3" w := by
      funext w
      simp [rubi04_07_09Rule012LinearPowerTimesSinPowerOverLinearInCosExpansionListCopyNondegenerate, eval, assignmentWithIntegralValues, Toolkit.toInt_two, Toolkit.toInt_neg_one]
      try first | ring1 | simp
    rw [hfun, hEF]
    refine (((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).add (hΦ3'.const_mul _)).congr_deriv ?_
    have hT : I.sin (env "c" + env "d" * t) ^ j = I.sin (env "c" + env "d" * t) ^ (j - 2) * I.sin (env "c" + env "d" * t) ^ 2 := by
      rw [← zpow_natCast, ← zpow_add' (Or.inr (Or.inl (by omega)))]; congr 1; push_cast; ring
    rw [hT]
    have hAA : (env "a" + env "b" * I.cos (env "c" + env "d" * t)) * (env "a" + env "b" * I.cos (env "c" + env "d" * t))⁻¹ = 1 := mul_inv_cancel₀ ht
    have hbb : env "b" * (env "b")⁻¹ = 1 := mul_inv_cancel₀ hb0
    have hb2 : env "b" ^ 2 * (env "b" ^ 2)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero 2 hb0)
    have hpt := hp (env "c" + env "d" * t)
    generalize (env "e" + env "f" * t) ^ k = P
    generalize I.sin (env "c" + env "d" * t) ^ (j - 2) = R
    generalize (env "a" + env "b" * I.cos (env "c" + env "d" * t))⁻¹ = Ai at hAA ⊢
    generalize (env "b")⁻¹ = bi at hbb ⊢
    generalize (env "b" ^ 2)⁻¹ = u2 at hb2 ⊢
    linear_combination (P * R) * (((1 - I.cos (env "c" + env "d" * t) ^ 2) * Ai + I.cos (env "c" + env "d" * t) * bi) * hb2 - u2 * (env "a" - env "b" * I.cos (env "c" + env "d" * t)) * hAA -
      I.cos (env "c" + env "d" * t) * env "b" * u2 * hbb - Ai * hpt)

theorem rubi04_07_09Rule012LinearPowerTimesSinPowerOverLinearInCosExpansionListCopyNondegenerate_holds_real_integer_exponents : rubi04_07_09Rule012LinearPowerTimesSinPowerOverLinearInCosExpansionListCopyNondegenerate.Holds .real :=
  rubi04_07_09Rule012LinearPowerTimesSinPowerOverLinearInCosExpansionListCopyNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real FieldInterpretation.real_lt_ratCast_iff Real.sin_sq_add_cos_sq

theorem rubi04_07_09Rule012LinearPowerTimesSinPowerOverLinearInCosExpansionListCopyNondegenerate_holds_complex_integer_exponents : rubi04_07_09Rule012LinearPowerTimesSinPowerOverLinearInCosExpansionListCopyNondegenerate.Holds .complex :=
  rubi04_07_09Rule012LinearPowerTimesSinPowerOverLinearInCosExpansionListCopyNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex FieldInterpretation.complex_lt_ratCast_iff Complex.sin_sq_add_cos_sq

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_07_09Rule012LinearPowerTimesSinPowerOverLinearInCosExpansionListCopy_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_09Rule012LinearPowerTimesSinPowerOverLinearInCosExpansionListCopy.conditions rubi04_07_09Rule012LinearPowerTimesSinPowerOverLinearInCosExpansionListCopy.body
        rubi04_07_09Rule012LinearPowerTimesSinPowerOverLinearInCosExpansionListCopy.result rubi04_07_09Rule012LinearPowerTimesSinPowerOverLinearInCosExpansionListCopy.integrals := by
  refine L.reduction_holds (derivative% rubi04_07_09Rule012LinearPowerTimesSinPowerOverLinearInCosExpansionListCopy) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_09Rule012LinearPowerTimesSinPowerOverLinearInCosExpansionListCopy, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
      evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "c" = c, env "d" = d, env "n" = n,
      env "a" = a, env "b" = b at *
  obtain ⟨⟨k1, rfl⟩, Ho1, H1, ⟨k2, rfl⟩, Hg1, H2, H3, H4, H5⟩ := hc
  obtain ⟨⟨H6, H7⟩, H8⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := e + f * x) (e := (k2 : 𝕜)) (r := (e + f * x) ^ k2) k2
      (L.pow.ne_zero _ _ H6)
      (by push_cast; ring) (rfl)
  have hp2 := L.pow_eq_of_zpow_eq (v := I.sin (c + d * x)) (e := (k1 : 𝕜)) (r := I.sin (c + d * x) ^ k1) k1
      (L.pow.ne_zero _ _ H7)
      (by push_cast; ring) (rfl)
  have hz1 : I.sin (c + d * x) ^ (k1 - 2) = I.sin (c + d * x) ^ k1 * (I.sin (c + d * x) ^ 2)⁻¹ :=
      zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H7) 1 (-2) (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp3 := L.pow_eq_of_zpow_eq (v := I.sin (c + d * x)) (e := (k1 : 𝕜) + -1 * 2) (r := I.sin
      (c + d * x) ^ k1 * (I.sin (c + d * x) ^ 2)⁻¹) (k1 - 2) ((L.pow.ne_zero _ _ H7))
      (by push_cast; ring) (hz1)
  simp only [hp1.2, hp2.2, hp3.2, and_true]
  refine ⟨⟨⟨hp1.1, hp3.1⟩, ⟨hp1.1, hp3.1⟩, ⟨hp1.1, hp3.1⟩, H8⟩, ⟨⟨pow_ne_zero _ (H5), H5⟩,
      pow_ne_zero _ (H5)⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-((e + f * x) ^ k2 * I.sin (c + d * x) ^ k1)) / (I.sin (c + d * x) ^ 2 *
      (a + b * I.cos (c + d * x)))) (L.fn.cos_sq_eq (c + d * x)) ?_
  have hx1 : I.sin (c + d * x) ≠ 0 := (L.pow.ne_zero _ _ H7)
  generalize I.sin (c + d * x) = X1 at *
  generalize (e + f * x) ^ k2 = X2 at *
  generalize X1 ^ k1 = X3 at *
  generalize I.cos (c + d * x) = X4 at *
  generalize eD1 : a + b * X4 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_07_09Rule012LinearPowerTimesSinPowerOverLinearInCosExpansionListCopy_holds_real : rubi04_07_09Rule012LinearPowerTimesSinPowerOverLinearInCosExpansionListCopy.HoldsForAllExponents .real :=
    rubi04_07_09Rule012LinearPowerTimesSinPowerOverLinearInCosExpansionListCopy_holds_of_laws InterpretationLaws.real

theorem rubi04_07_09Rule012LinearPowerTimesSinPowerOverLinearInCosExpansionListCopy_holds_complex : rubi04_07_09Rule012LinearPowerTimesSinPowerOverLinearInCosExpansionListCopy.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi04_07_09Rule012LinearPowerTimesSinPowerOverLinearInCosExpansionListCopy_holds_of_laws InterpretationLaws.complex

end

/-! ### The rules where a power with an integer exponent has its usual value at base 0 -/

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_07_09Rule012LinearPowerTimesSinPowerOverLinearInCosExpansionListCopy_holds_complex_integer_exponents : rubi04_07_09Rule012LinearPowerTimesSinPowerOverLinearInCosExpansionListCopy.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_07_09Rule012LinearPowerTimesSinPowerOverLinearInCosExpansionListCopyNondegenerate) rfl [(.ne (.pow (.var "b") (.int 2)) (.int 0))]
    (by simp [rubi04_07_09Rule012LinearPowerTimesSinPowerOverLinearInCosExpansionListCopy, rubi04_07_09Rule012LinearPowerTimesSinPowerOverLinearInCosExpansionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_07_09Rule012LinearPowerTimesSinPowerOverLinearInCosExpansionListCopy])
      have h1 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_07_09Rule012LinearPowerTimesSinPowerOverLinearInCosExpansionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_07_09Rule012LinearPowerTimesSinPowerOverLinearInCosExpansionListCopyNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_07_09Rule012LinearPowerTimesSinPowerOverLinearInCosExpansionListCopy_holds_real_integer_exponents : rubi04_07_09Rule012LinearPowerTimesSinPowerOverLinearInCosExpansionListCopy.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_07_09Rule012LinearPowerTimesSinPowerOverLinearInCosExpansionListCopyNondegenerate) rfl [(.ne (.pow (.var "b") (.int 2)) (.int 0))]
    (by simp [rubi04_07_09Rule012LinearPowerTimesSinPowerOverLinearInCosExpansionListCopy, rubi04_07_09Rule012LinearPowerTimesSinPowerOverLinearInCosExpansionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_07_09Rule012LinearPowerTimesSinPowerOverLinearInCosExpansionListCopy])
      have h1 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_07_09Rule012LinearPowerTimesSinPowerOverLinearInCosExpansionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_07_09Rule012LinearPowerTimesSinPowerOverLinearInCosExpansionListCopyNondegenerate_holds_real_integer_exponents
