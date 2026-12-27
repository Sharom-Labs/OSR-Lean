module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_07.StatedRules001To016WithPowersOfLinearAndQuadraticBinomial
public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.ReductionFormula
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.7: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- rubi01_01_02_07Rule004LinearTimesQuadraticBinomialPowerReductionCopyFrom01_02_01_02 with NeQ[Multiply[2, a, c, Add[p, 1]], 0]; NeQ[Multiply[2, a, Add[p, 1]], 0] (numerically checked) -/
def rubi01_01_02_07Rule004LinearTimesQuadraticBinomialPowerReductionCopyFrom01_02_01_02Nondegenerate : CalculusRule where
  id := "integration.rubi01_01_02_07Rule004LinearTimesQuadraticBinomialPowerReductionCopyFrom01_02_01_02Nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:12"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "a") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "d")) (.var "x"))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "c")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 3))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1))))]
  independent := ["a", "c", "d", "e", "p"]
  conditions := [.gt (.int (-1)) (.var "p"),
    .ne (.var "p") (.app2 .mul (.int (-3)) (.pow (.int 2) (.int (-1)))),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "c")) (.app2 .add (.var "p") (.int 1))) (.int 0),
    .ne (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.app2 .add (.var "p") (.int 1))) (.int 0)]
  priority := 9093
  description := "rubi01_01_02_07Rule004LinearTimesQuadraticBinomialPowerReductionCopyFrom01_02_01_02 with NeQ[Multiply[2, a, c, Add[p, 1]], 0]; NeQ[Multiply[2, a, Add[p, 1]], 0] (numerically checked)"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:12" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p.m#12"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **1.2.1.2 #12** with `2 a c (p + 1) ≠ 0` and `2 a (p + 1) ≠ 0`: the classical reduction of `p < -1`. -/
theorem rubi01_01_02_07Rule004LinearTimesQuadraticBinomialPowerReductionCopyFrom01_02_01_02Nondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) :
    ReductionHolds I "x" rubi01_01_02_07Rule004LinearTimesQuadraticBinomialPowerReductionCopyFrom01_02_01_02Nondegenerate.conditions rubi01_01_02_07Rule004LinearTimesQuadraticBinomialPowerReductionCopyFrom01_02_01_02Nondegenerate.body rubi01_01_02_07Rule004LinearTimesQuadraticBinomialPowerReductionCopyFrom01_02_01_02Nondegenerate.result rubi01_01_02_07Rule004LinearTimesQuadraticBinomialPowerReductionCopyFrom01_02_01_02Nondegenerate.integrals := by
  intro env hc t hF
  have hW : 2 * env "a" * env "c" * (env "p" + 1) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "c")) (.app2 .add (.var "p") (.int 1))) (.int 0)) (by simp [rubi01_01_02_07Rule004LinearTimesQuadraticBinomialPowerReductionCopyFrom01_02_01_02Nondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hW2 : 2 * env "a" * (env "p" + 1) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.app2 .add (.var "p") (.int 1))) (.int 0)) (by simp [rubi01_01_02_07Rule004LinearTimesQuadraticBinomialPowerReductionCopyFrom01_02_01_02Nondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hkp : I.toInt? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_02_07Rule004LinearTimesQuadraticBinomialPowerReductionCopyFrom01_02_01_02Nondegenerate, Defined, eval, hkp] at h
  have hp : env "p" = (q : 𝕜) := (I.toInt?_eq _ _).1 hkp
  have hkp1 : I.toInt? (env "p" + 1) = some (q + 1) :=
    (I.toInt?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) rubi01_01_02_07Rule004LinearTimesQuadraticBinomialPowerReductionCopyFrom01_02_01_02Nondegenerate.body →
      (q < 0 → (env "a" + env "c" * w ^ 2) ≠ 0) := by
    intro w h
    simp [rubi01_01_02_07Rule004LinearTimesQuadraticBinomialPowerReductionCopyFrom01_02_01_02Nondegenerate, Defined, eval, hkp, Toolkit.toInt_two] at h
    exact h
  have ht := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_01_02_07Rule004LinearTimesQuadraticBinomialPowerReductionCopyFrom01_02_01_02Nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, hkp1, Toolkit.toInt_two]
    exact fun h' => h (by omega)
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi01_01_02_07Rule004LinearTimesQuadraticBinomialPowerReductionCopyFrom01_02_01_02Nondegenerate, Defined, eval, assignmentWithIntegralValues, hkp1, Toolkit.toInt_two, Toolkit.toInt_neg_one]
    have hW' := hW
    have hW2' := hW2
    simp only [ne_eq, mul_eq_zero, not_or] at hW' hW2'
    exact ⟨⟨hW', fun h' => h (by omega)⟩, hW2'⟩
  · simp only [rubi01_01_02_07Rule004LinearTimesQuadraticBinomialPowerReductionCopyFrom01_02_01_02Nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "a" + env "c" * t ^ 2) ^ (q + 1)) t := by
      convert hΦ using 1
      simp [eval, hkp1, Toolkit.toInt_two]
    have hEF : eval I (Function.update env "x" t) rubi01_01_02_07Rule004LinearTimesQuadraticBinomialPowerReductionCopyFrom01_02_01_02Nondegenerate.body =
        (env "d" + env "e" * t) * (env "a" + env "c" * t ^ 2) ^ q := by
      simp [rubi01_01_02_07Rule004LinearTimesQuadraticBinomialPowerReductionCopyFrom01_02_01_02Nondegenerate, eval, hkp, Toolkit.toInt_two]
    set u := (2 * env "a" * env "c" * (env "p" + 1))⁻¹ with hu_def
    set u2 := (2 * env "a" * (env "p" + 1))⁻¹ with hu2_def
    have hU : 2 * env "a" * env "c" * (env "p" + 1) * u = 1 := by rw [hu_def]; exact mul_inv_cancel₀ hW
    have hU2 : 2 * env "a" * (env "p" + 1) * u2 = 1 := by rw [hu2_def]; exact mul_inv_cancel₀ hW2
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi01_01_02_07Rule004LinearTimesQuadraticBinomialPowerReductionCopyFrom01_02_01_02Nondegenerate.integrals.map (·.1)) Φ "x" w) rubi01_01_02_07Rule004LinearTimesQuadraticBinomialPowerReductionCopyFrom01_02_01_02Nondegenerate.result) =
        fun w => (env "a" * env "e" + -1 * env "c" * env "d" * w) * u * (env "a" + env "c" * w ^ 2) ^ (q + 1) +
          env "d" * (2 * env "p" + 3) * u2 * Φ "I1" w := by
      funext w
      simp [rubi01_01_02_07Rule004LinearTimesQuadraticBinomialPowerReductionCopyFrom01_02_01_02Nondegenerate, eval, assignmentWithIntegralValues, hkp1, Toolkit.toInt_two, Toolkit.toInt_neg_one, hu_def, hu2_def]
      try ring
    rw [hfun, hEF]
    have hA1 : (env "a" + env "c" * t ^ 2) ≠ 0 ∨ 0 ≤ q + 1 := by
      by_cases h : q + 1 < 0
      · exact Or.inl (ht (by omega))
      · exact Or.inr (by omega)
    have hA0 : (env "a" + env "c" * t ^ 2) ≠ 0 ∨ 0 ≤ q := by
      by_cases h : q < 0
      · exact Or.inl (ht h)
      · exact Or.inr (by omega)
    have hin : HasDerivAt (fun w => env "a" + env "c" * w ^ 2) (env "c" * (2 * t)) t := by
      have := ((hasDerivAt_pow 2 t).const_mul (env "c")).const_add (env "a")
      convert this using 1; push_cast; ring
    have hN : HasDerivAt (fun w => env "a" * env "e" + -1 * env "c" * env "d" * w) (-1 * env "c" * env "d") t := by
      simpa using ((hasDerivAt_id' t).const_mul (-1 * env "c" * env "d")).const_add (env "a" * env "e")
    refine (((hN.mul_const u).mul (HasDerivAt.comp t (hasDerivAt_zpow (q + 1) _ hA1) hin)).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right]
    rw [Toolkit.zpow_add_one_of _ _ hA0]
    generalize (env "a" + env "c" * t ^ 2) ^ q = Y
    clear_value u u2
    simp only [hp] at hU hU2 ⊢
    push_cast
    linear_combination (Y * ((env "d" + env "e" * t) - env "d" * (2 * (q : 𝕜) + 3) * (env "a" + env "c" * t ^ 2) * u2)) * hU +
      (Y * env "d" * (2 * (q : 𝕜) + 3) * (env "a" + env "c" * t ^ 2) * env "c" * u) * hU2

theorem rubi01_01_02_07Rule004LinearTimesQuadraticBinomialPowerReductionCopyFrom01_02_01_02Nondegenerate_holds_real_integer_exponents : rubi01_01_02_07Rule004LinearTimesQuadraticBinomialPowerReductionCopyFrom01_02_01_02Nondegenerate.Holds .real :=
  rubi01_01_02_07Rule004LinearTimesQuadraticBinomialPowerReductionCopyFrom01_02_01_02Nondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_01_02_07Rule004LinearTimesQuadraticBinomialPowerReductionCopyFrom01_02_01_02Nondegenerate_holds_complex_integer_exponents : rubi01_01_02_07Rule004LinearTimesQuadraticBinomialPowerReductionCopyFrom01_02_01_02Nondegenerate.Holds .complex :=
  rubi01_01_02_07Rule004LinearTimesQuadraticBinomialPowerReductionCopyFrom01_02_01_02Nondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_01_02_07Rule004LinearTimesQuadraticBinomialPowerReductionCopyFrom01_02_01_02_holds_complex_integer_exponents : rubi01_01_02_07Rule004LinearTimesQuadraticBinomialPowerReductionCopyFrom01_02_01_02.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_01_02_07Rule004LinearTimesQuadraticBinomialPowerReductionCopyFrom01_02_01_02Nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "c")) (.app2 .add (.var "p") (.int 1))) (.int 0)), (.ne (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi01_01_02_07Rule004LinearTimesQuadraticBinomialPowerReductionCopyFrom01_02_01_02, rubi01_01_02_07Rule004LinearTimesQuadraticBinomialPowerReductionCopyFrom01_02_01_02Nondegenerate]) (by
      intro env h
      have h0 := h (.gt (.int (-1)) (.var "p")) (by simp [rubi01_01_02_07Rule004LinearTimesQuadraticBinomialPowerReductionCopyFrom01_02_01_02])
      have h1 := h (.ne (.var "p") (.app2 .mul (.int (-3)) (.pow (.int 2) (.int (-1))))) (by simp [rubi01_01_02_07Rule004LinearTimesQuadraticBinomialPowerReductionCopyFrom01_02_01_02])
      have h2 := h (.ne (.var "a") (.int 0)) (by simp [rubi01_01_02_07Rule004LinearTimesQuadraticBinomialPowerReductionCopyFrom01_02_01_02])
      have h3 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_01_02_07Rule004LinearTimesQuadraticBinomialPowerReductionCopyFrom01_02_01_02])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_01_02_07Rule004LinearTimesQuadraticBinomialPowerReductionCopyFrom01_02_01_02Nondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_01_02_07Rule004LinearTimesQuadraticBinomialPowerReductionCopyFrom01_02_01_02_holds_real_integer_exponents : rubi01_01_02_07Rule004LinearTimesQuadraticBinomialPowerReductionCopyFrom01_02_01_02.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_01_02_07Rule004LinearTimesQuadraticBinomialPowerReductionCopyFrom01_02_01_02Nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "c")) (.app2 .add (.var "p") (.int 1))) (.int 0)), (.ne (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi01_01_02_07Rule004LinearTimesQuadraticBinomialPowerReductionCopyFrom01_02_01_02, rubi01_01_02_07Rule004LinearTimesQuadraticBinomialPowerReductionCopyFrom01_02_01_02Nondegenerate]) (by
      intro env h
      have h0 := h (.gt (.int (-1)) (.var "p")) (by simp [rubi01_01_02_07Rule004LinearTimesQuadraticBinomialPowerReductionCopyFrom01_02_01_02])
      have h1 := h (.ne (.var "p") (.app2 .mul (.int (-3)) (.pow (.int 2) (.int (-1))))) (by simp [rubi01_01_02_07Rule004LinearTimesQuadraticBinomialPowerReductionCopyFrom01_02_01_02])
      have h2 := h (.ne (.var "a") (.int 0)) (by simp [rubi01_01_02_07Rule004LinearTimesQuadraticBinomialPowerReductionCopyFrom01_02_01_02])
      have h3 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_01_02_07Rule004LinearTimesQuadraticBinomialPowerReductionCopyFrom01_02_01_02])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_01_02_07Rule004LinearTimesQuadraticBinomialPowerReductionCopyFrom01_02_01_02Nondegenerate_holds_real_integer_exponents

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_02_07Rule006LinearPowerTimesQuadraticBinomialPowerRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) [PowerOfConjugatesLaw I P] :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_07Rule006LinearPowerTimesQuadraticBinomialPowerRewriting.conditions rubi01_01_02_07Rule006LinearPowerTimesQuadraticBinomialPowerRewriting.body rubi01_01_02_07Rule006LinearPowerTimesQuadraticBinomialPowerRewriting.result rubi01_01_02_07Rule006LinearPowerTimesQuadraticBinomialPowerRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_07Rule006LinearPowerTimesQuadraticBinomialPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "n" = n, env "a" = a, env "b" = b, env "p" = p at *
  obtain ⟨hq1, Ho1, Ho2, -, H1, H2, H3, H4, H5, H6⟩ := hc
  have hn1 : d ^ 2 ≠ 0 := by
    rw [show d ^ 2 = d ^ 2 by ring]
    exact pow_ne_zero _ H2
  obtain rfl : a = -(b * c ^ 2) / d ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨H7, H8⟩ := hF
  have hs_1 : -(b * c ^ 2) / d ^ 2 + b * x ^ 2 = (-(b * c ^ 2) / d ^ 2 * c⁻¹ + b * d⁻¹ * x)
      * (c + d * x) := by field_simp; ring
  have hc_1 : (∃ k : ℤ, p = k) ∨ (I.lt 0 (-(b * c) / d ^ 2) ∧ I.lt 0 c) := by
    rcases Ho1 with h | hHo1
    · exact Or.inl h
    rcases Ho2 with h | hHo2
    · exact Or.inl h
    refine Or.inr ⟨?_, ?_⟩
    · rw [show -(b * c) / d ^ 2 = (-(b * c ^ 2) / d ^ 2) * c⁻¹ by (field_simp)]
      exact (L.lt_mul _ _ hHo1 (L.lt_inv _ hHo2))
    · exact hHo2
  have hj1 := L.conj (-(b * c ^ 2) / d ^ 2 * c⁻¹ + b * d⁻¹ * x) (c + d * x) (-(b
      * c) / d ^ 2) c p hc_1 (by field_simp; ring)
  have hj1d := hj1.1.1 (by rw [← hs_1]; exact H8)
  have hp1 : P.powDefined (-(b * c ^ 2) / d ^ 2 + b * x ^ 2) p ∧ P.pow (-(b * c ^ 2) / d ^ 2 + b
      * x ^ 2) p = P.pow (-(b * c ^ 2) / d ^ 2 * c⁻¹ + b * d⁻¹ * x) p * P.pow (c + d * x) p :=
      ⟨H8, by rw [hs_1, hj1.2 (by rw [← hs_1]; exact H8)]⟩
  have hp2 := L.pow_eq_of_two_exponent_integer_shift (v := c + d * x) (e := n + p) (r := P.pow (c + d * x) n * P.pow (c + d
      * x) p) 1 1 0 H7 hj1d.2
      rfl (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2]
  refine ⟨⟨hp2.1, ⟨H1, H2⟩, hj1d.1⟩, ?_⟩
  ring

theorem rubi01_01_02_07Rule006LinearPowerTimesQuadraticBinomialPowerRewriting_holds_real : rubi01_01_02_07Rule006LinearPowerTimesQuadraticBinomialPowerRewriting.HoldsForAllExponents .real := rubi01_01_02_07Rule006LinearPowerTimesQuadraticBinomialPowerRewriting_holds_of_laws InterpretationLawsNearPoint.real

theorem rubi01_01_02_07Rule006LinearPowerTimesQuadraticBinomialPowerRewriting_holds_complex : rubi01_01_02_07Rule006LinearPowerTimesQuadraticBinomialPowerRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_02_07Rule006LinearPowerTimesQuadraticBinomialPowerRewriting_holds_of_laws InterpretationLawsNearPoint.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_02_07Rule007LinearSquaredTimesQuadraticBinomialPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_07Rule007LinearSquaredTimesQuadraticBinomialPowerReduction.conditions rubi01_01_02_07Rule007LinearSquaredTimesQuadraticBinomialPowerReduction.body rubi01_01_02_07Rule007LinearSquaredTimesQuadraticBinomialPowerReduction.result rubi01_01_02_07Rule007LinearSquaredTimesQuadraticBinomialPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_07Rule007LinearSquaredTimesQuadraticBinomialPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_07Rule007LinearSquaredTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "a" = a, env "b" = b, env "p" = p at *
  obtain ⟨hq1, Ho1, H1, H2, H3, H4⟩ := hc
  have hn1 : d ^ 2 ≠ 0 := by
    rw [show d ^ 2 = d ^ 2 by ring]
    exact pow_ne_zero _ H2
  obtain rfl : a = -(b * c ^ 2) / d ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  have hp1 := L.shift (v := -(b * c ^ 2) / d ^ 2 + b * x ^ 2) (e := p + 1) (r := P.pow (-(b
      * c ^ 2) / d ^ 2 + b * x ^ 2) p * (-(b * c ^ 2) / d ^ 2 + b * x ^ 2)) 1 1 hF rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := -(b * c ^ 2) / d ^ 2 + b * x ^ 2) (e := p + 1 + -1) (r := P.pow (-(b
      * c ^ 2) / d ^ 2 + b * x ^ 2) p) 1 0 hF rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2]
  have hn2 : p + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn3 : b * (p + 1) ≠ 0 := by
    rw [show b * (p + 1) = b * (p + 1) by ring]
    exact mul_ne_zero (H4) (hn2)
  refine ⟨hp1.1, ⟨⟨hp1.1, hn3⟩, hn3⟩, ?_⟩
  have hn4 : p + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize P.pow (-(b * c ^ 2) / d ^ 2 + b * x ^ 2) p = X1 at *
  generalize eD1 : p + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_01_02_07Rule007LinearSquaredTimesQuadraticBinomialPowerReduction_holds_real : rubi01_01_02_07Rule007LinearSquaredTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .real := rubi01_01_02_07Rule007LinearSquaredTimesQuadraticBinomialPowerReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi01_01_02_07Rule007LinearSquaredTimesQuadraticBinomialPowerReduction_holds_complex : rubi01_01_02_07Rule007LinearSquaredTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_02_07Rule007LinearSquaredTimesQuadraticBinomialPowerReduction_holds_of_laws InterpretationLaws.complex .complex

end

end OSR.Rubi

/-! ### Rules with conditions as weak as the formula allows -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_02_07Rule005LinearTimesQuadraticBinomialPowerReduction_holds_of_laws [CharZero 𝕜] (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_07Rule005LinearTimesQuadraticBinomialPowerReduction.conditions rubi01_01_02_07Rule005LinearTimesQuadraticBinomialPowerReduction.body rubi01_01_02_07Rule005LinearTimesQuadraticBinomialPowerReduction.result rubi01_01_02_07Rule005LinearTimesQuadraticBinomialPowerReduction.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_07Rule005LinearTimesQuadraticBinomialPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hba := hF
  obtain ⟨hn1, hm⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2) (p + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬p + 1 = 0 := fun h => hm (by linear_combination h)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => a + b * v ^ 2) hd1.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).const_mul _).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2) (p + 1) = P.pow (a + b * t ^ 2) p * (a + b * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hd1 h1 hp1
  generalize P.pow (a + b * t ^ 2) (p + 1) = W1 at *
  generalize P.pow (a + b * t ^ 2) p = W2 at *
  generalize hz1 : a + b * t ^ 2 = z1 at *
  generalize hw1 : p + 1 = w1 at *
  field_simp
  subst hw1 hz1
  grind

theorem rubi01_01_02_07Rule005LinearTimesQuadraticBinomialPowerReduction_holds_real : rubi01_01_02_07Rule005LinearTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .real :=
  rubi01_01_02_07Rule005LinearTimesQuadraticBinomialPowerReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_02_07Rule005LinearTimesQuadraticBinomialPowerReduction_holds_complex : rubi01_01_02_07Rule005LinearTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_02_07Rule005LinearTimesQuadraticBinomialPowerReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

end OSR.Rubi
