module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01.Lemmas
public import OSR.Rubi.Chapter01.Section01_01_03_03.StatedRules001To072AndVersion4_16Rule015
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.Decide
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.3.3: rules that split into two integrals -/

namespace OSR.Rubi
section
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- Partial fractions of `1/((a + b x^n) (c + d x^n))`, in any interpretation. -/
theorem rubi01_01_03_03Rule022OneOverTwoBinomialsExpansion_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) :
    ReductionHolds I "x" rubi01_01_03_03Rule022OneOverTwoBinomialsExpansion.conditions rubi01_01_03_03Rule022OneOverTwoBinomialsExpansion.body rubi01_01_03_03Rule022OneOverTwoBinomialsExpansion.result
      rubi01_01_03_03Rule022OneOverTwoBinomialsExpansion.integrals := by
  intro env hc t hF
  have hK := hc (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi01_01_03_03Rule022OneOverTwoBinomialsExpansion])
  simp [Condition.Holds, Defined, eval] at hK
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_01_03_03Rule022OneOverTwoBinomialsExpansion, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;>
    · filter_upwards [hF] with w hw
      simp [rubi01_01_03_03Rule022OneOverTwoBinomialsExpansion, Defined, eval, Toolkit.toInt_neg_one] at hw ⊢
      tauto
  · exact Eventually.of_forall fun _ => by simp [rubi01_01_03_03Rule022OneOverTwoBinomialsExpansion, Defined, eval, assignmentWithIntegralValues, Toolkit.toInt_neg_one, hK]
  · simp only [rubi01_01_03_03Rule022OneOverTwoBinomialsExpansion, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨h1, h2⟩ := hΦ
    have ht := hF.self_of_nhds
    simp [rubi01_01_03_03Rule022OneOverTwoBinomialsExpansion, Defined, eval, Toolkit.toInt_neg_one] at ht
    obtain ⟨-, hA, hB⟩ := ht
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi01_01_03_03Rule022OneOverTwoBinomialsExpansion.integrals.map (·.1)) Φ "x" w)
        rubi01_01_03_03Rule022OneOverTwoBinomialsExpansion.result) = fun w =>
          env "b" * (env "b" * env "c" + -1 * env "a" * env "d")⁻¹ * Φ "I1" w +
            -1 * env "d" * (env "b" * env "c" + -1 * env "a" * env "d")⁻¹ * Φ "I2" w := by
      funext w
      simp [rubi01_01_03_03Rule022OneOverTwoBinomialsExpansion, eval, assignmentWithIntegralValues, Toolkit.toInt_neg_one]
    rw [hfun]
    refine ((h1.const_mul _).add (h2.const_mul _)).congr_deriv ?_
    simp [rubi01_01_03_03Rule022OneOverTwoBinomialsExpansion, eval, Toolkit.toInt_neg_one]
    field_simp
    ring

theorem rubi01_01_03_03Rule022OneOverTwoBinomialsExpansion_holds_real_integer_exponents : rubi01_01_03_03Rule022OneOverTwoBinomialsExpansion.Holds .real := rubi01_01_03_03Rule022OneOverTwoBinomialsExpansion_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_01_03_03Rule022OneOverTwoBinomialsExpansion_holds_complex_integer_exponents : rubi01_01_03_03Rule022OneOverTwoBinomialsExpansion.Holds .complex := rubi01_01_03_03Rule022OneOverTwoBinomialsExpansion_holds_of_laws_integer_exponents FieldInterpretation.complex

end
end OSR.Rubi

namespace OSR.Rubi
section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- ∫ (c + d x^n)/(a + b x^n) for n < 0, when a ≠ 0 -/
def rubi01_01_03_03Rule017BinomialOverBinomialReductionNondegenerate : CalculusRule where
  id := "integration.rubi01_01_03_03Rule017BinomialOverBinomialReductionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q:14"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.var "a") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.pow (.var "a") (.int (-1)))) (.var "I1")))
  integrals := [("I1", .app2 .mul (.int 1) (.pow (.app2 .add (.var "b") (.app2 .mul (.var "a") (.pow (.var "x") (.app2 .mul (.int (-1)) (.var "n"))))) (.int (-1))))]
  independent := ["a", "b", "c", "d", "n"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0), .gt (.int 0) (.var "n"),
    .ne (.var "a") (.int 0)]
  priority := 9113
  description := "∫ (c + d x^n)/(a + b x^n) for n < 0, when a ≠ 0"
  provenance := Section01.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q:14" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q.m#14"

end
end OSR.Rubi

namespace OSR.Rubi
section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem rubi01_01_03_03Rule017BinomialOverBinomialReductionNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) :
    ReductionHolds I "x" rubi01_01_03_03Rule017BinomialOverBinomialReductionNondegenerate.conditions rubi01_01_03_03Rule017BinomialOverBinomialReductionNondegenerate.body rubi01_01_03_03Rule017BinomialOverBinomialReductionNondegenerate.result rubi01_01_03_03Rule017BinomialOverBinomialReductionNondegenerate.integrals := by
  intro env hc t hF
  have hN0 := hc (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi01_01_03_03Rule017BinomialOverBinomialReductionNondegenerate])
  simp [Condition.Holds, Defined, eval] at hN0
  have hA0 := hc (.ne (.var "a") (.int 0)) (by simp [rubi01_01_03_03Rule017BinomialOverBinomialReductionNondegenerate])
  simp [Condition.Holds, Defined, eval] at hA0
  have hg := hc (.gt (.int 0) (.var "n")) (by simp [rubi01_01_03_03Rule017BinomialOverBinomialReductionNondegenerate])
  rcases hk_n : I.toInt? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_03_03Rule017BinomialOverBinomialReductionNondegenerate, Defined, eval, hk_n] at h
  have h_n : env "n" = (j : 𝕜) := (I.toInt?_eq _ _).1 hk_n
  have hj : j < 0 := by
    simp only [Condition.Holds, Defined, eval, true_and] at hg
    rw [h_n] at hg
    have h' : I.lt ((j : ℚ) : 𝕜) ((((0 : ℤ)) : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_intCast]; simpa using hg
    exact_mod_cast (hlt _ _).1 h'
  have em : I.toInt? (-1 * env "n") = some (-j) := (I.toInt?_eq _ _).2 (by rw [h_n]; push_cast; ring)
  have em' : I.toInt? (-env "n") = some (-j) := (I.toInt?_eq _ _).2 (by rw [h_n]; push_cast; ring)
  have hBody : ∀ w, Defined I (Function.update env "x" w) rubi01_01_03_03Rule017BinomialOverBinomialReductionNondegenerate.body →
      w ≠ 0 ∧ env "a" + env "b" * w ^ j ≠ 0 := by
    intro w h
    simp [rubi01_01_03_03Rule017BinomialOverBinomialReductionNondegenerate, Defined, eval, hk_n, Toolkit.toInt_neg_one, hj] at h
    first | exact ⟨h.1, h.2⟩ | exact ⟨h.1.1, h.2⟩ | tauto
  have hBne : ∀ w : 𝕜, w ≠ 0 → env "a" + env "b" * w ^ j ≠ 0 → env "b" + env "a" * (w ^ j)⁻¹ ≠ 0 := by
    intro w hw hA h
    apply hA
    have hT : w ^ j ≠ 0 := zpow_ne_zero _ hw
    have e : env "a" + env "b" * w ^ j = (env "b" + env "a" * (w ^ j)⁻¹) * w ^ j := by
      field_simp
      try ring
    rw [e, h, zero_mul]
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_01_03_03Rule017BinomialOverBinomialReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨hw0, hAw⟩ := hBody w hw
    simp [Defined, eval, em, em', Toolkit.toInt_neg_one]
    first | exact hBne w hw0 hAw | exact ⟨fun _ => hw0, hBne w hw0 hAw⟩
  · exact Eventually.of_forall fun w => by
      simp [rubi01_01_03_03Rule017BinomialOverBinomialReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, Toolkit.toInt_neg_one, hA0]
  · simp only [rubi01_01_03_03Rule017BinomialOverBinomialReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    obtain ⟨ht0, hAt⟩ := hBody t hF.self_of_nhds
    have hBt := hBne t ht0 hAt
    have hTt : t ^ j ≠ 0 := zpow_ne_zero _ ht0
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi01_01_03_03Rule017BinomialOverBinomialReductionNondegenerate.integrals.map (·.1)) Φ "x" w) rubi01_01_03_03Rule017BinomialOverBinomialReductionNondegenerate.result) =
        fun w => (((env "c" * w) * (env "a")⁻¹) + ((((-1) * ((env "b" * env "c") + (((-1) * env "a") * env "d"))) * (env "a")⁻¹) * Φ "I1" w)) := by
      funext w
      simp [rubi01_01_03_03Rule017BinomialOverBinomialReductionNondegenerate, eval, assignmentWithIntegralValues, Toolkit.toInt_neg_one, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
      try first | ring1 | simp
    rw [hfun]
    refine ((((hasDerivAt_id' t).const_mul _).mul_const _).add (hΦ.const_mul _)).congr_deriv ?_
    simp [rubi01_01_03_03Rule017BinomialOverBinomialReductionNondegenerate, eval, hk_n, em, em', Toolkit.toInt_neg_one]
    have hAt1 : env "b" * t ^ j + env "a" ≠ 0 := by rwa [add_comm] at hAt
    have hAt2 : t ^ j * env "b" + env "a" ≠ 0 := by rwa [add_comm, mul_comm] at hAt
    first | (field_simp; ring) | (field_simp [hAt, hAt1, hAt2, hBt, hTt, hA0]; ring)

theorem rubi01_01_03_03Rule017BinomialOverBinomialReductionNondegenerate_holds_real_integer_exponents : rubi01_01_03_03Rule017BinomialOverBinomialReductionNondegenerate.Holds .real :=
  rubi01_01_03_03Rule017BinomialOverBinomialReductionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real FieldInterpretation.real_lt_ratCast_iff

theorem rubi01_01_03_03Rule017BinomialOverBinomialReductionNondegenerate_holds_complex_integer_exponents : rubi01_01_03_03Rule017BinomialOverBinomialReductionNondegenerate.Holds .complex :=
  rubi01_01_03_03Rule017BinomialOverBinomialReductionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex FieldInterpretation.complex_lt_ratCast_iff

end
end OSR.Rubi

namespace OSR.Rubi
section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_03_03Rule022OneOverTwoBinomialsExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_03Rule022OneOverTwoBinomialsExpansion.conditions rubi01_01_03_03Rule022OneOverTwoBinomialsExpansion.body
      rubi01_01_03_03Rule022OneOverTwoBinomialsExpansion.result rubi01_01_03_03Rule022OneOverTwoBinomialsExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_03Rule022OneOverTwoBinomialsExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
    evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, one_mul, neg_mul,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero,
    one_ne_zero, neg_eq_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "c" = c, env "d" = d at *
  obtain ⟨H1, H2⟩ := hF
  have hA := left_ne_zero_of_mul H2
  have hB := right_ne_zero_of_mul H2
  refine ⟨by tauto, by tauto, ?_⟩
  generalize P.pow x n = W at *
  field_simp
  ring

theorem rubi01_01_03_03Rule022OneOverTwoBinomialsExpansion_holds_real : rubi01_01_03_03Rule022OneOverTwoBinomialsExpansion.HoldsForAllExponents .real := rubi01_01_03_03Rule022OneOverTwoBinomialsExpansion_holds_of_laws InterpretationLaws.real

theorem rubi01_01_03_03Rule022OneOverTwoBinomialsExpansion_holds_complex : rubi01_01_03_03Rule022OneOverTwoBinomialsExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_03_03Rule022OneOverTwoBinomialsExpansion_holds_of_laws InterpretationLaws.complex

theorem rubi01_01_03_03Rule017BinomialOverBinomialReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_03Rule017BinomialOverBinomialReduction.conditions rubi01_01_03_03Rule017BinomialOverBinomialReduction.body
      rubi01_01_03_03Rule017BinomialOverBinomialReduction.result rubi01_01_03_03Rule017BinomialOverBinomialReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_03_03Rule017BinomialOverBinomialReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_03Rule017BinomialOverBinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
    evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, one_mul, neg_mul,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero,
    one_ne_zero, neg_eq_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "n" = n, env "a" = a, env "b" = b at *
  obtain ⟨H1, -, H2⟩ := hF
  have hx := L.pow.ne_zero _ _ H1
  have hW := L.alg.ne_zero _ _ H1
  have h1 := L.shift (v := x) (e := -n) (r := (P.pow x n)⁻¹) (-1) 0 H1 rfl (by push_cast; ring)
    (by simp)
  simp only [h1.2]
  have hD : b + a * (P.pow x n)⁻¹ ≠ 0 := fun h => H2 (by field_simp at h; linear_combination h)
  refine ⟨by tauto, by tauto, ?_⟩
  generalize P.pow x n = W at *
  have hE : b * W + a ≠ 0 := fun h => H2 (by linear_combination h)
  field_simp
  ring

theorem rubi01_01_03_03Rule017BinomialOverBinomialReduction_holds_real : rubi01_01_03_03Rule017BinomialOverBinomialReduction.HoldsForAllExponents .real := rubi01_01_03_03Rule017BinomialOverBinomialReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_01_03_03Rule017BinomialOverBinomialReduction_holds_complex : rubi01_01_03_03Rule017BinomialOverBinomialReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_03_03Rule017BinomialOverBinomialReduction_holds_of_laws InterpretationLaws.complex

end
end OSR.Rubi
