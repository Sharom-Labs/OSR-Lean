module

public import OSR.Rubi.Chapter01.Section01_02_01_01.ProofsRules001To025AndVersion4_16Rules003To005OfQuadraticPower
public import OSR.Rubi.Chapter01.Section01_02_01_02.ProofsRules001To025AndVersion4_16Rule067OfLinearPowerAndQuadraticPower
public import OSR.Rubi.Chapter01.Section01_02_01_02.ProofsVersion4_16Rules028To048OfLinearPowerAndQuadraticBinomialPowerByRewriting
public import OSR.Rubi.Chapter01.Section01_02_01_02.ProofsVersion4_16Rules057To067OfLinearPower
public import OSR.Rubi.Chapter01.Section01_02_01_03.ProofsRules002To008OfQuadraticPowerAndTwoLinearPowersByRewriting
public import OSR.Rubi.Chapter01.Section01_02_01_03Version4_16.ProofsVersion4_16Rules032To056OfLinearAndLinearPower
public import OSR.Rubi.Chapter01.Section01_02_01_04.ProofsRules001To031
public import OSR.Rubi.Chapter01.Section01_02_01_04.ProofsRules032To041
public import OSR.Rubi.Chapter01.Section01_02_01_05.ProofsRules001To033
public import OSR.Rubi.Chapter01.Section01_02_01_07Version4_16.ProofsRule002AndVersion4_16Rules026To032ByExpansion
public import OSR.Rubi.Chapter01.Section01_02_02_01.ProofsRules002To028ByRewriting
public import OSR.Rubi.Chapter01.Section01_02_02_03.StatedRules001To114AndUnreleasedRules092To099AndVersion4_16Rules007To042
public import OSR.Rubi.Chapter01.Section01_02_02_04.ProofsRules078To098ByExpansion
public import OSR.Rubi.Chapter01.Section01_02_03_03.StatedRules001To067AndVersion4_16Rules011To012
public import OSR.Rubi.Chapter01.Section01_02_03_04.StatedRules001To115AndUnreleasedRules119To120AndVersion4_16Rules011To084
public import OSR.Rubi.Chapter01.Section01_02_03_05.ProofsRules002To008OfTrinomialPowerInClosedForm
public import OSRTest.Witnesses.Applies
public import OSRTest.Witnesses.SampleValues
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.Decide
import OSR.Rubi.Chapter01.Section01_02_01_01.RuleLemmas
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.Syntax
import OSR.TrinomialPrimitive

@[expose] public section
noncomputable section

/-! Checks of rules (trinomial products): sample points where a rule applies, conditions that cannot be dropped, and refuted or superseded variants. The rule proofs do not import this module. -/

set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace OSR.Toolkit

section

open OSR OSR.Calculus Filter Topology

/-- rubi01_01_02_07Rule017LinearPowerTimesQuadraticBinomialPowerReduction with the non-degeneracy conditions of its result -/
def _root_.OSR.Rubi.rubi01_02_01_02Rule040OneOverProductOfSqrtLinearAndSqrtQuadraticSubstitutionStatementCopy : CalculusRule where
  id := "integration.rubi_1_2_1_2_r40_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:40"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "e")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", .app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1))))]
  independent := ["a", "c", "d", "e", "m", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0), .gt (.int (-1)) (.var "p"), .gt (.var "m") (.int 0), .int (.app2 .mul (.int 2) (.var "p")),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "e")) (.app2 .add (.var "p") (.int 1))) (.int 0),
    .ne (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.app2 .add (.var "p") (.int 1))) (.int 0)]
  priority := 9190
  description := "rubi01_01_02_07Rule017LinearPowerTimesQuadraticBinomialPowerReduction with the non-degeneracy conditions of its result"
  provenance := provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:40" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p.m#40"

end

section

open OSR OSR.Calculus Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem _root_.OSR.Rubi.rubi01_02_01_02Rule040OneOverProductOfSqrtLinearAndSqrtQuadraticSubstitutionStatementCopy_holds [CharZero 𝕜] (I : FieldInterpretation 𝕜) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) :
    ReductionHolds I "x" Rubi.rubi01_02_01_02Rule040OneOverProductOfSqrtLinearAndSqrtQuadraticSubstitutionStatementCopy.conditions Rubi.rubi01_02_01_02Rule040OneOverProductOfSqrtLinearAndSqrtQuadraticSubstitutionStatementCopy.body Rubi.rubi01_02_01_02Rule040OneOverProductOfSqrtLinearAndSqrtQuadraticSubstitutionStatementCopy.result Rubi.rubi01_02_01_02Rule040OneOverProductOfSqrtLinearAndSqrtQuadraticSubstitutionStatementCopy.integrals := by
  intro env hc t hF
  have ord : ∀ (x y : ℤ), I.lt (x : 𝕜) (y : 𝕜) → x < y := by
    intro x y h
    have h' : I.lt ((x : ℚ) : 𝕜) ((y : ℚ) : 𝕜) := by rw [Rat.cast_intCast, Rat.cast_intCast]; exact h
    exact_mod_cast (hlt _ _).1 h'
  rcases hk_m : I.toInt? (env "m") with _ | k
  · exfalso; have h := hF.self_of_nhds; simp [Rubi.rubi01_02_01_02Rule040OneOverProductOfSqrtLinearAndSqrtQuadraticSubstitutionStatementCopy, Defined, eval, hk_m] at h
  rcases hk_p : I.toInt? (env "p") with _ | q
  · exfalso; have h := hF.self_of_nhds; simp [Rubi.rubi01_02_01_02Rule040OneOverProductOfSqrtLinearAndSqrtQuadraticSubstitutionStatementCopy, Defined, eval, hk_m, hk_p, toInt_two] at h
  have h_m : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hk_m
  have h_p : env "p" = (q : 𝕜) := (I.toInt?_eq _ _).1 hk_p
  have em1 : I.toInt? (env "m" + -1 * 1) = some (k - 1) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have em1' : I.toInt? (env "m" + -1) = some (k - 1) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have em2 : I.toInt? (env "m" + -1 * 2) = some (k - 2) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have em2' : I.toInt? (env "m" + -2) = some (k - 2) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have em3 : I.toInt? (env "m" + 1) = some (k + 1) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have ep1 : I.toInt? (env "p" + 1) = some (q + 1) := (I.toInt?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  have hBody : ∀ w, Defined I (Function.update env "x" w) Rubi.rubi01_02_01_02Rule040OneOverProductOfSqrtLinearAndSqrtQuadraticSubstitutionStatementCopy.body → (k < 0 → (env "d" + env "e" * w) ≠ 0) ∧ (q < 0 → (env "a" + env "c" * w ^ 2) ≠ 0) := by
    intro w h
    simp [Rubi.rubi01_02_01_02Rule040OneOverProductOfSqrtLinearAndSqrtQuadraticSubstitutionStatementCopy, Defined, eval, hk_m, hk_p, toInt_two] at h
    first | exact h | exact ⟨h.1, h.2⟩ | tauto
  have hDd : HasDerivAt (fun w => (env "d" + env "e" * w)) (env "e") t := by
    simpa using ((hasDerivAt_id' t).const_mul (env "e")).const_add (env "d")
  have hQd : HasDerivAt (fun w => (env "a" + env "c" * w ^ 2)) (env "c" * (2 * t)) t := by
    have := ((hasDerivAt_pow 2 t).const_mul (env "c")).const_add (env "a")
    convert this using 1
    norm_num
  have heq := hc (.eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [Rubi.rubi01_02_01_02Rule040OneOverProductOfSqrtLinearAndSqrtQuadraticSubstitutionStatementCopy])
  simp [Condition.Holds, Defined, eval, toInt_two] at heq
  have hA0 := hc (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "e")) (.app2 .add (.var "p") (.int 1))) (.int 0)) (by simp [Rubi.rubi01_02_01_02Rule040OneOverProductOfSqrtLinearAndSqrtQuadraticSubstitutionStatementCopy])
  simp [Condition.Holds, Defined, eval] at hA0
  have hA1 := hc (.ne (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.app2 .add (.var "p") (.int 1))) (.int 0)) (by simp [Rubi.rubi01_02_01_02Rule040OneOverProductOfSqrtLinearAndSqrtQuadraticSubstitutionStatementCopy])
  simp [Condition.Holds, Defined, eval] at hA1
  have ha0 : env "a" ≠ 0 := by intro h; simp [h] at hA0
  have he0 : env "e" ≠ 0 := by intro h; simp [h] at hA0
  have hp0 : env "p" + 1 ≠ 0 := by intro h; simp [h] at hA0
  have hc0 : env "c" ≠ 0 := by intro h; simp [h, ha0, he0] at heq
  have hd0 : env "d" ≠ 0 := by intro h; simp [h, ha0, he0] at heq
  have gp := hc (.gt (.int (-1)) (.var "p")) (by simp [Rubi.rubi01_02_01_02Rule040OneOverProductOfSqrtLinearAndSqrtQuadraticSubstitutionStatementCopy])
  have gm := hc (.gt (.var "m") (.int 0)) (by simp [Rubi.rubi01_02_01_02Rule040OneOverProductOfSqrtLinearAndSqrtQuadraticSubstitutionStatementCopy])
  have hq : q < -1 := by
    simp only [Condition.Holds, Defined, eval, true_and] at gp; rw [h_p] at gp; exact ord _ _ (by simpa using gp)
  have hk : 0 < k := by
    simp only [Condition.Holds, Defined, eval, true_and] at gm; rw [h_m] at gm; exact ord _ _ (by simpa using gm)
  have hk0 : ¬ k < 0 := by omega
  have hk1 : ¬ k - 1 < 0 := by omega
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [Rubi.rubi01_02_01_02Rule040OneOverProductOfSqrtLinearAndSqrtQuadraticSubstitutionStatementCopy, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨-, hQ⟩ := hBody w hw
    simp [Defined, eval, hk_m, hk_p, em1, em1', em2, em2', em3, ep1, toInt_neg_one, toInt_two, hk1]
    first | exact fun _ => hQ (by omega)
  · filter_upwards [hF] with w hw
    obtain ⟨-, hQ⟩ := hBody w hw
    simp [Rubi.rubi01_02_01_02Rule040OneOverProductOfSqrtLinearAndSqrtQuadraticSubstitutionStatementCopy, Defined, eval, assignmentWithIntegralValues, hk_m, hk_p, em1, em1', em2, em2', em3, ep1, toInt_neg_one, toInt_two, hk0, hA0, hA1]
    first | exact fun _ => hQ (by omega)
  · simp only [Rubi.rubi01_02_01_02Rule040OneOverProductOfSqrtLinearAndSqrtQuadraticSubstitutionStatementCopy, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hQ0 : (env "a" + env "c" * t ^ 2) ≠ 0 := (hBody t hF.self_of_nhds).2 (by omega)
    have hΦ' : HasDerivAt (Φ "I1") ((env "d" + env "e" * t) ^ (k - 1) * (env "a" + env "c" * t ^ 2) ^ (q + 1)) t := by
      convert hΦ using 1
      simp [eval, hk_m, hk_p, em1, em1', em2, em2', em3, ep1, toInt_neg_one, toInt_two]
    have hEF : eval I (Function.update env "x" t) Rubi.rubi01_02_01_02Rule040OneOverProductOfSqrtLinearAndSqrtQuadraticSubstitutionStatementCopy.body = (env "d" + env "e" * t) ^ k * (env "a" + env "c" * t ^ 2) ^ q := by
      simp [Rubi.rubi01_02_01_02Rule040OneOverProductOfSqrtLinearAndSqrtQuadraticSubstitutionStatementCopy, eval, hk_m, hk_p, em1, em1', em2, em2', em3, ep1, toInt_neg_one, toInt_two]
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (Rubi.rubi01_02_01_02Rule040OneOverProductOfSqrtLinearAndSqrtQuadraticSubstitutionStatementCopy.integrals.map (·.1)) Φ "x" w) Rubi.rubi01_02_01_02Rule040OneOverProductOfSqrtLinearAndSqrtQuadraticSubstitutionStatementCopy.result) =
        fun w => -1 * env "d" * (env "d" + env "e" * w) ^ k * (env "a" + env "c" * w ^ 2) ^ (q + 1) * (2 * env "a" * env "e" * (env "p" + 1))⁻¹ +
          env "d" * (env "m" + 2 * env "p" + 2) * (2 * env "a" * (env "p" + 1))⁻¹ * Φ "I1" w := by
      funext w
      simp [Rubi.rubi01_02_01_02Rule040OneOverProductOfSqrtLinearAndSqrtQuadraticSubstitutionStatementCopy, eval, assignmentWithIntegralValues, hk_m, hk_p, em1, em1', em2, em2', em3, ep1, toInt_neg_one, toInt_two, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
      try first | ring1 | simp
    rw [hfun, hEF]
    have hDp := HasDerivAt.comp t (hasDerivAt_zpow k _ (Or.inr (by omega))) hDd
    have hQp := HasDerivAt.comp t (hasDerivAt_zpow (q + 1) _ (Or.inl hQ0)) hQd
    refine ((((hDp.const_mul (-1 * env "d")).mul hQp).mul_const _).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right]
    rw [show (env "d" + env "e" * t) ^ k = (env "d" + env "e" * t) ^ (k - 1) * (env "d" + env "e" * t) by rw [← zpow_add_one_of _ _ (Or.inr (by omega)), sub_add_cancel],
      zpow_add_one₀ hQ0]
    generalize (env "d" + env "e" * t) ^ (k - 1) = Dk
    generalize (env "a" + env "c" * t ^ 2) ^ q = Qp
    have ha : env "a" = -(env "c" * env "d" ^ 2) / env "e" ^ 2 := by
      field_simp; linear_combination heq
    rw [h_m, h_p] at *
    rw [ha]
    rw [h_p] at hp0
    field_simp
    push_cast
    ring

theorem _root_.OSR.Rubi.rubi01_02_01_02Rule040OneOverProductOfSqrtLinearAndSqrtQuadraticSubstitutionStatementCopy_holds_real_integer_exponents : Rubi.rubi01_02_01_02Rule040OneOverProductOfSqrtLinearAndSqrtQuadraticSubstitutionStatementCopy.Holds .real := Rubi.rubi01_02_01_02Rule040OneOverProductOfSqrtLinearAndSqrtQuadraticSubstitutionStatementCopy_holds FieldInterpretation.real FieldInterpretation.real_lt_ratCast_iff

theorem _root_.OSR.Rubi.rubi01_02_01_02Rule040OneOverProductOfSqrtLinearAndSqrtQuadraticSubstitutionStatementCopy_holds_complex_integer_exponents : Rubi.rubi01_02_01_02Rule040OneOverProductOfSqrtLinearAndSqrtQuadraticSubstitutionStatementCopy.Holds .complex := Rubi.rubi01_02_01_02Rule040OneOverProductOfSqrtLinearAndSqrtQuadraticSubstitutionStatementCopy_holds FieldInterpretation.complex FieldInterpretation.complex_lt_ratCast_iff

end

section

open OSR OSR.Calculus

variable {K : Type} [NontriviallyNormedField K]

theorem _root_.OSR.Rubi.rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewriting_result_defined_only_if (I : FieldInterpretation K) (env : String → K) :
    Defined I env Rubi.rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewriting.result → env "c" ≠ 0 ∨ env "p" = 0 := c_ne_zero_or_p_eq_zero_of_result_defined I env

end

section

open OSR OSR.Calculus Filter Topology

theorem _root_.OSR.Rubi.rubi01_02_01_02Version4_16Rule039LinearPowerTimesQuadraticPowerReductionSuperseded_not_holds_real_integer_exponents : ¬ Rubi.rubi01_02_01_02Version4_16Rule039LinearPowerTimesQuadraticPowerReductionSuperseded.Holds .real := by
  show ¬ ReductionHolds FieldInterpretation.real "x" Rubi.rubi01_02_01_02Version4_16Rule039LinearPowerTimesQuadraticPowerReductionSuperseded.conditions Rubi.rubi01_02_01_02Version4_16Rule039LinearPowerTimesQuadraticPowerReductionSuperseded.body Rubi.rubi01_02_01_02Version4_16Rule039LinearPowerTimesQuadraticPowerReductionSuperseded.result Rubi.rubi01_02_01_02Version4_16Rule039LinearPowerTimesQuadraticPowerReductionSuperseded.integrals
  refine not_reductionHolds_of_result_undefined (fun s => if s = "p" then -3 else if s = "b" ∨ s = "d" ∨ s = "m" then 1 else 0) (1 : ℝ) (by simp [Rubi.rubi01_02_01_02Version4_16Rule039LinearPowerTimesQuadraticPowerReductionSuperseded, Condition.Holds, Defined, eval, FieldInterpretation.real, intValue_zero, intValue_one, intValue_two, intValue_three, intValue_four, intValue_neg_one, intValue_neg_two, intValue_neg_three, intValue_ofNat, intValue_neg_ofNat] <;> first | positivity | norm_num [intValue_two, intValue_neg_six, exists_intValue_two_nonneg, exists_intValue_neg_six, exists_intValue_neg_one, exists_intValue_neg_four])
    (by filter_upwards [eventually_ne_nhds (show (1 : ℝ) ≠ 0 by norm_num)] with w hw; simp [Rubi.rubi01_02_01_02Version4_16Rule039LinearPowerTimesQuadraticPowerReductionSuperseded, Defined, eval, FieldInterpretation.real, intValue_zero, intValue_one, intValue_two, intValue_three, intValue_four, intValue_neg_one, intValue_neg_two, intValue_neg_three, intValue_ofNat, intValue_neg_ofNat, intValue_neg_six, hw] <;> first | positivity | norm_num [intValue_two, intValue_neg_six, exists_intValue_two_nonneg, exists_intValue_neg_six, exists_intValue_neg_one, exists_intValue_neg_four])
    (fun h w => w * (((Rubi.rubi01_02_01_02Version4_16Rule039LinearPowerTimesQuadraticPowerReductionSuperseded.integrals.lookup h).map (eval FieldInterpretation.real (Function.update (fun s => if s = "p" then -3 else if s = "b" ∨ s = "d" ∨ s = "m" then 1 else 0) "x" (1 : ℝ)))).getD 0)) ?_ ?_
  · simp only [Rubi.rubi01_02_01_02Version4_16Rule039LinearPowerTimesQuadraticPowerReductionSuperseded, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [Rubi.rubi01_02_01_02Version4_16Rule039LinearPowerTimesQuadraticPowerReductionSuperseded, Defined, eval, FieldInterpretation.real, intValue_zero, intValue_one, intValue_two, intValue_three, intValue_four, intValue_neg_one, intValue_neg_two, intValue_neg_three, intValue_ofNat, intValue_neg_ofNat, intValue_neg_six, assignmentWithIntegralValues] at h <;> norm_num at h

theorem _root_.OSR.Rubi.rubi01_02_01_02Version4_16Rule039LinearPowerTimesQuadraticPowerReductionSuperseded_not_holds_complex_integer_exponents : ¬ Rubi.rubi01_02_01_02Version4_16Rule039LinearPowerTimesQuadraticPowerReductionSuperseded.Holds .complex := by
  show ¬ ReductionHolds FieldInterpretation.complex "x" Rubi.rubi01_02_01_02Version4_16Rule039LinearPowerTimesQuadraticPowerReductionSuperseded.conditions Rubi.rubi01_02_01_02Version4_16Rule039LinearPowerTimesQuadraticPowerReductionSuperseded.body Rubi.rubi01_02_01_02Version4_16Rule039LinearPowerTimesQuadraticPowerReductionSuperseded.result Rubi.rubi01_02_01_02Version4_16Rule039LinearPowerTimesQuadraticPowerReductionSuperseded.integrals
  refine not_reductionHolds_of_result_undefined (fun s => if s = "p" then -3 else if s = "b" ∨ s = "d" ∨ s = "m" then 1 else 0) (1 : ℂ) (by simp [Rubi.rubi01_02_01_02Version4_16Rule039LinearPowerTimesQuadraticPowerReductionSuperseded, Condition.Holds, Defined, eval, FieldInterpretation.complex, intValue_zero, intValue_one, intValue_two, intValue_three, intValue_four, intValue_neg_one, intValue_neg_two, intValue_neg_three, intValue_ofNat, intValue_neg_ofNat] <;> first | positivity | norm_num [intValue_two, intValue_neg_six, exists_intValue_two_nonneg, exists_intValue_neg_six, exists_intValue_neg_one, exists_intValue_neg_four])
    (by filter_upwards [eventually_ne_nhds (show (1 : ℂ) ≠ 0 by norm_num)] with w hw; simp [Rubi.rubi01_02_01_02Version4_16Rule039LinearPowerTimesQuadraticPowerReductionSuperseded, Defined, eval, FieldInterpretation.complex, intValue_zero, intValue_one, intValue_two, intValue_three, intValue_four, intValue_neg_one, intValue_neg_two, intValue_neg_three, intValue_ofNat, intValue_neg_ofNat, intValue_neg_six, hw] <;> first | positivity | norm_num [intValue_two, intValue_neg_six, exists_intValue_two_nonneg, exists_intValue_neg_six, exists_intValue_neg_one, exists_intValue_neg_four])
    (fun h w => w * (((Rubi.rubi01_02_01_02Version4_16Rule039LinearPowerTimesQuadraticPowerReductionSuperseded.integrals.lookup h).map (eval FieldInterpretation.complex (Function.update (fun s => if s = "p" then -3 else if s = "b" ∨ s = "d" ∨ s = "m" then 1 else 0) "x" (1 : ℂ)))).getD 0)) ?_ ?_
  · simp only [Rubi.rubi01_02_01_02Version4_16Rule039LinearPowerTimesQuadraticPowerReductionSuperseded, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [Rubi.rubi01_02_01_02Version4_16Rule039LinearPowerTimesQuadraticPowerReductionSuperseded, Defined, eval, FieldInterpretation.complex, intValue_zero, intValue_one, intValue_two, intValue_three, intValue_four, intValue_neg_one, intValue_neg_two, intValue_neg_three, intValue_ofNat, intValue_neg_ofNat, intValue_neg_six, assignmentWithIntegralValues] at h <;> norm_num at h

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

/-- Definedness of the original displayed coefficients already implies the appended guard. -/
theorem _root_.OSR.Rubi.rubi01_02_02_04Rule090XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion_result_defined_only_if (I : FieldInterpretation K) (env : String → K) (ok : Defined I env Rubi.rubi01_02_02_04Rule090XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion.result) :
    env "e" ≠ 0 := by
  intro zero
  norm_num [Rubi.rubi01_02_02_04Rule090XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion,Defined,eval,toInt_neg_one,toInt_two,zero] at ok

/-- Definedness of the original displayed coefficients already implies the appended guard. -/
theorem _root_.OSR.Rubi.rubi01_02_02_04Rule089XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion_result_defined_only_if (I : FieldInterpretation K) (env : String → K) (ok : Defined I env Rubi.rubi01_02_02_04Rule089XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion.result) :
    env "e" ≠ 0 := by
  intro zero
  norm_num [Rubi.rubi01_02_02_04Rule089XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion,Defined,eval,toInt_neg_one,toInt_two,zero] at ok

/-- Definedness of the original displayed coefficients already implies the appended guard. -/
theorem _root_.OSR.Rubi.rubi01_02_02_04Rule096XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion_result_defined_only_if (I : FieldInterpretation K) (env : String → K) (ok : Defined I env Rubi.rubi01_02_02_04Rule096XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion.result) :
    env "e" ≠ 0 := by
  intro zero
  norm_num [Rubi.rubi01_02_02_04Rule096XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion,Defined,eval,toInt_neg_one,toInt_two,zero] at ok

/-- Definedness of the original displayed coefficients already implies the appended guard. -/
theorem _root_.OSR.Rubi.rubi01_02_01_02Rule046LinearOverQuadraticExpansion_result_defined_only_if (I : FieldInterpretation K) (env : String → K) (ok : Defined I env Rubi.rubi01_02_01_02Rule046LinearOverQuadraticExpansion.result) :
    env "c" ≠ 0 := by
  intro zero
  norm_num [Rubi.rubi01_02_01_02Rule046LinearOverQuadraticExpansion,Defined,eval,toInt_neg_one,toInt_two,zero] at ok

end

section

open OSR OSR.Calculus OSR.Toolkit Filter Topology

local macro "verifyPoint" "(" tac:tactic ")" : tactic =>
  `(tactic| ($tac <;> first | assumption | positivity | (repeat' apply And.intro <;> first | assumption | positivity)))

theorem _root_.OSR.Rubi.rubi01_02_01_02Version4_16Rule062OneOverProductOfSqrtLinearAndSqrtQuadraticSubstitutionNondegenerate_applies_somewhere_real : ∃ env : String → ℝ, RuleAppliesAtInItsVariable FieldInterpretation.real Rubi.rubi01_02_01_02Version4_16Rule062OneOverProductOfSqrtLinearAndSqrtQuadraticSubstitutionNondegenerate env 0 := by
  let env : String → ℝ := fun s => if s="a" ∨ s="b" then 2 else if s="m" ∨ s="p" then -1 else 1
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq_some_iff _ _).mpr (by norm_num)
  have i3 : intValue? (3:ℝ) = some 3 := (intValue?_eq_some_iff _ _).mpr (by norm_num)
  have im : intValue? (-1:ℝ) = some (-1) := (intValue?_eq_some_iff _ _).mpr (by norm_num)
  have io : intValue? (1:ℝ) = some 1 := (intValue?_eq_some_iff _ _).mpr (by norm_num)
  refine ⟨env,?_,?_⟩
  · verifyPoint (norm_num [Rubi.rubi01_02_01_02Version4_16Rule062OneOverProductOfSqrtLinearAndSqrtQuadraticSubstitutionNondegenerate,Condition.Holds,Defined,eval,FieldInterpretation.real,env,i2,i3,im,io])
  · have ha : ∀ᶠ v in 𝓝 (0:ℝ), 1+v ≠ 0 := (continuous_const.add continuous_id).continuousAt.eventually_ne (by norm_num : 1+(0:ℝ) ≠ 0)
    have hq : ∀ᶠ v in 𝓝 (0:ℝ), 2+2*v+v^2 ≠ 0 := (show Continuous (fun v : ℝ => 2+2*v+v^2) by fun_prop).continuousAt.eventually_ne (by norm_num : 2+2*(0:ℝ)+0^2≠0)
    have aa : ∀ᶠ v in 𝓝 (0:ℝ), 0<1+v := (continuous_const.add continuous_id).continuousAt.eventually (lt_mem_nhds (by norm_num : (0:ℝ)<1+0))
    have qq : ∀ᶠ v in 𝓝 (0:ℝ), 0<2+2*v+v^2 := (show Continuous (fun v : ℝ => 2+2*v+v^2) by fun_prop).continuousAt.eventually (lt_mem_nhds (by norm_num : (0:ℝ)<2+2*0+0^2))
    filter_upwards [aa,qq] with v hv hqv
    norm_num [Rubi.rubi01_02_01_02Version4_16Rule062OneOverProductOfSqrtLinearAndSqrtQuadraticSubstitutionNondegenerate,Defined,eval,FieldInterpretation.real,env,i2,i3,im,io]
    exact ⟨⟨hv.le,hqv.le⟩,(Real.sqrt_pos.mpr hv).ne',(Real.sqrt_pos.mpr hqv).ne'⟩

theorem _root_.OSR.Rubi.rubi01_02_01_02Version4_16Rule063SqrtLinearOverSqrtQuadraticSubstitutionNondegenerate_applies_somewhere_real : ∃ env : String → ℝ, RuleAppliesAtInItsVariable FieldInterpretation.real Rubi.rubi01_02_01_02Version4_16Rule063SqrtLinearOverSqrtQuadraticSubstitutionNondegenerate env 0 := by
  let env : String → ℝ := fun s => if s="a" ∨ s="b" then 2 else if s="m" ∨ s="p" then -1 else 1
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq_some_iff _ _).mpr (by norm_num)
  have i3 : intValue? (3:ℝ) = some 3 := (intValue?_eq_some_iff _ _).mpr (by norm_num)
  have im : intValue? (-1:ℝ) = some (-1) := (intValue?_eq_some_iff _ _).mpr (by norm_num)
  have io : intValue? (1:ℝ) = some 1 := (intValue?_eq_some_iff _ _).mpr (by norm_num)
  refine ⟨env,?_,?_⟩
  · verifyPoint (norm_num [Rubi.rubi01_02_01_02Version4_16Rule063SqrtLinearOverSqrtQuadraticSubstitutionNondegenerate,Condition.Holds,Defined,eval,FieldInterpretation.real,env,i2,i3,im,io])
  · have ha : ∀ᶠ v in 𝓝 (0:ℝ), 1+v ≠ 0 := (continuous_const.add continuous_id).continuousAt.eventually_ne (by norm_num : 1+(0:ℝ) ≠ 0)
    have hq : ∀ᶠ v in 𝓝 (0:ℝ), 2+2*v+v^2 ≠ 0 := (show Continuous (fun v : ℝ => 2+2*v+v^2) by fun_prop).continuousAt.eventually_ne (by norm_num : 2+2*(0:ℝ)+0^2≠0)
    have aa : ∀ᶠ v in 𝓝 (0:ℝ), 0<1+v := (continuous_const.add continuous_id).continuousAt.eventually (lt_mem_nhds (by norm_num : (0:ℝ)<1+0))
    have qq : ∀ᶠ v in 𝓝 (0:ℝ), 0<2+2*v+v^2 := (show Continuous (fun v : ℝ => 2+2*v+v^2) by fun_prop).continuousAt.eventually (lt_mem_nhds (by norm_num : (0:ℝ)<2+2*0+0^2))
    filter_upwards [aa,qq] with v hv hqv
    norm_num [Rubi.rubi01_02_01_02Version4_16Rule063SqrtLinearOverSqrtQuadraticSubstitutionNondegenerate,Defined,eval,FieldInterpretation.real,env,i2,i3,im,io]
    exact ⟨hv.le,hqv.le,(Real.sqrt_pos.mpr hqv).ne'⟩

theorem _root_.OSR.Rubi.rubi01_02_01_02Version4_16Rule067LinearPowerTimesQuadraticPowerSubstitutionNondegenerate_applies_somewhere_real : ∃ env : String → ℝ, RuleAppliesAtInItsVariable FieldInterpretation.real Rubi.rubi01_02_01_02Version4_16Rule067LinearPowerTimesQuadraticPowerSubstitutionNondegenerate env 0 := by
  let env : String → ℝ := fun s => if s="a" ∨ s="b" then 2 else if s="m" ∨ s="p" then -1 else 1
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq_some_iff _ _).mpr (by norm_num)
  have i3 : intValue? (3:ℝ) = some 3 := (intValue?_eq_some_iff _ _).mpr (by norm_num)
  have im : intValue? (-1:ℝ) = some (-1) := (intValue?_eq_some_iff _ _).mpr (by norm_num)
  have io : intValue? (1:ℝ) = some 1 := (intValue?_eq_some_iff _ _).mpr (by norm_num)
  refine ⟨env,?_,?_⟩
  · verifyPoint (norm_num [Rubi.rubi01_02_01_02Version4_16Rule067LinearPowerTimesQuadraticPowerSubstitutionNondegenerate,Condition.Holds,Defined,eval,FieldInterpretation.real,env,i2,i3,im,io])
  · have ha : ∀ᶠ v in 𝓝 (0:ℝ), 1+v ≠ 0 := (continuous_const.add continuous_id).continuousAt.eventually_ne (by norm_num : 1+(0:ℝ) ≠ 0)
    have hq : ∀ᶠ v in 𝓝 (0:ℝ), 2+2*v+v^2 ≠ 0 := (show Continuous (fun v : ℝ => 2+2*v+v^2) by fun_prop).continuousAt.eventually_ne (by norm_num : 2+2*(0:ℝ)+0^2≠0)
    filter_upwards [ha,hq] with v hv hqv
    verifyPoint (norm_num [Rubi.rubi01_02_01_02Version4_16Rule067LinearPowerTimesQuadraticPowerSubstitutionNondegenerate,Defined,eval,FieldInterpretation.real,env,i2,i3,im,io])

theorem _root_.OSR.Rubi.rubi01_02_01_02Version4_16Rule067LinearPowerTimesQuadraticPowerSubstitutionNondegenerate_applies_somewhere_complex : ∃ env : String → ℂ, RuleAppliesAtInItsVariable FieldInterpretation.complex Rubi.rubi01_02_01_02Version4_16Rule067LinearPowerTimesQuadraticPowerSubstitutionNondegenerate env 0 := by
  let env : String → ℂ := fun s => if s="a" ∨ s="b" then 2 else if s="m" ∨ s="p" then -1 else 1
  have i2 : intValue? (2:ℂ) = some 2 := (intValue?_eq_some_iff _ _).mpr (by norm_num)
  have i3 : intValue? (3:ℂ) = some 3 := (intValue?_eq_some_iff _ _).mpr (by norm_num)
  have im : intValue? (-1:ℂ) = some (-1) := (intValue?_eq_some_iff _ _).mpr (by norm_num)
  have io : intValue? (1:ℂ) = some 1 := (intValue?_eq_some_iff _ _).mpr (by norm_num)
  refine ⟨env,?_,?_⟩
  · verifyPoint (norm_num [Rubi.rubi01_02_01_02Version4_16Rule067LinearPowerTimesQuadraticPowerSubstitutionNondegenerate,Condition.Holds,Defined,eval,FieldInterpretation.complex,env,i2,i3,im,io])
  · have ha : ∀ᶠ v in 𝓝 (0:ℂ), 1+v ≠ 0 := (continuous_const.add continuous_id).continuousAt.eventually_ne (by norm_num : 1+(0:ℂ) ≠ 0)
    have hq : ∀ᶠ v in 𝓝 (0:ℂ), 2+2*v+v^2 ≠ 0 := (show Continuous (fun v : ℂ => 2+2*v+v^2) by fun_prop).continuousAt.eventually_ne (by norm_num : 2+2*(0:ℂ)+0^2≠0)
    filter_upwards [ha,hq] with v hv hqv
    verifyPoint (norm_num [Rubi.rubi01_02_01_02Version4_16Rule067LinearPowerTimesQuadraticPowerSubstitutionNondegenerate,Defined,eval,FieldInterpretation.complex,env,i2,i3,im,io])

end

section

open OSR OSR.Calculus OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **1.2.1.2 #39** with `e (p + 1) (b² - 4 a c) ≠ 0`, `m > 0` and `p < -1`: the derivative identity is `2 (b + 2 c x) (p + 1)` times the converted condition. -/
theorem _root_.OSR.Rubi.rubi01_02_01_02Version4_16Rule039LinearPowerTimesQuadraticPowerReduction_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) :
    ReductionHolds I "x" Rubi.rubi01_02_01_02Version4_16Rule039LinearPowerTimesQuadraticPowerReductionNondegenerate.conditions Rubi.rubi01_02_01_02Version4_16Rule039LinearPowerTimesQuadraticPowerReductionNondegenerate.body Rubi.rubi01_02_01_02Version4_16Rule039LinearPowerTimesQuadraticPowerReductionNondegenerate.result Rubi.rubi01_02_01_02Version4_16Rule039LinearPowerTimesQuadraticPowerReductionNondegenerate.integrals := by
  intro env hc t hF
  have hW1 : (env "e" * (env "p" + 1) * (env "b" ^ 2 + -1 * 4 * env "a" * env "c")) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.var "p") (.int 1))) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.int 0)) (by simp [Rubi.rubi01_02_01_02Version4_16Rule039LinearPowerTimesQuadraticPowerReductionNondegenerate])
    simpa [Condition.Holds, Defined, eval, toInt_two] using h
  have hW2 : ((env "p" + 1) * (env "b" ^ 2 + -1 * 4 * env "a" * env "c")) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .add (.var "p") (.int 1)) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.int 0)) (by simp [Rubi.rubi01_02_01_02Version4_16Rule039LinearPowerTimesQuadraticPowerReductionNondegenerate])
    simpa [Condition.Holds, Defined, eval, toInt_two] using h
  have hcnd : env "c" * env "d" ^ 2 + -1 * env "b" * env "d" * env "e" + env "a" * env "e" ^ 2 = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [Rubi.rubi01_02_01_02Version4_16Rule039LinearPowerTimesQuadraticPowerReductionNondegenerate])
    simp [Condition.Holds, Defined, eval, toInt_two] at h
    linear_combination h
  have hg_m := hc (.gt (.var "m") (.int 0)) (by simp [Rubi.rubi01_02_01_02Version4_16Rule039LinearPowerTimesQuadraticPowerReductionNondegenerate])
  have hg_p := hc (.gt (.int (-1)) (.var "p")) (by simp [Rubi.rubi01_02_01_02Version4_16Rule039LinearPowerTimesQuadraticPowerReductionNondegenerate])
  rcases hkm : I.toInt? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [Rubi.rubi01_02_01_02Version4_16Rule039LinearPowerTimesQuadraticPowerReductionNondegenerate, Defined, eval, hkm] at h
  rcases hkp : I.toInt? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [Rubi.rubi01_02_01_02Version4_16Rule039LinearPowerTimesQuadraticPowerReductionNondegenerate, Defined, eval, hkm, hkp] at h
  have hm : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hkm
  have hp : env "p" = (q : 𝕜) := (I.toInt?_eq _ _).1 hkp
  have hgt_m : 0 < k := by
    simp only [Condition.Holds, Defined, eval, true_and] at hg_m
    rw [hm] at hg_m
    have h' : I.lt ((((0 : ℤ)) : ℚ) : 𝕜) ((k : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_intCast]; simpa using hg_m
    exact_mod_cast (hlt _ _).1 h'
  have hgt_p : q < -1 := by
    simp only [Condition.Holds, Defined, eval, true_and] at hg_p
    rw [hp] at hg_p
    have h' : I.lt ((q : ℚ) : 𝕜) ((((-1 : ℤ)) : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_intCast]; simpa using hg_p
    exact_mod_cast (hlt _ _).1 h'
  have e1 : I.toInt? (env "m" + -1 * 1) = some (k - 1) := (I.toInt?_eq _ _).2 (by rw [hm]; push_cast; ring)
  have e1' : I.toInt? (env "m" + -1) = some (k - 1) := (I.toInt?_eq _ _).2 (by rw [hm]; push_cast; ring)
  have e2 : I.toInt? (env "p" + 1) = some (q + 1) := (I.toInt?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) Rubi.rubi01_02_01_02Version4_16Rule039LinearPowerTimesQuadraticPowerReductionNondegenerate.body → (env "a" + env "b" * w + env "c" * w ^ 2) ≠ 0 := by
    intro w h
    simp [Rubi.rubi01_02_01_02Version4_16Rule039LinearPowerTimesQuadraticPowerReductionNondegenerate, Defined, eval, hkm, hkp, toInt_two] at h
    exact h.2 (by omega)
  have ht := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [Rubi.rubi01_02_01_02Version4_16Rule039LinearPowerTimesQuadraticPowerReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, e1, e1', e2, toInt_two]
    first | exact ⟨fun h' => absurd h' (by omega), fun _ => h⟩
  · filter_upwards [hF] with w hw
    have h := hD w hw
    have hW1' := hW1
    have hW2' := hW2
    simp only [ne_eq, mul_eq_zero, not_or] at hW1' hW2'
    simp [Rubi.rubi01_02_01_02Version4_16Rule039LinearPowerTimesQuadraticPowerReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, hkm, e2, toInt_two, toInt_neg_one]
    exact ⟨⟨⟨fun h' => absurd h' (by omega), fun _ => h⟩, hW1'.1, by simpa using hW1'.2⟩, hW2'.1, by simpa using hW2'.2⟩
  · simp only [Rubi.rubi01_02_01_02Version4_16Rule039LinearPowerTimesQuadraticPowerReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "d" + env "e" * t) ^ (k - 1) * (env "a" + env "b" * t + env "c" * t ^ 2) ^ (q + 1)) t := by
      convert hΦ using 1
      simp [eval, e1, e1', e2, toInt_two]
    have hEF : eval I (Function.update env "x" t) Rubi.rubi01_02_01_02Version4_16Rule039LinearPowerTimesQuadraticPowerReductionNondegenerate.body = (env "d" + env "e" * t) ^ k * (env "a" + env "b" * t + env "c" * t ^ 2) ^ q := by
      simp [Rubi.rubi01_02_01_02Version4_16Rule039LinearPowerTimesQuadraticPowerReductionNondegenerate, eval, hkm, hkp, toInt_two]
    set u1 := (env "e" * (env "p" + 1) * (env "b" ^ 2 + -1 * 4 * env "a" * env "c"))⁻¹ with hu1_def
    set u2 := ((env "p" + 1) * (env "b" ^ 2 + -1 * 4 * env "a" * env "c"))⁻¹ with hu2_def
    have hU1 : (env "e" * (env "p" + 1) * (env "b" ^ 2 + -1 * 4 * env "a" * env "c")) * u1 = 1 := by rw [hu1_def]; exact mul_inv_cancel₀ hW1
    have hU2 : ((env "p" + 1) * (env "b" ^ 2 + -1 * 4 * env "a" * env "c")) * u2 = 1 := by rw [hu2_def]; exact mul_inv_cancel₀ hW2
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (Rubi.rubi01_02_01_02Version4_16Rule039LinearPowerTimesQuadraticPowerReductionNondegenerate.integrals.map (·.1)) Φ "x" w) Rubi.rubi01_02_01_02Version4_16Rule039LinearPowerTimesQuadraticPowerReductionNondegenerate.result) =
        fun w => (2 * env "c" * env "d" + -1 * env "b" * env "e") * (env "d" + env "e" * w) ^ k * (env "a" + env "b" * w + env "c" * w ^ 2) ^ (q + 1) * u1 + -1 * (2 * env "c" * env "d" + -1 * env "b" * env "e") * (env "m" + 2 * env "p" + 2) * u2 * Φ "I1" w := by
      funext w
      simp [Rubi.rubi01_02_01_02Version4_16Rule039LinearPowerTimesQuadraticPowerReductionNondegenerate, eval, assignmentWithIntegralValues, hkm, e2, toInt_two, toInt_neg_one, hu1_def, hu2_def]
      try first | ring1 | simp
    rw [hfun, hEF]
    have hA1 : (env "a" + env "b" * t + env "c" * t ^ 2) ≠ 0 ∨ 0 ≤ q + 1 := Or.inl ht
    have hA0 : (env "a" + env "b" * t + env "c" * t ^ 2) ≠ 0 ∨ 0 ≤ q := Or.inl ht
    have hin : HasDerivAt (fun w => (env "a" + env "b" * w + env "c" * w ^ 2)) (env "b" + env "c" * (2 * t)) t := by
      have := (((hasDerivAt_id' t).const_mul (env "b")).const_add (env "a")).add ((hasDerivAt_pow 2 t).const_mul (env "c"))
      convert this using 1 <;> first | (norm_num; ring) | ring | (funext w; simp only [id]) | (funext w; ring)
    have hlin : HasDerivAt (fun w => (env "d" + env "e" * w)) (env "e") t := by
      have := ((hasDerivAt_id' t).const_mul (env "e")).const_add (env "d")
      convert this using 1 <;> first | ring | (funext w; simp only [id])
    refine ((((((HasDerivAt.comp t (hasDerivAt_zpow k _ (Or.inr (by omega))) hlin).const_mul (2 * env "c" * env "d" + -1 * env "b" * env "e")).mul
      (HasDerivAt.comp t (hasDerivAt_zpow (q + 1) _ hA1) hin)).mul_const u1)).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right]
    have hZ1 : (env "d" + env "e" * t) ^ k = (env "d" + env "e" * t) ^ (k - 1) * (env "d" + env "e" * t) := by
      rw [← zpow_add_one_of _ _ (Or.inr (by omega)), sub_add_cancel]
    rw [hZ1, zpow_add_one_of _ _ hA0]
    generalize (env "d" + env "e" * t) ^ (k - 1) = Z
    generalize (env "a" + env "b" * t + env "c" * t ^ 2) ^ q = Y
    clear_value u1 u2
    simp only [hm, hp] at hU1 hU2 ⊢
    push_cast
    linear_combination (Z * Y) * ((u1 * 2 * (env "b" + 2 * env "c" * t) * ((q : 𝕜) + 1)) * hcnd +
      ((env "d" + env "e" * t) - (-1 * (2 * env "c" * env "d" + -1 * env "b" * env "e") * ((k : 𝕜) + 2 * (q : 𝕜) + 2)) * (env "a" + env "b" * t + env "c" * t ^ 2) * u2) * hU1 + ((-1 * (2 * env "c" * env "d" + -1 * env "b" * env "e") * ((k : 𝕜) + 2 * (q : 𝕜) + 2)) * (env "a" + env "b" * t + env "c" * t ^ 2) * u1 * env "e") * hU2)

theorem _root_.OSR.Rubi.rubi01_02_01_02Version4_16Rule039LinearPowerTimesQuadraticPowerReductionNondegenerate_holds_real_integer_exponents : Rubi.rubi01_02_01_02Version4_16Rule039LinearPowerTimesQuadraticPowerReductionNondegenerate.Holds .real :=
  Rubi.rubi01_02_01_02Version4_16Rule039LinearPowerTimesQuadraticPowerReduction_holds_of_laws_integer_exponents FieldInterpretation.real FieldInterpretation.real_lt_ratCast_iff

theorem _root_.OSR.Rubi.rubi01_02_01_02Version4_16Rule039LinearPowerTimesQuadraticPowerReductionNondegenerate_holds_complex_integer_exponents : Rubi.rubi01_02_01_02Version4_16Rule039LinearPowerTimesQuadraticPowerReductionNondegenerate.Holds .complex :=
  Rubi.rubi01_02_01_02Version4_16Rule039LinearPowerTimesQuadraticPowerReduction_holds_of_laws_integer_exponents FieldInterpretation.complex FieldInterpretation.complex_lt_ratCast_iff

end

section

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

open OSR OSR.Calculus OSR.Toolkit Filter Topology

variable [CharZero 𝕜]

theorem _root_.OSR.Rubi.rubi01_02_03_05Rule003BinomialTimesTrinomialPowerClosedFormNondegenerate_holds (I : FieldInterpretation 𝕜) :
    AntiderivativeHoldsUnderConditions I "x" Rubi.rubi01_02_03_05Rule003BinomialTimesTrinomialPowerClosedFormNondegenerate.conditions Rubi.rubi01_02_03_05Rule003BinomialTimesTrinomialPowerClosedFormNondegenerate.body Rubi.rubi01_02_03_05Rule003BinomialTimesTrinomialPowerClosedFormNondegenerate.result := by
  intro env hcs t hF
  have hn2 := hcs (Rubi.rubi01_02_03_05Rule003BinomialTimesTrinomialPowerClosedFormNondegenerate.conditions[0]!) (by simp [Rubi.rubi01_02_03_05Rule003BinomialTimesTrinomialPowerClosedFormNondegenerate])
  simp [Rubi.rubi01_02_03_05Rule003BinomialTimesTrinomialPowerClosedFormNondegenerate, Condition.Holds, Defined, eval] at hn2
  obtain ⟨n, hn⟩ : ∃ n, I.toInt? (env "n") = some n := by
    cases h : I.toInt? (env "n") with
    | some n => exact ⟨n, rfl⟩
    | none => have hf := hF.self_of_nhds; simp [Rubi.rubi01_02_03_05Rule003BinomialTimesTrinomialPowerClosedFormNondegenerate, Defined, eval, h] at hf
  obtain ⟨p, hp⟩ : ∃ p, I.toInt? (env "p") = some p := by
    cases h : I.toInt? (env "p") with
    | some p => exact ⟨p, rfl⟩
    | none => have hf := hF.self_of_nhds; simp [Rubi.rubi01_02_03_05Rule003BinomialTimesTrinomialPowerClosedFormNondegenerate, Defined, eval, h] at hf
  have en := (I.toInt?_eq _ _).mp hn
  have ep := (I.toInt?_eq _ _).mp hp
  have h2n : I.toInt? (2*env "n") = some (2*n) :=
    (I.toInt?_eq _ _).mpr (by rw [en]; push_cast; ring)
  have hpp : I.toInt? (env "p"+1) = some (p+1) :=
    (I.toInt?_eq _ _).mpr (by rw [ep]; push_cast; ring)
  have hinv : I.toInt? (-1) = some (-1) := by simpa using FieldInterpretation.toInt?_cast I (-1)
  have h2 : I.toInt? 2 = some 2 := by simpa using FieldInterpretation.toInt?_cast I 2
  have coef1 := hcs (Rubi.rubi01_02_03_05Rule003BinomialTimesTrinomialPowerClosedFormNondegenerate.conditions[1]!) (by simp [Rubi.rubi01_02_03_05Rule003BinomialTimesTrinomialPowerClosedFormNondegenerate])
  simp [Rubi.rubi01_02_03_05Rule003BinomialTimesTrinomialPowerClosedFormNondegenerate, Condition.Holds, Defined, eval, *] at coef1
  have coef2 := hcs (Rubi.rubi01_02_03_05Rule003BinomialTimesTrinomialPowerClosedFormNondegenerate.conditions[2]!) (by simp [Rubi.rubi01_02_03_05Rule003BinomialTimesTrinomialPowerClosedFormNondegenerate])
  simp [Rubi.rubi01_02_03_05Rule003BinomialTimesTrinomialPowerClosedFormNondegenerate, Condition.Holds, Defined, eval, *] at coef2
  have den := hcs (Rubi.rubi01_02_03_05Rule003BinomialTimesTrinomialPowerClosedFormNondegenerate.conditions[3]!) (by simp [Rubi.rubi01_02_03_05Rule003BinomialTimesTrinomialPowerClosedFormNondegenerate])
  simp [Rubi.rubi01_02_03_05Rule003BinomialTimesTrinomialPowerClosedFormNondegenerate, Condition.Holds, Defined, eval, *] at den
  let A := env "d"
  let B := 0
  let D := env "a"
  let T := fun y : 𝕜 => env "d"+(0)*y+(env "f")*y^2+(0)*y^3
  have hD : D ≠ 0 := by simp [D, *]
  have domains : ∀ᶠ w in 𝓝 t, (w ≠ 0 ∨ 0 ≤ n) ∧
      (env "a"+env "b"*w^n+env "c"*(w^n)^2 ≠ 0 ∨ 0 ≤ p) := by
    filter_upwards [hF] with w hw
    norm_num [Rubi.rubi01_02_03_05Rule003BinomialTimesTrinomialPowerClosedFormNondegenerate, Defined, eval, hn2, hn, hp, h2n, zpow_two_mul_eq_zpow_sq] at hw
    exact ⟨or_iff_not_imp_left.mpr (by intro hz; by_contra! hn'; tauto),
      or_iff_not_imp_left.mpr (by intro hz; by_contra! hp'; tauto)⟩
  refine ⟨?_, ?_⟩
  · filter_upwards [domains] with w hw
    obtain ⟨hw, hq⟩ := hw
    norm_num [Rubi.rubi01_02_03_05Rule003BinomialTimesTrinomialPowerClosedFormNondegenerate, Defined, eval, hn, hpp, h2n, hinv, h2, zpow_two_mul_eq_zpow_sq]
    all_goals first | (simp_all; done) | (obtain hw | hw := hw <;> obtain hq | hq := hq <;> simp_all <;> omega)
  · have hp' := TrinomialPrimitive.hasDerivAt_linear_mul_trinomial_zpow t (env "a") (env "b") (env "c") A B D n p
      (T (t^n)) domains.self_of_nhds.1 domains.self_of_nhds.2 hD (by
        dsimp only [A,B,D,T]
        let y := t^n
        linear_combination (env "d" * (env "b"*y + 2*env "c"*y^2))*coef1 - y^2*coef2)
    norm_num [Rubi.rubi01_02_03_05Rule003BinomialTimesTrinomialPowerClosedFormNondegenerate, eval, hn2, hn, hp, hpp, h2n, h2, hinv, zpow_two_mul_eq_zpow_sq]
    simp [A,B,D,T] at hp'
    convert hp' using 1
    funext w
    ring

theorem _root_.OSR.Rubi.rubi01_02_03_05Rule005XPowerSumTimesTrinomialPowerClosedFormNondegenerate_holds (I : FieldInterpretation 𝕜) :
    AntiderivativeHoldsUnderConditions I "x" Rubi.rubi01_02_03_05Rule005XPowerSumTimesTrinomialPowerClosedFormNondegenerate.conditions Rubi.rubi01_02_03_05Rule005XPowerSumTimesTrinomialPowerClosedFormNondegenerate.body Rubi.rubi01_02_03_05Rule005XPowerSumTimesTrinomialPowerClosedFormNondegenerate.result := by
  intro env hcs t hF
  have hn2 := hcs (Rubi.rubi01_02_03_05Rule005XPowerSumTimesTrinomialPowerClosedFormNondegenerate.conditions[0]!) (by simp [Rubi.rubi01_02_03_05Rule005XPowerSumTimesTrinomialPowerClosedFormNondegenerate])
  simp [Rubi.rubi01_02_03_05Rule005XPowerSumTimesTrinomialPowerClosedFormNondegenerate, Condition.Holds, Defined, eval] at hn2
  have hn3 := hcs (Rubi.rubi01_02_03_05Rule005XPowerSumTimesTrinomialPowerClosedFormNondegenerate.conditions[1]!) (by simp [Rubi.rubi01_02_03_05Rule005XPowerSumTimesTrinomialPowerClosedFormNondegenerate])
  simp [Rubi.rubi01_02_03_05Rule005XPowerSumTimesTrinomialPowerClosedFormNondegenerate, Condition.Holds, Defined, eval] at hn3
  obtain ⟨n, hn⟩ : ∃ n, I.toInt? (env "n") = some n := by
    cases h : I.toInt? (env "n") with
    | some n => exact ⟨n, rfl⟩
    | none => have hf := hF.self_of_nhds; simp [Rubi.rubi01_02_03_05Rule005XPowerSumTimesTrinomialPowerClosedFormNondegenerate, Defined, eval, h] at hf
  obtain ⟨p, hp⟩ : ∃ p, I.toInt? (env "p") = some p := by
    cases h : I.toInt? (env "p") with
    | some p => exact ⟨p, rfl⟩
    | none => have hf := hF.self_of_nhds; simp [Rubi.rubi01_02_03_05Rule005XPowerSumTimesTrinomialPowerClosedFormNondegenerate, Defined, eval, h] at hf
  have en := (I.toInt?_eq _ _).mp hn
  have ep := (I.toInt?_eq _ _).mp hp
  have h2n : I.toInt? (2*env "n") = some (2*n) :=
    (I.toInt?_eq _ _).mpr (by rw [en]; push_cast; ring)
  have hpp : I.toInt? (env "p"+1) = some (p+1) :=
    (I.toInt?_eq _ _).mpr (by rw [ep]; push_cast; ring)
  have hinv : I.toInt? (-1) = some (-1) := by simpa using FieldInterpretation.toInt?_cast I (-1)
  have h2 : I.toInt? 2 = some 2 := by simpa using FieldInterpretation.toInt?_cast I 2
  have h3n : I.toInt? (3*env "n") = some (3*n) :=
    (I.toInt?_eq _ _).mpr (by rw [en]; push_cast; ring)
  have coef1 := hcs (Rubi.rubi01_02_03_05Rule005XPowerSumTimesTrinomialPowerClosedFormNondegenerate.conditions[3]!) (by simp [Rubi.rubi01_02_03_05Rule005XPowerSumTimesTrinomialPowerClosedFormNondegenerate])
  simp [Rubi.rubi01_02_03_05Rule005XPowerSumTimesTrinomialPowerClosedFormNondegenerate, Condition.Holds, Defined, eval, *] at coef1
  have coef2 := hcs (Rubi.rubi01_02_03_05Rule005XPowerSumTimesTrinomialPowerClosedFormNondegenerate.conditions[4]!) (by simp [Rubi.rubi01_02_03_05Rule005XPowerSumTimesTrinomialPowerClosedFormNondegenerate])
  simp [Rubi.rubi01_02_03_05Rule005XPowerSumTimesTrinomialPowerClosedFormNondegenerate, Condition.Holds, Defined, eval, *] at coef2
  have den := hcs (Rubi.rubi01_02_03_05Rule005XPowerSumTimesTrinomialPowerClosedFormNondegenerate.conditions[5]!) (by simp [Rubi.rubi01_02_03_05Rule005XPowerSumTimesTrinomialPowerClosedFormNondegenerate])
  simp [Rubi.rubi01_02_03_05Rule005XPowerSumTimesTrinomialPowerClosedFormNondegenerate, Condition.Holds, Defined, eval, *] at den
  let A := env "a"*env "d"*((n:𝕜)+1)
  let B := env "a"*(env "e")-env "b"*env "d"*((n:𝕜)*((p:𝕜)+1)+1)
  let D := (env "a")^2*((n:𝕜)+1)
  let T := fun y : 𝕜 => env "d"+(env "e")*y+(env "f")*y^2+(env "g")*y^3
  have hD : D ≠ 0 := by simp [D, *]
  have domains : ∀ᶠ w in 𝓝 t, (w ≠ 0 ∨ 0 ≤ n) ∧
      (env "a"+env "b"*w^n+env "c"*(w^n)^2 ≠ 0 ∨ 0 ≤ p) := by
    filter_upwards [hF] with w hw
    norm_num [Rubi.rubi01_02_03_05Rule005XPowerSumTimesTrinomialPowerClosedFormNondegenerate, Defined, eval, hn2, hn, hp, h2n, zpow_two_mul_eq_zpow_sq, hn3, h3n, zpow_three_mul_eq_cube] at hw
    exact ⟨or_iff_not_imp_left.mpr (by intro hz; by_contra! hn'; tauto),
      or_iff_not_imp_left.mpr (by intro hz; by_contra! hp'; tauto)⟩
  refine ⟨?_, ?_⟩
  · filter_upwards [domains] with w hw
    obtain ⟨hw, hq⟩ := hw
    norm_num [Rubi.rubi01_02_03_05Rule005XPowerSumTimesTrinomialPowerClosedFormNondegenerate, Defined, eval, hn, hpp, h2n, hinv, h2, zpow_two_mul_eq_zpow_sq]
    all_goals first | (simp_all; done) | (obtain hw | hw := hw <;> obtain hq | hq := hq <;> simp_all <;> omega)
  · have hp' := TrinomialPrimitive.hasDerivAt_linear_mul_trinomial_zpow t (env "a") (env "b") (env "c") A B D n p
      (T (t^n)) domains.self_of_nhds.1 domains.self_of_nhds.2 hD (by
        dsimp only [A,B,D,T]
        let y := t^n
        linear_combination (-y^3)*coef1 - y^2*coef2)
    norm_num [Rubi.rubi01_02_03_05Rule005XPowerSumTimesTrinomialPowerClosedFormNondegenerate, eval, hn2, hn, hp, hpp, h2n, h2, hinv, zpow_two_mul_eq_zpow_sq, hn3, h3n, zpow_three_mul_eq_cube]
    simp [A,B,D,T, mul_inv_rev] at hp'
    simp only [en,ep]
    convert hp' using 1
    funext w
    ring

theorem _root_.OSR.Rubi.rubi01_02_03_05Rule006XPowerSumTimesTrinomialPowerClosedFormNondegenerate_holds (I : FieldInterpretation 𝕜) :
    AntiderivativeHoldsUnderConditions I "x" Rubi.rubi01_02_03_05Rule006XPowerSumTimesTrinomialPowerClosedFormNondegenerate.conditions Rubi.rubi01_02_03_05Rule006XPowerSumTimesTrinomialPowerClosedFormNondegenerate.body Rubi.rubi01_02_03_05Rule006XPowerSumTimesTrinomialPowerClosedFormNondegenerate.result := by
  intro env hcs t hF
  have hn2 := hcs (Rubi.rubi01_02_03_05Rule006XPowerSumTimesTrinomialPowerClosedFormNondegenerate.conditions[0]!) (by simp [Rubi.rubi01_02_03_05Rule006XPowerSumTimesTrinomialPowerClosedFormNondegenerate])
  simp [Rubi.rubi01_02_03_05Rule006XPowerSumTimesTrinomialPowerClosedFormNondegenerate, Condition.Holds, Defined, eval] at hn2
  have hn3 := hcs (Rubi.rubi01_02_03_05Rule006XPowerSumTimesTrinomialPowerClosedFormNondegenerate.conditions[1]!) (by simp [Rubi.rubi01_02_03_05Rule006XPowerSumTimesTrinomialPowerClosedFormNondegenerate])
  simp [Rubi.rubi01_02_03_05Rule006XPowerSumTimesTrinomialPowerClosedFormNondegenerate, Condition.Holds, Defined, eval] at hn3
  obtain ⟨n, hn⟩ : ∃ n, I.toInt? (env "n") = some n := by
    cases h : I.toInt? (env "n") with
    | some n => exact ⟨n, rfl⟩
    | none => have hf := hF.self_of_nhds; simp [Rubi.rubi01_02_03_05Rule006XPowerSumTimesTrinomialPowerClosedFormNondegenerate, Defined, eval, h] at hf
  obtain ⟨p, hp⟩ : ∃ p, I.toInt? (env "p") = some p := by
    cases h : I.toInt? (env "p") with
    | some p => exact ⟨p, rfl⟩
    | none => have hf := hF.self_of_nhds; simp [Rubi.rubi01_02_03_05Rule006XPowerSumTimesTrinomialPowerClosedFormNondegenerate, Defined, eval, h] at hf
  have en := (I.toInt?_eq _ _).mp hn
  have ep := (I.toInt?_eq _ _).mp hp
  have h2n : I.toInt? (2*env "n") = some (2*n) :=
    (I.toInt?_eq _ _).mpr (by rw [en]; push_cast; ring)
  have hpp : I.toInt? (env "p"+1) = some (p+1) :=
    (I.toInt?_eq _ _).mpr (by rw [ep]; push_cast; ring)
  have hinv : I.toInt? (-1) = some (-1) := by simpa using FieldInterpretation.toInt?_cast I (-1)
  have h2 : I.toInt? 2 = some 2 := by simpa using FieldInterpretation.toInt?_cast I 2
  have h3n : I.toInt? (3*env "n") = some (3*n) :=
    (I.toInt?_eq _ _).mpr (by rw [en]; push_cast; ring)
  have coef1 := hcs (Rubi.rubi01_02_03_05Rule006XPowerSumTimesTrinomialPowerClosedFormNondegenerate.conditions[3]!) (by simp [Rubi.rubi01_02_03_05Rule006XPowerSumTimesTrinomialPowerClosedFormNondegenerate])
  simp [Rubi.rubi01_02_03_05Rule006XPowerSumTimesTrinomialPowerClosedFormNondegenerate, Condition.Holds, Defined, eval, *] at coef1
  have coef2 := hcs (Rubi.rubi01_02_03_05Rule006XPowerSumTimesTrinomialPowerClosedFormNondegenerate.conditions[4]!) (by simp [Rubi.rubi01_02_03_05Rule006XPowerSumTimesTrinomialPowerClosedFormNondegenerate])
  simp [Rubi.rubi01_02_03_05Rule006XPowerSumTimesTrinomialPowerClosedFormNondegenerate, Condition.Holds, Defined, eval, *] at coef2
  have den := hcs (Rubi.rubi01_02_03_05Rule006XPowerSumTimesTrinomialPowerClosedFormNondegenerate.conditions[5]!) (by simp [Rubi.rubi01_02_03_05Rule006XPowerSumTimesTrinomialPowerClosedFormNondegenerate])
  simp [Rubi.rubi01_02_03_05Rule006XPowerSumTimesTrinomialPowerClosedFormNondegenerate, Condition.Holds, Defined, eval, *] at den
  let A := env "a"*env "d"*((n:𝕜)+1)
  let B := env "a"*(0)-env "b"*env "d"*((n:𝕜)*((p:𝕜)+1)+1)
  let D := (env "a")^2*((n:𝕜)+1)
  let T := fun y : 𝕜 => env "d"+(0)*y+(env "f")*y^2+(env "g")*y^3
  have hD : D ≠ 0 := by simp [D, *]
  have domains : ∀ᶠ w in 𝓝 t, (w ≠ 0 ∨ 0 ≤ n) ∧
      (env "a"+env "b"*w^n+env "c"*(w^n)^2 ≠ 0 ∨ 0 ≤ p) := by
    filter_upwards [hF] with w hw
    norm_num [Rubi.rubi01_02_03_05Rule006XPowerSumTimesTrinomialPowerClosedFormNondegenerate, Defined, eval, hn2, hn, hp, h2n, zpow_two_mul_eq_zpow_sq, hn3, h3n, zpow_three_mul_eq_cube] at hw
    exact ⟨or_iff_not_imp_left.mpr (by intro hz; by_contra! hn'; tauto),
      or_iff_not_imp_left.mpr (by intro hz; by_contra! hp'; tauto)⟩
  refine ⟨?_, ?_⟩
  · filter_upwards [domains] with w hw
    obtain ⟨hw, hq⟩ := hw
    norm_num [Rubi.rubi01_02_03_05Rule006XPowerSumTimesTrinomialPowerClosedFormNondegenerate, Defined, eval, hn, hpp, h2n, hinv, h2, zpow_two_mul_eq_zpow_sq]
    all_goals first | (simp_all; done) | (obtain hw | hw := hw <;> obtain hq | hq := hq <;> simp_all <;> omega)
  · have hp' := TrinomialPrimitive.hasDerivAt_linear_mul_trinomial_zpow t (env "a") (env "b") (env "c") A B D n p
      (T (t^n)) domains.self_of_nhds.1 domains.self_of_nhds.2 hD (by
        dsimp only [A,B,D,T]
        let y := t^n
        linear_combination (-y^3)*coef1 - y^2*coef2)
    norm_num [Rubi.rubi01_02_03_05Rule006XPowerSumTimesTrinomialPowerClosedFormNondegenerate, eval, hn2, hn, hp, hpp, h2n, h2, hinv, zpow_two_mul_eq_zpow_sq, hn3, h3n, zpow_three_mul_eq_cube]
    simp [A,B,D,T, mul_inv_rev] at hp'
    simp only [en,ep]
    convert hp' using 1
    funext w
    ring

theorem _root_.OSR.Rubi.rubi01_02_03_05Rule007XPowerSumTimesTrinomialPowerClosedFormNondegenerate_holds (I : FieldInterpretation 𝕜) :
    AntiderivativeHoldsUnderConditions I "x" Rubi.rubi01_02_03_05Rule007XPowerSumTimesTrinomialPowerClosedFormNondegenerate.conditions Rubi.rubi01_02_03_05Rule007XPowerSumTimesTrinomialPowerClosedFormNondegenerate.body Rubi.rubi01_02_03_05Rule007XPowerSumTimesTrinomialPowerClosedFormNondegenerate.result := by
  intro env hcs t hF
  have hn2 := hcs (Rubi.rubi01_02_03_05Rule007XPowerSumTimesTrinomialPowerClosedFormNondegenerate.conditions[0]!) (by simp [Rubi.rubi01_02_03_05Rule007XPowerSumTimesTrinomialPowerClosedFormNondegenerate])
  simp [Rubi.rubi01_02_03_05Rule007XPowerSumTimesTrinomialPowerClosedFormNondegenerate, Condition.Holds, Defined, eval] at hn2
  have hn3 := hcs (Rubi.rubi01_02_03_05Rule007XPowerSumTimesTrinomialPowerClosedFormNondegenerate.conditions[1]!) (by simp [Rubi.rubi01_02_03_05Rule007XPowerSumTimesTrinomialPowerClosedFormNondegenerate])
  simp [Rubi.rubi01_02_03_05Rule007XPowerSumTimesTrinomialPowerClosedFormNondegenerate, Condition.Holds, Defined, eval] at hn3
  obtain ⟨n, hn⟩ : ∃ n, I.toInt? (env "n") = some n := by
    cases h : I.toInt? (env "n") with
    | some n => exact ⟨n, rfl⟩
    | none => have hf := hF.self_of_nhds; simp [Rubi.rubi01_02_03_05Rule007XPowerSumTimesTrinomialPowerClosedFormNondegenerate, Defined, eval, h] at hf
  obtain ⟨p, hp⟩ : ∃ p, I.toInt? (env "p") = some p := by
    cases h : I.toInt? (env "p") with
    | some p => exact ⟨p, rfl⟩
    | none => have hf := hF.self_of_nhds; simp [Rubi.rubi01_02_03_05Rule007XPowerSumTimesTrinomialPowerClosedFormNondegenerate, Defined, eval, h] at hf
  have en := (I.toInt?_eq _ _).mp hn
  have ep := (I.toInt?_eq _ _).mp hp
  have h2n : I.toInt? (2*env "n") = some (2*n) :=
    (I.toInt?_eq _ _).mpr (by rw [en]; push_cast; ring)
  have hpp : I.toInt? (env "p"+1) = some (p+1) :=
    (I.toInt?_eq _ _).mpr (by rw [ep]; push_cast; ring)
  have hinv : I.toInt? (-1) = some (-1) := by simpa using FieldInterpretation.toInt?_cast I (-1)
  have h2 : I.toInt? 2 = some 2 := by simpa using FieldInterpretation.toInt?_cast I 2
  have h3n : I.toInt? (3*env "n") = some (3*n) :=
    (I.toInt?_eq _ _).mpr (by rw [en]; push_cast; ring)
  have coef1 := hcs (Rubi.rubi01_02_03_05Rule007XPowerSumTimesTrinomialPowerClosedFormNondegenerate.conditions[3]!) (by simp [Rubi.rubi01_02_03_05Rule007XPowerSumTimesTrinomialPowerClosedFormNondegenerate])
  simp [Rubi.rubi01_02_03_05Rule007XPowerSumTimesTrinomialPowerClosedFormNondegenerate, Condition.Holds, Defined, eval, *] at coef1
  have coef2 := hcs (Rubi.rubi01_02_03_05Rule007XPowerSumTimesTrinomialPowerClosedFormNondegenerate.conditions[4]!) (by simp [Rubi.rubi01_02_03_05Rule007XPowerSumTimesTrinomialPowerClosedFormNondegenerate])
  simp [Rubi.rubi01_02_03_05Rule007XPowerSumTimesTrinomialPowerClosedFormNondegenerate, Condition.Holds, Defined, eval, *] at coef2
  have den := hcs (Rubi.rubi01_02_03_05Rule007XPowerSumTimesTrinomialPowerClosedFormNondegenerate.conditions[5]!) (by simp [Rubi.rubi01_02_03_05Rule007XPowerSumTimesTrinomialPowerClosedFormNondegenerate])
  simp [Rubi.rubi01_02_03_05Rule007XPowerSumTimesTrinomialPowerClosedFormNondegenerate, Condition.Holds, Defined, eval, *] at den
  let A := env "a"*env "d"*((n:𝕜)+1)
  let B := env "a"*(env "e")-env "b"*env "d"*((n:𝕜)*((p:𝕜)+1)+1)
  let D := (env "a")^2*((n:𝕜)+1)
  let T := fun y : 𝕜 => env "d"+(env "e")*y+(0)*y^2+(env "g")*y^3
  have hD : D ≠ 0 := by simp [D, *]
  have domains : ∀ᶠ w in 𝓝 t, (w ≠ 0 ∨ 0 ≤ n) ∧
      (env "a"+env "b"*w^n+env "c"*(w^n)^2 ≠ 0 ∨ 0 ≤ p) := by
    filter_upwards [hF] with w hw
    norm_num [Rubi.rubi01_02_03_05Rule007XPowerSumTimesTrinomialPowerClosedFormNondegenerate, Defined, eval, hn2, hn, hp, h2n, zpow_two_mul_eq_zpow_sq, hn3, h3n, zpow_three_mul_eq_cube] at hw
    exact ⟨or_iff_not_imp_left.mpr (by intro hz; by_contra! hn'; tauto),
      or_iff_not_imp_left.mpr (by intro hz; by_contra! hp'; tauto)⟩
  refine ⟨?_, ?_⟩
  · filter_upwards [domains] with w hw
    obtain ⟨hw, hq⟩ := hw
    norm_num [Rubi.rubi01_02_03_05Rule007XPowerSumTimesTrinomialPowerClosedFormNondegenerate, Defined, eval, hn, hpp, h2n, hinv, h2, zpow_two_mul_eq_zpow_sq]
    all_goals first | (simp_all; done) | (obtain hw | hw := hw <;> obtain hq | hq := hq <;> simp_all <;> omega)
  · have hp' := TrinomialPrimitive.hasDerivAt_linear_mul_trinomial_zpow t (env "a") (env "b") (env "c") A B D n p
      (T (t^n)) domains.self_of_nhds.1 domains.self_of_nhds.2 hD (by
        dsimp only [A,B,D,T]
        let y := t^n
        linear_combination (-y^3)*coef1 + y^2*coef2)
    norm_num [Rubi.rubi01_02_03_05Rule007XPowerSumTimesTrinomialPowerClosedFormNondegenerate, eval, hn2, hn, hp, hpp, h2n, h2, hinv, zpow_two_mul_eq_zpow_sq, hn3, h3n, zpow_three_mul_eq_cube]
    simp [A,B,D,T, mul_inv_rev] at hp'
    simp only [en,ep]
    convert hp' using 1
    funext w
    ring

theorem _root_.OSR.Rubi.rubi01_02_03_05Rule008BinomialTimesTrinomialPowerClosedFormNondegenerate_holds (I : FieldInterpretation 𝕜) :
    AntiderivativeHoldsUnderConditions I "x" Rubi.rubi01_02_03_05Rule008BinomialTimesTrinomialPowerClosedFormNondegenerate.conditions Rubi.rubi01_02_03_05Rule008BinomialTimesTrinomialPowerClosedFormNondegenerate.body Rubi.rubi01_02_03_05Rule008BinomialTimesTrinomialPowerClosedFormNondegenerate.result := by
  intro env hcs t hF
  have hn2 := hcs (Rubi.rubi01_02_03_05Rule008BinomialTimesTrinomialPowerClosedFormNondegenerate.conditions[0]!) (by simp [Rubi.rubi01_02_03_05Rule008BinomialTimesTrinomialPowerClosedFormNondegenerate])
  simp [Rubi.rubi01_02_03_05Rule008BinomialTimesTrinomialPowerClosedFormNondegenerate, Condition.Holds, Defined, eval] at hn2
  have hn3 := hcs (Rubi.rubi01_02_03_05Rule008BinomialTimesTrinomialPowerClosedFormNondegenerate.conditions[1]!) (by simp [Rubi.rubi01_02_03_05Rule008BinomialTimesTrinomialPowerClosedFormNondegenerate])
  simp [Rubi.rubi01_02_03_05Rule008BinomialTimesTrinomialPowerClosedFormNondegenerate, Condition.Holds, Defined, eval] at hn3
  obtain ⟨n, hn⟩ : ∃ n, I.toInt? (env "n") = some n := by
    cases h : I.toInt? (env "n") with
    | some n => exact ⟨n, rfl⟩
    | none => have hf := hF.self_of_nhds; simp [Rubi.rubi01_02_03_05Rule008BinomialTimesTrinomialPowerClosedFormNondegenerate, Defined, eval, h] at hf
  obtain ⟨p, hp⟩ : ∃ p, I.toInt? (env "p") = some p := by
    cases h : I.toInt? (env "p") with
    | some p => exact ⟨p, rfl⟩
    | none => have hf := hF.self_of_nhds; simp [Rubi.rubi01_02_03_05Rule008BinomialTimesTrinomialPowerClosedFormNondegenerate, Defined, eval, h] at hf
  have en := (I.toInt?_eq _ _).mp hn
  have ep := (I.toInt?_eq _ _).mp hp
  have h2n : I.toInt? (2*env "n") = some (2*n) :=
    (I.toInt?_eq _ _).mpr (by rw [en]; push_cast; ring)
  have hpp : I.toInt? (env "p"+1) = some (p+1) :=
    (I.toInt?_eq _ _).mpr (by rw [ep]; push_cast; ring)
  have hinv : I.toInt? (-1) = some (-1) := by simpa using FieldInterpretation.toInt?_cast I (-1)
  have h2 : I.toInt? 2 = some 2 := by simpa using FieldInterpretation.toInt?_cast I 2
  have h3n : I.toInt? (3*env "n") = some (3*n) :=
    (I.toInt?_eq _ _).mpr (by rw [en]; push_cast; ring)
  have coef1 := hcs (Rubi.rubi01_02_03_05Rule008BinomialTimesTrinomialPowerClosedFormNondegenerate.conditions[3]!) (by simp [Rubi.rubi01_02_03_05Rule008BinomialTimesTrinomialPowerClosedFormNondegenerate])
  simp [Rubi.rubi01_02_03_05Rule008BinomialTimesTrinomialPowerClosedFormNondegenerate, Condition.Holds, Defined, eval, *] at coef1
  have coef2 := hcs (Rubi.rubi01_02_03_05Rule008BinomialTimesTrinomialPowerClosedFormNondegenerate.conditions[4]!) (by simp [Rubi.rubi01_02_03_05Rule008BinomialTimesTrinomialPowerClosedFormNondegenerate])
  simp [Rubi.rubi01_02_03_05Rule008BinomialTimesTrinomialPowerClosedFormNondegenerate, Condition.Holds, Defined, eval, *] at coef2
  have den := hcs (Rubi.rubi01_02_03_05Rule008BinomialTimesTrinomialPowerClosedFormNondegenerate.conditions[5]!) (by simp [Rubi.rubi01_02_03_05Rule008BinomialTimesTrinomialPowerClosedFormNondegenerate])
  simp [Rubi.rubi01_02_03_05Rule008BinomialTimesTrinomialPowerClosedFormNondegenerate, Condition.Holds, Defined, eval, *] at den
  let A := env "a"*env "d"*((n:𝕜)+1)
  let B := env "a"*(0)-env "b"*env "d"*((n:𝕜)*((p:𝕜)+1)+1)
  let D := (env "a")^2*((n:𝕜)+1)
  let T := fun y : 𝕜 => env "d"+(0)*y+(0)*y^2+(env "g")*y^3
  have hD : D ≠ 0 := by simp [D, *]
  have domains : ∀ᶠ w in 𝓝 t, (w ≠ 0 ∨ 0 ≤ n) ∧
      (env "a"+env "b"*w^n+env "c"*(w^n)^2 ≠ 0 ∨ 0 ≤ p) := by
    filter_upwards [hF] with w hw
    norm_num [Rubi.rubi01_02_03_05Rule008BinomialTimesTrinomialPowerClosedFormNondegenerate, Defined, eval, hn2, hn, hp, h2n, zpow_two_mul_eq_zpow_sq, hn3, h3n, zpow_three_mul_eq_cube] at hw
    exact ⟨or_iff_not_imp_left.mpr (by intro hz; by_contra! hn'; tauto),
      or_iff_not_imp_left.mpr (by intro hz; by_contra! hp'; tauto)⟩
  refine ⟨?_, ?_⟩
  · filter_upwards [domains] with w hw
    obtain ⟨hw, hq⟩ := hw
    norm_num [Rubi.rubi01_02_03_05Rule008BinomialTimesTrinomialPowerClosedFormNondegenerate, Defined, eval, hn, hpp, h2n, hinv, h2, zpow_two_mul_eq_zpow_sq]
    all_goals first | (simp_all; done) | (obtain hw | hw := hw <;> obtain hq | hq := hq <;> simp_all <;> omega)
  · have hp' := TrinomialPrimitive.hasDerivAt_linear_mul_trinomial_zpow t (env "a") (env "b") (env "c") A B D n p
      (T (t^n)) domains.self_of_nhds.1 domains.self_of_nhds.2 hD (by
        dsimp only [A,B,D,T]
        let y := t^n
        linear_combination (-y^3)*coef1 + y^2*coef2)
    norm_num [Rubi.rubi01_02_03_05Rule008BinomialTimesTrinomialPowerClosedFormNondegenerate, eval, hn2, hn, hp, hpp, h2n, h2, hinv, zpow_two_mul_eq_zpow_sq, hn3, h3n, zpow_three_mul_eq_cube]
    simp [A,B,D,T, mul_inv_rev] at hp'
    simp only [en,ep]
    convert hp' using 1
    funext w
    ring

theorem _root_.OSR.Rubi.rubi01_02_03_05Rule003BinomialTimesTrinomialPowerClosedFormNondegenerate_holds_real_integer_exponents_second_proof : Rubi.rubi01_02_03_05Rule003BinomialTimesTrinomialPowerClosedFormNondegenerate.Holds .real := Rubi.rubi01_02_03_05Rule003BinomialTimesTrinomialPowerClosedFormNondegenerate_holds .real

theorem _root_.OSR.Rubi.rubi01_02_03_05Rule003BinomialTimesTrinomialPowerClosedFormNondegenerate_holds_complex_integer_exponents_second_proof : Rubi.rubi01_02_03_05Rule003BinomialTimesTrinomialPowerClosedFormNondegenerate.Holds .complex := Rubi.rubi01_02_03_05Rule003BinomialTimesTrinomialPowerClosedFormNondegenerate_holds .complex

theorem _root_.OSR.Rubi.rubi01_02_03_05Rule005XPowerSumTimesTrinomialPowerClosedFormNondegenerate_holds_real_integer_exponents_second_proof : Rubi.rubi01_02_03_05Rule005XPowerSumTimesTrinomialPowerClosedFormNondegenerate.Holds .real := Rubi.rubi01_02_03_05Rule005XPowerSumTimesTrinomialPowerClosedFormNondegenerate_holds .real

theorem _root_.OSR.Rubi.rubi01_02_03_05Rule005XPowerSumTimesTrinomialPowerClosedFormNondegenerate_holds_complex_integer_exponents_second_proof : Rubi.rubi01_02_03_05Rule005XPowerSumTimesTrinomialPowerClosedFormNondegenerate.Holds .complex := Rubi.rubi01_02_03_05Rule005XPowerSumTimesTrinomialPowerClosedFormNondegenerate_holds .complex

theorem _root_.OSR.Rubi.rubi01_02_03_05Rule006XPowerSumTimesTrinomialPowerClosedFormNondegenerate_holds_real_integer_exponents_second_proof : Rubi.rubi01_02_03_05Rule006XPowerSumTimesTrinomialPowerClosedFormNondegenerate.Holds .real := Rubi.rubi01_02_03_05Rule006XPowerSumTimesTrinomialPowerClosedFormNondegenerate_holds .real

theorem _root_.OSR.Rubi.rubi01_02_03_05Rule006XPowerSumTimesTrinomialPowerClosedFormNondegenerate_holds_complex_integer_exponents_second_proof : Rubi.rubi01_02_03_05Rule006XPowerSumTimesTrinomialPowerClosedFormNondegenerate.Holds .complex := Rubi.rubi01_02_03_05Rule006XPowerSumTimesTrinomialPowerClosedFormNondegenerate_holds .complex

theorem _root_.OSR.Rubi.rubi01_02_03_05Rule007XPowerSumTimesTrinomialPowerClosedFormNondegenerate_holds_real_integer_exponents_second_proof : Rubi.rubi01_02_03_05Rule007XPowerSumTimesTrinomialPowerClosedFormNondegenerate.Holds .real := Rubi.rubi01_02_03_05Rule007XPowerSumTimesTrinomialPowerClosedFormNondegenerate_holds .real

theorem _root_.OSR.Rubi.rubi01_02_03_05Rule007XPowerSumTimesTrinomialPowerClosedFormNondegenerate_holds_complex_integer_exponents_second_proof : Rubi.rubi01_02_03_05Rule007XPowerSumTimesTrinomialPowerClosedFormNondegenerate.Holds .complex := Rubi.rubi01_02_03_05Rule007XPowerSumTimesTrinomialPowerClosedFormNondegenerate_holds .complex

theorem _root_.OSR.Rubi.rubi01_02_03_05Rule008BinomialTimesTrinomialPowerClosedFormNondegenerate_holds_real_integer_exponents_second_proof : Rubi.rubi01_02_03_05Rule008BinomialTimesTrinomialPowerClosedFormNondegenerate.Holds .real := Rubi.rubi01_02_03_05Rule008BinomialTimesTrinomialPowerClosedFormNondegenerate_holds .real

theorem _root_.OSR.Rubi.rubi01_02_03_05Rule008BinomialTimesTrinomialPowerClosedFormNondegenerate_holds_complex_integer_exponents_second_proof : Rubi.rubi01_02_03_05Rule008BinomialTimesTrinomialPowerClosedFormNondegenerate.Holds .complex := Rubi.rubi01_02_03_05Rule008BinomialTimesTrinomialPowerClosedFormNondegenerate_holds .complex

end

section

open OSR OSR.Calculus OSR.Toolkit OSR.SymbolicDerivative Filter Topology

attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_neg_one

theorem _root_.OSR.Rubi.rubi01_02_01_04Rule033SqrtQuadraticOverQuadraticExpansionNondegenerate_holds_real_integer_exponents_second_proof : Rubi.rubi01_02_01_04Rule033SqrtQuadraticOverQuadraticExpansionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" Rubi.rubi01_02_01_04Rule033SqrtQuadraticOverQuadraticExpansionNondegenerate.conditions Rubi.rubi01_02_01_04Rule033SqrtQuadraticOverQuadraticExpansionNondegenerate.body Rubi.rubi01_02_01_04Rule033SqrtQuadraticOverQuadraticExpansionNondegenerate.result Rubi.rubi01_02_01_04Rule033SqrtQuadraticOverQuadraticExpansionNondegenerate.integrals
  refine SymbolicDerivative.two_integral_expansion_holds_of_pointwise_eq DerivativeLaws.real _ ((Rubi.rubi01_02_01_04Rule033SqrtQuadraticOverQuadraticExpansionNondegenerate.integrals[0]!).2) ((Rubi.rubi01_02_01_04Rule033SqrtQuadraticOverQuadraticExpansionNondegenerate.integrals[1]!).2) (.app2 .mul (.var "c") (.pow (.var "f") (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.var "f") (.int (-1)))) (by decide) (by decide) ?_
  intro env hcs t hF
  have hc0 := hcs (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [Rubi.rubi01_02_01_04Rule033SqrtQuadraticOverQuadraticExpansionNondegenerate])
  simp [Condition.Holds, Defined, eval, FieldInterpretation.real] at hc0
  have hc1 := hcs (.ne (.app2 .add (.pow (.var "e") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "d")) (.var "f"))) (.int 0)) (by simp [Rubi.rubi01_02_01_04Rule033SqrtQuadraticOverQuadraticExpansionNondegenerate])
  simp [Condition.Holds, Defined, eval, FieldInterpretation.real] at hc1
  have hc2 := hcs (.ne (.var "f") (.int 0)) (by simp [Rubi.rubi01_02_01_04Rule033SqrtQuadraticOverQuadraticExpansionNondegenerate])
  simp [Condition.Holds, Defined, eval] at hc2
  have h0 := hF.self_of_nhds
  simp [Rubi.rubi01_02_01_04Rule033SqrtQuadraticOverQuadraticExpansionNondegenerate, Defined, eval, FieldInterpretation.real] at h0
  have hp : 0 < env "a" + env "b" * t + env "c" * t ^ 2 := by
    apply quadratic_radicand_pos (by convert hc0 using 1; ring)
    filter_upwards [hF] with x hx
    simp [Rubi.rubi01_02_01_04Rule033SqrtQuadraticOverQuadraticExpansionNondegenerate, Defined, eval, FieldInterpretation.real] at hx
    tauto
  repeat' casesm* _ ∧ _
  have hs := Real.sq_sqrt hp.le
  have hs0 := (Real.sqrt_pos.mpr hp).ne'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp [Rubi.rubi01_02_01_04Rule033SqrtQuadraticOverQuadraticExpansionNondegenerate, IsDifferentiable, DerivativeLaws.real, Expr.varList, Defined, eval, FieldInterpretation.real]
  all_goals first | tauto | grind (splits := 0) (ematch := 0)

theorem _root_.OSR.Rubi.rubi01_02_01_04Rule034SqrtQuadraticOverQuadraticBinomialExpansionCopyFrom01_02_01_05Nondegenerate_holds_real_integer_exponents_second_proof : Rubi.rubi01_02_01_04Rule034SqrtQuadraticOverQuadraticBinomialExpansionCopyFrom01_02_01_05Nondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" Rubi.rubi01_02_01_04Rule034SqrtQuadraticOverQuadraticBinomialExpansionCopyFrom01_02_01_05Nondegenerate.conditions Rubi.rubi01_02_01_04Rule034SqrtQuadraticOverQuadraticBinomialExpansionCopyFrom01_02_01_05Nondegenerate.body Rubi.rubi01_02_01_04Rule034SqrtQuadraticOverQuadraticBinomialExpansionCopyFrom01_02_01_05Nondegenerate.result Rubi.rubi01_02_01_04Rule034SqrtQuadraticOverQuadraticBinomialExpansionCopyFrom01_02_01_05Nondegenerate.integrals
  refine SymbolicDerivative.two_integral_expansion_holds_of_pointwise_eq DerivativeLaws.real _ ((Rubi.rubi01_02_01_04Rule034SqrtQuadraticOverQuadraticBinomialExpansionCopyFrom01_02_01_05Nondegenerate.integrals[0]!).2) ((Rubi.rubi01_02_01_04Rule034SqrtQuadraticOverQuadraticBinomialExpansionCopyFrom01_02_01_05Nondegenerate.integrals[1]!).2) (.app2 .mul (.var "c") (.pow (.var "f") (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.var "f") (.int (-1)))) (by decide) (by decide) ?_
  intro env hcs t hF
  have hc0 := hcs (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [Rubi.rubi01_02_01_04Rule034SqrtQuadraticOverQuadraticBinomialExpansionCopyFrom01_02_01_05Nondegenerate])
  simp [Condition.Holds, Defined, eval, FieldInterpretation.real] at hc0
  have hc1 := hcs (.ne (.var "f") (.int 0)) (by simp [Rubi.rubi01_02_01_04Rule034SqrtQuadraticOverQuadraticBinomialExpansionCopyFrom01_02_01_05Nondegenerate])
  simp [Condition.Holds, Defined, eval] at hc1
  have h0 := hF.self_of_nhds
  simp [Rubi.rubi01_02_01_04Rule034SqrtQuadraticOverQuadraticBinomialExpansionCopyFrom01_02_01_05Nondegenerate, Defined, eval, FieldInterpretation.real] at h0
  have hp : 0 < env "a" + env "b" * t + env "c" * t ^ 2 := by
    apply quadratic_radicand_pos (by convert hc0 using 1; ring)
    filter_upwards [hF] with x hx
    simp [Rubi.rubi01_02_01_04Rule034SqrtQuadraticOverQuadraticBinomialExpansionCopyFrom01_02_01_05Nondegenerate, Defined, eval, FieldInterpretation.real] at hx
    tauto
  repeat' casesm* _ ∧ _
  have hs := Real.sq_sqrt hp.le
  have hs0 := (Real.sqrt_pos.mpr hp).ne'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp [Rubi.rubi01_02_01_04Rule034SqrtQuadraticOverQuadraticBinomialExpansionCopyFrom01_02_01_05Nondegenerate, IsDifferentiable, DerivativeLaws.real, Expr.varList, Defined, eval, FieldInterpretation.real]
  all_goals first | tauto | grind (splits := 0) (ematch := 0)

theorem _root_.OSR.Rubi.rubi01_02_01_07Version4_16Rule027QuadraticOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate_holds_real_integer_exponents_second_proof : Rubi.rubi01_02_01_07Version4_16Rule027QuadraticOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" Rubi.rubi01_02_01_07Version4_16Rule027QuadraticOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate.conditions Rubi.rubi01_02_01_07Version4_16Rule027QuadraticOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate.body Rubi.rubi01_02_01_07Version4_16Rule027QuadraticOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate.result Rubi.rubi01_02_01_07Version4_16Rule027QuadraticOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate.integrals
  refine SymbolicDerivative.two_integral_expansion_holds_of_pointwise_eq DerivativeLaws.real _ ((Rubi.rubi01_02_01_07Version4_16Rule027QuadraticOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate.integrals[0]!).2) ((Rubi.rubi01_02_01_07Version4_16Rule027QuadraticOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate.integrals[1]!).2) (.app2 .mul (.var "C") (.pow (.var "c") (.int (-1)))) (.app2 .mul (.int 1) (.pow (.var "c") (.int (-1)))) (by decide) (by decide) ?_
  intro env hcs t hF
  have hc0 := hcs (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [Rubi.rubi01_02_01_07Version4_16Rule027QuadraticOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate])
  simp [Condition.Holds, Defined, eval, FieldInterpretation.real] at hc0
  have hc1 := hcs (.ne (.app2 .add (.pow (.var "e") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "d")) (.var "f"))) (.int 0)) (by simp [Rubi.rubi01_02_01_07Version4_16Rule027QuadraticOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate])
  simp [Condition.Holds, Defined, eval, FieldInterpretation.real] at hc1
  have hc2 := hcs (.ne (.var "c") (.int 0)) (by simp [Rubi.rubi01_02_01_07Version4_16Rule027QuadraticOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate])
  simp [Condition.Holds, Defined, eval] at hc2
  have h0 := hF.self_of_nhds
  simp [Rubi.rubi01_02_01_07Version4_16Rule027QuadraticOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate, Defined, eval, FieldInterpretation.real] at h0
  repeat' casesm* _ ∧ _
  have hp2 : 0 < env "d" + env "e" * t + env "f" * t^2 := by grind
  have hs2 := (Real.sqrt_pos.mpr hp2).ne'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp [Rubi.rubi01_02_01_07Version4_16Rule027QuadraticOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate, IsDifferentiable, DerivativeLaws.real, Expr.varList, Defined, eval, FieldInterpretation.real]
  all_goals first | tauto | grind (splits := 0) (ematch := 0)

theorem _root_.OSR.Rubi.rubi01_02_01_07Version4_16Rule028QuadraticBinomialOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate_holds_real_integer_exponents_second_proof : Rubi.rubi01_02_01_07Version4_16Rule028QuadraticBinomialOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" Rubi.rubi01_02_01_07Version4_16Rule028QuadraticBinomialOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate.conditions Rubi.rubi01_02_01_07Version4_16Rule028QuadraticBinomialOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate.body Rubi.rubi01_02_01_07Version4_16Rule028QuadraticBinomialOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate.result Rubi.rubi01_02_01_07Version4_16Rule028QuadraticBinomialOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate.integrals
  refine SymbolicDerivative.two_integral_expansion_holds_of_pointwise_eq DerivativeLaws.real _ ((Rubi.rubi01_02_01_07Version4_16Rule028QuadraticBinomialOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate.integrals[0]!).2) ((Rubi.rubi01_02_01_07Version4_16Rule028QuadraticBinomialOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate.integrals[1]!).2) (.app2 .mul (.var "C") (.pow (.var "c") (.int (-1)))) (.app2 .mul (.int 1) (.pow (.var "c") (.int (-1)))) (by decide) (by decide) ?_
  intro env hcs t hF
  have hc0 := hcs (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [Rubi.rubi01_02_01_07Version4_16Rule028QuadraticBinomialOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate])
  simp [Condition.Holds, Defined, eval, FieldInterpretation.real] at hc0
  have hc1 := hcs (.ne (.app2 .add (.pow (.var "e") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "d")) (.var "f"))) (.int 0)) (by simp [Rubi.rubi01_02_01_07Version4_16Rule028QuadraticBinomialOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate])
  simp [Condition.Holds, Defined, eval, FieldInterpretation.real] at hc1
  have hc2 := hcs (.ne (.var "c") (.int 0)) (by simp [Rubi.rubi01_02_01_07Version4_16Rule028QuadraticBinomialOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate])
  simp [Condition.Holds, Defined, eval] at hc2
  have h0 := hF.self_of_nhds
  simp [Rubi.rubi01_02_01_07Version4_16Rule028QuadraticBinomialOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate, Defined, eval, FieldInterpretation.real] at h0
  repeat' casesm* _ ∧ _
  have hp2 : 0 < env "d" + env "e" * t + env "f" * t^2 := by grind
  have hs2 := (Real.sqrt_pos.mpr hp2).ne'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp [Rubi.rubi01_02_01_07Version4_16Rule028QuadraticBinomialOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate, IsDifferentiable, DerivativeLaws.real, Expr.varList, Defined, eval, FieldInterpretation.real]
  all_goals first | tauto | grind (splits := 0) (ematch := 0)

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem _root_.OSR.Rubi.rubi01_02_01_02Rule001LinearPowerTimesQuadraticPowerRewriting_applies_somewhere_in_every_field_with_nonzero_integrand [CharZero K] (I : FieldInterpretation K) : RuleAppliesAtOneWithNonzeroIntegrand I Rubi.rubi01_02_01_02Rule001LinearPowerTimesQuadraticPowerRewriting := by
  let sample := fun s:String => if s="b" then 2 else (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.rubi01_02_01_02Rule001LinearPowerTimesQuadraticPowerRewriting,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some]
  ·
    filter_upwards with z
    projectNum [Rubi.rubi01_02_01_02Rule001LinearPowerTimesQuadraticPowerRewriting,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some] at *
  · projectNum [Rubi.rubi01_02_01_02Rule001LinearPowerTimesQuadraticPowerRewriting,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some]

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

theorem _root_.OSR.Rubi.rubi01_02_01_02Rule001LinearPowerTimesQuadraticPowerRewriting_applies_somewhere_real_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_02_01_02Rule001LinearPowerTimesQuadraticPowerRewriting := Rubi.rubi01_02_01_02Rule001LinearPowerTimesQuadraticPowerRewriting_applies_somewhere_in_every_field_with_nonzero_integrand _

theorem _root_.OSR.Rubi.rubi01_02_01_02Rule001LinearPowerTimesQuadraticPowerRewriting_applies_somewhere_complex_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.complex Rubi.rubi01_02_01_02Rule001LinearPowerTimesQuadraticPowerRewriting := Rubi.rubi01_02_01_02Rule001LinearPowerTimesQuadraticPowerRewriting_applies_somewhere_in_every_field_with_nonzero_integrand _

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem _root_.OSR.Rubi.rubi01_02_01_02Rule001LinearPowerTimesQuadraticPowerRewritingNondegenerate_applies_somewhere_in_every_field_with_nonzero_integrand [CharZero K] (I : FieldInterpretation K) : RuleAppliesAtOneWithNonzeroIntegrand I Rubi.rubi01_02_01_02Rule001LinearPowerTimesQuadraticPowerRewritingNondegenerate := by
  let sample := fun s:String => if s="b" then 2 else (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.rubi01_02_01_02Rule001LinearPowerTimesQuadraticPowerRewritingNondegenerate,Rubi.rubi01_02_01_02Rule001LinearPowerTimesQuadraticPowerRewriting,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some]
  ·
    filter_upwards with z
    projectNum [Rubi.rubi01_02_01_02Rule001LinearPowerTimesQuadraticPowerRewritingNondegenerate,Rubi.rubi01_02_01_02Rule001LinearPowerTimesQuadraticPowerRewriting,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some] at *
  · projectNum [Rubi.rubi01_02_01_02Rule001LinearPowerTimesQuadraticPowerRewritingNondegenerate,Rubi.rubi01_02_01_02Rule001LinearPowerTimesQuadraticPowerRewriting,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some]

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

theorem _root_.OSR.Rubi.rubi01_02_01_02Rule001LinearPowerTimesQuadraticPowerRewritingNondegenerate_applies_somewhere_real_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_02_01_02Rule001LinearPowerTimesQuadraticPowerRewritingNondegenerate := Rubi.rubi01_02_01_02Rule001LinearPowerTimesQuadraticPowerRewritingNondegenerate_applies_somewhere_in_every_field_with_nonzero_integrand _

theorem _root_.OSR.Rubi.rubi01_02_01_02Rule001LinearPowerTimesQuadraticPowerRewritingNondegenerate_applies_somewhere_complex_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.complex Rubi.rubi01_02_01_02Rule001LinearPowerTimesQuadraticPowerRewritingNondegenerate := Rubi.rubi01_02_01_02Rule001LinearPowerTimesQuadraticPowerRewritingNondegenerate_applies_somewhere_in_every_field_with_nonzero_integrand _

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem _root_.OSR.Rubi.rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewriting_applies_somewhere_in_every_field_with_nonzero_integrand [CharZero K] (I : FieldInterpretation K) : RuleAppliesAtOneWithNonzeroIntegrand I Rubi.rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewriting := by
  let sample := fun s:String => if s="b" then 2 else (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewriting,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some]
  ·
    filter_upwards with z
    projectNum [Rubi.rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewriting,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some] at *
  · projectNum [Rubi.rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewriting,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some]

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

theorem _root_.OSR.Rubi.rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewriting_applies_somewhere_real_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewriting := Rubi.rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewriting_applies_somewhere_in_every_field_with_nonzero_integrand _

theorem _root_.OSR.Rubi.rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewriting_applies_somewhere_complex_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.complex Rubi.rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewriting := Rubi.rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewriting_applies_somewhere_in_every_field_with_nonzero_integrand _

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem _root_.OSR.Rubi.rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewritingNondegenerate_applies_somewhere_in_every_field_with_nonzero_integrand [CharZero K] (I : FieldInterpretation K) : RuleAppliesAtOneWithNonzeroIntegrand I Rubi.rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewritingNondegenerate := by
  let sample := fun s:String => if s="b" then 2 else (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewritingNondegenerate,Rubi.rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewriting,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some]
  ·
    filter_upwards with z
    projectNum [Rubi.rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewritingNondegenerate,Rubi.rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewriting,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some] at *
  · projectNum [Rubi.rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewritingNondegenerate,Rubi.rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewriting,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some]

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

theorem _root_.OSR.Rubi.rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewritingNondegenerate_applies_somewhere_real_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewritingNondegenerate := Rubi.rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewritingNondegenerate_applies_somewhere_in_every_field_with_nonzero_integrand _

theorem _root_.OSR.Rubi.rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewritingNondegenerate_applies_somewhere_complex_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.complex Rubi.rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewritingNondegenerate := Rubi.rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewritingNondegenerate_applies_somewhere_in_every_field_with_nonzero_integrand _

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem _root_.OSR.Rubi.rubi01_02_01_04Rule001TwoQuadraticPowersRewriting_applies_somewhere_in_every_field_with_nonzero_integrand [CharZero K] (I : FieldInterpretation K) : RuleAppliesAtOneWithNonzeroIntegrand I Rubi.rubi01_02_01_04Rule001TwoQuadraticPowersRewriting := by
  let sample := fun s:String => if s="b" then 2 else (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.rubi01_02_01_04Rule001TwoQuadraticPowersRewriting,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some]
  ·
    filter_upwards with z
    projectNum [Rubi.rubi01_02_01_04Rule001TwoQuadraticPowersRewriting,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some] at *
  · projectNum [Rubi.rubi01_02_01_04Rule001TwoQuadraticPowersRewriting,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some]

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

theorem _root_.OSR.Rubi.rubi01_02_01_04Rule001TwoQuadraticPowersRewriting_applies_somewhere_real_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_02_01_04Rule001TwoQuadraticPowersRewriting := Rubi.rubi01_02_01_04Rule001TwoQuadraticPowersRewriting_applies_somewhere_in_every_field_with_nonzero_integrand _

theorem _root_.OSR.Rubi.rubi01_02_01_04Rule001TwoQuadraticPowersRewriting_applies_somewhere_complex_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.complex Rubi.rubi01_02_01_04Rule001TwoQuadraticPowersRewriting := Rubi.rubi01_02_01_04Rule001TwoQuadraticPowersRewriting_applies_somewhere_in_every_field_with_nonzero_integrand _

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem _root_.OSR.Rubi.rubi01_02_01_04Rule001TwoQuadraticPowersRewritingNondegenerate_applies_somewhere_in_every_field_with_nonzero_integrand [CharZero K] (I : FieldInterpretation K) : RuleAppliesAtOneWithNonzeroIntegrand I Rubi.rubi01_02_01_04Rule001TwoQuadraticPowersRewritingNondegenerate := by
  let sample := fun s:String => if s="b" then 2 else (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.rubi01_02_01_04Rule001TwoQuadraticPowersRewritingNondegenerate,Rubi.rubi01_02_01_04Rule001TwoQuadraticPowersRewriting,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some]
  ·
    filter_upwards with z
    projectNum [Rubi.rubi01_02_01_04Rule001TwoQuadraticPowersRewritingNondegenerate,Rubi.rubi01_02_01_04Rule001TwoQuadraticPowersRewriting,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some] at *
  · projectNum [Rubi.rubi01_02_01_04Rule001TwoQuadraticPowersRewritingNondegenerate,Rubi.rubi01_02_01_04Rule001TwoQuadraticPowersRewriting,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some]

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

theorem _root_.OSR.Rubi.rubi01_02_01_04Rule001TwoQuadraticPowersRewritingNondegenerate_applies_somewhere_real_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_02_01_04Rule001TwoQuadraticPowersRewritingNondegenerate := Rubi.rubi01_02_01_04Rule001TwoQuadraticPowersRewritingNondegenerate_applies_somewhere_in_every_field_with_nonzero_integrand _

theorem _root_.OSR.Rubi.rubi01_02_01_04Rule001TwoQuadraticPowersRewritingNondegenerate_applies_somewhere_complex_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.complex Rubi.rubi01_02_01_04Rule001TwoQuadraticPowersRewritingNondegenerate := Rubi.rubi01_02_01_04Rule001TwoQuadraticPowersRewritingNondegenerate_applies_somewhere_in_every_field_with_nonzero_integrand _

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem _root_.OSR.Rubi.rubi01_02_01_05Rule003LinearPowerTimesTwoQuadraticPowersRewriting_applies_somewhere_in_every_field_with_nonzero_integrand [CharZero K] (I : FieldInterpretation K) : RuleAppliesAtOneWithNonzeroIntegrand I Rubi.rubi01_02_01_05Rule003LinearPowerTimesTwoQuadraticPowersRewriting := by
  let sample := fun s:String => if s="b" then 2 else (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.rubi01_02_01_05Rule003LinearPowerTimesTwoQuadraticPowersRewriting,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some]
  ·
    filter_upwards with z
    projectNum [Rubi.rubi01_02_01_05Rule003LinearPowerTimesTwoQuadraticPowersRewriting,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some] at *
  · projectNum [Rubi.rubi01_02_01_05Rule003LinearPowerTimesTwoQuadraticPowersRewriting,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some]

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

theorem _root_.OSR.Rubi.rubi01_02_01_05Rule003LinearPowerTimesTwoQuadraticPowersRewriting_applies_somewhere_real_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_02_01_05Rule003LinearPowerTimesTwoQuadraticPowersRewriting := Rubi.rubi01_02_01_05Rule003LinearPowerTimesTwoQuadraticPowersRewriting_applies_somewhere_in_every_field_with_nonzero_integrand _

theorem _root_.OSR.Rubi.rubi01_02_01_05Rule003LinearPowerTimesTwoQuadraticPowersRewriting_applies_somewhere_complex_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.complex Rubi.rubi01_02_01_05Rule003LinearPowerTimesTwoQuadraticPowersRewriting := Rubi.rubi01_02_01_05Rule003LinearPowerTimesTwoQuadraticPowersRewriting_applies_somewhere_in_every_field_with_nonzero_integrand _

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem _root_.OSR.Rubi.rubi01_02_01_05Rule003LinearPowerTimesTwoQuadraticPowersRewritingNondegenerate_applies_somewhere_in_every_field_with_nonzero_integrand [CharZero K] (I : FieldInterpretation K) : RuleAppliesAtOneWithNonzeroIntegrand I Rubi.rubi01_02_01_05Rule003LinearPowerTimesTwoQuadraticPowersRewritingNondegenerate := by
  let sample := fun s:String => if s="b" then 2 else (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.rubi01_02_01_05Rule003LinearPowerTimesTwoQuadraticPowersRewritingNondegenerate,Rubi.rubi01_02_01_05Rule003LinearPowerTimesTwoQuadraticPowersRewriting,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some]
  ·
    filter_upwards with z
    projectNum [Rubi.rubi01_02_01_05Rule003LinearPowerTimesTwoQuadraticPowersRewritingNondegenerate,Rubi.rubi01_02_01_05Rule003LinearPowerTimesTwoQuadraticPowersRewriting,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some] at *
  · projectNum [Rubi.rubi01_02_01_05Rule003LinearPowerTimesTwoQuadraticPowersRewritingNondegenerate,Rubi.rubi01_02_01_05Rule003LinearPowerTimesTwoQuadraticPowersRewriting,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some]

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

theorem _root_.OSR.Rubi.rubi01_02_01_05Rule003LinearPowerTimesTwoQuadraticPowersRewritingNondegenerate_applies_somewhere_real_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_02_01_05Rule003LinearPowerTimesTwoQuadraticPowersRewritingNondegenerate := Rubi.rubi01_02_01_05Rule003LinearPowerTimesTwoQuadraticPowersRewritingNondegenerate_applies_somewhere_in_every_field_with_nonzero_integrand _

theorem _root_.OSR.Rubi.rubi01_02_01_05Rule003LinearPowerTimesTwoQuadraticPowersRewritingNondegenerate_applies_somewhere_complex_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.complex Rubi.rubi01_02_01_05Rule003LinearPowerTimesTwoQuadraticPowersRewritingNondegenerate := Rubi.rubi01_02_01_05Rule003LinearPowerTimesTwoQuadraticPowersRewritingNondegenerate_applies_somewhere_in_every_field_with_nonzero_integrand _

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem _root_.OSR.Rubi.rubi01_02_01_05Rule004LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewriting_applies_somewhere_in_every_field_with_nonzero_integrand [CharZero K] (I : FieldInterpretation K) : RuleAppliesAtOneWithNonzeroIntegrand I Rubi.rubi01_02_01_05Rule004LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewriting := by
  let sample := fun s:String => if s="b" then 2 else (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.rubi01_02_01_05Rule004LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewriting,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some]
  ·
    filter_upwards with z
    projectNum [Rubi.rubi01_02_01_05Rule004LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewriting,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some] at *
  · projectNum [Rubi.rubi01_02_01_05Rule004LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewriting,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some]

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

theorem _root_.OSR.Rubi.rubi01_02_01_05Rule004LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewriting_applies_somewhere_real_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_02_01_05Rule004LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewriting := Rubi.rubi01_02_01_05Rule004LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewriting_applies_somewhere_in_every_field_with_nonzero_integrand _

theorem _root_.OSR.Rubi.rubi01_02_01_05Rule004LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewriting_applies_somewhere_complex_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.complex Rubi.rubi01_02_01_05Rule004LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewriting := Rubi.rubi01_02_01_05Rule004LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewriting_applies_somewhere_in_every_field_with_nonzero_integrand _

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem _root_.OSR.Rubi.rubi01_02_01_05Rule004LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate_applies_somewhere_in_every_field_with_nonzero_integrand [CharZero K] (I : FieldInterpretation K) : RuleAppliesAtOneWithNonzeroIntegrand I Rubi.rubi01_02_01_05Rule004LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate := by
  let sample := fun s:String => if s="b" then 2 else (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.rubi01_02_01_05Rule004LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate,Rubi.rubi01_02_01_05Rule004LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewriting,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some]
  ·
    filter_upwards with z
    projectNum [Rubi.rubi01_02_01_05Rule004LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate,Rubi.rubi01_02_01_05Rule004LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewriting,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some] at *
  · projectNum [Rubi.rubi01_02_01_05Rule004LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate,Rubi.rubi01_02_01_05Rule004LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewriting,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some]

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

theorem _root_.OSR.Rubi.rubi01_02_01_05Rule004LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate_applies_somewhere_real_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_02_01_05Rule004LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate := Rubi.rubi01_02_01_05Rule004LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate_applies_somewhere_in_every_field_with_nonzero_integrand _

theorem _root_.OSR.Rubi.rubi01_02_01_05Rule004LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate_applies_somewhere_complex_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.complex Rubi.rubi01_02_01_05Rule004LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate := Rubi.rubi01_02_01_05Rule004LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate_applies_somewhere_in_every_field_with_nonzero_integrand _

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem _root_.OSR.Rubi.rubi01_02_03_03Rule064TwoBinomialPowersTimesTrinomialPowerRewriting_applies_somewhere_real_with_nonzero_integrand_at_sample  : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_02_03_03Rule064TwoBinomialPowersTimesTrinomialPowerRewriting := by
  let sample := fun s:String => if s="e1" ∨ s="e2" ∨ s="n" ∨ s="n2" ∨ s="non2" then 0 else (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.rubi01_02_03_03Rule064TwoBinomialPowersTimesTrinomialPowerRewriting,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [Rubi.rubi01_02_03_03Rule064TwoBinomialPowersTimesTrinomialPowerRewriting,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero'] at *
  · projectNum [Rubi.rubi01_02_03_03Rule064TwoBinomialPowersTimesTrinomialPowerRewriting,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

theorem _root_.OSR.Rubi.rubi01_02_03_03Rule064TwoBinomialPowersTimesTrinomialPowerRewriting_applies_somewhere_real_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_02_03_03Rule064TwoBinomialPowersTimesTrinomialPowerRewriting := Rubi.rubi01_02_03_03Rule064TwoBinomialPowersTimesTrinomialPowerRewriting_applies_somewhere_real_with_nonzero_integrand_at_sample

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem _root_.OSR.Rubi.rubi01_02_03_04Rule115XPowerTimesTwoBinomialPowersTimesTrinomialPowerRewriting_applies_somewhere_real_with_nonzero_integrand_at_sample  : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_02_03_04Rule115XPowerTimesTwoBinomialPowersTimesTrinomialPowerRewriting := by
  let sample := fun s:String => if s="e1" ∨ s="e2" ∨ s="m" ∨ s="n" ∨ s="n2" ∨ s="non2" then 0 else (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.rubi01_02_03_04Rule115XPowerTimesTwoBinomialPowersTimesTrinomialPowerRewriting,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [Rubi.rubi01_02_03_04Rule115XPowerTimesTwoBinomialPowersTimesTrinomialPowerRewriting,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero'] at *
  · projectNum [Rubi.rubi01_02_03_04Rule115XPowerTimesTwoBinomialPowersTimesTrinomialPowerRewriting,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

theorem _root_.OSR.Rubi.rubi01_02_03_04Rule115XPowerTimesTwoBinomialPowersTimesTrinomialPowerRewriting_applies_somewhere_real_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_02_03_04Rule115XPowerTimesTwoBinomialPowersTimesTrinomialPowerRewriting := Rubi.rubi01_02_03_04Rule115XPowerTimesTwoBinomialPowersTimesTrinomialPowerRewriting_applies_somewhere_real_with_nonzero_integrand_at_sample

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem _root_.OSR.Rubi.rubi01_02_01_03Rule002TwoLinearPowersTimesQuadraticPowerRewriting_applies_somewhere_real_with_nonzero_integrand_at_sample  : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_02_01_03Rule002TwoLinearPowersTimesQuadraticPowerRewriting := by
  let sample := fun s:String => if s="m" ∨ s="n" ∨ s="p" then 0 else (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.rubi01_02_01_03Rule002TwoLinearPowersTimesQuadraticPowerRewriting,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [Rubi.rubi01_02_01_03Rule002TwoLinearPowersTimesQuadraticPowerRewriting,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero'] at *
  · projectNum [Rubi.rubi01_02_01_03Rule002TwoLinearPowersTimesQuadraticPowerRewriting,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

theorem _root_.OSR.Rubi.rubi01_02_01_03Rule002TwoLinearPowersTimesQuadraticPowerRewriting_applies_somewhere_real_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_02_01_03Rule002TwoLinearPowersTimesQuadraticPowerRewriting := Rubi.rubi01_02_01_03Rule002TwoLinearPowersTimesQuadraticPowerRewriting_applies_somewhere_real_with_nonzero_integrand_at_sample

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem _root_.OSR.Rubi.rubi01_02_01_03Rule066TwoLinearPowersTimesQuadraticPowerRewriting_applies_somewhere_real_with_nonzero_integrand_at_sample  : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_02_01_03Rule066TwoLinearPowersTimesQuadraticPowerRewriting := by
  let sample := fun s:String => if s="c" then -1 else if s="a" then 3 else if s="b" then 2 else (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.rubi01_02_01_03Rule066TwoLinearPowersTimesQuadraticPowerRewriting,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [Rubi.rubi01_02_01_03Rule066TwoLinearPowersTimesQuadraticPowerRewriting,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero'] at *
  · projectNum [Rubi.rubi01_02_01_03Rule066TwoLinearPowersTimesQuadraticPowerRewriting,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

theorem _root_.OSR.Rubi.rubi01_02_01_03Rule066TwoLinearPowersTimesQuadraticPowerRewriting_applies_somewhere_real_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_02_01_03Rule066TwoLinearPowersTimesQuadraticPowerRewriting := Rubi.rubi01_02_01_03Rule066TwoLinearPowersTimesQuadraticPowerRewriting_applies_somewhere_real_with_nonzero_integrand_at_sample

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

theorem _root_.OSR.Rubi.rubi01_02_02_04Rule095XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion_applies_somewhere_real_with_nonzero_integrand_at_sample  : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_02_02_04Rule095XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion := by
  let sample := fun s:String => (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · norm_num [Rubi.rubi01_02_02_04Rule095XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    norm_num [Rubi.rubi01_02_02_04Rule095XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero'] at *
    all_goals (repeat' constructor) <;> positivity
  · norm_num [Rubi.rubi01_02_02_04Rule095XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']

theorem _root_.OSR.Rubi.rubi01_02_02_04Rule095XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion_applies_somewhere_real_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_02_02_04Rule095XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion := Rubi.rubi01_02_02_04Rule095XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion_applies_somewhere_real_with_nonzero_integrand_at_sample

theorem _root_.OSR.Rubi.rubi01_02_02_04Rule095XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionNondegenerate_applies_somewhere_real_with_nonzero_integrand_at_sample  : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_02_02_04Rule095XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionNondegenerate := by
  let sample := fun s:String => (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · norm_num [Rubi.rubi01_02_02_04Rule095XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionNondegenerate,Rubi.rubi01_02_02_04Rule095XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    norm_num [Rubi.rubi01_02_02_04Rule095XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionNondegenerate,Rubi.rubi01_02_02_04Rule095XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero'] at *
    all_goals (repeat' constructor) <;> positivity
  · norm_num [Rubi.rubi01_02_02_04Rule095XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionNondegenerate,Rubi.rubi01_02_02_04Rule095XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']

theorem _root_.OSR.Rubi.rubi01_02_02_04Rule095XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionNondegenerate_applies_somewhere_real_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_02_02_04Rule095XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionNondegenerate := Rubi.rubi01_02_02_04Rule095XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionNondegenerate_applies_somewhere_real_with_nonzero_integrand_at_sample

theorem _root_.OSR.Rubi.rubi01_02_02_04Rule095XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion_result_defined_only_if (I : FieldInterpretation K) (env : String → K) (ok : Defined I env Rubi.rubi01_02_02_04Rule095XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion.result) :
    env "e" ≠ 0 := by
  intro zero
  norm_num [Rubi.rubi01_02_02_04Rule095XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion,Defined,eval,toInt_neg_one,toInt_two,zero] at ok

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem _root_.OSR.Rubi.rubi01_02_02_03Rule062SqrtQuarticTrinomialOverQuadraticBinomialExpansion_applies_somewhere_real_with_nonzero_integrand_at_sample  : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_02_02_03Rule062SqrtQuarticTrinomialOverQuadraticBinomialExpansion := by
  let sample := fun s:String => (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.rubi01_02_02_03Rule062SqrtQuarticTrinomialOverQuadraticBinomialExpansion,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [Rubi.rubi01_02_02_03Rule062SqrtQuarticTrinomialOverQuadraticBinomialExpansion,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero'] at * ; sampleDomain
  · projectNum [Rubi.rubi01_02_02_03Rule062SqrtQuarticTrinomialOverQuadraticBinomialExpansion,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

theorem _root_.OSR.Rubi.rubi01_02_02_03Rule062SqrtQuarticTrinomialOverQuadraticBinomialExpansion_applies_somewhere_real_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_02_02_03Rule062SqrtQuarticTrinomialOverQuadraticBinomialExpansion := Rubi.rubi01_02_02_03Rule062SqrtQuarticTrinomialOverQuadraticBinomialExpansion_applies_somewhere_real_with_nonzero_integrand_at_sample

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem _root_.OSR.Rubi.rubi01_02_02_03Rule063SqrtQuarticBinomialOverQuadraticBinomialExpansion_applies_somewhere_real_with_nonzero_integrand_at_sample  : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_02_02_03Rule063SqrtQuarticBinomialOverQuadraticBinomialExpansion := by
  let sample := fun s:String => (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.rubi01_02_02_03Rule063SqrtQuarticBinomialOverQuadraticBinomialExpansion,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [Rubi.rubi01_02_02_03Rule063SqrtQuarticBinomialOverQuadraticBinomialExpansion,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero'] at * ; sampleDomain
  · projectNum [Rubi.rubi01_02_02_03Rule063SqrtQuarticBinomialOverQuadraticBinomialExpansion,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

theorem _root_.OSR.Rubi.rubi01_02_02_03Rule063SqrtQuarticBinomialOverQuadraticBinomialExpansion_applies_somewhere_real_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_02_02_03Rule063SqrtQuarticBinomialOverQuadraticBinomialExpansion := Rubi.rubi01_02_02_03Rule063SqrtQuarticBinomialOverQuadraticBinomialExpansion_applies_somewhere_real_with_nonzero_integrand_at_sample

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem _root_.OSR.Rubi.rubi01_02_01_01Rule001QuadraticPowerRewriting_applies_somewhere_in_every_field_with_nonzero_integrand [CharZero K] (I : FieldInterpretation K) : RuleAppliesAtOneWithNonzeroIntegrand I Rubi.rubi01_02_01_01Rule001QuadraticPowerRewriting := by
  let sample := fun s:String => if s="b" then 2 else (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.rubi01_02_01_01Rule001QuadraticPowerRewriting,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some]
  ·
    filter_upwards with z
    projectNum [Rubi.rubi01_02_01_01Rule001QuadraticPowerRewriting,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some] at *
  · projectNum [Rubi.rubi01_02_01_01Rule001QuadraticPowerRewriting,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some]

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

theorem _root_.OSR.Rubi.rubi01_02_01_01Rule001QuadraticPowerRewriting_applies_somewhere_real_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_02_01_01Rule001QuadraticPowerRewriting := Rubi.rubi01_02_01_01Rule001QuadraticPowerRewriting_applies_somewhere_in_every_field_with_nonzero_integrand _

theorem _root_.OSR.Rubi.rubi01_02_01_01Rule001QuadraticPowerRewriting_applies_somewhere_complex_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.complex Rubi.rubi01_02_01_01Rule001QuadraticPowerRewriting := Rubi.rubi01_02_01_01Rule001QuadraticPowerRewriting_applies_somewhere_in_every_field_with_nonzero_integrand _

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem _root_.OSR.Rubi.rubi01_02_01_01Rule001QuadraticPowerRewritingNondegenerate_applies_somewhere_in_every_field_with_nonzero_integrand [CharZero K] (I : FieldInterpretation K) : RuleAppliesAtOneWithNonzeroIntegrand I Rubi.rubi01_02_01_01Rule001QuadraticPowerRewritingNondegenerate := by
  let sample := fun s:String => if s="b" then 2 else (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.rubi01_02_01_01Rule001QuadraticPowerRewritingNondegenerate,Rubi.rubi01_02_01_01Rule001QuadraticPowerRewriting,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some]
  ·
    filter_upwards with z
    projectNum [Rubi.rubi01_02_01_01Rule001QuadraticPowerRewritingNondegenerate,Rubi.rubi01_02_01_01Rule001QuadraticPowerRewriting,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some] at *
  · projectNum [Rubi.rubi01_02_01_01Rule001QuadraticPowerRewritingNondegenerate,Rubi.rubi01_02_01_01Rule001QuadraticPowerRewriting,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some]

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

theorem _root_.OSR.Rubi.rubi01_02_01_01Rule001QuadraticPowerRewritingNondegenerate_applies_somewhere_real_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_02_01_01Rule001QuadraticPowerRewritingNondegenerate := Rubi.rubi01_02_01_01Rule001QuadraticPowerRewritingNondegenerate_applies_somewhere_in_every_field_with_nonzero_integrand _

theorem _root_.OSR.Rubi.rubi01_02_01_01Rule001QuadraticPowerRewritingNondegenerate_applies_somewhere_complex_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.complex Rubi.rubi01_02_01_01Rule001QuadraticPowerRewritingNondegenerate := Rubi.rubi01_02_01_01Rule001QuadraticPowerRewritingNondegenerate_applies_somewhere_in_every_field_with_nonzero_integrand _

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem _root_.OSR.Rubi.rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewriting_applies_somewhere_in_every_field_with_nonzero_integrand [CharZero K] (I : FieldInterpretation K) : RuleAppliesAtOneWithNonzeroIntegrand I Rubi.rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewriting := by
  let sample := fun s:String => if s="b" ∨ s="n2" then 2 else (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewriting,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some]
  ·
    filter_upwards with z
    projectNum [Rubi.rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewriting,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some] at *
  · projectNum [Rubi.rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewriting,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some]

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

theorem _root_.OSR.Rubi.rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewriting_applies_somewhere_real_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewriting := Rubi.rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewriting_applies_somewhere_in_every_field_with_nonzero_integrand _

theorem _root_.OSR.Rubi.rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewriting_applies_somewhere_complex_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.complex Rubi.rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewriting := Rubi.rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewriting_applies_somewhere_in_every_field_with_nonzero_integrand _

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem _root_.OSR.Rubi.rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewritingNondegenerate_applies_somewhere_in_every_field_with_nonzero_integrand [CharZero K] (I : FieldInterpretation K) : RuleAppliesAtOneWithNonzeroIntegrand I Rubi.rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewritingNondegenerate := by
  let sample := fun s:String => if s="b" then 2 else if s="n" ∨ s="n2" then 0 else (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewritingNondegenerate,Rubi.rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewriting,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some]
  ·
    filter_upwards with z
    projectNum [Rubi.rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewritingNondegenerate,Rubi.rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewriting,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some] at *
  · projectNum [Rubi.rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewritingNondegenerate,Rubi.rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewriting,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some]

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

theorem _root_.OSR.Rubi.rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewritingNondegenerate_applies_somewhere_real_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewritingNondegenerate := Rubi.rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewritingNondegenerate_applies_somewhere_in_every_field_with_nonzero_integrand _

theorem _root_.OSR.Rubi.rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewritingNondegenerate_applies_somewhere_complex_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.complex Rubi.rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewritingNondegenerate := Rubi.rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewritingNondegenerate_applies_somewhere_in_every_field_with_nonzero_integrand _

end

section

open OSR OSR.Calculus OSR.Toolkit

open Lean.Parser.Tactic

local syntax "project" simpArgs (location)? : tactic
macro_rules
  | `(tactic| project [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
variable {K : Type} [NontriviallyNormedField K]

theorem _root_.OSR.Rubi.rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewriting_result_defined_only_if (env : String → ℝ)
    (src : Defined FieldInterpretation.real env Rubi.rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewriting.integrals[0].2) :
    env "d"≠0 ∧ env "e"≠0 := by
  have im : intValue? (-1:ℝ)=some (-1) := (intValue?_eq_some_iff _ _).2 (by simp)
  project [Rubi.rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewriting,FieldInterpretation.real,Defined,eval,im] at src
  grind

theorem _root_.OSR.Rubi.rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewriting_result_defined_only_if (env : String → ℝ)
    (src : Defined FieldInterpretation.real env Rubi.rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewriting.integrals[0].2) :
    env "d"≠0 ∧ env "e"≠0 := by
  have im : intValue? (-1:ℝ)=some (-1) := (intValue?_eq_some_iff _ _).2 (by simp)
  project [Rubi.rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewriting,FieldInterpretation.real,Defined,eval,im] at src
  grind

theorem _root_.OSR.Rubi.rubi01_02_01_03Rule035LinearPowerTimesQuadraticPowerOverLinearRewriting_result_defined_only_if (env : String → ℝ)
    (src : Defined FieldInterpretation.real env Rubi.rubi01_02_01_03Rule035LinearPowerTimesQuadraticPowerOverLinearRewriting.integrals[0].2) :
    env "d"≠0 ∧ env "e"≠0 := by
  have im : intValue? (-1:ℝ)=some (-1) := (intValue?_eq_some_iff _ _).2 (by simp)
  project [Rubi.rubi01_02_01_03Rule035LinearPowerTimesQuadraticPowerOverLinearRewriting,FieldInterpretation.real,Defined,eval,im] at src
  grind

end

section

open OSR OSR.Calculus OSR.Toolkit

open Lean.Parser.Tactic

variable {K : Type} [NontriviallyNormedField K]

open Filter Topology

theorem _root_.OSR.Rubi.rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingNondegenerate_weightedReductionHoldsWithVaryingParameters : WeightedReductionHoldsWithVaryingParameters Rubi.rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingNondegenerate := weightedReductionHoldsWithVaryingParameters_of_weightedRecurrenceStep Rubi.rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingNondegenerate Rubi.rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingNondegenerate_weightedRecurrenceStep_real

theorem _root_.OSR.Rubi.rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewritingNondegenerate_weightedReductionHoldsWithVaryingParameters : WeightedReductionHoldsWithVaryingParameters Rubi.rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewritingNondegenerate := weightedReductionHoldsWithVaryingParameters_of_weightedRecurrenceStep Rubi.rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewritingNondegenerate Rubi.rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewritingNondegenerate_weightedRecurrenceStep_real

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem _root_.OSR.Rubi.rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewriting_applies_somewhere_real_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewriting := by
  let sample := fun s:String => if s="n2" ∨ s="d" then 2 else if s="c" then -1 else if s="a" then 6 else (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewriting,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four]
  · filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [Rubi.rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewriting,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four]
  · projectNum [Rubi.rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewriting,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four]

theorem _root_.OSR.Rubi.rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingNondegenerate_applies_somewhere_real_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingNondegenerate := by
  let sample := fun s:String => if s="n2" then 2 else if s="d" then 2 else if s="c" then -1 else if s="b" then 0 else if s="a" then 4 else (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingNondegenerate,Rubi.rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewriting,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four]
  · filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [Rubi.rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingNondegenerate,Rubi.rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewriting,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four]
  · projectNum [Rubi.rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingNondegenerate,Rubi.rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewriting,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four]

theorem _root_.OSR.Rubi.rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewriting_applies_somewhere_real_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewriting := by
  let sample := fun s:String => if s="n2" then 2 else if s="d" then 2 else if s="c" then -1 else if s="b" then 0 else if s="a" then 4 else (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewriting,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four]
  · filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [Rubi.rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewriting,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four]
  · projectNum [Rubi.rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewriting,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four]

theorem _root_.OSR.Rubi.rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewritingNondegenerate_applies_somewhere_real_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewritingNondegenerate := by
  let sample := fun s:String => if s="n2" then 2 else if s="d" then 2 else if s="c" then -1 else if s="b" then 0 else if s="a" then 4 else (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewritingNondegenerate,Rubi.rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewriting,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four]
  · filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [Rubi.rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewritingNondegenerate,Rubi.rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewriting,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four]
  · projectNum [Rubi.rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewritingNondegenerate,Rubi.rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewriting,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four]

theorem _root_.OSR.Rubi.rubi01_02_01_03Rule035LinearPowerTimesQuadraticPowerOverLinearRewriting_applies_somewhere_real_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_02_01_03Rule035LinearPowerTimesQuadraticPowerOverLinearRewriting := by
  let sample := fun s:String => if s="n2" ∨ s="d" then 2 else if s="c" then -1 else if s="a" then 6 else (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.rubi01_02_01_03Rule035LinearPowerTimesQuadraticPowerOverLinearRewriting,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four]
  · filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [Rubi.rubi01_02_01_03Rule035LinearPowerTimesQuadraticPowerOverLinearRewriting,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four]; positivity
  · projectNum [Rubi.rubi01_02_01_03Rule035LinearPowerTimesQuadraticPowerOverLinearRewriting,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four]

end

section

open OSR OSR.Calculus OSR.Toolkit OSR.SymbolicDerivative Filter Topology

attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_neg_one_eq_add_neg_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_intCast
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two_add_neg_one

set_option maxHeartbeats 1800000 in
theorem _root_.OSR.Rubi.rubi01_02_01_03Version4_16Rule032LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate_holds_real_integer_exponents_second_proof : Rubi.rubi01_02_01_03Version4_16Rule032LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" Rubi.rubi01_02_01_03Version4_16Rule032LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate.conditions Rubi.rubi01_02_01_03Version4_16Rule032LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate.body Rubi.rubi01_02_01_03Version4_16Rule032LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate.result Rubi.rubi01_02_01_03Version4_16Rule032LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate.integrals
  refine reductionHolds_of_derivative_add_mul_pointwise DerivativeLaws.real _ (.app2 .mul (.app2 .mul (.app2 .mul (.var "g") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2))) (.int (-1)))) (Rubi.rubi01_02_01_03Version4_16Rule032LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate.integrals.head!.2) (.app2 .mul (.app2 .add (.app2 .mul (.var "m") (.app2 .add (.app2 .mul (.var "g") (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e")))) (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.var "f")))) (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.var "p") (.int 1))) (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "g"))))) (.pow (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2))) (.int (-1)))) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : intValue? (env "m") with _ | km
  · have ht := hF.self_of_nhds
    simp [Rubi.rubi01_02_01_03Version4_16Rule032LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate, Defined, eval, FieldInterpretation.real, hm] at ht
  have hmcast : env "m" = (km : ℝ) := (intValue?_eq_some_iff _ _).1 hm
  rcases hp : intValue? (env "p") with _ | kp
  · have ht := hF.self_of_nhds
    simp [Rubi.rubi01_02_01_03Version4_16Rule032LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate, Defined, eval, FieldInterpretation.real, hp] at ht
  have hpcast : env "p" = (kp : ℝ) := (intValue?_eq_some_iff _ _).1 hp
  have hc0 := hcs (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [Rubi.rubi01_02_01_03Version4_16Rule032LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate])
  simp [Condition.Holds, Defined, eval, FieldInterpretation.real] at hc0
  have hc1 := hcs (.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [Rubi.rubi01_02_01_03Version4_16Rule032LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate])
  simp [Condition.Holds, Defined, eval, FieldInterpretation.real] at hc1
  have hc2 := hcs (.ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2)) (.int 0)) (by simp [Rubi.rubi01_02_01_03Version4_16Rule032LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate])
  simp [Condition.Holds, Defined, eval, hmcast, hpcast] at hc2
  have hc4 := hcs (.ne (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2))) (.int 0)) (by simp [Rubi.rubi01_02_01_03Version4_16Rule032LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate])
  simp [Condition.Holds, Defined, eval, hmcast, hpcast] at hc4
  have hc5 := hcs (.ne (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2))) (.int 0)) (by simp [Rubi.rubi01_02_01_03Version4_16Rule032LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate])
  simp [Condition.Holds, Defined, eval, hmcast, hpcast] at hc5
  have ht := hF.self_of_nhds
  simp [Rubi.rubi01_02_01_03Version4_16Rule032LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate, Defined, eval, FieldInterpretation.real, hmcast, hpcast, intValue?_eq_some_iff] at ht
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp [Rubi.rubi01_02_01_03Version4_16Rule032LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, DerivativeLaws.real, FieldInterpretation.real, Expr.varList, hmcast, hpcast, intValue?_eq_some_iff]
  all_goals try solve | tauto | grind (splits := 4) (ematch := 0)
  have hPshift := real_zpow_add_one_of_neg_imp_ne_zero (x := env "a" + env "b" * t + env "c" * t^2) (m := kp) (by assumption)
  have hfactor : (env "e")^2 * (env "a" + env "b" * t + env "c" * t^2) = (env "d" + env "e" * t) * (env "e"*env "c"*t + env "e"*env "b" - env "c"*env "d") := by
    linear_combination hc1
  rw [hPshift]
  by_cases hx : env "d" + env "e" * t = 0
  · have hZ : env "a" + env "b" * t + env "c" * t^2 = 0 := by
      rw [hx, zero_mul] at hfactor
      rcases mul_eq_zero.mp hfactor with he | h
      · have : env "e" = 0 := by simpa using he
        contradiction
      · exact h
    by_cases hm0 : km = 0 <;> by_cases hp0 : kp = 0
    all_goals simp [hx, hZ, hm0, hp0, zero_zpow_eq]
    field_simp [*]
    ring1
  · rw [zpow_add₀ hx, zpow_neg_one]
    generalize (env "d" + env "e" * t) ^ km = P
    generalize (env "a" + env "b" * t + env "c" * t^2) ^ kp = Q
    field_simp (disch := first | positivity | assumption | grind (ematch := 0))
    grind (splits := 0)

end

section

open OSR OSR.Calculus OSR.Toolkit OSR.SymbolicDerivative Filter Topology

attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_intCast
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two_add_neg_one

end

end OSR.Toolkit
