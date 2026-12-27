module

public import OSR.Rubi.Chapter01.Section01_02_01_01.ProofsRules001To025AndVersion4_16Rules003To005OfQuadraticPower
public import OSR.Rubi.Chapter01.Section01_02_01_02.ProofsRules001To025AndVersion4_16Rule067OfLinearPowerAndQuadraticPower
public import OSR.Rubi.Chapter01.Section01_02_01_02.ProofsVersion4_16Rules028To048OfLinearPowerAndQuadraticBinomialPowerByRewriting
public import OSR.Rubi.Chapter01.Section01_02_01_02.ProofsVersion4_16Rules057To067OfLinearPower
public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedRules044To076WithPowersOfLinearAndQuadratic
public import OSRTest.Witnesses.Applies
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.Decide
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers

@[expose] public section
noncomputable section

/-! # Checks of rules (trinomial products, sections 1.2.1.1 and 1.2.1.2): sample points where a rule applies, conditions that cannot be dropped, and refuted or superseded variants. The rule proofs do not import this module. -/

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

end OSR.Toolkit
