module

public import OSR.Rubi.Chapter04.Section04_01_05.StatedRules001To043
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.Provenance
public import OSR.Toolkit.Sine
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.IntegrationFindings
import OSR.Toolkit.General
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.LogarithmProducts
import OSR.Toolkit.Tangent
import OSR.Toolkit.TrigReduction
import OSR.Toolkit.Trigonometric
import OSR.Toolkit.TrigonometricValues
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.5: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_nine _root_.OSR.Toolkit.intValue_complex_eight _root_.OSR.Toolkit.intValue_complex_seven _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_five _root_.OSR.Toolkit.intValue_complex_four _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_fourteen _root_.OSR.Toolkit.intValue_complex_thirteen _root_.OSR.Toolkit.intValue_complex_twelve _root_.OSR.Toolkit.intValue_complex_eleven _root_.OSR.Toolkit.intValue_complex_ten _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_neg_nine _root_.OSR.Toolkit.intValue_complex_neg_eight _root_.OSR.Toolkit.intValue_complex_neg_seven _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_five _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_fourteen _root_.OSR.Toolkit.intValue_complex_neg_thirteen _root_.OSR.Toolkit.intValue_complex_neg_twelve _root_.OSR.Toolkit.intValue_complex_neg_eleven _root_.OSR.Toolkit.intValue_complex_neg_ten _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.complex_one_add_sinh_one_ne_zero _root_.OSR.Toolkit.complex_one_add_sin_one_ne_zero _root_.OSR.Toolkit.complex_one_add_cosh_one_ne_zero _root_.OSR.Toolkit.complex_one_add_cos_one_ne_zero
open OSR.Toolkit
open OSR OSR.Calculus Filter Topology
local macro "cnorm" r:ident e:ident : tactic =>
  `(tactic| norm_num [$r:ident,$e:ident, _root_.OSR.Condition.Holds, _root_.OSR.Defined, _root_.OSR.eval, _root_.OSR.FieldInterpretation.complex,
    assignmentWithSubstitutedIntegralValues, substitutedValueAt, assignmentWithIntegralValues, List.lookup, Complex.cot_eq_cos_div_sin,
    Complex.tan_eq_sin_div_cos] <;> try norm_num [$r:ident,$e:ident])
local macro "source_complex_near" r:ident e:ident : tactic =>
  `(tactic| first
    | (apply Eventually.of_forall; intro w; cnorm $r:ident $e:ident; done)
    | (cnorm $r:ident $e:ident
       repeat' apply Filter.Eventually.and
       all_goals first | (apply _root_.OSR.Rubi.Section06_07_08.eventually_ne_zero_of_continuousAt; fun_prop; norm_num) | filter_upwards with w; simp))

end

section
attribute [local simp] _root_.OSR.Toolkit.complex_sin_three_halves_ne_zero _root_.OSR.Toolkit.complex_sin_three_ne_zero _root_.OSR.Toolkit.complex_sin_two_ne_zero _root_.OSR.Toolkit.complex_sin_half_ne_zero _root_.OSR.Toolkit.complex_sin_one_ne_zero _root_.OSR.Toolkit.complex_log_three_ne_zero _root_.OSR.Toolkit.intValue_complex_nine _root_.OSR.Toolkit.intValue_complex_eight _root_.OSR.Toolkit.intValue_complex_seven _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_five _root_.OSR.Toolkit.intValue_complex_four _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_fourteen _root_.OSR.Toolkit.intValue_complex_thirteen _root_.OSR.Toolkit.intValue_complex_twelve _root_.OSR.Toolkit.intValue_complex_eleven _root_.OSR.Toolkit.intValue_complex_ten _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_neg_nine _root_.OSR.Toolkit.intValue_complex_neg_eight _root_.OSR.Toolkit.intValue_complex_neg_seven _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_five _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_fourteen _root_.OSR.Toolkit.intValue_complex_neg_thirteen _root_.OSR.Toolkit.intValue_complex_neg_twelve _root_.OSR.Toolkit.intValue_complex_neg_eleven _root_.OSR.Toolkit.intValue_complex_neg_ten _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.complex_cos_three_halves_ne_zero _root_.OSR.Toolkit.complex_cos_three_ne_zero _root_.OSR.Toolkit.complex_cos_two_ne_zero _root_.OSR.Toolkit.complex_cos_half_ne_zero _root_.OSR.Toolkit.complex_cos_one_ne_zero _root_.OSR.Toolkit.complex_one_add_sinh_one_ne_zero _root_.OSR.Toolkit.complex_one_add_sin_one_ne_zero _root_.OSR.Toolkit.complex_one_add_cosh_one_ne_zero _root_.OSR.Toolkit.complex_one_add_cos_one_ne_zero
open OSR OSR.Calculus Filter Topology
local macro "cnorm" r:ident e:ident : tactic =>
  `(tactic| norm_num [$r:ident,$e:ident, _root_.OSR.Condition.Holds, _root_.OSR.Defined, _root_.OSR.eval, _root_.OSR.FieldInterpretation.complex,
    assignmentWithSubstitutedIntegralValues, substitutedValueAt, assignmentWithIntegralValues, List.lookup, Complex.cot_eq_cos_div_sin,
    Complex.tan_eq_sin_div_cos] <;> try norm_num [show CalculusRule.x $r:ident = "x" from rfl, Function.update, $e:ident, Complex.tan_eq_sin_div_cos])
local macro "source_complex_near" r:ident e:ident : tactic =>
  `(tactic| first
    | (apply Eventually.of_forall; intro w; cnorm $r:ident $e:ident; done)
    | (cnorm $r:ident $e:ident
       repeat' apply And.intro
       all_goals first | (apply _root_.OSR.Rubi.Section04_03_09.eventually_ne_zero_of_continuousAt; fun_prop; norm_num) | assumption | (filter_upwards with w; simp)))

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_add_one _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_add_neg_one _root_.OSR.Toolkit.intValue_real_intCast
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜}

theorem Section04_01_05.three_integral_expansion_holds {cs : List Condition} (F H J K A B C : Expr)
    (a : "x" ∉ A.varList ∧ ∀ h ∈ Toolkit.threeIntegralNames, h ∉ A.varList)
    (b : "x" ∉ B.varList ∧ ∀ h ∈ Toolkit.threeIntegralNames, h ∉ B.varList)
    (c : "x" ∉ C.varList ∧ ∀ h ∈ Toolkit.threeIntegralNames, h ∉ C.varList)
    (step : ∀ env : String → 𝕜, (∀ g ∈ cs, g.Holds I env) → ∀ w,
      Defined I (Function.update env "x" w) F → Defined I env A ∧ Defined I env B ∧ Defined I env C ∧
        Defined I (Function.update env "x" w) H ∧ Defined I (Function.update env "x" w) J ∧ Defined I (Function.update env "x" w) K ∧
        eval I (Function.update env "x" w) F = eval I env A * eval I (Function.update env "x" w) H + eval I env B * eval I (Function.update env "x" w) J + eval I env C * eval I (Function.update env "x" w) K) :
    ReductionHolds I "x" cs F
      (Toolkit.sumExpression (Toolkit.sumExpression (Toolkit.productExpression A (.var "osrIntegral1")) (Toolkit.productExpression B (.var "osrIntegral2")))
        (Toolkit.productExpression C (.var "osrIntegral3")))
      [("osrIntegral1",H),("osrIntegral2",J),("osrIntegral3",K)] := by
  intro env guards t source
  obtain ⟨da, db, dc, _, _, _, eqn⟩ := step env guards t source.self_of_nhds
  constructor
  · intro j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl
    · exact source.mono fun w h => (step env guards w h).2.2.2.1
    · exact source.mono fun w h => (step env guards w h).2.2.2.2.1
    · exact source.mono fun w h => (step env guards w h).2.2.2.2.2.1
  · intro Φ hp
    have d1 := hp ("osrIntegral1",H) (by simp)
    have d2 := hp ("osrIntegral2",J) (by simp)
    have d3 := hp ("osrIntegral3",K) (by simp)
    constructor
    · filter_upwards with w
      change Defined I (assignmentWithIntegralValues env Toolkit.threeIntegralNames Φ "x" w) _
      simp [Toolkit.sumExpression, Toolkit.productExpression, Defined, (Toolkit.eval_assignmentWithIntegralValues_of_constant a.1 a.2 env Φ w).2,
        (Toolkit.eval_assignmentWithIntegralValues_of_constant b.1 b.2 env Φ w).2, (Toolkit.eval_assignmentWithIntegralValues_of_constant c.1 c.2 env Φ w).2, da, db, dc]
    · rw [eqn]
      have h := ((d1.const_mul (eval I env A)).add (d2.const_mul (eval I env B))).add
        (d3.const_mul (eval I env C))
      apply h.congr_of_eventuallyEq
      filter_upwards with w
      change eval I (assignmentWithIntegralValues env Toolkit.threeIntegralNames Φ "x" w) _ = _
      simp only [Toolkit.sumExpression, Toolkit.productExpression, eval, (Toolkit.eval_assignmentWithIntegralValues_of_constant a.1 a.2 env Φ w).1,
        (Toolkit.eval_assignmentWithIntegralValues_of_constant b.1 b.2 env Φ w).1, (Toolkit.eval_assignmentWithIntegralValues_of_constant c.1 c.2 env Φ w).1,
        Pi.add_apply]
      simp [Toolkit.threeIntegralNames, assignmentWithIntegralValues]

def Section04_01_05.leftOperandOrSelf : Expr → Expr | .app2 _ a _ => a | x => x

def Section04_01_05.rightOperandOrSelf : Expr → Expr | .app2 _ _ b => b | x => x

theorem Section04_01_05.sine_cosine_power_split_identity (a b co si M N Q : ℝ) (circle : si^2+co^2=1)
    (den : a^2+b^2 ≠ 0) :
    (M*co)*(N*si)*Q = b*(a^2+b^2)⁻¹*((M*co)*N*(Q*(a*co+b*si))) +
      a*(a^2+b^2)⁻¹*(M*(N*si)*(Q*(a*co+b*si))) +
      (-(a*b)*(a^2+b^2)⁻¹)*(M*N*Q) := by
  field_simp
  linear_combination -a*b*M*N*Q*circle

theorem rubi04_01_05Rule041CosPowerTimesSinPowerOverLinearInCosAndSinExpansion_holds_real_integer_exponents : rubi04_01_05Rule041CosPowerTimesSinPowerOverLinearInCosAndSinExpansion.Holds .real := by
  let R := rubi04_01_05Rule041CosPowerTimesSinPowerOverLinearInCosAndSinExpansion
  apply Section04_01_05.three_integral_expansion_holds R.body (R.integrals[0]!).2 (R.integrals[1]!).2 (R.integrals[2]!).2
    (Section04_01_05.leftOperandOrSelf (Section04_01_05.leftOperandOrSelf (Section04_01_05.leftOperandOrSelf R.result))) (Section04_01_05.leftOperandOrSelf (Section04_01_05.rightOperandOrSelf (Section04_01_05.leftOperandOrSelf R.result))) (Section04_01_05.leftOperandOrSelf (Section04_01_05.rightOperandOrSelf R.result)) (by decide) (by decide) (by decide)
  intro env guards w hw
  obtain ⟨km, hkm⟩ := (guards _ (show R.conditions[1]! ∈ R.conditions by simp [R,rubi04_01_05Rule041CosPowerTimesSinPowerOverLinearInCosAndSinExpansion])).2
  have em : env "m" = (km:ℝ) := (intValue?_eq_some_iff _ _).1 hkm
  have guardm := (guards _ (show R.conditions[2]! ∈ R.conditions by simp [R,rubi04_01_05Rule041CosPowerTimesSinPowerOverLinearInCosAndSinExpansion])).2.2
  have hm : 0 < km := by simpa [R,rubi04_01_05Rule041CosPowerTimesSinPowerOverLinearInCosAndSinExpansion,eval,FieldInterpretation.real,em] using guardm
  obtain ⟨kn, hkn⟩ := (guards _ (show R.conditions[3]! ∈ R.conditions by simp [R,rubi04_01_05Rule041CosPowerTimesSinPowerOverLinearInCosAndSinExpansion])).2
  have en : env "n" = (kn:ℝ) := (intValue?_eq_some_iff _ _).1 hkn
  have guardn := (guards _ (show R.conditions[4]! ∈ R.conditions by simp [R,rubi04_01_05Rule041CosPowerTimesSinPowerOverLinearInCosAndSinExpansion])).2.2
  have hn : 0 < kn := by simpa [R,rubi04_01_05Rule041CosPowerTimesSinPowerOverLinearInCosAndSinExpansion,eval,FieldInterpretation.real,en] using guardn
  have hd := (guards _ (show R.conditions[0]! ∈ R.conditions by simp [R,rubi04_01_05Rule041CosPowerTimesSinPowerOverLinearInCosAndSinExpansion])).2.2
  norm_num [R,rubi04_01_05Rule041CosPowerTimesSinPowerOverLinearInCosAndSinExpansion,eval,FieldInterpretation.real] at hd
  have hm0 : ¬km < 0 := by omega
  have hn0 : ¬kn < 0 := by omega
  have hm1 : ¬km-1 < 0 := by omega
  have hn1 : ¬kn-1 < 0 := by omega
  norm_num [R,rubi04_01_05Rule041CosPowerTimesSinPowerOverLinearInCosAndSinExpansion,Section04_01_05.leftOperandOrSelf,Section04_01_05.rightOperandOrSelf,Defined,eval,FieldInterpretation.real,em,en,hm0,hn0,hm1,hn1] at hw ⊢
  have nz : (env "a" * (Real.cos (env "c" + env "d" * w)) + env "b" * (Real.sin (env "c" + env "d" * w))) ≠ 0 := by tauto
  have eq := Section04_01_05.sine_cosine_power_split_identity (env "a") (env "b") (Real.cos (env "c" + env "d" * w)) (Real.sin (env "c" + env "d" * w)) ((Real.cos (env "c" + env "d" * w))^(km-1)) ((Real.sin (env "c" + env "d" * w))^(kn-1)) ((env "a" * (Real.cos (env "c" + env "d" * w)) + env "b" * (Real.sin (env "c" + env "d" * w)))⁻¹) (Real.sin_sq_add_cos_sq _) hd
  rw [← Toolkit.zpow_eq_zpow_sub_one_mul _ _ hm, ← Toolkit.zpow_eq_zpow_sub_one_mul _ _ hn] at eq
  simp only [inv_mul_cancel₀ nz, mul_one] at eq
  (repeat' apply And.intro) <;> first | assumption | (convert eq using 1; ring)

theorem rubi04_01_05Rule043CosPowerTimesSinPowerTimesPowerOfLinearInCosAndSinExpansion_holds_real_integer_exponents : rubi04_01_05Rule043CosPowerTimesSinPowerTimesPowerOfLinearInCosAndSinExpansion.Holds .real := by
  let R := rubi04_01_05Rule043CosPowerTimesSinPowerTimesPowerOfLinearInCosAndSinExpansion
  apply Section04_01_05.three_integral_expansion_holds R.body (R.integrals[0]!).2 (R.integrals[1]!).2 (R.integrals[2]!).2
    (Section04_01_05.leftOperandOrSelf (Section04_01_05.leftOperandOrSelf (Section04_01_05.leftOperandOrSelf R.result))) (Section04_01_05.leftOperandOrSelf (Section04_01_05.rightOperandOrSelf (Section04_01_05.leftOperandOrSelf R.result))) (Section04_01_05.leftOperandOrSelf (Section04_01_05.rightOperandOrSelf R.result)) (by decide) (by decide) (by decide)
  intro env guards w hw
  obtain ⟨km, hkm⟩ := (guards _ (show R.conditions[1]! ∈ R.conditions by simp [R,rubi04_01_05Rule043CosPowerTimesSinPowerTimesPowerOfLinearInCosAndSinExpansion])).2
  have em : env "m" = (km:ℝ) := (intValue?_eq_some_iff _ _).1 hkm
  have guardm := (guards _ (show R.conditions[2]! ∈ R.conditions by simp [R,rubi04_01_05Rule043CosPowerTimesSinPowerTimesPowerOfLinearInCosAndSinExpansion])).2.2
  have hm : 0 < km := by simpa [R,rubi04_01_05Rule043CosPowerTimesSinPowerTimesPowerOfLinearInCosAndSinExpansion,eval,FieldInterpretation.real,em] using guardm
  obtain ⟨kn, hkn⟩ := (guards _ (show R.conditions[3]! ∈ R.conditions by simp [R,rubi04_01_05Rule043CosPowerTimesSinPowerTimesPowerOfLinearInCosAndSinExpansion])).2
  have en : env "n" = (kn:ℝ) := (intValue?_eq_some_iff _ _).1 hkn
  have guardn := (guards _ (show R.conditions[4]! ∈ R.conditions by simp [R,rubi04_01_05Rule043CosPowerTimesSinPowerTimesPowerOfLinearInCosAndSinExpansion])).2.2
  have hn : 0 < kn := by simpa [R,rubi04_01_05Rule043CosPowerTimesSinPowerTimesPowerOfLinearInCosAndSinExpansion,eval,FieldInterpretation.real,en] using guardn
  obtain ⟨kp, hkp⟩ := (guards _ (show R.conditions[5]! ∈ R.conditions by simp [R,rubi04_01_05Rule043CosPowerTimesSinPowerTimesPowerOfLinearInCosAndSinExpansion])).2
  have ep : env "p" = (kp:ℝ) := (intValue?_eq_some_iff _ _).1 hkp
  have guardp := (guards _ (show R.conditions[6]! ∈ R.conditions by simp [R,rubi04_01_05Rule043CosPowerTimesSinPowerTimesPowerOfLinearInCosAndSinExpansion])).2.2
  have hp : kp < 0 := by simpa [R,rubi04_01_05Rule043CosPowerTimesSinPowerTimesPowerOfLinearInCosAndSinExpansion,eval,FieldInterpretation.real,ep] using guardp
  have hd := (guards _ (show R.conditions[0]! ∈ R.conditions by simp [R,rubi04_01_05Rule043CosPowerTimesSinPowerTimesPowerOfLinearInCosAndSinExpansion])).2.2
  norm_num [R,rubi04_01_05Rule043CosPowerTimesSinPowerTimesPowerOfLinearInCosAndSinExpansion,eval,FieldInterpretation.real] at hd
  have hm0 : ¬km < 0 := by omega
  have hn0 : ¬kn < 0 := by omega
  have hm1 : ¬km-1 < 0 := by omega
  have hn1 : ¬kn-1 < 0 := by omega
  norm_num [R,rubi04_01_05Rule043CosPowerTimesSinPowerTimesPowerOfLinearInCosAndSinExpansion,Section04_01_05.leftOperandOrSelf,Section04_01_05.rightOperandOrSelf,Defined,eval,FieldInterpretation.real,em,en,ep,hm0,hn0,hm1,hn1,hp] at hw ⊢
  have nz : (env "a" * (Real.cos (env "c" + env "d" * w)) + env "b" * (Real.sin (env "c" + env "d" * w))) ≠ 0 := by tauto
  have eq := Section04_01_05.sine_cosine_power_split_identity (env "a") (env "b") (Real.cos (env "c" + env "d" * w)) (Real.sin (env "c" + env "d" * w)) ((Real.cos (env "c" + env "d" * w))^(km-1)) ((Real.sin (env "c" + env "d" * w))^(kn-1)) ((env "a" * (Real.cos (env "c" + env "d" * w)) + env "b" * (Real.sin (env "c" + env "d" * w)))^kp) (Real.sin_sq_add_cos_sq _) hd
  rw [← Toolkit.zpow_eq_zpow_sub_one_mul _ _ hm, ← Toolkit.zpow_eq_zpow_sub_one_mul _ _ hn] at eq
  rw [← zpow_add_one₀ nz] at eq
  (repeat' apply And.intro) <;> first | assumption | (intros; assumption) | (convert eq using 1; ring)

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

def Section04_01_05.provenanceFromIntegrationRulesAndRubi (legacy rubi : String) : Provenance :=
  { method := .derived,
    sources := [
      { name := Toolkit.integrationRulesRepository, locator := legacy, revision := some Toolkit.integrationRulesRevision, license := some "MIT" },
      { name := "Rubi", locator := rubi, revision := some "4.16.1", license := some "MIT" }] }

def rubi04_01_00_01Rule021SinPowerTimesSecPowerReductionCopy : CalculusRule where
  id := "integration.release4173_4_1_0_1_r21"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.0.1 (a sin)^m (b trg)^n.m:21"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")) (.pow (.app2 .mul (.var "b") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "b")) (.pow (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (1)))))) (.pow (.app2 .mul (.var "b") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int (1)))))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int (1))))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "a") (.int (2))) (.pow (.var "b") (.int (2)))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (1))))) (.pow (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int (1)))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (2))))) (.pow (.app2 .mul (.var "b") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int (2)))))))]
  conditions := [.gt (.var "n") (.int (1)), .gt (.var "m") (.int (1)), .int (.app2 .mul (.int (2)) (.var "m")), .int (.app2 .mul (.int (2)) (.var "n"))]
  independent := ["a", "b", "e", "f", "m", "n"]
  priority := 3143
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.1 Sine/4.1.0.1 (a sin)^m (b trg)^n.m#21", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi04_01_00_01Rule022SinPowerTimesSecPowerReductionCopy : CalculusRule where
  id := "integration.release4173_4_1_0_1_r22"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.0.1 (a sin)^m (b trg)^n.m:22"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")) (.pow (.app2 .mul (.var "b") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "m") (.int (1)))) (.pow (.app2 .mul (.var "b") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.int (1))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "b")) (.var "f")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n")))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .add (.var "n") (.int (1))) (.pow (.app2 .mul (.pow (.var "b") (.int (2))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n")))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")) (.pow (.app2 .mul (.var "b") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.int (2))))))]
  conditions := [.gt (.var "n") (.int (1)), .int (.app2 .mul (.int (2)) (.var "m")), .int (.app2 .mul (.int (2)) (.var "n"))]
  independent := ["a", "b", "e", "f", "m", "n"]
  priority := 3144
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.1 Sine/4.1.0.1 (a sin)^m (b trg)^n.m#22", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi04_01_00_01Rule023SinPowerTimesSecPowerReductionCopy : CalculusRule where
  id := "integration.release4173_4_1_0_1_r23"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.0.1 (a sin)^m (b trg)^n.m:23"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")) (.pow (.app2 .mul (.var "b") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "m") (.int (1)))) (.pow (.app2 .mul (.var "b") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.int (1))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "b")) (.var "f")) (.app2 .add (.var "m") (.int (1)))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .add (.var "n") (.int (1))) (.pow (.app2 .mul (.app2 .mul (.pow (.var "a") (.int (2))) (.pow (.var "b") (.int (2)))) (.app2 .add (.var "m") (.int (1)))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "m") (.int (2)))) (.pow (.app2 .mul (.var "b") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.int (2))))))]
  conditions := [.gt (.int (-1)) (.var "n"), .gt (.int (-1)) (.var "m"), .int (.app2 .mul (.int (2)) (.var "m")), .int (.app2 .mul (.int (2)) (.var "n"))]
  independent := ["a", "b", "e", "f", "m", "n"]
  priority := 3145
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.1 Sine/4.1.0.1 (a sin)^m (b trg)^n.m#23", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi04_01_00_01Rule024SinPowerTimesSecPowerReductionCopy : CalculusRule where
  id := "integration.release4173_4_1_0_1_r24"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.0.1 (a sin)^m (b trg)^n.m:24"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")) (.pow (.app2 .mul (.var "b") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "m") (.int (1)))) (.pow (.app2 .mul (.var "b") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.int (1))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "b")) (.var "f")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n")))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .add (.var "n") (.int (1))) (.pow (.app2 .mul (.pow (.var "b") (.int (2))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n")))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")) (.pow (.app2 .mul (.var "b") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.int (2))))))]
  conditions := [.gt (.int (-1)) (.var "n"), .ne (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int (0)), .int (.app2 .mul (.int (2)) (.var "m")), .int (.app2 .mul (.int (2)) (.var "n"))]
  independent := ["a", "b", "e", "f", "m", "n"]
  priority := 3146
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.1 Sine/4.1.0.1 (a sin)^m (b trg)^n.m#24", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi04_01_00_01Rule025SinPowerTimesSecPowerReductionCopy : CalculusRule where
  id := "integration.release4173_4_1_0_1_r25"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.0.1 (a sin)^m (b trg)^n.m:25"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")) (.pow (.app2 .mul (.var "b") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.pow (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (1)))))) (.pow (.app2 .mul (.var "b") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int (1)))))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n")))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "a") (.int (2))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (1))))) (.pow (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (2))))) (.pow (.app2 .mul (.var "b") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))))]
  conditions := [.gt (.var "m") (.int (1)), .ne (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int (0)), .int (.app2 .mul (.int (2)) (.var "m")), .int (.app2 .mul (.int (2)) (.var "n"))]
  independent := ["a", "b", "e", "f", "m", "n"]
  priority := 3147
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.1 Sine/4.1.0.1 (a sin)^m (b trg)^n.m#25", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi04_01_00_01Rule026SinPowerTimesSecPowerReductionCopy : CalculusRule where
  id := "integration.release4173_4_1_0_1_r26"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.0.1 (a sin)^m (b trg)^n.m:26"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")) (.pow (.app2 .mul (.var "b") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "m") (.int (1))))) (.pow (.app2 .mul (.var "b") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int (1)))))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.app2 .add (.var "m") (.int (1)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int (2))) (.pow (.app2 .mul (.pow (.var "a") (.int (2))) (.app2 .add (.var "m") (.int (1)))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "m") (.int (2)))) (.pow (.app2 .mul (.var "b") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))))]
  conditions := [.gt (.int (-1)) (.var "m"), .int (.app2 .mul (.int (2)) (.var "m")), .int (.app2 .mul (.int (2)) (.var "n"))]
  independent := ["a", "b", "e", "f", "m", "n"]
  priority := 3148
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.1 Sine/4.1.0.1 (a sin)^m (b trg)^n.m#26", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi04_01_00_02Rule005SinPowerTimesTanPowerReductionCopy : CalculusRule where
  id := "integration.release4173_4_1_0_2_r5"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.0.2 (a trg)^m (b tan)^n.m:5"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")) (.pow (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "m") (.int (2))))) (.pow (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int (1)))))) (.pow (.app2 .mul (.app2 .mul (.pow (.var "a") (.int (2))) (.var "f")) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int (1))))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int (2))) (.app2 .add (.var "m") (.int (2)))) (.pow (.app2 .mul (.pow (.var "a") (.int (2))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int (1))))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "m") (.int (2)))) (.pow (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int (2)))))))]
  conditions := [.gt (.var "n") (.int (1)), .or (.gt (.int (-1)) (.var "m")) (.eq (.var "m") (.int (-1))), .or (.gt (.int (-1)) (.var "m")) (.eq (.var "n") (.app2 .mul (.int (3)) (.pow (.int (2)) (.int (-1))))), .int (.app2 .mul (.int (2)) (.var "m")), .int (.app2 .mul (.int (2)) (.var "n"))]
  independent := ["a", "b", "e", "f", "m", "n"]
  priority := 3157
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.1 Sine/4.1.0.2 (a trg)^m (b tan)^n.m#5", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi04_01_00_02Rule008SinPowerTimesTanPowerReductionCopy : CalculusRule where
  id := "integration.release4173_4_1_0_2_r8"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.0.2 (a trg)^m (b tan)^n.m:8"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")) (.pow (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")) (.pow (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.int (1))))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.var "m")) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "a") (.int (2))) (.app2 .add (.var "n") (.int (1)))) (.pow (.app2 .mul (.pow (.var "b") (.int (2))) (.var "m")) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (2))))) (.pow (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.int (2))))))]
  conditions := [.gt (.int (-1)) (.var "n"), .gt (.var "m") (.int (1)), .int (.app2 .mul (.int (2)) (.var "m")), .int (.app2 .mul (.int (2)) (.var "n"))]
  independent := ["a", "b", "e", "f", "m", "n"]
  priority := 3160
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.1 Sine/4.1.0.2 (a trg)^m (b tan)^n.m#8", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi04_01_00_02Rule010SinPowerTimesTanPowerReductionCopy : CalculusRule where
  id := "integration.release4173_4_1_0_2_r10"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.0.2 (a trg)^m (b tan)^n.m:10"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")) (.pow (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m"))) (.pow (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int (1)))))) (.pow (.app2 .mul (.var "f") (.var "m")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "a") (.int (2))) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.app2 .mul (.int (-1)) (.int (1))))) (.pow (.var "m") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (2))))) (.pow (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))))]
  conditions := [.or (.gt (.var "m") (.int (1))) (.eq (.var "m") (.int (1))), .or (.gt (.var "m") (.int (1))) (.eq (.var "n") (.app2 .mul (.int (1)) (.pow (.int (2)) (.int (-1))))), .int (.app2 .mul (.int (2)) (.var "m")), .int (.app2 .mul (.int (2)) (.var "n"))]
  independent := ["a", "b", "e", "f", "m", "n"]
  priority := 3162
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.1 Sine/4.1.0.2 (a trg)^m (b tan)^n.m#10", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi04_01_00_03Rule005CscPowerTimesSecPowerReductionCopy : CalculusRule where
  id := "integration.release4173_4_1_0_3_r5"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.0.3 (a csc)^m (b sec)^n.m:5"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app2 .mul (.var "a") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")) (.pow (.app2 .mul (.var "b") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.app2 .mul (.var "a") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (1)))))) (.pow (.app2 .mul (.var "b") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.int (1))))) (.pow (.app2 .mul (.app2 .mul (.var "f") (.var "b")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (1))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "a") (.int (2))) (.app2 .add (.var "n") (.int (1)))) (.pow (.app2 .mul (.pow (.var "b") (.int (2))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (1))))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "a") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (2))))) (.pow (.app2 .mul (.var "b") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.int (2))))))]
  conditions := [.gt (.var "m") (.int (1)), .gt (.int (-1)) (.var "n"), .int (.app2 .mul (.int (2)) (.var "m")), .int (.app2 .mul (.int (2)) (.var "n"))]
  independent := ["a", "b", "e", "f", "m", "n"]
  priority := 3187
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.1 Sine/4.1.0.3 (a csc)^m (b sec)^n.m#5", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi04_01_00_03Rule006CscPowerTimesSecPowerReductionCopy : CalculusRule where
  id := "integration.release4173_4_1_0_3_r6"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.0.3 (a csc)^m (b sec)^n.m:6"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app2 .mul (.var "a") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")) (.pow (.app2 .mul (.var "b") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "a") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "m") (.int (1))))) (.pow (.app2 .mul (.var "b") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int (1)))))) (.pow (.app2 .mul (.app2 .mul (.var "f") (.var "a")) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int (1))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int (2))) (.app2 .add (.var "m") (.int (1)))) (.pow (.app2 .mul (.pow (.var "a") (.int (2))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int (1))))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "a") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "m") (.int (2)))) (.pow (.app2 .mul (.var "b") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int (2)))))))]
  conditions := [.gt (.var "n") (.int (1)), .gt (.int (-1)) (.var "m"), .int (.app2 .mul (.int (2)) (.var "m")), .int (.app2 .mul (.int (2)) (.var "n"))]
  independent := ["a", "b", "e", "f", "m", "n"]
  priority := 3188
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.1 Sine/4.1.0.3 (a csc)^m (b sec)^n.m#6", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi04_01_01_02Rule010CosPowerTimesPowerOfLinearInSinReductionCopy : CalculusRule where
  id := "integration.release4173_4_1_1_2_r10"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.1.2 (g cos)^p (a+b sin)^m.m:10"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-2)) (.var "b")) (.pow (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "p") (.int (1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (1)))))) (.pow (.app2 .mul (.app2 .mul (.var "f") (.var "g")) (.app2 .add (.var "p") (.int (1)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int (2))) (.app2 .add (.app2 .add (.app2 .mul (.int (2)) (.var "m")) (.var "p")) (.app2 .mul (.int (-1)) (.int (1))))) (.pow (.app2 .mul (.pow (.var "g") (.int (2))) (.app2 .add (.var "p") (.int (1)))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "p") (.int (2)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (2)))))))]
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2))))) (.int (0)), .gt (.var "m") (.int (1)), .gt (.int (-1)) (.var "p"), .int (.app2 .mul (.int (2)) (.var "m")), .int (.app2 .mul (.int (2)) (.var "p"))]
  independent := ["a", "b", "e", "f", "g", "m", "p"]
  priority := 3239
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.1 Sine/4.1.1.2 (g cos)^p (a+b sin)^m.m#10", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi04_01_01_02Rule013CosPowerTimesPowerOfLinearInSinReductionCopy : CalculusRule where
  id := "integration.release4173_4_1_1_2_r13"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.1.2 (g cos)^p (a+b sin)^m.m:13"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "g") (.pow (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int (1)))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int (1))))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.app2 .add (.var "m") (.var "p"))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "g") (.int (2))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int (1))))) (.pow (.app2 .mul (.var "a") (.app2 .add (.var "m") (.var "p"))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int (2))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int (1))))))]
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2))))) (.int (0)), .gt (.int (-1)) (.var "m"), .gt (.var "p") (.int (1)), .or (.or (.gt (.var "m") (.int (-2))) (.eq (.app2 .add (.app2 .add (.app2 .mul (.int (2)) (.var "m")) (.var "p")) (.int (1))) (.int (0)))) (.eq (.var "m") (.int (-2))), .or (.or (.gt (.var "m") (.int (-2))) (.eq (.app2 .add (.app2 .add (.app2 .mul (.int (2)) (.var "m")) (.var "p")) (.int (1))) (.int (0)))) (.int (.var "p")), .ne (.app2 .add (.var "m") (.var "p")) (.int (0)), .int (.app2 .mul (.int (2)) (.var "m")), .int (.app2 .mul (.int (2)) (.var "p"))]
  independent := ["a", "b", "e", "f", "g", "m", "p"]
  priority := 3242
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.1 Sine/4.1.1.2 (g cos)^p (a+b sin)^m.m#13", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi04_01_01_02Rule015CosPowerTimesPowerOfLinearInSinReductionCopyFirst : CalculusRule where
  id := "integration.release4173_4_1_1_2_r15"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.1.2 (g cos)^p (a+b sin)^m.m:15"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "p") (.int (1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.var "g")) (.app2 .add (.app2 .add (.app2 .mul (.int (2)) (.var "m")) (.var "p")) (.int (1)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int (1))) (.pow (.app2 .mul (.var "a") (.app2 .add (.app2 .add (.app2 .mul (.int (2)) (.var "m")) (.var "p")) (.int (1)))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int (1))))))]
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2))))) (.int (0)), .gt (.int (-1)) (.var "m"), .ne (.app2 .add (.app2 .add (.app2 .mul (.int (2)) (.var "m")) (.var "p")) (.int (1))) (.int (0)), .int (.app2 .mul (.int (2)) (.var "m")), .int (.app2 .mul (.int (2)) (.var "p"))]
  independent := ["a", "b", "e", "f", "g", "m", "p"]
  priority := 3244
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.1 Sine/4.1.1.2 (g cos)^p (a+b sin)^m.m#15", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi04_01_01_02Rule016CosPowerOverLinearInSinReductionCopyFirst : CalculusRule where
  id := "integration.release4173_4_1_1_2_r16"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.1.2 (g cos)^p (a+b sin)^m.m:16"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "g") (.pow (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int (1)))))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int (1))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.pow (.var "g") (.int (2))) (.pow (.var "a") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.pow (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int (2))))))]
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2))))) (.int (0)), .gt (.var "p") (.int (1)), .int (.app2 .mul (.int (2)) (.var "p"))]
  independent := ["a", "b", "e", "f", "g", "p"]
  priority := 3245
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.1 Sine/4.1.1.2 (g cos)^p (a+b sin)^m.m#16", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi04_01_01_02Rule021CosPowerOverSqrtOfLinearInSinReductionCopy : CalculusRule where
  id := "integration.release4173_4_1_1_2_r21"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.1.2 (g cos)^p (a+b sin)^m.m:21"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "p")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (2))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "p") (.int (1))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.var "g")) (.app2 .add (.var "p") (.int (1)))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (2)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.app2 .add (.app2 .mul (.int (2)) (.var "p")) (.int (1)))) (.pow (.app2 .mul (.app2 .mul (.int (2)) (.pow (.var "g") (.int (2)))) (.app2 .add (.var "p") (.int (1)))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "p") (.int (2)))) (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .mul (.int (3)) (.pow (.int (2)) (.int (-1))))) (.int (-1)))))]
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2))))) (.int (0)), .gt (.int (-1)) (.var "p"), .int (.app2 .mul (.int (2)) (.var "p"))]
  independent := ["a", "b", "e", "f", "g", "p"]
  priority := 3250
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.1 Sine/4.1.1.2 (g cos)^p (a+b sin)^m.m#21", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi04_01_01_02Rule027CosPowerTimesPowerOfLinearInSinReductionCopy : CalculusRule where
  id := "integration.release4173_4_1_1_2_r27"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.1.2 (g cos)^p (a+b sin)^m.m:27"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "g") (.pow (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int (1)))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int (1))))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.app2 .add (.var "m") (.int (1)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "g") (.int (2))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int (1))))) (.pow (.app2 .mul (.var "b") (.app2 .add (.var "m") (.int (1)))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int (2))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int (1))))) (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2))))) (.int (0)), .gt (.int (-1)) (.var "m"), .gt (.var "p") (.int (1)), .int (.app2 .mul (.int (2)) (.var "m")), .int (.app2 .mul (.int (2)) (.var "p"))]
  independent := ["a", "b", "e", "f", "g", "m", "p"]
  priority := 3256
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.1 Sine/4.1.1.2 (g cos)^p (a+b sin)^m.m#27", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi04_01_01_02Rule028CosPowerTimesPowerOfLinearInSinReductionCopy : CalculusRule where
  id := "integration.release4173_4_1_1_2_r28"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.1.2 (g cos)^p (a+b sin)^m.m:28"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "p") (.int (1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int (1))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "f") (.var "g")) (.app2 .add (.pow (.var "a") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2)))))) (.app2 .add (.var "m") (.int (1)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int (1)) (.pow (.app2 .mul (.app2 .add (.pow (.var "a") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2))))) (.app2 .add (.var "m") (.int (1)))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int (1))))) (.app2 .add (.app2 .mul (.var "a") (.app2 .add (.var "m") (.int (1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int (2)))) (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))))]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2))))) (.int (0)), .gt (.int (-1)) (.var "m"), .int (.app2 .mul (.int (2)) (.var "m")), .int (.app2 .mul (.int (2)) (.var "p"))]
  independent := ["a", "b", "e", "f", "g", "m", "p"]
  priority := 3257
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.1 Sine/4.1.1.2 (g cos)^p (a+b sin)^m.m#28", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi04_01_01_02Rule029CosPowerTimesPowerOfLinearInSinReductionCopy : CalculusRule where
  id := "integration.release4173_4_1_1_2_r29"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.1.2 (g cos)^p (a+b sin)^m.m:29"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "g") (.pow (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int (1)))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int (1))))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.app2 .add (.var "m") (.var "p"))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "g") (.int (2))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int (1))))) (.pow (.app2 .mul (.var "b") (.app2 .add (.var "m") (.var "p"))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int (2))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.app2 .add (.var "b") (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))))]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2))))) (.int (0)), .gt (.var "p") (.int (1)), .ne (.app2 .add (.var "m") (.var "p")) (.int (0)), .int (.app2 .mul (.int (2)) (.var "m")), .int (.app2 .mul (.int (2)) (.var "p"))]
  independent := ["a", "b", "e", "f", "g", "m", "p"]
  priority := 3258
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.1 Sine/4.1.1.2 (g cos)^p (a+b sin)^m.m#29", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi04_01_01_02Rule030CosPowerTimesPowerOfLinearInSinReductionCopy : CalculusRule where
  id := "integration.release4173_4_1_1_2_r30"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.1.2 (g cos)^p (a+b sin)^m.m:30"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "p") (.int (1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int (1))))) (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "f") (.var "g")) (.app2 .add (.pow (.var "a") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2)))))) (.app2 .add (.var "p") (.int (1)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int (1)) (.pow (.app2 .mul (.app2 .mul (.pow (.var "g") (.int (2))) (.app2 .add (.pow (.var "a") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2)))))) (.app2 .add (.var "p") (.int (1)))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "p") (.int (2)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.app2 .add (.app2 .add (.app2 .mul (.pow (.var "a") (.int (2))) (.app2 .add (.var "p") (.int (2)))) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2)))) (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int (2))))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "b")) (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int (3)))) (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))))]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2))))) (.int (0)), .gt (.int (-1)) (.var "p"), .int (.app2 .mul (.int (2)) (.var "m")), .int (.app2 .mul (.int (2)) (.var "p"))]
  independent := ["a", "b", "e", "f", "g", "m", "p"]
  priority := 3259
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.1 Sine/4.1.1.2 (g cos)^p (a+b sin)^m.m#30", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi04_01_01_03Rule019PowerOfLinearInSinOverTanFourthPowerReductionCopy : CalculusRule where
  id := "integration.release4173_4_1_1_3_r19"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.1.3 (g tan)^p (a+b sin)^m.m:19"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.pow (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int (4))) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int (1))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int (3)) (.var "a")) (.var "f")) (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int (3)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.int (3)) (.pow (.var "a") (.int (2)))) (.app2 .mul (.pow (.var "b") (.int (2))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (2))))))) (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int (1))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (3)) (.pow (.var "a") (.int (2)))) (.var "b")) (.var "f")) (.app2 .add (.var "m") (.int (1)))) (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int (2)))) (.int (-1))))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int (1)) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int (3)) (.pow (.var "a") (.int (2)))) (.var "b")) (.app2 .add (.var "m") (.int (1)))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int (1)))) (.pow (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int (3))) (.int (-1)))) (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.int (6)) (.pow (.var "a") (.int (2)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2)))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (1))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (2)))))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "b")) (.app2 .add (.var "m") (.int (1)))) (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.int (3)) (.pow (.var "a") (.int (2)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2)))) (.var "m")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (2))))))) (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int (2)))))))]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2))))) (.int (0)), .gt (.int (-1)) (.var "m"), .int (.app2 .mul (.int (2)) (.var "m"))]
  independent := ["a", "b", "e", "f", "m"]
  priority := 3287
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.1 Sine/4.1.1.3 (g tan)^p (a+b sin)^m.m#19", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi04_01_01_03Rule021PowerOfLinearInSinOverTanFourthPowerReductionCopy : CalculusRule where
  id := "integration.release4173_4_1_1_3_r21"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.1.3 (g tan)^p (a+b sin)^m.m:21"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.pow (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int (4))) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int (1))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int (3)) (.var "a")) (.var "f")) (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int (3)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (2))))) (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int (1))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int (6)) (.pow (.var "a") (.int (2)))) (.var "f")) (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int (2)))) (.int (-1))))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int (1)) (.pow (.app2 .mul (.int (6)) (.pow (.var "a") (.int (2)))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int (2))) (.int (-1)))) (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.int (8)) (.pow (.var "a") (.int (2)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2)))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (1))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (2)))))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "b")) (.var "m")) (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.int (6)) (.pow (.var "a") (.int (2)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2)))) (.var "m")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (2))))))) (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int (2)))))))]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2))))) (.int (0)), .ge (.var "m") (.int (-1)), .int (.app2 .mul (.int (2)) (.var "m"))]
  independent := ["a", "b", "e", "f", "m"]
  priority := 3288
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.1 Sine/4.1.1.3 (g tan)^p (a+b sin)^m.m#21", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi04_01_01_03Rule022PowerOfLinearInSinOverTanSixthPowerReductionCopy : CalculusRule where
  id := "integration.release4173_4_1_1_3_r22"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.1.3 (g tan)^p (a+b sin)^m.m:22"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.pow (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int (6))) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int (1))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int (5)) (.var "a")) (.var "f")) (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int (5)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (4))))) (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int (1))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int (20)) (.pow (.var "a") (.int (2)))) (.var "f")) (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int (4)))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int (1))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int (2))) (.var "f")) (.var "m")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (1))))) (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int (3)))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int (1))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.var "m")) (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int (2)))) (.int (-1))))) (.app2 .mul (.app2 .mul (.int (1)) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (20)) (.pow (.var "a") (.int (2)))) (.pow (.var "b") (.int (2)))) (.var "m")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (1))))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int (4))) (.int (-1)))) (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.int (60)) (.pow (.var "a") (.int (4)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int (44))) (.pow (.var "a") (.int (2)))) (.pow (.var "b") (.int (2)))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (1))))) (.var "m"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int (4))) (.var "m")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (1))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (3))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (4)))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "b")) (.var "m")) (.app2 .add (.app2 .mul (.int (20)) (.pow (.var "a") (.int (2)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2)))) (.var "m")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (1))))))) (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .add (.app2 .mul (.int (40)) (.pow (.var "a") (.int (4)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int (4))) (.var "m")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (1))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (2))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (4)))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int (20))) (.pow (.var "a") (.int (2)))) (.pow (.var "b") (.int (2)))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (1))))) (.app2 .add (.app2 .mul (.int (2)) (.var "m")) (.int (1)))))) (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int (2)))))))]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2))))) (.int (0)), .ne (.var "m") (.int (1)), .int (.app2 .mul (.int (2)) (.var "m"))]
  independent := ["a", "b", "e", "f", "m"]
  priority := 3289
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.1 Sine/4.1.1.3 (g tan)^p (a+b sin)^m.m#22", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi04_01_02_01Rule011TwoPowersOfLinearInSinReductionCopy : CalculusRule where
  id := "integration.release4173_4_1_2_1_r11"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n.m:11"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n"))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.app2 .add (.app2 .mul (.int (2)) (.var "m")) (.int (1)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int (1))) (.pow (.app2 .mul (.var "a") (.app2 .add (.app2 .mul (.int (2)) (.var "m")) (.int (1)))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int (1)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n"))))]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int (0)), .eq (.app2 .add (.pow (.var "a") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2))))) (.int (0)), .gt (.int (-1)) (.var "m"), .or (.ge (.var "m") (.var "n")) (.ge (.var "n") (.int (-1))), .int (.app2 .mul (.int (2)) (.var "m")), .int (.app2 .mul (.int (2)) (.var "n"))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n"]
  priority := 3307
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n.m#11", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi04_01_02_01Rule014OneOverTwoFactorsOfLinearInSinExpansionCopy : CalculusRule where
  id := "integration.release4173_4_1_2_1_r14"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n.m:14"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.int (1)) (.pow (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "d") (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.int (1)) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1))))), ("I2", (.app2 .mul (.int (1)) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1)))))]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (0))]
  independent := ["a", "b", "c", "d", "e", "f"]
  priority := 3310
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n.m#14", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi04_01_02_01Rule021PowerOfLinearInSinTimesLinearInSinReductionCopy : CalculusRule where
  id := "integration.release4173_4_1_2_1_r21"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n.m:21"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int (1))))) (.pow (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int (1)))) (.app2 .add (.pow (.var "a") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2)))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int (1)) (.pow (.app2 .mul (.app2 .add (.var "m") (.int (1))) (.app2 .add (.pow (.var "a") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2)))))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int (1)))) (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.var "a") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d"))) (.app2 .add (.var "m") (.int (1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app2 .add (.var "m") (.int (2)))) (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))))]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (0)), .ne (.app2 .add (.pow (.var "a") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2))))) (.int (0)), .gt (.int (-1)) (.var "m"), .int (.app2 .mul (.int (2)) (.var "m"))]
  independent := ["a", "b", "c", "d", "e", "f", "m"]
  priority := 3317
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n.m#21", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi04_01_02_01Rule031TwoPowersOfLinearInSinReductionCopy : CalculusRule where
  id := "integration.release4173_4_1_2_1_r31"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n.m:31"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n"))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.app2 .add (.app2 .mul (.int (2)) (.var "m")) (.int (1)))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int (1)) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "b")) (.app2 .add (.app2 .mul (.int (2)) (.var "m")) (.int (1)))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int (1)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int (1)))))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.var "n")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.app2 .add (.var "m") (.int (1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int (1)))) (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))))]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (0)), .eq (.app2 .add (.pow (.var "a") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2))))) (.int (0)), .ne (.app2 .add (.pow (.var "c") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int (2))))) (.int (0)), .gt (.int (-1)) (.var "m"), .gt (.var "n") (.int (0)), .gt (.int (1)) (.var "n"), .or (.int (.app2 .mul (.int (2)) (.var "m"))) (.int (.var "m")), .or (.int (.app2 .mul (.int (2)) (.var "m"))) (.eq (.var "c") (.int (0))), .or (.int (.app2 .mul (.int (2)) (.var "n"))) (.int (.var "m")), .or (.int (.app2 .mul (.int (2)) (.var "n"))) (.eq (.var "c") (.int (0)))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n"]
  priority := 3327
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n.m#31", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi04_01_02_01Rule037SqrtOfLinearInSinTimesPowerOfLinearInSinReductionCopy : CalculusRule where
  id := "integration.release4173_4_1_2_1_r37"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n.m:37"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (2))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-2)) (.var "b")) (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n"))) (.pow (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.app2 .mul (.int (2)) (.var "n")) (.int (1)))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (2)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (2)) (.var "n")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d")))) (.pow (.app2 .mul (.var "b") (.app2 .add (.app2 .mul (.int (2)) (.var "n")) (.int (1)))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (2))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int (1)))))))]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (0)), .eq (.app2 .add (.pow (.var "a") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2))))) (.int (0)), .ne (.app2 .add (.pow (.var "c") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int (2))))) (.int (0)), .gt (.var "n") (.int (0)), .int (.app2 .mul (.int (2)) (.var "n"))]
  independent := ["a", "b", "c", "d", "e", "f", "n"]
  priority := 3333
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n.m#37", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi04_01_02_01Rule039SqrtOfLinearInSinTimesPowerOfLinearInSinReductionCopy : CalculusRule where
  id := "integration.release4173_4_1_2_1_r39"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n.m:39"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (2))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "n") (.int (1))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.var "n") (.int (1)))) (.app2 .add (.pow (.var "c") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int (2)))))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (2)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.int (2)) (.var "n")) (.int (3))) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int (2)) (.var "b")) (.app2 .add (.var "n") (.int (1)))) (.app2 .add (.pow (.var "c") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int (2)))))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (2))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "n") (.int (1))))))]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (0)), .eq (.app2 .add (.pow (.var "a") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2))))) (.int (0)), .ne (.app2 .add (.pow (.var "c") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int (2))))) (.int (0)), .gt (.int (-1)) (.var "n"), .ne (.app2 .add (.app2 .mul (.int (2)) (.var "n")) (.int (3))) (.int (0)), .int (.app2 .mul (.int (2)) (.var "n"))]
  independent := ["a", "b", "c", "d", "e", "f", "n"]
  priority := 3335
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n.m#39", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi04_01_02_01Rule047OneOverProductOfSqrtOfLinearInSinAndLinearInSinExpansionCopy : CalculusRule where
  id := "integration.release4173_4_1_2_1_r47"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n.m:47"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.int (1)) (.pow (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (2))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "d") (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.int (1)) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (2))) (.int (-1))))), ("I2", (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (2))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1)))))]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (0)), .eq (.app2 .add (.pow (.var "a") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2))))) (.int (0)), .ne (.app2 .add (.pow (.var "c") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int (2))))) (.int (0))]
  independent := ["a", "b", "c", "d", "e", "f"]
  priority := 3343
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n.m#47", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi04_01_02_01Rule064TwoPowersOfLinearInSinReductionCopy : CalculusRule where
  id := "integration.release4173_4_1_2_1_r64"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n.m:64"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int (1))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n"))) (.pow (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int (1)))) (.app2 .add (.pow (.var "a") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2)))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int (1)) (.pow (.app2 .mul (.app2 .add (.var "m") (.int (1))) (.app2 .add (.pow (.var "a") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2)))))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int (1)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int (1)))))) (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.app2 .add (.var "m") (.int (1)))) (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "n"))) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "m") (.int (1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.app2 .add (.var "m") (.int (2))))) (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int (2)))) (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int (2)))))))]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (0)), .ne (.app2 .add (.pow (.var "a") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2))))) (.int (0)), .ne (.app2 .add (.pow (.var "c") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int (2))))) (.int (0)), .gt (.int (-1)) (.var "m"), .gt (.var "n") (.int (0)), .gt (.int (1)) (.var "n"), .int (.app2 .mul (.int (2)) (.var "m")), .int (.app2 .mul (.int (2)) (.var "n"))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n"]
  priority := 3359
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n.m#64", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi04_01_02_01Rule067TwoPowersOfLinearInSinReductionCopy : CalculusRule where
  id := "integration.release4173_4_1_2_1_r67"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n.m:67"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int (1))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int (1)))))) (.pow (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int (1)))) (.app2 .add (.pow (.var "a") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2)))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int (1)) (.pow (.app2 .mul (.app2 .add (.var "m") (.int (1))) (.app2 .add (.pow (.var "a") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2)))))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int (1)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int (2)))))) (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.app2 .mul (.var "a") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")))) (.app2 .add (.var "m") (.int (1)))) (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int (1)))))) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.app2 .mul (.var "a") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")))) (.app2 .add (.var "m") (.int (1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app2 .add (.var "m") (.int (2))))) (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int (1)))) (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int (2)))))))]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (0)), .ne (.app2 .add (.pow (.var "a") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2))))) (.int (0)), .ne (.app2 .add (.pow (.var "c") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int (2))))) (.int (0)), .gt (.int (-1)) (.var "m"), .gt (.var "n") (.int (1)), .gt (.int (2)) (.var "n"), .int (.app2 .mul (.int (2)) (.var "m")), .int (.app2 .mul (.int (2)) (.var "n"))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n"]
  priority := 3362
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n.m#67", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi04_01_02_02Rule018CosPowerTimesTwoPowersOfLinearInSinReductionCopy : CalculusRule where
  id := "integration.release4173_4_1_2_2_r18"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.2.2 (g cos)^p (a+b sin)^m (c+d sin)^n.m:18"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-2)) (.var "b")) (.pow (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "p") (.int (1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (1)))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n"))) (.pow (.app2 .mul (.app2 .mul (.var "f") (.var "g")) (.app2 .add (.app2 .add (.app2 .mul (.int (2)) (.var "n")) (.var "p")) (.int (1)))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.app2 .add (.app2 .mul (.int (2)) (.var "m")) (.var "p")) (.app2 .mul (.int (-1)) (.int (1))))) (.pow (.app2 .mul (.var "d") (.app2 .add (.app2 .add (.app2 .mul (.int (2)) (.var "n")) (.var "p")) (.int (1)))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (1)))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "n") (.int (1))))))]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int (0)), .eq (.app2 .add (.pow (.var "a") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2))))) (.int (0)), .gt (.var "m") (.int (0)), .gt (.int (-1)) (.var "n"), .ne (.app2 .add (.app2 .add (.app2 .mul (.int (2)) (.var "n")) (.var "p")) (.int (1))) (.int (0)), .int (.app2 .mul (.int (2)) (.var "m")), .int (.app2 .mul (.int (2)) (.var "n")), .int (.app2 .mul (.int (2)) (.var "p"))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "m", "n", "p"]
  priority := 3413
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.1 Sine/4.1.2.2 (g cos)^p (a+b sin)^m (c+d sin)^n.m#18", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi04_01_02_02Rule020CosPowerTimesTwoPowersOfLinearInSinReductionCopy : CalculusRule where
  id := "integration.release4173_4_1_2_2_r20"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.2.2 (g cos)^p (a+b sin)^m (c+d sin)^n.m:20"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "p") (.int (1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n"))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.var "g")) (.app2 .add (.app2 .add (.app2 .mul (.int (2)) (.var "m")) (.var "p")) (.int (1)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .add (.app2 .add (.var "m") (.var "n")) (.var "p")) (.int (1))) (.pow (.app2 .mul (.var "a") (.app2 .add (.app2 .add (.app2 .mul (.int (2)) (.var "m")) (.var "p")) (.int (1)))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int (1))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n"))))]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int (0)), .eq (.app2 .add (.pow (.var "a") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2))))) (.int (0)), .gt (.int (-1)) (.var "m"), .ne (.app2 .add (.app2 .add (.app2 .mul (.int (2)) (.var "m")) (.var "p")) (.int (1))) (.int (0)), .or (.ge (.var "m") (.var "n")) (.ge (.var "n") (.int (-1))), .int (.app2 .mul (.int (2)) (.var "m")), .int (.app2 .mul (.int (2)) (.var "n")), .int (.app2 .mul (.int (2)) (.var "p"))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "m", "n", "p"]
  priority := 3415
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.1 Sine/4.1.2.2 (g cos)^p (a+b sin)^m (c+d sin)^n.m#20", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi04_01_02_02Rule031CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionCopy : CalculusRule where
  id := "integration.release4173_4_1_2_2_r31"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.2.2 (g cos)^p (a+b sin)^m (c+d sin)^n.m:31"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "g") (.pow (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int (1)))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int (1))))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int (1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")) (.var "p"))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "m") (.int (1)))) (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int (2))) (.var "f")) (.app2 .add (.var "m") (.int (1)))) (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int (1)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "g") (.int (2))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int (1))))) (.pow (.app2 .mul (.app2 .mul (.pow (.var "b") (.int (2))) (.app2 .add (.var "m") (.int (1)))) (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int (1)))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int (2))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int (1))))) (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "m") (.int (1)))) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int (1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")) (.var "p"))) (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))))]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2))))) (.int (0)), .gt (.int (-1)) (.var "m"), .gt (.var "p") (.int (1)), .ne (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int (1))) (.int (0)), .int (.app2 .mul (.int (2)) (.var "m"))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "m", "p"]
  priority := 3426
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.1 Sine/4.1.2.2 (g cos)^p (a+b sin)^m (c+d sin)^n.m#31", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi04_01_02_02Rule032CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionCopy : CalculusRule where
  id := "integration.release4173_4_1_2_2_r32"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.2.2 (g cos)^p (a+b sin)^m (c+d sin)^n.m:32"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "p") (.int (1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int (1))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "f") (.var "g")) (.app2 .add (.pow (.var "a") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2)))))) (.app2 .add (.var "m") (.int (1)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int (1)) (.pow (.app2 .mul (.app2 .add (.pow (.var "a") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2))))) (.app2 .add (.var "m") (.int (1)))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int (1))))) (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.var "a") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d"))) (.app2 .add (.var "m") (.int (1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int (2)))) (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))))]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2))))) (.int (0)), .gt (.int (-1)) (.var "m"), .int (.app2 .mul (.int (2)) (.var "m"))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "m", "p"]
  priority := 3427
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.1 Sine/4.1.2.2 (g cos)^p (a+b sin)^m (c+d sin)^n.m#32", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi04_01_02_02Rule043CosPowerTimesSinPowerTimesPowerOfLinearInSinRewritingCopy : CalculusRule where
  id := "integration.release4173_4_1_2_2_r43"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.2.2 (g cos)^p (a+b sin)^m (c+d sin)^n.m:43"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "p")) (.pow (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")))
  result := (.app2 .mul (.pow (.app2 .mul (.var "a") (.pow (.var "g") (.int (-1)))) (.app2 .mul (.int (2)) (.var "m"))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.app2 .mul (.int (2)) (.var "m")) (.var "p"))) (.pow (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.int (-1)))))]
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2))))) (.int (0)), .int (.var "m"), .gt (.int (0)) (.var "m")]
  independent := ["a", "b", "d", "e", "f", "g", "m", "n", "p"]
  priority := 3438
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.1 Sine/4.1.2.2 (g cos)^p (a+b sin)^m (c+d sin)^n.m#43", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi04_01_02_02Rule059CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReductionCopy : CalculusRule where
  id := "integration.release4173_4_1_2_2_r59"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.2.2 (g cos)^p (a+b sin)^m (c+d sin)^n.m:59"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.pow (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int (4))) (.pow (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.int (1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int (1))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.var "f")) (.app2 .add (.var "n") (.int (1)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.pow (.var "a") (.int (2))) (.app2 .add (.var "n") (.int (1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2)))) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int (2)))))) (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.int (2))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int (1))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "a") (.int (2))) (.var "b")) (.pow (.var "d") (.int (2)))) (.var "f")) (.app2 .add (.var "n") (.int (1)))) (.app2 .add (.var "m") (.int (1)))) (.int (-1))))) (.app2 .mul (.app2 .mul (.int (1)) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "a") (.int (2))) (.var "b")) (.var "d")) (.app2 .add (.var "n") (.int (1)))) (.app2 .add (.var "m") (.int (1)))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.int (1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int (1))))) (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "a") (.int (2))) (.app2 .add (.var "n") (.int (1)))) (.app2 .add (.var "n") (.int (2)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2)))) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int (2)))) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int (3))))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "b")) (.app2 .add (.var "m") (.int (1)))) (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "a") (.int (2))) (.app2 .add (.var "n") (.int (1)))) (.app2 .add (.var "n") (.int (3)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2)))) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int (2)))) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int (4)))))) (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int (2)))))))]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2))))) (.int (0)), .int (.app2 .mul (.int (2)) (.var "m")), .int (.app2 .mul (.int (2)) (.var "n")), .gt (.int (-1)) (.var "m"), .gt (.int (-1)) (.var "n")]
  independent := ["a", "b", "d", "e", "f", "m", "n"]
  priority := 3453
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.1 Sine/4.1.2.2 (g cos)^p (a+b sin)^m (c+d sin)^n.m#59", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi04_01_02_02Rule061CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReductionCopy : CalculusRule where
  id := "integration.release4173_4_1_2_2_r61"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.2.2 (g cos)^p (a+b sin)^m (c+d sin)^n.m:61"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.pow (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int (4))) (.pow (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.pow (.var "a") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2))))) (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int (1))))) (.pow (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.int (1))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.pow (.var "b") (.int (2)))) (.var "d")) (.var "f")) (.app2 .add (.var "m") (.int (1)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int (2))))) (.pow (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.int (1))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int (2))) (.var "d")) (.var "f")) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int (4)))) (.int (-1))))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int (1)) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.pow (.var "b") (.int (2)))) (.app2 .add (.var "m") (.int (1)))) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int (4)))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int (1)))) (.pow (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "a") (.int (2))) (.app2 .add (.var "n") (.int (1)))) (.app2 .add (.var "n") (.int (3)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2)))) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int (2)))) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int (4))))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "b")) (.app2 .add (.var "m") (.int (1)))) (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "a") (.int (2))) (.app2 .add (.var "n") (.int (2)))) (.app2 .add (.var "n") (.int (3)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2)))) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int (3)))) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int (4)))))) (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int (2)))))))]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2))))) (.int (0)), .int (.app2 .mul (.int (2)) (.var "m")), .int (.app2 .mul (.int (2)) (.var "n")), .gt (.int (-1)) (.var "m"), .ge (.var "n") (.int (-1)), .ne (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int (4))) (.int (0))]
  independent := ["a", "b", "d", "e", "f", "m", "n"]
  priority := 3455
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.1 Sine/4.1.2.2 (g cos)^p (a+b sin)^m (c+d sin)^n.m#61", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi04_01_02_02Rule083CosPowerTimesSinPowerTimesPowerOfLinearInSinExpansionCopy : CalculusRule where
  id := "integration.release4173_4_1_2_2_r83"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.2.2 (g cos)^p (a+b sin)^m (c+d sin)^n.m:83"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "p")) (.pow (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "g") (.int (2))) (.pow (.var "a") (.int (-1)))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "g") (.int (2)))) (.pow (.app2 .mul (.pow (.var "a") (.int (2))) (.var "d")) (.int (-1)))) (.var "I2")))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "g") (.int (2))) (.app2 .add (.pow (.var "a") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2)))))) (.pow (.app2 .mul (.pow (.var "a") (.int (2))) (.pow (.var "d") (.int (2)))) (.int (-1)))) (.var "I3"))))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int (2))))) (.pow (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int (1)))))), ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int (2))))) (.pow (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.int (1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int (1)))))), ("I3", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int (2))))) (.pow (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.int (2))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))))]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2))))) (.int (0)), .int (.var "m"), .int (.app2 .mul (.int (2)) (.var "n")), .int (.app2 .mul (.int (2)) (.var "p")), .gt (.int (0)) (.var "m"), .gt (.var "p") (.int (1)), .or (.ge (.int (-2)) (.var "n")) (.eq (.var "m") (.int (-1))), .or (.ge (.int (-2)) (.var "n")) (.eq (.var "n") (.app2 .mul (.int (-3)) (.pow (.int (2)) (.int (-1))))), .or (.ge (.int (-2)) (.var "n")) (.eq (.var "p") (.app2 .mul (.int (3)) (.pow (.int (2)) (.int (-1)))))]
  independent := ["a", "b", "d", "e", "f", "g", "m", "n", "p"]
  priority := 3476
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.1 Sine/4.1.2.2 (g cos)^p (a+b sin)^m (c+d sin)^n.m#83", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi04_01_02_03Rule007SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansionCopy : CalculusRule where
  id := "integration.release4173_4_1_2_3_r7"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.2.3 (g sin)^p (a+b sin)^m (c+d sin)^n.m:7"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (2))) (.pow (.app2 .mul (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int (1)) (.pow (.var "c") (.int (-1)))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "d") (.pow (.var "c") (.int (-1)))) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (2))) (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int (-1))))), ("I2", (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (2))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1)))))]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (0)), .eq (.app2 .add (.pow (.var "a") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2))))) (.int (0))]
  independent := ["a", "b", "c", "d", "e", "f"]
  priority := 3497
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.1 Sine/4.1.2.3 (g sin)^p (a+b sin)^m (c+d sin)^n.m#7", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi04_01_02_03Rule011OneOverProductOfSqrtSinAndSqrtOfLinearInSinAndLinearInSinExpansionCopy : CalculusRule where
  id := "integration.release4173_4_1_2_3_r11"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.2.3 (g sin)^p (a+b sin)^m (c+d sin)^n.m:11"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.int (1)) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.app2 .mul (.var "g") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.int (2))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (2)))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "d") (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.int (1)) (.pow (.app2 .mul (.app2 .root (.app2 .mul (.var "g") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.int (2))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (2)))) (.int (-1))))), ("I2", (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (2))) (.pow (.app2 .mul (.app2 .root (.app2 .mul (.var "g") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.int (2))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.int (-1)))))]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (0)), .or (.eq (.app2 .add (.pow (.var "a") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2))))) (.int (0))) (.eq (.app2 .add (.pow (.var "c") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int (2))))) (.int (0)))]
  independent := ["a", "b", "c", "d", "e", "f", "g"]
  priority := 3501
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.1 Sine/4.1.2.3 (g sin)^p (a+b sin)^m (c+d sin)^n.m#11", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi04_01_02_03Rule012OneOverProductOfSqrtSinAndSqrtOfLinearInSinAndLinearInSinExpansionCopy : CalculusRule where
  id := "integration.release4173_4_1_2_3_r12"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.2.3 (g sin)^p (a+b sin)^m (c+d sin)^n.m:12"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.int (1)) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.app2 .mul (.var "g") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.int (2))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (2)))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int (1)) (.pow (.var "c") (.int (-1)))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "d") (.pow (.app2 .mul (.var "c") (.var "g")) (.int (-1)))) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.int (1)) (.pow (.app2 .mul (.app2 .root (.app2 .mul (.var "g") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.int (2))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (2)))) (.int (-1))))), ("I2", (.app2 .mul (.app2 .root (.app2 .mul (.var "g") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.int (2))) (.pow (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (2))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.int (-1)))))]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (0)), .ne (.app2 .add (.pow (.var "a") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2))))) (.int (0)), .ne (.app2 .add (.pow (.var "c") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int (2))))) (.int (0))]
  independent := ["a", "b", "c", "d", "e", "f", "g"]
  priority := 3502
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.1 Sine/4.1.2.3 (g sin)^p (a+b sin)^m (c+d sin)^n.m#12", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi04_01_03_01Rule010TwoPowersOfLinearInSinTimesLinearInSinReductionCopy : CalculusRule where
  id := "integration.release4173_4_1_3_1_r10"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.3.1 (a+b sin)^m (c+d sin)^n (A+B sin).m:10"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n"))) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2)))) (.app2 .add (.app2 .mul (.var "B") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "A")) (.var "d")))) (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (1)))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "n") (.int (1))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.var "n") (.int (1)))) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d")))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.var "n") (.int (1)))) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d")))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (1))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "n") (.int (1))))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "A")) (.var "d")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.app2 .mul (.int (-1)) (.int (2))))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "B")) (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (1))))) (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int (1))))))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "A") (.var "b")) (.var "d")) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int (1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "B")) (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "m")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")) (.app2 .add (.var "n") (.int (1)))))))) (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))))]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (0)), .eq (.app2 .add (.pow (.var "a") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2))))) (.int (0)), .ne (.app2 .add (.pow (.var "c") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int (2))))) (.int (0)), .gt (.var "m") (.app2 .mul (.int (1)) (.pow (.int (2)) (.int (-1)))), .gt (.int (-1)) (.var "n"), .int (.app2 .mul (.int (2)) (.var "m")), .or (.int (.app2 .mul (.int (2)) (.var "n"))) (.eq (.var "c") (.int (0)))]
  independent := ["A", "B", "a", "b", "c", "d", "e", "f", "m", "n"]
  priority := 3538
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.1 Sine/4.1.3.1 (a+b sin)^m (c+d sin)^n (A+B sin).m#10", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi04_01_03_01Rule011TwoPowersOfLinearInSinTimesLinearInSinReductionCopy : CalculusRule where
  id := "integration.release4173_4_1_3_1_r11"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.3.1 (a+b sin)^m (c+d sin)^n (A+B sin).m:11"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n"))) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "B")) (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (1)))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "n") (.int (1))))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int (1)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int (1)) (.pow (.app2 .mul (.var "d") (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int (1)))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (1))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n"))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "A")) (.var "d")) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int (1)))) (.app2 .mul (.var "B") (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (1))))) (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int (1))))))) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "A") (.var "b")) (.var "d")) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int (1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "B")) (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "m")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")) (.app2 .add (.app2 .mul (.int (2)) (.var "m")) (.var "n")))))) (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))))]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (0)), .eq (.app2 .add (.pow (.var "a") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2))))) (.int (0)), .ne (.app2 .add (.pow (.var "c") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int (2))))) (.int (0)), .gt (.var "m") (.app2 .mul (.int (1)) (.pow (.int (2)) (.int (-1)))), .ge (.var "n") (.int (-1)), .int (.app2 .mul (.int (2)) (.var "m")), .or (.int (.app2 .mul (.int (2)) (.var "n"))) (.eq (.var "c") (.int (0)))]
  independent := ["A", "B", "a", "b", "c", "d", "e", "f", "m", "n"]
  priority := 3539
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.1 Sine/4.1.3.1 (a+b sin)^m (c+d sin)^n (A+B sin).m#11", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi04_01_03_01Rule012TwoPowersOfLinearInSinTimesLinearInSinReductionCopy : CalculusRule where
  id := "integration.release4173_4_1_3_1_r12"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.3.1 (a+b sin)^m (c+d sin)^n (A+B sin).m:12"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n"))) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B"))) (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n"))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.app2 .add (.app2 .mul (.int (2)) (.var "m")) (.int (1)))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int (1)) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "b")) (.app2 .add (.app2 .mul (.int (2)) (.var "m")) (.int (1)))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int (1)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int (1)))))) (.app2 .add (.app2 .add (.app2 .mul (.var "A") (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.var "n")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.app2 .add (.var "m") (.int (1)))))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "B")) (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.var "m")) (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "n"))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "B")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n")))) (.app2 .mul (.app2 .mul (.var "A") (.var "b")) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int (1)))))) (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))))]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (0)), .eq (.app2 .add (.pow (.var "a") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2))))) (.int (0)), .ne (.app2 .add (.pow (.var "c") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int (2))))) (.int (0)), .gt (.app2 .mul (.int (-1)) (.pow (.int (2)) (.int (-1)))) (.var "m"), .gt (.var "n") (.int (0)), .int (.app2 .mul (.int (2)) (.var "m")), .or (.int (.app2 .mul (.int (2)) (.var "n"))) (.eq (.var "c") (.int (0)))]
  independent := ["A", "B", "a", "b", "c", "d", "e", "f", "m", "n"]
  priority := 3540
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.1 Sine/4.1.3.1 (a+b sin)^m (c+d sin)^n (A+B sin).m#12", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi04_01_05Rule025SinPowerTimesPowerOfLinearInCosAndSinExpansionCopy : CalculusRule where
  id := "integration.release4173_4_1_5_r25"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.5 trig^m (a cos+b sin)^n.m:25"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "m")) (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "n")))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.pow (.var "a") (.int (2))) (.pow (.var "b") (.int (2))))) (.var "I1")) (.app2 .mul (.app2 .mul (.int (2)) (.var "b")) (.var "I2"))) (.app2 .mul (.pow (.var "a") (.int (2))) (.var "I3")))
  integrals := [("I1", (.app2 .mul (.pow (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "m") (.int (2)))) (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int (2))))))), ("I2", (.app2 .mul (.pow (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "m") (.int (1)))) (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int (1))))))), ("I3", (.app2 .mul (.pow (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "m")) (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int (2)))))))]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int (2))) (.pow (.var "b") (.int (2)))) (.int (0)), .gt (.var "n") (.int (1)), .gt (.int (-1)) (.var "m")]
  independent := ["a", "b", "c", "d", "m", "n"]
  priority := 3658
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.1 Sine/4.1.5 trig^m (a cos+b sin)^n.m#25", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi04_01_05Rule026CosPowerTimesPowerOfLinearInCosAndSinExpansionCopy : CalculusRule where
  id := "integration.release4173_4_1_5_r26"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.5 trig^m (a cos+b sin)^n.m:26"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "m")) (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "n")))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.pow (.var "a") (.int (2))) (.pow (.var "b") (.int (2))))) (.var "I1")) (.app2 .mul (.app2 .mul (.int (2)) (.var "a")) (.var "I2"))) (.app2 .mul (.pow (.var "b") (.int (2))) (.var "I3")))
  integrals := [("I1", (.app2 .mul (.pow (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "m") (.int (2)))) (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int (2))))))), ("I2", (.app2 .mul (.pow (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "m") (.int (1)))) (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int (1))))))), ("I3", (.app2 .mul (.pow (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "m")) (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int (2)))))))]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int (2))) (.pow (.var "b") (.int (2)))) (.int (0)), .gt (.var "n") (.int (1)), .gt (.int (-1)) (.var "m")]
  independent := ["a", "b", "c", "d", "m", "n"]
  priority := 3659
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.1 Sine/4.1.5 trig^m (a cos+b sin)^n.m#26", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi04_01_05Rule027SinOverLinearInCosAndSinReductionCopy : CalculusRule where
  id := "integration.release4173_4_1_5_r27"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.5 trig^m (a cos+b sin)^n.m:27"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "x")) (.pow (.app2 .add (.pow (.var "a") (.int (2))) (.pow (.var "b") (.int (2)))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "a") (.pow (.app2 .add (.pow (.var "a") (.int (2))) (.pow (.var "b") (.int (2)))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int (2))) (.pow (.var "b") (.int (2)))) (.int (0))]
  independent := ["a", "b", "c", "d"]
  priority := 3660
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.1 Sine/4.1.5 trig^m (a cos+b sin)^n.m#27", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi04_01_05Rule041CosPowerTimesSinPowerOverLinearInCosAndSinExpansionCopy : CalculusRule where
  id := "integration.release4173_4_1_5_r41"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.5 trig^m (a cos+b sin)^n.m:41"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.pow (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "m")) (.pow (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n"))) (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .add (.pow (.var "a") (.int (2))) (.pow (.var "b") (.int (2)))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.var "a") (.pow (.app2 .add (.pow (.var "a") (.int (2))) (.pow (.var "b") (.int (2)))) (.int (-1)))) (.var "I2"))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "b")) (.pow (.app2 .add (.pow (.var "a") (.int (2))) (.pow (.var "b") (.int (2)))) (.int (-1)))) (.var "I3"))))
  integrals := [("I1", (.app2 .mul (.pow (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "m")) (.pow (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int (1))))))), ("I2", (.app2 .mul (.pow (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (1))))) (.pow (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n")))), ("I3", (.app2 .mul (.app2 .mul (.pow (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (1))))) (.pow (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int (1)))))) (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int (2))) (.pow (.var "b") (.int (2)))) (.int (0)), .int (.var "m"), .gt (.var "m") (.int (0)), .int (.var "n"), .gt (.var "n") (.int (0))]
  independent := ["a", "b", "c", "d", "m", "n"]
  priority := 3674
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.1 Sine/4.1.5 trig^m (a cos+b sin)^n.m#41", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi04_01_05Rule043CosPowerTimesSinPowerTimesPowerOfLinearInCosAndSinExpansionCopy : CalculusRule where
  id := "integration.release4173_4_1_5_r43"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.5 trig^m (a cos+b sin)^n.m:43"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.pow (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "m")) (.pow (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n"))) (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "p")))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .add (.pow (.var "a") (.int (2))) (.pow (.var "b") (.int (2)))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.var "a") (.pow (.app2 .add (.pow (.var "a") (.int (2))) (.pow (.var "b") (.int (2)))) (.int (-1)))) (.var "I2"))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "b")) (.pow (.app2 .add (.pow (.var "a") (.int (2))) (.pow (.var "b") (.int (2)))) (.int (-1)))) (.var "I3"))))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "m")) (.pow (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int (1)))))) (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.app2 .add (.var "p") (.int (1)))))), ("I2", (.app2 .mul (.app2 .mul (.pow (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (1))))) (.pow (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n"))) (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.app2 .add (.var "p") (.int (1)))))), ("I3", (.app2 .mul (.app2 .mul (.pow (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (1))))) (.pow (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int (1)))))) (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "p"))))]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int (2))) (.pow (.var "b") (.int (2)))) (.int (0)), .int (.var "m"), .gt (.var "m") (.int (0)), .int (.var "n"), .gt (.var "n") (.int (0)), .int (.var "p"), .gt (.int (0)) (.var "p")]
  independent := ["a", "b", "c", "d", "m", "n", "p"]
  priority := 3676
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.1 Sine/4.1.5 trig^m (a cos+b sin)^n.m#43", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi04_01_10Rule013LinearPowerTimesSinExpansionCopy : CalculusRule where
  id := "integration.release4173_4_1_10_r13"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.10 (c+d x)^m (a+b sin)^n.m:13"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "ImaginaryI") (.pow (.int (2)) (.int (-1)))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "ImaginaryI") (.pow (.int (2)) (.int (-1)))) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.app1 .exp (.app2 .mul (.app2 .mul (.int (-1)) (.var "ImaginaryI")) (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))), ("I2", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.app1 .exp (.app2 .mul (.var "ImaginaryI") (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))))]
  conditions := []
  independent := ["ImaginaryI", "c", "d", "e", "f", "m"]
  priority := 3879
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.1 Sine/4.1.10 (c+d x)^m (a+b sin)^n.m#13", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi04_01_10Rule032LinearPowerOverLinearInSinRewritingCopy : CalculusRule where
  id := "integration.release4173_4_1_10_r32"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.10 (c+d x)^m (a+b sin)^n.m:32"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1))))
  result := (.app2 .mul (.int (2)) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.app1 .exp (.app2 .mul (.var "ImaginaryI") (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "ImaginaryI") (.var "b")) (.app2 .mul (.app2 .mul (.int (2)) (.var "a")) (.app1 .exp (.app2 .mul (.var "ImaginaryI") (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "ImaginaryI")) (.var "b")) (.app1 .exp (.app2 .mul (.app2 .mul (.int (2)) (.var "ImaginaryI")) (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.int (-1)))))]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2))))) (.int (0)), .int (.var "m"), .gt (.var "m") (.int (0))]
  independent := ["ImaginaryI", "a", "b", "c", "d", "e", "f", "m"]
  priority := 3894
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.1 Sine/4.1.10 (c+d x)^m (a+b sin)^n.m#32", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi04_01_01_02Rule004CosPowerTimesPowerOfLinearInSinRewritingCopy : CalculusRule where
  id := "integration.release4173_4_1_12_r4"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m:4"
  x := "x"
  shape := .antiderivRec
  body := (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int (2))))))
  result := (.app2 .add (.app2 .mul (.app1 .cos (.var "c")) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app1 .sin (.var "c")) (.var "I2"))))
  integrals := [("I1", (.app1 .cos (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int (2)))))), ("I2", (.app1 .sin (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int (2))))))]
  conditions := []
  independent := ["c", "d", "e", "f"]
  priority := 3925
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#4", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi04_01_01_02Rule005CosPowerTimesPowerOfLinearInSinClosedFormCopy : CalculusRule where
  id := "integration.release4173_4_1_12_r5"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m:5"
  x := "x"
  shape := .antiderivRec
  body := (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "n")))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "ImaginaryI") (.pow (.int (2)) (.int (-1)))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "ImaginaryI") (.pow (.int (2)) (.int (-1)))) (.var "I2"))))
  integrals := [("I1", (.app1 .exp (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "ImaginaryI")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "ImaginaryI")) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "n")))))), ("I2", (.app1 .exp (.app2 .add (.app2 .mul (.var "c") (.var "ImaginaryI")) (.app2 .mul (.app2 .mul (.var "d") (.var "ImaginaryI")) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "n"))))))]
  conditions := [.int (.var "n"), .gt (.var "n") (.int (2))]
  independent := ["ImaginaryI", "c", "d", "e", "f", "n"]
  priority := 3926
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#5", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi04_01_01_02Rule006CosPowerTimesPowerOfLinearInSinReductionCopy : CalculusRule where
  id := "integration.release4173_4_1_12_r6"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m:6"
  x := "x"
  shape := .antiderivRec
  body := (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "n")))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int (1)) (.pow (.int (2)) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.int (1)) (.pow (.int (2)) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app1 .exp (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "ImaginaryI")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "ImaginaryI")) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "n")))))), ("I2", (.app1 .exp (.app2 .add (.app2 .mul (.var "c") (.var "ImaginaryI")) (.app2 .mul (.app2 .mul (.var "d") (.var "ImaginaryI")) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "n"))))))]
  conditions := [.int (.var "n"), .gt (.var "n") (.int (2))]
  independent := ["ImaginaryI", "c", "d", "e", "f", "n"]
  priority := 3927
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#6", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi04_01_01_02Rule015CosPowerTimesPowerOfLinearInSinReductionCopySecond : CalculusRule where
  id := "integration.release4173_4_1_12_r15"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m:15"
  x := "x"
  shape := .antiderivRec
  body := (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "n")))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "ImaginaryI") (.pow (.int (2)) (.int (-1)))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "ImaginaryI") (.pow (.int (2)) (.int (-1)))) (.var "I2"))))
  integrals := [("I1", (.app1 .exp (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "ImaginaryI")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "ImaginaryI")) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "n")))))), ("I2", (.app1 .exp (.app2 .add (.app2 .mul (.var "c") (.var "ImaginaryI")) (.app2 .mul (.app2 .mul (.var "d") (.var "ImaginaryI")) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "n"))))))]
  conditions := []
  independent := ["ImaginaryI", "c", "d", "e", "f", "n"]
  priority := 3936
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#15", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi04_01_01_02Rule016CosPowerOverLinearInSinReductionCopySecond : CalculusRule where
  id := "integration.release4173_4_1_12_r16"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m:16"
  x := "x"
  shape := .antiderivRec
  body := (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "n")))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int (1)) (.pow (.int (2)) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.int (1)) (.pow (.int (2)) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app1 .exp (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "ImaginaryI")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "ImaginaryI")) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "n")))))), ("I2", (.app1 .exp (.app2 .add (.app2 .mul (.var "c") (.var "ImaginaryI")) (.app2 .mul (.app2 .mul (.var "d") (.var "ImaginaryI")) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "n"))))))]
  conditions := []
  independent := ["ImaginaryI", "c", "d", "e", "f", "n"]
  priority := 3937
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#16", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi04_01_01_02Rule039SecPowerTimesPowerOfLinearInSinRewritingCopy : CalculusRule where
  id := "integration.release4173_4_1_12_r39"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m:39"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "ImaginaryI") (.pow (.int (2)) (.int (-1)))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "ImaginaryI") (.pow (.int (2)) (.int (-1)))) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.app1 .exp (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "ImaginaryI")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "ImaginaryI")) (.pow (.var "x") (.var "n"))))))), ("I2", (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.app1 .exp (.app2 .add (.app2 .mul (.var "c") (.var "ImaginaryI")) (.app2 .mul (.app2 .mul (.var "d") (.var "ImaginaryI")) (.pow (.var "x") (.var "n")))))))]
  conditions := [.int (.var "n"), .gt (.var "n") (.int (0))]
  independent := ["ImaginaryI", "c", "d", "e", "m", "n"]
  priority := 3960
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#39", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi04_01_12Rule040XPowerTimesCosOfBinomialExpansionCopy : CalculusRule where
  id := "integration.release4173_4_1_12_r40"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m:40"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int (1)) (.pow (.int (2)) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.int (1)) (.pow (.int (2)) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.app1 .exp (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "ImaginaryI")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "ImaginaryI")) (.pow (.var "x") (.var "n"))))))), ("I2", (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.app1 .exp (.app2 .add (.app2 .mul (.var "c") (.var "ImaginaryI")) (.app2 .mul (.app2 .mul (.var "d") (.var "ImaginaryI")) (.pow (.var "x") (.var "n")))))))]
  conditions := [.int (.var "n"), .gt (.var "n") (.int (0))]
  independent := ["ImaginaryI", "c", "d", "e", "m", "n"]
  priority := 3961
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#40", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi04_01_12Rule041XPowerTimesSquareOfSinOfBinomialExpansionCopy : CalculusRule where
  id := "integration.release4173_4_1_12_r41"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m:41"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))) (.pow (.int (2)) (.int (-1)))))) (.int (2))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int (1)) (.pow (.int (2)) (.int (-1)))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int (1)) (.pow (.int (2)) (.int (-1)))) (.var "I2"))))
  integrals := [("I1", (.pow (.var "x") (.var "m"))), ("I2", (.app2 .mul (.pow (.var "x") (.var "m")) (.app1 .cos (.app2 .add (.app2 .mul (.int (2)) (.var "a")) (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))))))]
  conditions := []
  independent := ["a", "b", "m", "n"]
  priority := 3962
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#41", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi04_01_12Rule043XPowerTimesPowerOfSinOfBinomialReductionCopy : CalculusRule where
  id := "integration.release4173_4_1_12_r43"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m:43"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int (1)))) (.pow (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.var "p"))) (.pow (.app2 .add (.var "m") (.int (1))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "p")) (.pow (.app2 .add (.var "m") (.int (1))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.pow (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int (1))))) (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))))))]
  conditions := [.int (.var "p"), .gt (.var "p") (.int (1)), .eq (.app2 .add (.var "m") (.var "n")) (.int (0)), .ne (.var "n") (.int (1)), .int (.var "n")]
  independent := ["a", "b", "m", "n", "p"]
  priority := 3964
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#43", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi04_01_12Rule073XPowerTimesSinOfBinomialExpansionCopy : CalculusRule where
  id := "integration.release4173_4_1_12_r73"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m:73"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "ImaginaryI") (.pow (.int (2)) (.int (-1)))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "ImaginaryI") (.pow (.int (2)) (.int (-1)))) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.app1 .exp (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "ImaginaryI")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "ImaginaryI")) (.pow (.var "x") (.var "n"))))))), ("I2", (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.app1 .exp (.app2 .add (.app2 .mul (.var "c") (.var "ImaginaryI")) (.app2 .mul (.app2 .mul (.var "d") (.var "ImaginaryI")) (.pow (.var "x") (.var "n")))))))]
  conditions := []
  independent := ["ImaginaryI", "c", "d", "e", "m", "n"]
  priority := 3994
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#73", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi04_01_12Rule074XPowerTimesCosOfBinomialExpansionCopy : CalculusRule where
  id := "integration.release4173_4_1_12_r74"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m:74"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int (1)) (.pow (.int (2)) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.int (1)) (.pow (.int (2)) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.app1 .exp (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "ImaginaryI")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "ImaginaryI")) (.pow (.var "x") (.var "n"))))))), ("I2", (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.app1 .exp (.app2 .add (.app2 .mul (.var "c") (.var "ImaginaryI")) (.app2 .mul (.app2 .mul (.var "d") (.var "ImaginaryI")) (.pow (.var "x") (.var "n")))))))]
  conditions := []
  independent := ["ImaginaryI", "c", "d", "e", "m", "n"]
  priority := 3995
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#74", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi04_01_12Rule095XPowerTimesPowerOfSinOfBinomialTimesCosOfBinomialReductionCopyFirst : CalculusRule where
  id := "integration.release4173_4_1_12_r95"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m:95"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.var "p"))) (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int (1)))) (.pow (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.app2 .add (.var "p") (.int (1))))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int (1)))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int (1))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int (1)))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n")))) (.pow (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.app2 .add (.var "p") (.int (1))))))]
  conditions := [.gt (.var "n") (.int (0)), .gt (.app2 .add (.var "m") (.int (1))) (.var "n"), .ne (.var "p") (.int (-1))]
  independent := ["a", "b", "m", "n", "p"]
  priority := 4014
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#95", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section
open OSR OSR.Calculus OSR.Toolkit OSR.SymbolicDerivative Filter Topology

/-- Over ℂ, a square root defined near `t` (radicand off the negative reals or zero) has its
radicand off the cut at `t` unless the radicand has a double zero there: a radicand with a
simple zero at `t` takes negative real values arbitrarily close to `t`. -/
theorem Section04_01_05.mem_slitPlane_of_eventually_mem_or_eq_zero {u : ℂ → ℂ} {u' t : ℂ} (hu : HasStrictDerivAt u u' t)
    (h : ∀ᶠ v in 𝓝 t, u v ∈ Complex.slitPlane ∨ u v = 0) (h0 : u t = 0 → u' ≠ 0) :
    u t ∈ Complex.slitPlane := by
  rcases h.self_of_nhds with hs | hz
  · exact hs
  · exfalso
    have hmap := hu.map_nhds_eq (h0 hz)
    have h' : ∀ᶠ w in 𝓝 (u t), w ∈ Complex.slitPlane ∨ w = 0 := by
      rw [← hmap]; exact Filter.eventually_map.2 h
    rw [hz] at h'
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 h'
    have hw := hball (y := ((-(ε / 2) : ℝ) : ℂ)) (by
      rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos (by linarith)]
      linarith)
    rcases hw with hw | hw
    · rw [Complex.mem_slitPlane_iff] at hw
      simp at hw
      linarith
    · have : (-(ε / 2) : ℝ) = 0 := by exact_mod_cast hw
      linarith

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_01_05Rule029SinPowerOverLinearInCosAndSinReduction with non-degeneracy conditions (numerically checked) -/
def rubi04_01_05Rule029SinPowerOverLinearInCosAndSinReductionNondegenerate : CalculusRule where
  id := "integration.rubi04_01_05Rule029SinPowerOverLinearInCosAndSinReductionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.5 trig^m (a cos+b sin)^n:29"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "m")) (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2)))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.pow (.var "a") (.int 2)) (.pow (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.pow (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))),
    ("I2", (.app2 .mul (.pow (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "m"]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0),
    .gt (.var "m") (.int 1),
    .ne (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2)))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.int 0)]
  priority := 13028
  description := "RUBI 4.1.5 #29"
  provenance := _root_.OSR.Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.5 trig^m (a cos+b sin)^n:29" "4 Trig functions/4.1 Sine/4.1.5 trig^m (a cos+b sin)^n.m#29"

end

section
open OSR OSR.Calculus OSR.Toolkit OSR.SymbolicDerivative Filter Topology

set_option maxHeartbeats 3000000 in
/-- RUBI rubi04_01_05Rule029SinPowerOverLinearInCosAndSinReductionNondegenerate: explicit term by the symbolic derivative. -/
theorem rubi04_01_05Rule029SinPowerOverLinearInCosAndSinReductionNondegenerate_holds_complex_integer_exponents : rubi04_01_05Rule029SinPowerOverLinearInCosAndSinReductionNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi04_01_05Rule029SinPowerOverLinearInCosAndSinReductionNondegenerate.conditions rubi04_01_05Rule029SinPowerOverLinearInCosAndSinReductionNondegenerate.body rubi04_01_05Rule029SinPowerOverLinearInCosAndSinReductionNondegenerate.result rubi04_01_05Rule029SinPowerOverLinearInCosAndSinReductionNondegenerate.integrals
  have hm1 : FieldInterpretation.complex.toInt? (-1 : ℂ) = some (-1) := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex (-1)
  have hm2 : FieldInterpretation.complex.toInt? (-2 : ℂ) = some (-2) := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex (-2)
  have h2 : FieldInterpretation.complex.toInt? (2 : ℂ) = some 2 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex 2
  have hm11 : FieldInterpretation.complex.toInt? (-1 + -1 : ℂ) = some (-2) := by
    rw [show (-1 + -1 : ℂ) = -2 by norm_num]; exact hm2
  have hn1 : FieldInterpretation.complex.toInt? (1 : ℂ) = some 1 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex 1
  have hn3 : FieldInterpretation.complex.toInt? (3 : ℂ) = some 3 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex 3
  have hn21 : FieldInterpretation.complex.toInt? (2 + -1 : ℂ) = some 1 := by rw [show (2 + -1 : ℂ) = 1 by norm_num]; exact hn1
  have hn31 : FieldInterpretation.complex.toInt? (3 + -1 : ℂ) = some 2 := by rw [show (3 + -1 : ℂ) = 2 by norm_num]; exact h2
  have hn32 : FieldInterpretation.complex.toInt? (3 + -2 : ℂ) = some 1 := by rw [show (3 + -2 : ℂ) = 1 by norm_num]; exact hn1
  have hn10 : FieldInterpretation.complex.toInt? (1 + -1 : ℂ) = some 0 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex 0
  have hn4 : FieldInterpretation.complex.toInt? (4 : ℂ) = some 4 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex 4
  have hn5 : FieldInterpretation.complex.toInt? (5 : ℂ) = some 5 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex 5
  have hn6 : FieldInterpretation.complex.toInt? (6 : ℂ) = some 6 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex 6
  have hn7 : FieldInterpretation.complex.toInt? (7 : ℂ) = some 7 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex 7
  have hn8 : FieldInterpretation.complex.toInt? (8 : ℂ) = some 8 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex 8
  have hmm3 : FieldInterpretation.complex.toInt? (-3 : ℂ) = some (-3) := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex (-3)
  have hmm4 : FieldInterpretation.complex.toInt? (-4 : ℂ) = some (-4) := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex (-4)
  have hmm5 : FieldInterpretation.complex.toInt? (-5 : ℂ) = some (-5) := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex (-5)
  have hmm6 : FieldInterpretation.complex.toInt? (-6 : ℂ) = some (-6) := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex (-6)
  have dln : ∀ z : ℂ, FieldInterpretation.complex.lnDefined z ↔ z ≠ 0 := fun _ => Iff.rfl
  have dtan : ∀ z : ℂ, FieldInterpretation.complex.tanDefined z ↔ Complex.cos z ≠ 0 := fun _ => Iff.rfl
  have dsec : ∀ z : ℂ, FieldInterpretation.complex.fnDefined .sec z ↔ Complex.cos z ≠ 0 := fun _ => Iff.rfl
  have dcsc : ∀ z : ℂ, FieldInterpretation.complex.fnDefined .csc z ↔ Complex.sin z ≠ 0 := fun _ => Iff.rfl
  have dcot : ∀ z : ℂ, FieldInterpretation.complex.fnDefined .cot z ↔ Complex.sin z ≠ 0 := fun _ => Iff.rfl
  have dcsch : ∀ z : ℂ, FieldInterpretation.complex.fnDefined .csch z ↔ Complex.sinh z ≠ 0 := fun _ => Iff.rfl
  have dtanh : ∀ z : ℂ, FieldInterpretation.complex.fnDefined .tanh z ↔ Complex.cosh z ≠ 0 := fun _ => Iff.rfl
  have dsech : ∀ z : ℂ, FieldInterpretation.complex.fnDefined .sech z ↔ Complex.cosh z ≠ 0 := fun _ => Iff.rfl
  have fsec : ∀ z : ℂ, FieldInterpretation.complex.fn .sec z = 1 / Complex.cos z := fun _ => rfl
  have fcsc : ∀ z : ℂ, FieldInterpretation.complex.fn .csc z = 1 / Complex.sin z := fun _ => rfl
  have fcot : ∀ z : ℂ, FieldInterpretation.complex.fn .cot z = Complex.cos z / Complex.sin z := fun z => Complex.cot_eq_cos_div_sin z
  have ftanh : ∀ z : ℂ, FieldInterpretation.complex.fn .tanh z = Complex.sinh z / Complex.cosh z := fun z => Complex.tanh_eq_sinh_div_cosh z
  have fsech : ∀ z : ℂ, FieldInterpretation.complex.fn .sech z = 1 / Complex.cosh z := fun _ => rfl
  have fcsch : ∀ z : ℂ, FieldInterpretation.complex.fn .csch z = 1 / Complex.sinh z := fun _ => rfl
  have fsinh : ∀ z : ℂ, FieldInterpretation.complex.fn .sinh z = Complex.sinh z := fun _ => rfl
  have fcosh : ∀ z : ℂ, FieldInterpretation.complex.fn .cosh z = Complex.cosh z := fun _ => rfl
  have ftan : ∀ z : ℂ, FieldInterpretation.complex.tan z = Complex.sin z / Complex.cos z := fun z => Complex.tan_eq_sin_div_cos z
  have fsin : ∀ z : ℂ, FieldInterpretation.complex.sin z = Complex.sin z := fun _ => rfl
  have fcos : ∀ z : ℂ, FieldInterpretation.complex.cos z = Complex.cos z := fun _ => rfl
  have fexp : ∀ z : ℂ, FieldInterpretation.complex.exp z = Complex.exp z := fun _ => rfl
  have drootC : ∀ z n : ℂ, FieldInterpretation.complex.root z n = ComplexFunctions.sqrt z := fun _ _ => rfl
  have drootDC : ∀ z n : ℂ, FieldInterpretation.complex.rootDefined z n ↔
      intValue? n = some 2 ∧ (z ∈ Complex.slitPlane ∨ z = 0) := fun _ _ => Iff.rfl
  have hiv2 : intValue? (2 : ℂ) = some 2 := by simpa using intValue?_intCast (α := ℂ) 2
  have fsq : ∀ z : ℂ, ComplexFunctions.sqrt z ^ 2 = z := fun z => Complex.cpow_ofNat_inv_pow z 2
  have fsqZ : ∀ z : ℂ, ComplexFunctions.sqrt z ^ (2 : ℤ) = z := fun z => by
    rw [zpow_ofNat]; exact Complex.cpow_ofNat_inv_pow z 2
  have fsqz : ∀ z : ℂ, ComplexFunctions.sqrt z = 0 ↔ z = 0 := by
    intro z
    constructor
    · intro h
      have h2 := Complex.cpow_ofNat_inv_pow z 2
      simp only [ComplexFunctions.sqrt] at h
      rw [h] at h2
      simpa using h2.symm
    · intro h
      subst h
      exact Complex.zero_cpow (by norm_num)
  refine two_integral_reduction_holds_on_open DerivativeLaws.complex _ (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2)))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.int (-1)))) ((rubi04_01_05Rule029SinPowerOverLinearInCosAndSinReductionNondegenerate.integrals[0]!).2) ((rubi04_01_05Rule029SinPowerOverLinearInCosAndSinReductionNondegenerate.integrals[1]!).2) (.app2 .mul (.var "b") (.pow (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int (-1)))) (.app2 .mul (.pow (.var "a") (.int 2)) (.pow (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int (-1)))) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hkm : FieldInterpretation.complex.toInt? (env "m") with _ | km
  · exfalso
    have h0 := hF.self_of_nhds
    simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi04_01_05Rule029SinPowerOverLinearInCosAndSinReductionNondegenerate, Defined, eval, hkm, hm1, h2] at h0
  have hem : env "m" = (km : ℂ) := (FieldInterpretation.complex.toInt?_eq _ _).1 hkm
  have hom1 : FieldInterpretation.complex.toInt? ((-1 : ℂ) + (km : ℂ)) = some (-1 + km) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hqm1 : FieldInterpretation.complex.toInt? ((km : ℂ) + (-1 : ℂ)) = some (km + -1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hom2 : FieldInterpretation.complex.toInt? ((1 : ℂ) + (km : ℂ)) = some (1 + km) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hqm2 : FieldInterpretation.complex.toInt? ((km : ℂ) + (1 : ℂ)) = some (km + 1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hom3 : FieldInterpretation.complex.toInt? ((-2 : ℂ) + (km : ℂ)) = some (-2 + km) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hqm3 : FieldInterpretation.complex.toInt? ((km : ℂ) + (-2 : ℂ)) = some (km + -2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hom4 : FieldInterpretation.complex.toInt? ((2 : ℂ) + (km : ℂ)) = some (2 + km) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hqm4 : FieldInterpretation.complex.toInt? ((km : ℂ) + (2 : ℂ)) = some (km + 2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hsm1 : FieldInterpretation.complex.toInt? ((km : ℂ) - 1) = some (km - 1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hsm2 : FieldInterpretation.complex.toInt? ((km : ℂ) - 2) = some (km - 2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegm1 : FieldInterpretation.complex.toInt? (-(km : ℂ) - 1) = some (-km - 1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegpm1 : FieldInterpretation.complex.toInt? (-(km : ℂ) + 1) = some (-km + 1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegm2 : FieldInterpretation.complex.toInt? (-(km : ℂ) - 2) = some (-km - 2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegpm2 : FieldInterpretation.complex.toInt? (-(km : ℂ) + 2) = some (-km + 2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegm3 : FieldInterpretation.complex.toInt? (-(km : ℂ) - 3) = some (-km - 3) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegpm3 : FieldInterpretation.complex.toInt? (-(km : ℂ) + 3) = some (-km + 3) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hmlm2 : FieldInterpretation.complex.toInt? ((2 : ℂ) * (km : ℂ)) = some (2 * km) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hmrm2 : FieldInterpretation.complex.toInt? ((km : ℂ) * 2) = some (km * 2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hmlm3 : FieldInterpretation.complex.toInt? ((3 : ℂ) * (km : ℂ)) = some (3 * km) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hmrm3 : FieldInterpretation.complex.toInt? ((km : ℂ) * 3) = some (km * 3) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hmlm4 : FieldInterpretation.complex.toInt? ((4 : ℂ) * (km : ℂ)) = some (4 * km) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hmrm4 : FieldInterpretation.complex.toInt? ((km : ℂ) * 4) = some (km * 4) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hneg0m : FieldInterpretation.complex.toInt? (-(km : ℂ)) = some (-km) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm00 : FieldInterpretation.complex.toInt? ((km : ℂ) + -2 + -2) = some (km + -2 + -2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm01 : FieldInterpretation.complex.toInt? ((km : ℂ) + -2 + -1) = some (km + -2 + -1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm02 : FieldInterpretation.complex.toInt? ((km : ℂ) + -2 + 1) = some (km + -2 + 1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm03 : FieldInterpretation.complex.toInt? ((km : ℂ) + -2 + 2) = some (km + -2 + 2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm10 : FieldInterpretation.complex.toInt? ((km : ℂ) + -1 + -2) = some (km + -1 + -2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm11 : FieldInterpretation.complex.toInt? ((km : ℂ) + -1 + -1) = some (km + -1 + -1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm12 : FieldInterpretation.complex.toInt? ((km : ℂ) + -1 + 1) = some (km + -1 + 1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm13 : FieldInterpretation.complex.toInt? ((km : ℂ) + -1 + 2) = some (km + -1 + 2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm20 : FieldInterpretation.complex.toInt? ((km : ℂ) + 1 + -2) = some (km + 1 + -2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm21 : FieldInterpretation.complex.toInt? ((km : ℂ) + 1 + -1) = some (km + 1 + -1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm22 : FieldInterpretation.complex.toInt? ((km : ℂ) + 1 + 1) = some (km + 1 + 1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm23 : FieldInterpretation.complex.toInt? ((km : ℂ) + 1 + 2) = some (km + 1 + 2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm30 : FieldInterpretation.complex.toInt? ((km : ℂ) + 2 + -2) = some (km + 2 + -2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm31 : FieldInterpretation.complex.toInt? ((km : ℂ) + 2 + -1) = some (km + 2 + -1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm32 : FieldInterpretation.complex.toInt? ((km : ℂ) + 2 + 1) = some (km + 2 + 1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm33 : FieldInterpretation.complex.toInt? ((km : ℂ) + 2 + 2) = some (km + 2 + 2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hkmp1 : FieldInterpretation.complex.toInt? (env "m" + 1) = some (km + 1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by rw [(FieldInterpretation.complex.toInt?_eq _ _).1 hkm]; push_cast; ring)
  have hkmp2 : FieldInterpretation.complex.toInt? (env "m" + 2) = some (km + 2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by rw [(FieldInterpretation.complex.toInt?_eq _ _).1 hkm]; push_cast; ring)
  have hkmm1 : FieldInterpretation.complex.toInt? (env "m" + -1) = some (km + -1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by rw [(FieldInterpretation.complex.toInt?_eq _ _).1 hkm]; push_cast; ring)
  have hkmm2 : FieldInterpretation.complex.toInt? (env "m" + -2) = some (km + -2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by rw [(FieldInterpretation.complex.toInt?_eq _ _).1 hkm]; push_cast; ring)
  have hbm1gt : 1 < km := by
    have h := hcs (.gt (.var "m") (.int 1)) (by simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi04_01_05Rule029SinPowerOverLinearInCosAndSinReductionNondegenerate])
    simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, Condition.Holds, Defined, eval, FieldInterpretation.complex, hem, Complex.ext_iff] at h
    first
    | exact_mod_cast h
    | exact_mod_cast h.2.2
    | exact_mod_cast h.2
    | (obtain ⟨-, -, h⟩ := h; exact_mod_cast h)
    | (rcases h with h | h <;> first | exact_mod_cast h.le | exact_mod_cast h.ge | exact_mod_cast h.2.2.le | exact_mod_cast h.symm.le | exact_mod_cast h.symm.ge)
  have h0 := hF.self_of_nhds
  simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi04_01_05Rule029SinPowerOverLinearInCosAndSinReductionNondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hmlm2, hmlm3, hmlm4, hmrm2, hmrm3, hmrm4, hneg0m, hnegm1, hnegm2, hnegm3, hnegpm1, hnegpm2, hnegpm3, hkm, hkmp1, hkmp2, hkmm1, hkmm2, hem, hom1, hqm1, hom2, hqm2, hom3, hqm3, hom4, hqm4, FieldInterpretation.toInt?_cast] at h0
  try casesm* _ ∧ _
  have hc0 := hcs (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0)) (by simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi04_01_05Rule029SinPowerOverLinearInCosAndSinReductionNondegenerate])
  simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, Condition.Holds, Defined, eval, hm1, hm2, h2, hn1, hn3] at hc0
  have hc2 := hcs (.ne (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2)))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.int 0)) (by simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi04_01_05Rule029SinPowerOverLinearInCosAndSinReductionNondegenerate])
  simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, Condition.Holds, Defined, eval, hm1, hm2, h2, hn1, hn3] at hc2
  try simp only [hem, Int.cast_eq_zero, ne_eq] at hc0 hc2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi04_01_05Rule029SinPowerOverLinearInCosAndSinReductionNondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc2, hmlm2, hmlm3, hmlm4, hmrm2, hmrm3, hmrm4, hneg0m, hnegm1, hnegm2, hnegm3, hnegpm1, hnegpm2, hnegpm3, hkm, hkmp1, hkmp2, hkmm1, hkmm2, hem, hom1, hqm1, hom2, hqm2, hom3, hqm3, hom4, hqm4, FieldInterpretation.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (rcases lt_or_ge km 0 with hsm | hsm <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega)) <;> (simp_all; done))
    | (rcases lt_or_ge km 0 with hsm | hsm <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega)) <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi04_01_05Rule029SinPowerOverLinearInCosAndSinReductionNondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc2, hmlm2, hmlm3, hmlm4, hmrm2, hmrm3, hmrm4, hneg0m, hnegm1, hnegm2, hnegm3, hnegpm1, hnegpm2, hnegpm3, hkm, hkmp1, hkmp2, hkmm1, hkmm2, hem, hom1, hqm1, hom2, hqm2, hom3, hqm3, hom4, hqm4, FieldInterpretation.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (rcases lt_or_ge km 0 with hsm | hsm <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega)) <;> (simp_all; done))
    | (rcases lt_or_ge km 0 with hsm | hsm <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega)) <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi04_01_05Rule029SinPowerOverLinearInCosAndSinReductionNondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc2, hmlm2, hmlm3, hmlm4, hmrm2, hmrm3, hmrm4, hneg0m, hnegm1, hnegm2, hnegm3, hnegpm1, hnegpm2, hnegpm3, hkm, hkmp1, hkmp2, hkmm1, hkmm2, hem, hom1, hqm1, hom2, hqm2, hom3, hqm3, hom4, hqm4, FieldInterpretation.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (rcases lt_or_ge km 0 with hsm | hsm <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega)) <;> (simp_all; done))
    | (rcases lt_or_ge km 0 with hsm | hsm <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega)) <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi04_01_05Rule029SinPowerOverLinearInCosAndSinReductionNondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc2, hmlm2, hmlm3, hmlm4, hmrm2, hmrm3, hmrm4, hneg0m, hnegm1, hnegm2, hnegm3, hnegpm1, hnegpm2, hnegpm3, hkm, hkmp1, hkmp2, hkmm1, hkmm2, hem, hom1, hqm1, hom2, hqm2, hom3, hqm3, hom4, hqm4, FieldInterpretation.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (rcases lt_or_ge km 0 with hsm | hsm <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega)) <;> (simp_all; done))
    | (rcases lt_or_ge km 0 with hsm | hsm <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega)) <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi04_01_05Rule029SinPowerOverLinearInCosAndSinReductionNondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc2, hmlm2, hmlm3, hmlm4, hmrm2, hmrm3, hmrm4, hneg0m, hnegm1, hnegm2, hnegm3, hnegpm1, hnegpm2, hnegpm3, hkm, hkmp1, hkmp2, hkmm1, hkmm2, hem, hom1, hqm1, hom2, hqm2, hom3, hqm3, hom4, hqm4, FieldInterpretation.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (rcases lt_or_ge km 0 with hsm | hsm <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega)) <;> (simp_all; done))
    | (rcases lt_or_ge km 0 with hsm | hsm <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega)) <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi04_01_05Rule029SinPowerOverLinearInCosAndSinReductionNondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc2, hmlm2, hmlm3, hmlm4, hmrm2, hmrm3, hmrm4, hneg0m, hnegm1, hnegm2, hnegm3, hnegpm1, hnegpm2, hnegpm3, hkm, hkmp1, hkmp2, hkmm1, hkmm2, hem, hom1, hqm1, hom2, hqm2, hom3, hqm3, hom4, hqm4, FieldInterpretation.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (rcases lt_or_ge km 0 with hsm | hsm <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega)) <;> (simp_all; done))
    | (rcases lt_or_ge km 0 with hsm | hsm <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega)) <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi04_01_05Rule029SinPowerOverLinearInCosAndSinReductionNondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc2, hmlm2, hmlm3, hmlm4, hmrm2, hmrm3, hmrm4, hneg0m, hnegm1, hnegm2, hnegm3, hnegpm1, hnegpm2, hnegpm3, hkm, hkmp1, hkmp2, hkmm1, hkmm2, hem, hom1, hqm1, hom2, hqm2, hom3, hqm3, hom4, hqm4, FieldInterpretation.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (rcases lt_or_ge km 0 with hsm | hsm <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega)) <;> (simp_all; done))
    | (rcases lt_or_ge km 0 with hsm | hsm <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega)) <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi04_01_05Rule029SinPowerOverLinearInCosAndSinReductionNondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc2, hmlm2, hmlm3, hmlm4, hmrm2, hmrm3, hmrm4, hneg0m, hnegm1, hnegm2, hnegm3, hnegpm1, hnegpm2, hnegpm3, hkm, hkmp1, hkmp2, hkmm1, hkmm2, hem, hom1, hqm1, hom2, hqm2, hom3, hqm3, hom4, hqm4, FieldInterpretation.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (rcases lt_or_ge km 0 with hsm | hsm <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega)) <;> (simp_all; done))
    | (rcases lt_or_ge km 0 with hsm | hsm <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega)) <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi04_01_05Rule029SinPowerOverLinearInCosAndSinReductionNondegenerate, eval, derivativeExpr, hm1, hm2, h2, hm11, hn1, hn3, hn21, hn31, hn32, hn10, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc2, hem, hsm1, hsm2, hmlm2, hmlm3, hmlm4, hmrm2, hmrm3, hmrm4, hneg0m, hnegm1, hnegm2, hnegm3, hnegpm1, hnegpm2, hnegpm3, hwm00, hwm01, hwm02, hwm03, hwm10, hwm11, hwm12, hwm13, hwm20, hwm21, hwm22, hwm23, hwm30, hwm31, hwm32, hwm33, hom1, hqm1, hom2, hqm2, hom3, hqm3, hom4, hqm4, FieldInterpretation.toInt?_cast]
    try have hqmm30 : (km : ℂ) - 3 ≠ 0 := by exact_mod_cast (show km - 3 ≠ 0 by omega)
    try have hqmm31 : -3 + (km : ℂ) ≠ 0 := by exact_mod_cast (show km - 3 ≠ 0 by omega)
    try have hqmm20 : (km : ℂ) - 2 ≠ 0 := by exact_mod_cast (show km - 2 ≠ 0 by omega)
    try have hqmm21 : -2 + (km : ℂ) ≠ 0 := by exact_mod_cast (show km - 2 ≠ 0 by omega)
    try have hqmm10 : (km : ℂ) - 1 ≠ 0 := by exact_mod_cast (show km - 1 ≠ 0 by omega)
    try have hqmm11 : -1 + (km : ℂ) ≠ 0 := by exact_mod_cast (show km - 1 ≠ 0 by omega)
    try have hqmp00 : (km : ℂ) ≠ 0 := by exact_mod_cast (show km ≠ 0 by omega)
    try have hqmp10 : (km : ℂ) + 1 ≠ 0 := by exact_mod_cast (show km + 1 ≠ 0 by omega)
    try have hqmp11 : 1 + (km : ℂ) ≠ 0 := by exact_mod_cast (show km + 1 ≠ 0 by omega)
    try have hqmp20 : (km : ℂ) + 2 ≠ 0 := by exact_mod_cast (show km + 2 ≠ 0 by omega)
    try have hqmp21 : 2 + (km : ℂ) ≠ 0 := by exact_mod_cast (show km + 2 ≠ 0 by omega)
    try have hqmp30 : (km : ℂ) + 3 ≠ 0 := by exact_mod_cast (show km + 3 ≠ 0 by omega)
    try have hqmp31 : 3 + (km : ℂ) ≠ 0 := by exact_mod_cast (show km + 3 ≠ 0 by omega)
    try rw [show (-2 + km : ℤ) = km + -2 by ring]
    try rw [show (km - 2 : ℤ) = km + -2 by ring]
    try rw [show (-2 + km : ℤ) = km + -2 by ring]
    try rw [show (km + -1 + -1 : ℤ) = km + -2 by ring]
    try rw [show (-1 + (km + -1) : ℤ) = km + -2 by ring]
    try rw [show (-1 + km : ℤ) = km + -1 by ring]
    try rw [show (km - 1 : ℤ) = km + -1 by ring]
    try rw [show (-1 + km : ℤ) = km + -1 by ring]
    try rw [show (km + -2 + 1 : ℤ) = km + -1 by ring]
    try rw [show (km + 1 + -2 : ℤ) = km + -1 by ring]
    try rw [show (-2 + (km + 1) : ℤ) = km + -1 by ring]
    try rw [show (1 + (km + -2) : ℤ) = km + -1 by ring]
    try rw [show (km + -2 + 2 : ℤ) = km by ring]
    try rw [show (km + -1 + 1 : ℤ) = km by ring]
    try rw [show (km + 1 + -1 : ℤ) = km by ring]
    try rw [show (km + 2 + -2 : ℤ) = km by ring]
    try rw [show (-2 + (km + 2) : ℤ) = km by ring]
    try rw [show (-1 + (km + 1) : ℤ) = km by ring]
    try rw [show (1 + (km + -1) : ℤ) = km by ring]
    try rw [show (2 + (km + -2) : ℤ) = km by ring]
    first
    | (have hz0 : (Complex.sin (env "c" + (env "d" * t))) ≠ 0 ∨ 0 ≤ km + -2 := by
        first
        | exact Or.inr (by omega)
        | (rcases lt_or_ge (km + -2) 0 with hzz | hzz
           · left; first | assumption | (simp_all; done) | tauto
           · exact Or.inr hzz))
    | (rcases ne_or_eq ((Complex.sin (env "c" + (env "d" * t)))) 0 with hb0 | hb0
       on_goal 2 =>
         first
         | (simp only [hb0, zero_zpow_eq] at *
            split_ifs <;> first | (exfalso; omega) | (field_simp; ring1) | (simp_all; done) | grind)
         | grind
       have hz0 : (Complex.sin (env "c" + (env "d" * t))) ≠ 0 ∨ 0 ≤ km + -2 := Or.inl hb0)
    try rw [show (Complex.sin (env "c" + (env "d" * t))) ^ (km + -1) = (Complex.sin (env "c" + (env "d" * t))) ^ (km + -2) * (Complex.sin (env "c" + (env "d" * t))) ^ 1 from by
      have := zpow_add_natCast_of_division_ring ((Complex.sin (env "c" + (env "d" * t)))) (km + -2) 1 hz0
      rwa [show km + -2 + ((1 : ℕ) : ℤ) = km + -1 by push_cast; ring] at this]
    try rw [show (Complex.sin (env "c" + (env "d" * t))) ^ (km) = (Complex.sin (env "c" + (env "d" * t))) ^ (km + -2) * (Complex.sin (env "c" + (env "d" * t))) ^ 2 from by
      have := zpow_add_natCast_of_division_ring ((Complex.sin (env "c" + (env "d" * t)))) (km + -2) 2 hz0
      rwa [show km + -2 + ((2 : ℕ) : ℤ) = km by push_cast; ring] at this]
    set P0 := (Complex.sin (env "c" + (env "d" * t))) ^ (km + -2) with hP0
    try casesm* _ ∧ _
    first
    | (field_simp
       ring1)
    | (linear_combination (norm := skip) ((((Complex.cos (env "c" + (env "d" * t))) * P0 * (env "a" ^ 5)) + ((Complex.sin (env "c" + (env "d" * t))) * env "b" * P0 * (env "a" ^ 4)) + ((Complex.sin (env "c" + (env "d" * t))) * P0 * (env "a" ^ 2) * (env "b" ^ 3)) + ((Complex.cos (env "c" + (env "d" * t))) * P0 * (env "a" ^ 3) * (env "b" ^ 2))) / (((env "a" ^ 2) + (env "b" ^ 2)) * (((Complex.sin (env "c" + (env "d" * t))) * env "b") + ((Complex.cos (env "c" + (env "d" * t))) * env "a")) * (((Complex.sin (env "c" + (env "d" * t))) * (env "b" ^ 3)) + ((Complex.cos (env "c" + (env "d" * t))) * (env "a" ^ 3)) + ((Complex.sin (env "c" + (env "d" * t))) * env "b" * (env "a" ^ 2)) + ((Complex.cos (env "c" + (env "d" * t))) * env "a" * (env "b" ^ 2))))) * (Complex.sin_sq_add_cos_sq (env "c" + (env "d" * t))); field_simp; ring1)
    | (field_simp
       first | grind | grind [Complex.sin_sq_add_cos_sq] | (try ring_nf at *); grind)

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_01_05Rule030CosPowerOverLinearInCosAndSinReduction with non-degeneracy conditions (numerically checked) -/
def rubi04_01_05Rule030CosPowerOverLinearInCosAndSinReductionNondegenerate : CalculusRule where
  id := "integration.rubi04_01_05Rule030CosPowerOverLinearInCosAndSinReductionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.5 trig^m (a cos+b sin)^n:30"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "m")) (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.pow (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2)))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.var "a") (.pow (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.pow (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))),
    ("I2", (.app2 .mul (.pow (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "m"]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0),
    .gt (.var "m") (.int 1),
    .ne (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2)))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.int 0)]
  priority := 13117
  description := "RUBI 4.1.5 #30"
  provenance := _root_.OSR.Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.5 trig^m (a cos+b sin)^n:30" "4 Trig functions/4.1 Sine/4.1.5 trig^m (a cos+b sin)^n.m#30"

end

section
open OSR OSR.Calculus OSR.Toolkit OSR.SymbolicDerivative Filter Topology

set_option maxHeartbeats 3000000 in
/-- RUBI rubi04_01_05Rule030CosPowerOverLinearInCosAndSinReductionNondegenerate: explicit term by the symbolic derivative. -/
theorem rubi04_01_05Rule030CosPowerOverLinearInCosAndSinReductionNondegenerate_holds_complex_integer_exponents : rubi04_01_05Rule030CosPowerOverLinearInCosAndSinReductionNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi04_01_05Rule030CosPowerOverLinearInCosAndSinReductionNondegenerate.conditions rubi04_01_05Rule030CosPowerOverLinearInCosAndSinReductionNondegenerate.body rubi04_01_05Rule030CosPowerOverLinearInCosAndSinReductionNondegenerate.result rubi04_01_05Rule030CosPowerOverLinearInCosAndSinReductionNondegenerate.integrals
  have hm1 : FieldInterpretation.complex.toInt? (-1 : ℂ) = some (-1) := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex (-1)
  have hm2 : FieldInterpretation.complex.toInt? (-2 : ℂ) = some (-2) := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex (-2)
  have h2 : FieldInterpretation.complex.toInt? (2 : ℂ) = some 2 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex 2
  have hm11 : FieldInterpretation.complex.toInt? (-1 + -1 : ℂ) = some (-2) := by
    rw [show (-1 + -1 : ℂ) = -2 by norm_num]; exact hm2
  have hn1 : FieldInterpretation.complex.toInt? (1 : ℂ) = some 1 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex 1
  have hn3 : FieldInterpretation.complex.toInt? (3 : ℂ) = some 3 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex 3
  have hn21 : FieldInterpretation.complex.toInt? (2 + -1 : ℂ) = some 1 := by rw [show (2 + -1 : ℂ) = 1 by norm_num]; exact hn1
  have hn31 : FieldInterpretation.complex.toInt? (3 + -1 : ℂ) = some 2 := by rw [show (3 + -1 : ℂ) = 2 by norm_num]; exact h2
  have hn32 : FieldInterpretation.complex.toInt? (3 + -2 : ℂ) = some 1 := by rw [show (3 + -2 : ℂ) = 1 by norm_num]; exact hn1
  have hn10 : FieldInterpretation.complex.toInt? (1 + -1 : ℂ) = some 0 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex 0
  have hn4 : FieldInterpretation.complex.toInt? (4 : ℂ) = some 4 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex 4
  have hn5 : FieldInterpretation.complex.toInt? (5 : ℂ) = some 5 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex 5
  have hn6 : FieldInterpretation.complex.toInt? (6 : ℂ) = some 6 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex 6
  have hn7 : FieldInterpretation.complex.toInt? (7 : ℂ) = some 7 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex 7
  have hn8 : FieldInterpretation.complex.toInt? (8 : ℂ) = some 8 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex 8
  have hmm3 : FieldInterpretation.complex.toInt? (-3 : ℂ) = some (-3) := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex (-3)
  have hmm4 : FieldInterpretation.complex.toInt? (-4 : ℂ) = some (-4) := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex (-4)
  have hmm5 : FieldInterpretation.complex.toInt? (-5 : ℂ) = some (-5) := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex (-5)
  have hmm6 : FieldInterpretation.complex.toInt? (-6 : ℂ) = some (-6) := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex (-6)
  have dln : ∀ z : ℂ, FieldInterpretation.complex.lnDefined z ↔ z ≠ 0 := fun _ => Iff.rfl
  have dtan : ∀ z : ℂ, FieldInterpretation.complex.tanDefined z ↔ Complex.cos z ≠ 0 := fun _ => Iff.rfl
  have dsec : ∀ z : ℂ, FieldInterpretation.complex.fnDefined .sec z ↔ Complex.cos z ≠ 0 := fun _ => Iff.rfl
  have dcsc : ∀ z : ℂ, FieldInterpretation.complex.fnDefined .csc z ↔ Complex.sin z ≠ 0 := fun _ => Iff.rfl
  have dcot : ∀ z : ℂ, FieldInterpretation.complex.fnDefined .cot z ↔ Complex.sin z ≠ 0 := fun _ => Iff.rfl
  have dcsch : ∀ z : ℂ, FieldInterpretation.complex.fnDefined .csch z ↔ Complex.sinh z ≠ 0 := fun _ => Iff.rfl
  have dtanh : ∀ z : ℂ, FieldInterpretation.complex.fnDefined .tanh z ↔ Complex.cosh z ≠ 0 := fun _ => Iff.rfl
  have dsech : ∀ z : ℂ, FieldInterpretation.complex.fnDefined .sech z ↔ Complex.cosh z ≠ 0 := fun _ => Iff.rfl
  have fsec : ∀ z : ℂ, FieldInterpretation.complex.fn .sec z = 1 / Complex.cos z := fun _ => rfl
  have fcsc : ∀ z : ℂ, FieldInterpretation.complex.fn .csc z = 1 / Complex.sin z := fun _ => rfl
  have fcot : ∀ z : ℂ, FieldInterpretation.complex.fn .cot z = Complex.cos z / Complex.sin z := fun z => Complex.cot_eq_cos_div_sin z
  have ftanh : ∀ z : ℂ, FieldInterpretation.complex.fn .tanh z = Complex.sinh z / Complex.cosh z := fun z => Complex.tanh_eq_sinh_div_cosh z
  have fsech : ∀ z : ℂ, FieldInterpretation.complex.fn .sech z = 1 / Complex.cosh z := fun _ => rfl
  have fcsch : ∀ z : ℂ, FieldInterpretation.complex.fn .csch z = 1 / Complex.sinh z := fun _ => rfl
  have fsinh : ∀ z : ℂ, FieldInterpretation.complex.fn .sinh z = Complex.sinh z := fun _ => rfl
  have fcosh : ∀ z : ℂ, FieldInterpretation.complex.fn .cosh z = Complex.cosh z := fun _ => rfl
  have ftan : ∀ z : ℂ, FieldInterpretation.complex.tan z = Complex.sin z / Complex.cos z := fun z => Complex.tan_eq_sin_div_cos z
  have fsin : ∀ z : ℂ, FieldInterpretation.complex.sin z = Complex.sin z := fun _ => rfl
  have fcos : ∀ z : ℂ, FieldInterpretation.complex.cos z = Complex.cos z := fun _ => rfl
  have fexp : ∀ z : ℂ, FieldInterpretation.complex.exp z = Complex.exp z := fun _ => rfl
  have drootC : ∀ z n : ℂ, FieldInterpretation.complex.root z n = ComplexFunctions.sqrt z := fun _ _ => rfl
  have drootDC : ∀ z n : ℂ, FieldInterpretation.complex.rootDefined z n ↔
      intValue? n = some 2 ∧ (z ∈ Complex.slitPlane ∨ z = 0) := fun _ _ => Iff.rfl
  have hiv2 : intValue? (2 : ℂ) = some 2 := by simpa using intValue?_intCast (α := ℂ) 2
  have fsq : ∀ z : ℂ, ComplexFunctions.sqrt z ^ 2 = z := fun z => Complex.cpow_ofNat_inv_pow z 2
  have fsqZ : ∀ z : ℂ, ComplexFunctions.sqrt z ^ (2 : ℤ) = z := fun z => by
    rw [zpow_ofNat]; exact Complex.cpow_ofNat_inv_pow z 2
  have fsqz : ∀ z : ℂ, ComplexFunctions.sqrt z = 0 ↔ z = 0 := by
    intro z
    constructor
    · intro h
      have h2 := Complex.cpow_ofNat_inv_pow z 2
      simp only [ComplexFunctions.sqrt] at h
      rw [h] at h2
      simpa using h2.symm
    · intro h
      subst h
      exact Complex.zero_cpow (by norm_num)
  refine two_integral_reduction_holds_on_open DerivativeLaws.complex _ (.app2 .mul (.app2 .mul (.var "b") (.pow (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2)))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.int (-1)))) ((rubi04_01_05Rule030CosPowerOverLinearInCosAndSinReductionNondegenerate.integrals[0]!).2) ((rubi04_01_05Rule030CosPowerOverLinearInCosAndSinReductionNondegenerate.integrals[1]!).2) (.app2 .mul (.var "a") (.pow (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int (-1)))) (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int (-1)))) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hkm : FieldInterpretation.complex.toInt? (env "m") with _ | km
  · exfalso
    have h0 := hF.self_of_nhds
    simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi04_01_05Rule030CosPowerOverLinearInCosAndSinReductionNondegenerate, Defined, eval, hkm, hm1, h2] at h0
  have hem : env "m" = (km : ℂ) := (FieldInterpretation.complex.toInt?_eq _ _).1 hkm
  have hom1 : FieldInterpretation.complex.toInt? ((-1 : ℂ) + (km : ℂ)) = some (-1 + km) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hqm1 : FieldInterpretation.complex.toInt? ((km : ℂ) + (-1 : ℂ)) = some (km + -1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hom2 : FieldInterpretation.complex.toInt? ((1 : ℂ) + (km : ℂ)) = some (1 + km) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hqm2 : FieldInterpretation.complex.toInt? ((km : ℂ) + (1 : ℂ)) = some (km + 1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hom3 : FieldInterpretation.complex.toInt? ((-2 : ℂ) + (km : ℂ)) = some (-2 + km) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hqm3 : FieldInterpretation.complex.toInt? ((km : ℂ) + (-2 : ℂ)) = some (km + -2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hom4 : FieldInterpretation.complex.toInt? ((2 : ℂ) + (km : ℂ)) = some (2 + km) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hqm4 : FieldInterpretation.complex.toInt? ((km : ℂ) + (2 : ℂ)) = some (km + 2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hsm1 : FieldInterpretation.complex.toInt? ((km : ℂ) - 1) = some (km - 1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hsm2 : FieldInterpretation.complex.toInt? ((km : ℂ) - 2) = some (km - 2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegm1 : FieldInterpretation.complex.toInt? (-(km : ℂ) - 1) = some (-km - 1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegpm1 : FieldInterpretation.complex.toInt? (-(km : ℂ) + 1) = some (-km + 1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegm2 : FieldInterpretation.complex.toInt? (-(km : ℂ) - 2) = some (-km - 2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegpm2 : FieldInterpretation.complex.toInt? (-(km : ℂ) + 2) = some (-km + 2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegm3 : FieldInterpretation.complex.toInt? (-(km : ℂ) - 3) = some (-km - 3) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegpm3 : FieldInterpretation.complex.toInt? (-(km : ℂ) + 3) = some (-km + 3) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hmlm2 : FieldInterpretation.complex.toInt? ((2 : ℂ) * (km : ℂ)) = some (2 * km) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hmrm2 : FieldInterpretation.complex.toInt? ((km : ℂ) * 2) = some (km * 2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hmlm3 : FieldInterpretation.complex.toInt? ((3 : ℂ) * (km : ℂ)) = some (3 * km) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hmrm3 : FieldInterpretation.complex.toInt? ((km : ℂ) * 3) = some (km * 3) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hmlm4 : FieldInterpretation.complex.toInt? ((4 : ℂ) * (km : ℂ)) = some (4 * km) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hmrm4 : FieldInterpretation.complex.toInt? ((km : ℂ) * 4) = some (km * 4) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hneg0m : FieldInterpretation.complex.toInt? (-(km : ℂ)) = some (-km) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm00 : FieldInterpretation.complex.toInt? ((km : ℂ) + -2 + -2) = some (km + -2 + -2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm01 : FieldInterpretation.complex.toInt? ((km : ℂ) + -2 + -1) = some (km + -2 + -1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm02 : FieldInterpretation.complex.toInt? ((km : ℂ) + -2 + 1) = some (km + -2 + 1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm03 : FieldInterpretation.complex.toInt? ((km : ℂ) + -2 + 2) = some (km + -2 + 2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm10 : FieldInterpretation.complex.toInt? ((km : ℂ) + -1 + -2) = some (km + -1 + -2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm11 : FieldInterpretation.complex.toInt? ((km : ℂ) + -1 + -1) = some (km + -1 + -1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm12 : FieldInterpretation.complex.toInt? ((km : ℂ) + -1 + 1) = some (km + -1 + 1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm13 : FieldInterpretation.complex.toInt? ((km : ℂ) + -1 + 2) = some (km + -1 + 2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm20 : FieldInterpretation.complex.toInt? ((km : ℂ) + 1 + -2) = some (km + 1 + -2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm21 : FieldInterpretation.complex.toInt? ((km : ℂ) + 1 + -1) = some (km + 1 + -1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm22 : FieldInterpretation.complex.toInt? ((km : ℂ) + 1 + 1) = some (km + 1 + 1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm23 : FieldInterpretation.complex.toInt? ((km : ℂ) + 1 + 2) = some (km + 1 + 2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm30 : FieldInterpretation.complex.toInt? ((km : ℂ) + 2 + -2) = some (km + 2 + -2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm31 : FieldInterpretation.complex.toInt? ((km : ℂ) + 2 + -1) = some (km + 2 + -1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm32 : FieldInterpretation.complex.toInt? ((km : ℂ) + 2 + 1) = some (km + 2 + 1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm33 : FieldInterpretation.complex.toInt? ((km : ℂ) + 2 + 2) = some (km + 2 + 2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hkmp1 : FieldInterpretation.complex.toInt? (env "m" + 1) = some (km + 1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by rw [(FieldInterpretation.complex.toInt?_eq _ _).1 hkm]; push_cast; ring)
  have hkmp2 : FieldInterpretation.complex.toInt? (env "m" + 2) = some (km + 2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by rw [(FieldInterpretation.complex.toInt?_eq _ _).1 hkm]; push_cast; ring)
  have hkmm1 : FieldInterpretation.complex.toInt? (env "m" + -1) = some (km + -1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by rw [(FieldInterpretation.complex.toInt?_eq _ _).1 hkm]; push_cast; ring)
  have hkmm2 : FieldInterpretation.complex.toInt? (env "m" + -2) = some (km + -2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by rw [(FieldInterpretation.complex.toInt?_eq _ _).1 hkm]; push_cast; ring)
  have hbm1gt : 1 < km := by
    have h := hcs (.gt (.var "m") (.int 1)) (by simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi04_01_05Rule030CosPowerOverLinearInCosAndSinReductionNondegenerate])
    simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, Condition.Holds, Defined, eval, FieldInterpretation.complex, hem, Complex.ext_iff] at h
    first
    | exact_mod_cast h
    | exact_mod_cast h.2.2
    | exact_mod_cast h.2
    | (obtain ⟨-, -, h⟩ := h; exact_mod_cast h)
    | (rcases h with h | h <;> first | exact_mod_cast h.le | exact_mod_cast h.ge | exact_mod_cast h.2.2.le | exact_mod_cast h.symm.le | exact_mod_cast h.symm.ge)
  have h0 := hF.self_of_nhds
  simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi04_01_05Rule030CosPowerOverLinearInCosAndSinReductionNondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hmlm2, hmlm3, hmlm4, hmrm2, hmrm3, hmrm4, hneg0m, hnegm1, hnegm2, hnegm3, hnegpm1, hnegpm2, hnegpm3, hkm, hkmp1, hkmp2, hkmm1, hkmm2, hem, hom1, hqm1, hom2, hqm2, hom3, hqm3, hom4, hqm4, FieldInterpretation.toInt?_cast] at h0
  try casesm* _ ∧ _
  have hc0 := hcs (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0)) (by simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi04_01_05Rule030CosPowerOverLinearInCosAndSinReductionNondegenerate])
  simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, Condition.Holds, Defined, eval, hm1, hm2, h2, hn1, hn3] at hc0
  have hc2 := hcs (.ne (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2)))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.int 0)) (by simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi04_01_05Rule030CosPowerOverLinearInCosAndSinReductionNondegenerate])
  simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, Condition.Holds, Defined, eval, hm1, hm2, h2, hn1, hn3] at hc2
  try simp only [hem, Int.cast_eq_zero, ne_eq] at hc0 hc2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi04_01_05Rule030CosPowerOverLinearInCosAndSinReductionNondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc2, hmlm2, hmlm3, hmlm4, hmrm2, hmrm3, hmrm4, hneg0m, hnegm1, hnegm2, hnegm3, hnegpm1, hnegpm2, hnegpm3, hkm, hkmp1, hkmp2, hkmm1, hkmm2, hem, hom1, hqm1, hom2, hqm2, hom3, hqm3, hom4, hqm4, FieldInterpretation.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (rcases lt_or_ge km 0 with hsm | hsm <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega)) <;> (simp_all; done))
    | (rcases lt_or_ge km 0 with hsm | hsm <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega)) <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi04_01_05Rule030CosPowerOverLinearInCosAndSinReductionNondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc2, hmlm2, hmlm3, hmlm4, hmrm2, hmrm3, hmrm4, hneg0m, hnegm1, hnegm2, hnegm3, hnegpm1, hnegpm2, hnegpm3, hkm, hkmp1, hkmp2, hkmm1, hkmm2, hem, hom1, hqm1, hom2, hqm2, hom3, hqm3, hom4, hqm4, FieldInterpretation.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (rcases lt_or_ge km 0 with hsm | hsm <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega)) <;> (simp_all; done))
    | (rcases lt_or_ge km 0 with hsm | hsm <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega)) <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi04_01_05Rule030CosPowerOverLinearInCosAndSinReductionNondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc2, hmlm2, hmlm3, hmlm4, hmrm2, hmrm3, hmrm4, hneg0m, hnegm1, hnegm2, hnegm3, hnegpm1, hnegpm2, hnegpm3, hkm, hkmp1, hkmp2, hkmm1, hkmm2, hem, hom1, hqm1, hom2, hqm2, hom3, hqm3, hom4, hqm4, FieldInterpretation.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (rcases lt_or_ge km 0 with hsm | hsm <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega)) <;> (simp_all; done))
    | (rcases lt_or_ge km 0 with hsm | hsm <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega)) <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi04_01_05Rule030CosPowerOverLinearInCosAndSinReductionNondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc2, hmlm2, hmlm3, hmlm4, hmrm2, hmrm3, hmrm4, hneg0m, hnegm1, hnegm2, hnegm3, hnegpm1, hnegpm2, hnegpm3, hkm, hkmp1, hkmp2, hkmm1, hkmm2, hem, hom1, hqm1, hom2, hqm2, hom3, hqm3, hom4, hqm4, FieldInterpretation.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (rcases lt_or_ge km 0 with hsm | hsm <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega)) <;> (simp_all; done))
    | (rcases lt_or_ge km 0 with hsm | hsm <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega)) <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi04_01_05Rule030CosPowerOverLinearInCosAndSinReductionNondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc2, hmlm2, hmlm3, hmlm4, hmrm2, hmrm3, hmrm4, hneg0m, hnegm1, hnegm2, hnegm3, hnegpm1, hnegpm2, hnegpm3, hkm, hkmp1, hkmp2, hkmm1, hkmm2, hem, hom1, hqm1, hom2, hqm2, hom3, hqm3, hom4, hqm4, FieldInterpretation.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (rcases lt_or_ge km 0 with hsm | hsm <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega)) <;> (simp_all; done))
    | (rcases lt_or_ge km 0 with hsm | hsm <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega)) <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi04_01_05Rule030CosPowerOverLinearInCosAndSinReductionNondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc2, hmlm2, hmlm3, hmlm4, hmrm2, hmrm3, hmrm4, hneg0m, hnegm1, hnegm2, hnegm3, hnegpm1, hnegpm2, hnegpm3, hkm, hkmp1, hkmp2, hkmm1, hkmm2, hem, hom1, hqm1, hom2, hqm2, hom3, hqm3, hom4, hqm4, FieldInterpretation.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (rcases lt_or_ge km 0 with hsm | hsm <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega)) <;> (simp_all; done))
    | (rcases lt_or_ge km 0 with hsm | hsm <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega)) <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi04_01_05Rule030CosPowerOverLinearInCosAndSinReductionNondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc2, hmlm2, hmlm3, hmlm4, hmrm2, hmrm3, hmrm4, hneg0m, hnegm1, hnegm2, hnegm3, hnegpm1, hnegpm2, hnegpm3, hkm, hkmp1, hkmp2, hkmm1, hkmm2, hem, hom1, hqm1, hom2, hqm2, hom3, hqm3, hom4, hqm4, FieldInterpretation.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (rcases lt_or_ge km 0 with hsm | hsm <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega)) <;> (simp_all; done))
    | (rcases lt_or_ge km 0 with hsm | hsm <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega)) <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi04_01_05Rule030CosPowerOverLinearInCosAndSinReductionNondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc2, hmlm2, hmlm3, hmlm4, hmrm2, hmrm3, hmrm4, hneg0m, hnegm1, hnegm2, hnegm3, hnegpm1, hnegpm2, hnegpm3, hkm, hkmp1, hkmp2, hkmm1, hkmm2, hem, hom1, hqm1, hom2, hqm2, hom3, hqm3, hom4, hqm4, FieldInterpretation.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (rcases lt_or_ge km 0 with hsm | hsm <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega)) <;> (simp_all; done))
    | (rcases lt_or_ge km 0 with hsm | hsm <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega)) <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi04_01_05Rule030CosPowerOverLinearInCosAndSinReductionNondegenerate, eval, derivativeExpr, hm1, hm2, h2, hm11, hn1, hn3, hn21, hn31, hn32, hn10, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc2, hem, hsm1, hsm2, hmlm2, hmlm3, hmlm4, hmrm2, hmrm3, hmrm4, hneg0m, hnegm1, hnegm2, hnegm3, hnegpm1, hnegpm2, hnegpm3, hwm00, hwm01, hwm02, hwm03, hwm10, hwm11, hwm12, hwm13, hwm20, hwm21, hwm22, hwm23, hwm30, hwm31, hwm32, hwm33, hom1, hqm1, hom2, hqm2, hom3, hqm3, hom4, hqm4, FieldInterpretation.toInt?_cast]
    try have hqmm30 : (km : ℂ) - 3 ≠ 0 := by exact_mod_cast (show km - 3 ≠ 0 by omega)
    try have hqmm31 : -3 + (km : ℂ) ≠ 0 := by exact_mod_cast (show km - 3 ≠ 0 by omega)
    try have hqmm20 : (km : ℂ) - 2 ≠ 0 := by exact_mod_cast (show km - 2 ≠ 0 by omega)
    try have hqmm21 : -2 + (km : ℂ) ≠ 0 := by exact_mod_cast (show km - 2 ≠ 0 by omega)
    try have hqmm10 : (km : ℂ) - 1 ≠ 0 := by exact_mod_cast (show km - 1 ≠ 0 by omega)
    try have hqmm11 : -1 + (km : ℂ) ≠ 0 := by exact_mod_cast (show km - 1 ≠ 0 by omega)
    try have hqmp00 : (km : ℂ) ≠ 0 := by exact_mod_cast (show km ≠ 0 by omega)
    try have hqmp10 : (km : ℂ) + 1 ≠ 0 := by exact_mod_cast (show km + 1 ≠ 0 by omega)
    try have hqmp11 : 1 + (km : ℂ) ≠ 0 := by exact_mod_cast (show km + 1 ≠ 0 by omega)
    try have hqmp20 : (km : ℂ) + 2 ≠ 0 := by exact_mod_cast (show km + 2 ≠ 0 by omega)
    try have hqmp21 : 2 + (km : ℂ) ≠ 0 := by exact_mod_cast (show km + 2 ≠ 0 by omega)
    try have hqmp30 : (km : ℂ) + 3 ≠ 0 := by exact_mod_cast (show km + 3 ≠ 0 by omega)
    try have hqmp31 : 3 + (km : ℂ) ≠ 0 := by exact_mod_cast (show km + 3 ≠ 0 by omega)
    try rw [show (-2 + km : ℤ) = km + -2 by ring]
    try rw [show (km - 2 : ℤ) = km + -2 by ring]
    try rw [show (-2 + km : ℤ) = km + -2 by ring]
    try rw [show (km + -1 + -1 : ℤ) = km + -2 by ring]
    try rw [show (-1 + (km + -1) : ℤ) = km + -2 by ring]
    try rw [show (-1 + km : ℤ) = km + -1 by ring]
    try rw [show (km - 1 : ℤ) = km + -1 by ring]
    try rw [show (-1 + km : ℤ) = km + -1 by ring]
    try rw [show (km + -2 + 1 : ℤ) = km + -1 by ring]
    try rw [show (km + 1 + -2 : ℤ) = km + -1 by ring]
    try rw [show (-2 + (km + 1) : ℤ) = km + -1 by ring]
    try rw [show (1 + (km + -2) : ℤ) = km + -1 by ring]
    try rw [show (km + -2 + 2 : ℤ) = km by ring]
    try rw [show (km + -1 + 1 : ℤ) = km by ring]
    try rw [show (km + 1 + -1 : ℤ) = km by ring]
    try rw [show (km + 2 + -2 : ℤ) = km by ring]
    try rw [show (-2 + (km + 2) : ℤ) = km by ring]
    try rw [show (-1 + (km + 1) : ℤ) = km by ring]
    try rw [show (1 + (km + -1) : ℤ) = km by ring]
    try rw [show (2 + (km + -2) : ℤ) = km by ring]
    first
    | (have hz0 : (Complex.cos (env "c" + (env "d" * t))) ≠ 0 ∨ 0 ≤ km + -2 := by
        first
        | exact Or.inr (by omega)
        | (rcases lt_or_ge (km + -2) 0 with hzz | hzz
           · left; first | assumption | (simp_all; done) | tauto
           · exact Or.inr hzz))
    | (rcases ne_or_eq ((Complex.cos (env "c" + (env "d" * t)))) 0 with hb0 | hb0
       on_goal 2 =>
         first
         | (simp only [hb0, zero_zpow_eq] at *
            split_ifs <;> first | (exfalso; omega) | (field_simp; ring1) | (simp_all; done) | grind)
         | grind
       have hz0 : (Complex.cos (env "c" + (env "d" * t))) ≠ 0 ∨ 0 ≤ km + -2 := Or.inl hb0)
    try rw [show (Complex.cos (env "c" + (env "d" * t))) ^ (km + -1) = (Complex.cos (env "c" + (env "d" * t))) ^ (km + -2) * (Complex.cos (env "c" + (env "d" * t))) ^ 1 from by
      have := zpow_add_natCast_of_division_ring ((Complex.cos (env "c" + (env "d" * t)))) (km + -2) 1 hz0
      rwa [show km + -2 + ((1 : ℕ) : ℤ) = km + -1 by push_cast; ring] at this]
    try rw [show (Complex.cos (env "c" + (env "d" * t))) ^ (km) = (Complex.cos (env "c" + (env "d" * t))) ^ (km + -2) * (Complex.cos (env "c" + (env "d" * t))) ^ 2 from by
      have := zpow_add_natCast_of_division_ring ((Complex.cos (env "c" + (env "d" * t)))) (km + -2) 2 hz0
      rwa [show km + -2 + ((2 : ℕ) : ℤ) = km by push_cast; ring] at this]
    set P0 := (Complex.cos (env "c" + (env "d" * t))) ^ (km + -2) with hP0
    try casesm* _ ∧ _
    first
    | (field_simp
       ring1)
    | (linear_combination (norm := skip) ((((Complex.sin (env "c" + (env "d" * t))) * P0 * (env "b" ^ 5)) + ((Complex.sin (env "c" + (env "d" * t))) * P0 * (env "a" ^ 2) * (env "b" ^ 3)) + ((Complex.cos (env "c" + (env "d" * t))) * env "a" * P0 * (env "b" ^ 4)) + ((Complex.cos (env "c" + (env "d" * t))) * P0 * (env "a" ^ 3) * (env "b" ^ 2))) / (((env "a" ^ 2) + (env "b" ^ 2)) * (((Complex.sin (env "c" + (env "d" * t))) * env "b") + ((Complex.cos (env "c" + (env "d" * t))) * env "a")) * (((Complex.sin (env "c" + (env "d" * t))) * (env "b" ^ 3)) + ((Complex.cos (env "c" + (env "d" * t))) * (env "a" ^ 3)) + ((Complex.sin (env "c" + (env "d" * t))) * env "b" * (env "a" ^ 2)) + ((Complex.cos (env "c" + (env "d" * t))) * env "a" * (env "b" ^ 2))))) * (Complex.sin_sq_add_cos_sq (env "c" + (env "d" * t))); field_simp; ring1)
    | (field_simp
       first | grind | grind [Complex.sin_sq_add_cos_sq] | (try ring_nf at *); grind)

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative OSR.Toolkit Filter Topology

set_option maxHeartbeats 1750000 in
theorem rubi04_01_05Rule029SinPowerOverLinearInCosAndSinReductionNondegenerate_holds_real_integer_exponents : rubi04_01_05Rule029SinPowerOverLinearInCosAndSinReductionNondegenerate.Holds .real := by
  refine two_integral_reduction_holds_on_open DerivativeLaws.real rubi04_01_05Rule029SinPowerOverLinearInCosAndSinReductionNondegenerate.body (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2)))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.int (-1)))) (rubi04_01_05Rule029SinPowerOverLinearInCosAndSinReductionNondegenerate.integrals[0]!).2 (rubi04_01_05Rule029SinPowerOverLinearInCosAndSinReductionNondegenerate.integrals[1]!).2 (.app2 .mul (.var "b") (.pow (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int (-1)))) (.app2 .mul (.pow (.var "a") (.int 2)) (.pow (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int (-1)))) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : intValue? (env "m") with _ | m
  · have h := hF.self_of_nhds
    simp [rubi04_01_05Rule029SinPowerOverLinearInCosAndSinReductionNondegenerate, FieldInterpretation.real, Defined, eval, hm] at h
  have em := (intValue?_eq_some_iff _ _).mp hm
  have idx0 : intValue? ((((m:ℝ) + (-1*1)) + -1) : ℝ) = some (m - 2) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx1 : intValue? (((m:ℝ) + (-1*1)) : ℝ) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx2 : intValue? (((m:ℝ) + (-1*2)) : ℝ) = some (m - 2) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx3 : intValue? ((-1 + -1) : ℝ) = some (-2) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx4 : intValue? ((2 + -1) : ℝ) = some (1) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx5 : intValue? ((m:ℝ) : ℝ) = some (m) :=
    (intValue?_eq_some_iff _ _).mpr (by ring)
  have idx6 : intValue? (-1 : ℝ) = some (-1) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx7 : intValue? (-2 : ℝ) = some (-2) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx8 : intValue? (0 : ℝ) = some (0) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx9 : intValue? (1 : ℝ) = some (1) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx10 : intValue? (2 : ℝ) = some (2) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx11 : intValue? (3 : ℝ) = some (3) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  norm_num at idx0 idx1 idx2 idx3 idx4 idx5 idx6 idx7 idx8 idx9 idx10 idx11
  try simp only [sub_eq_add_neg] at idx0 idx1 idx2 idx3 idx4 idx5 idx6 idx7 idx8 idx9 idx10 idx11
  have guard0 := hcs (rubi04_01_05Rule029SinPowerOverLinearInCosAndSinReductionNondegenerate.conditions[0]!) (by simp [rubi04_01_05Rule029SinPowerOverLinearInCosAndSinReductionNondegenerate])
  norm_num [rubi04_01_05Rule029SinPowerOverLinearInCosAndSinReductionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11] at guard0
  have guard1 := hcs (rubi04_01_05Rule029SinPowerOverLinearInCosAndSinReductionNondegenerate.conditions[1]!) (by simp [rubi04_01_05Rule029SinPowerOverLinearInCosAndSinReductionNondegenerate])
  norm_num [rubi04_01_05Rule029SinPowerOverLinearInCosAndSinReductionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11] at guard1
  have bound1 : 1 < m := by exact_mod_cast guard1
  have guard2 := hcs (rubi04_01_05Rule029SinPowerOverLinearInCosAndSinReductionNondegenerate.conditions[2]!) (by simp [rubi04_01_05Rule029SinPowerOverLinearInCosAndSinReductionNondegenerate])
  norm_num [rubi04_01_05Rule029SinPowerOverLinearInCosAndSinReductionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11] at guard2
  have h0 := hF.self_of_nhds
  norm_num [rubi04_01_05Rule029SinPowerOverLinearInCosAndSinReductionNondegenerate, Defined, eval, FieldInterpretation.real, em, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11] at h0
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [rubi04_01_05Rule029SinPowerOverLinearInCosAndSinReductionNondegenerate, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, DerivativeLaws.real, FieldInterpretation.real, em, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11]
  all_goals try solve | grind -ring (splits := 5)
  have dom0 : (Real.sin (env "c" + (env "d" * t))) ≠ 0 ∨ 0 ≤ (m + (-2)) := by grind -ring
  have power0_1 : (Real.sin (env "c" + (env "d" * t)))^(m + (-1)) = (Real.sin (env "c" + (env "d" * t)))^(m + (-2)) * (Real.sin (env "c" + (env "d" * t)))^1 := by
    exact (congrArg (fun exponent : ℤ => (Real.sin (env "c" + (env "d" * t)))^exponent)
      (show (m + (-1)) = (m + (-2))+(1:ℕ) by omega)).trans (zpow_add_int (Real.sin (env "c" + (env "d" * t))) (m + (-2)) 1 dom0)
  have power0_2 : (Real.sin (env "c" + (env "d" * t)))^m = (Real.sin (env "c" + (env "d" * t)))^(m + (-2)) * (Real.sin (env "c" + (env "d" * t)))^2 := by
    exact (congrArg (fun exponent : ℤ => (Real.sin (env "c" + (env "d" * t)))^exponent)
      (show m = (m + (-2))+(2:ℕ) by omega)).trans (zpow_add_int (Real.sin (env "c" + (env "d" * t))) (m + (-2)) 2 dom0)
  try simp only [power0_1, power0_2]
  generalize (Real.sin (env "c" + (env "d" * t)))^(m + (-2)) = W0
  have circle := Real.sin_sq_add_cos_sq (env "c" + (env "d" * t))
  generalize Real.sin (env "c" + (env "d" * t)) = S at *
  generalize Real.cos (env "c" + (env "d" * t)) = C at *
  field_simp [*]
  grind (splits := 0)

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative OSR.Toolkit Filter Topology

set_option maxHeartbeats 1750000 in
theorem rubi04_01_05Rule030CosPowerOverLinearInCosAndSinReductionNondegenerate_holds_real_integer_exponents : rubi04_01_05Rule030CosPowerOverLinearInCosAndSinReductionNondegenerate.Holds .real := by
  refine two_integral_reduction_holds_on_open DerivativeLaws.real rubi04_01_05Rule030CosPowerOverLinearInCosAndSinReductionNondegenerate.body (.app2 .mul (.app2 .mul (.var "b") (.pow (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2)))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.int (-1)))) (rubi04_01_05Rule030CosPowerOverLinearInCosAndSinReductionNondegenerate.integrals[0]!).2 (rubi04_01_05Rule030CosPowerOverLinearInCosAndSinReductionNondegenerate.integrals[1]!).2 (.app2 .mul (.var "a") (.pow (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int (-1)))) (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int (-1)))) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : intValue? (env "m") with _ | m
  · have h := hF.self_of_nhds
    simp [rubi04_01_05Rule030CosPowerOverLinearInCosAndSinReductionNondegenerate, FieldInterpretation.real, Defined, eval, hm] at h
  have em := (intValue?_eq_some_iff _ _).mp hm
  have idx0 : intValue? ((((m:ℝ) + (-1*1)) + -1) : ℝ) = some (m - 2) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx1 : intValue? (((m:ℝ) + (-1*1)) : ℝ) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx2 : intValue? (((m:ℝ) + (-1*2)) : ℝ) = some (m - 2) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx3 : intValue? ((-1 + -1) : ℝ) = some (-2) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx4 : intValue? ((2 + -1) : ℝ) = some (1) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx5 : intValue? ((m:ℝ) : ℝ) = some (m) :=
    (intValue?_eq_some_iff _ _).mpr (by ring)
  have idx6 : intValue? (-1 : ℝ) = some (-1) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx7 : intValue? (-2 : ℝ) = some (-2) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx8 : intValue? (0 : ℝ) = some (0) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx9 : intValue? (1 : ℝ) = some (1) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx10 : intValue? (2 : ℝ) = some (2) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx11 : intValue? (3 : ℝ) = some (3) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  norm_num at idx0 idx1 idx2 idx3 idx4 idx5 idx6 idx7 idx8 idx9 idx10 idx11
  try simp only [sub_eq_add_neg] at idx0 idx1 idx2 idx3 idx4 idx5 idx6 idx7 idx8 idx9 idx10 idx11
  have guard0 := hcs (rubi04_01_05Rule030CosPowerOverLinearInCosAndSinReductionNondegenerate.conditions[0]!) (by simp [rubi04_01_05Rule030CosPowerOverLinearInCosAndSinReductionNondegenerate])
  norm_num [rubi04_01_05Rule030CosPowerOverLinearInCosAndSinReductionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11] at guard0
  have guard1 := hcs (rubi04_01_05Rule030CosPowerOverLinearInCosAndSinReductionNondegenerate.conditions[1]!) (by simp [rubi04_01_05Rule030CosPowerOverLinearInCosAndSinReductionNondegenerate])
  norm_num [rubi04_01_05Rule030CosPowerOverLinearInCosAndSinReductionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11] at guard1
  have bound1 : 1 < m := by exact_mod_cast guard1
  have guard2 := hcs (rubi04_01_05Rule030CosPowerOverLinearInCosAndSinReductionNondegenerate.conditions[2]!) (by simp [rubi04_01_05Rule030CosPowerOverLinearInCosAndSinReductionNondegenerate])
  norm_num [rubi04_01_05Rule030CosPowerOverLinearInCosAndSinReductionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11] at guard2
  have h0 := hF.self_of_nhds
  norm_num [rubi04_01_05Rule030CosPowerOverLinearInCosAndSinReductionNondegenerate, Defined, eval, FieldInterpretation.real, em, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11] at h0
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [rubi04_01_05Rule030CosPowerOverLinearInCosAndSinReductionNondegenerate, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, DerivativeLaws.real, FieldInterpretation.real, em, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11]
  all_goals try solve | grind -ring (splits := 5)
  have dom0 : (Real.cos (env "c" + (env "d" * t))) ≠ 0 ∨ 0 ≤ (m + (-2)) := by grind -ring
  have power0_1 : (Real.cos (env "c" + (env "d" * t)))^(m + (-1)) = (Real.cos (env "c" + (env "d" * t)))^(m + (-2)) * (Real.cos (env "c" + (env "d" * t)))^1 := by
    exact (congrArg (fun exponent : ℤ => (Real.cos (env "c" + (env "d" * t)))^exponent)
      (show (m + (-1)) = (m + (-2))+(1:ℕ) by omega)).trans (zpow_add_int (Real.cos (env "c" + (env "d" * t))) (m + (-2)) 1 dom0)
  have power0_2 : (Real.cos (env "c" + (env "d" * t)))^m = (Real.cos (env "c" + (env "d" * t)))^(m + (-2)) * (Real.cos (env "c" + (env "d" * t)))^2 := by
    exact (congrArg (fun exponent : ℤ => (Real.cos (env "c" + (env "d" * t)))^exponent)
      (show m = (m + (-2))+(2:ℕ) by omega)).trans (zpow_add_int (Real.cos (env "c" + (env "d" * t))) (m + (-2)) 2 dom0)
  try simp only [power0_1, power0_2]
  generalize (Real.cos (env "c" + (env "d" * t)))^(m + (-2)) = W0
  have circle := Real.sin_sq_add_cos_sq (env "c" + (env "d" * t))
  generalize Real.sin (env "c" + (env "d" * t)) = S at *
  generalize Real.cos (env "c" + (env "d" * t)) = C at *
  field_simp [*]
  grind (splits := 0)

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_01_05Rule033SinPowerOverLinearInCosAndSinReductionListCopy with non-degeneracy conditions (numerically checked) -/
def rubi04_01_05Rule033SinPowerOverLinearInCosAndSinReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi04_01_05Rule033SinPowerOverLinearInCosAndSinReductionListCopyNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.5 trig^m (a cos+b sin)^n:33"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "m")) (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.pow (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.pow (.var "a") (.int 2)) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.pow (.pow (.var "a") (.int 2)) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.pow (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "m") (.int 1)))),
    ("I2", (.app2 .mul (.pow (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "m") (.int 2))) (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "m"]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0),
    .gt (.int (-1)) (.var "m"),
    .ne (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "m") (.int 1))) (.int 0)]
  priority := 13542
  description := "RUBI 4.1.5 #33"
  provenance := _root_.OSR.Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.5 trig^m (a cos+b sin)^n:33" "4 Trig functions/4.1 Sine/4.1.5 trig^m (a cos+b sin)^n.m#33"

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative OSR.Toolkit Filter Topology

set_option maxHeartbeats 1750000 in
theorem rubi04_01_05Rule033SinPowerOverLinearInCosAndSinReductionListCopyNondegenerate_holds_real_integer_exponents : rubi04_01_05Rule033SinPowerOverLinearInCosAndSinReductionListCopyNondegenerate.Holds .real := by
  refine two_integral_reduction_holds_on_open DerivativeLaws.real rubi04_01_05Rule033SinPowerOverLinearInCosAndSinReductionListCopyNondegenerate.body (.app2 .mul (.pow (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (rubi04_01_05Rule033SinPowerOverLinearInCosAndSinReductionListCopyNondegenerate.integrals[0]!).2 (rubi04_01_05Rule033SinPowerOverLinearInCosAndSinReductionListCopyNondegenerate.integrals[1]!).2 (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.pow (.var "a") (.int 2)) (.int (-1)))) (.app2 .mul (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.pow (.pow (.var "a") (.int 2)) (.int (-1)))) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : intValue? (env "m") with _ | m
  · have h := hF.self_of_nhds
    simp [rubi04_01_05Rule033SinPowerOverLinearInCosAndSinReductionListCopyNondegenerate, FieldInterpretation.real, Defined, eval, hm] at h
  have em := (intValue?_eq_some_iff _ _).mp hm
  have idx0 : intValue? ((((m:ℝ) + 1) + -1) : ℝ) = some (m) :=
    (intValue?_eq_some_iff _ _).mpr (by ring)
  have idx1 : intValue? (((m:ℝ) + 1) : ℝ) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx2 : intValue? (((m:ℝ) + 2) : ℝ) = some (m + 2) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx3 : intValue? ((-1 + -1) : ℝ) = some (-2) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx4 : intValue? ((m:ℝ) : ℝ) = some (m) :=
    (intValue?_eq_some_iff _ _).mpr (by ring)
  have idx5 : intValue? (-1 : ℝ) = some (-1) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx6 : intValue? (-2 : ℝ) = some (-2) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx7 : intValue? (0 : ℝ) = some (0) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx8 : intValue? (1 : ℝ) = some (1) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx9 : intValue? (2 : ℝ) = some (2) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx10 : intValue? (3 : ℝ) = some (3) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  norm_num at idx0 idx1 idx2 idx3 idx4 idx5 idx6 idx7 idx8 idx9 idx10
  have guard0 := hcs (rubi04_01_05Rule033SinPowerOverLinearInCosAndSinReductionListCopyNondegenerate.conditions[0]!) (by simp [rubi04_01_05Rule033SinPowerOverLinearInCosAndSinReductionListCopyNondegenerate])
  norm_num [rubi04_01_05Rule033SinPowerOverLinearInCosAndSinReductionListCopyNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10] at guard0
  have guard1 := hcs (rubi04_01_05Rule033SinPowerOverLinearInCosAndSinReductionListCopyNondegenerate.conditions[1]!) (by simp [rubi04_01_05Rule033SinPowerOverLinearInCosAndSinReductionListCopyNondegenerate])
  norm_num [rubi04_01_05Rule033SinPowerOverLinearInCosAndSinReductionListCopyNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10] at guard1
  have bound1 : m < -1 := by exact_mod_cast guard1
  have guard2 := hcs (rubi04_01_05Rule033SinPowerOverLinearInCosAndSinReductionListCopyNondegenerate.conditions[2]!) (by simp [rubi04_01_05Rule033SinPowerOverLinearInCosAndSinReductionListCopyNondegenerate])
  norm_num [rubi04_01_05Rule033SinPowerOverLinearInCosAndSinReductionListCopyNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10] at guard2
  have h0 := hF.self_of_nhds
  norm_num [rubi04_01_05Rule033SinPowerOverLinearInCosAndSinReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, em, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10] at h0
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [rubi04_01_05Rule033SinPowerOverLinearInCosAndSinReductionListCopyNondegenerate, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, DerivativeLaws.real, FieldInterpretation.real, em, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10]
  all_goals try solve | grind -ring (splits := 5)
  have dom0 : (Real.sin (env "c" + (env "d" * t))) ≠ 0 ∨ 0 ≤ m := by grind -ring
  have power0_1 : (Real.sin (env "c" + (env "d" * t)))^(m + (1)) = (Real.sin (env "c" + (env "d" * t)))^m * (Real.sin (env "c" + (env "d" * t)))^1 := by
    exact (congrArg (fun exponent : ℤ => (Real.sin (env "c" + (env "d" * t)))^exponent)
      (show (m + (1)) = m+(1:ℕ) by omega)).trans (zpow_add_int (Real.sin (env "c" + (env "d" * t))) m 1 dom0)
  have power0_2 : (Real.sin (env "c" + (env "d" * t)))^(m + (2)) = (Real.sin (env "c" + (env "d" * t)))^m * (Real.sin (env "c" + (env "d" * t)))^2 := by
    exact (congrArg (fun exponent : ℤ => (Real.sin (env "c" + (env "d" * t)))^exponent)
      (show (m + (2)) = m+(2:ℕ) by omega)).trans (zpow_add_int (Real.sin (env "c" + (env "d" * t))) m 2 dom0)
  try simp only [power0_1, power0_2]
  generalize (Real.sin (env "c" + (env "d" * t)))^m = W0
  have circle := Real.sin_sq_add_cos_sq (env "c" + (env "d" * t))
  generalize Real.sin (env "c" + (env "d" * t)) = S at *
  generalize Real.cos (env "c" + (env "d" * t)) = C at *
  field_simp [*]
  grind (splits := 0)

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_01_05Rule034CosPowerOverLinearInCosAndSinReductionListCopy with non-degeneracy conditions (numerically checked) -/
def rubi04_01_05Rule034CosPowerOverLinearInCosAndSinReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi04_01_05Rule034CosPowerOverLinearInCosAndSinReductionListCopyNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.5 trig^m (a cos+b sin)^n:34"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "m")) (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.pow (.var "b") (.int 2)) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.pow (.pow (.var "b") (.int 2)) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.pow (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "m") (.int 1)))),
    ("I2", (.app2 .mul (.pow (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "m") (.int 2))) (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "m"]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0),
    .gt (.int (-1)) (.var "m"),
    .ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "m") (.int 1))) (.int 0)]
  priority := 13029
  description := "RUBI 4.1.5 #34"
  provenance := _root_.OSR.Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.5 trig^m (a cos+b sin)^n:34" "4 Trig functions/4.1 Sine/4.1.5 trig^m (a cos+b sin)^n.m#34"

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative OSR.Toolkit Filter Topology

set_option maxHeartbeats 1750000 in
theorem rubi04_01_05Rule034CosPowerOverLinearInCosAndSinReductionListCopyNondegenerate_holds_real_integer_exponents : rubi04_01_05Rule034CosPowerOverLinearInCosAndSinReductionListCopyNondegenerate.Holds .real := by
  refine two_integral_reduction_holds_on_open DerivativeLaws.real rubi04_01_05Rule034CosPowerOverLinearInCosAndSinReductionListCopyNondegenerate.body (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (rubi04_01_05Rule034CosPowerOverLinearInCosAndSinReductionListCopyNondegenerate.integrals[0]!).2 (rubi04_01_05Rule034CosPowerOverLinearInCosAndSinReductionListCopyNondegenerate.integrals[1]!).2 (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.pow (.var "b") (.int 2)) (.int (-1)))) (.app2 .mul (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.pow (.pow (.var "b") (.int 2)) (.int (-1)))) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : intValue? (env "m") with _ | m
  · have h := hF.self_of_nhds
    simp [rubi04_01_05Rule034CosPowerOverLinearInCosAndSinReductionListCopyNondegenerate, FieldInterpretation.real, Defined, eval, hm] at h
  have em := (intValue?_eq_some_iff _ _).mp hm
  have idx0 : intValue? ((((m:ℝ) + 1) + -1) : ℝ) = some (m) :=
    (intValue?_eq_some_iff _ _).mpr (by ring)
  have idx1 : intValue? (((m:ℝ) + 1) : ℝ) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx2 : intValue? (((m:ℝ) + 2) : ℝ) = some (m + 2) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx3 : intValue? ((-1 + -1) : ℝ) = some (-2) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx4 : intValue? ((m:ℝ) : ℝ) = some (m) :=
    (intValue?_eq_some_iff _ _).mpr (by ring)
  have idx5 : intValue? (-1 : ℝ) = some (-1) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx6 : intValue? (-2 : ℝ) = some (-2) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx7 : intValue? (0 : ℝ) = some (0) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx8 : intValue? (1 : ℝ) = some (1) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx9 : intValue? (2 : ℝ) = some (2) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx10 : intValue? (3 : ℝ) = some (3) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  norm_num at idx0 idx1 idx2 idx3 idx4 idx5 idx6 idx7 idx8 idx9 idx10
  have guard0 := hcs (rubi04_01_05Rule034CosPowerOverLinearInCosAndSinReductionListCopyNondegenerate.conditions[0]!) (by simp [rubi04_01_05Rule034CosPowerOverLinearInCosAndSinReductionListCopyNondegenerate])
  norm_num [rubi04_01_05Rule034CosPowerOverLinearInCosAndSinReductionListCopyNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10] at guard0
  have guard1 := hcs (rubi04_01_05Rule034CosPowerOverLinearInCosAndSinReductionListCopyNondegenerate.conditions[1]!) (by simp [rubi04_01_05Rule034CosPowerOverLinearInCosAndSinReductionListCopyNondegenerate])
  norm_num [rubi04_01_05Rule034CosPowerOverLinearInCosAndSinReductionListCopyNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10] at guard1
  have bound1 : m < -1 := by exact_mod_cast guard1
  have guard2 := hcs (rubi04_01_05Rule034CosPowerOverLinearInCosAndSinReductionListCopyNondegenerate.conditions[2]!) (by simp [rubi04_01_05Rule034CosPowerOverLinearInCosAndSinReductionListCopyNondegenerate])
  norm_num [rubi04_01_05Rule034CosPowerOverLinearInCosAndSinReductionListCopyNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10] at guard2
  have h0 := hF.self_of_nhds
  norm_num [rubi04_01_05Rule034CosPowerOverLinearInCosAndSinReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, em, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10] at h0
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [rubi04_01_05Rule034CosPowerOverLinearInCosAndSinReductionListCopyNondegenerate, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, DerivativeLaws.real, FieldInterpretation.real, em, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10]
  all_goals try solve | grind -ring (splits := 5)
  have dom0 : (Real.cos (env "c" + (env "d" * t))) ≠ 0 ∨ 0 ≤ m := by grind -ring
  have power0_1 : (Real.cos (env "c" + (env "d" * t)))^(m + (1)) = (Real.cos (env "c" + (env "d" * t)))^m * (Real.cos (env "c" + (env "d" * t)))^1 := by
    exact (congrArg (fun exponent : ℤ => (Real.cos (env "c" + (env "d" * t)))^exponent)
      (show (m + (1)) = m+(1:ℕ) by omega)).trans (zpow_add_int (Real.cos (env "c" + (env "d" * t))) m 1 dom0)
  have power0_2 : (Real.cos (env "c" + (env "d" * t)))^(m + (2)) = (Real.cos (env "c" + (env "d" * t)))^m * (Real.cos (env "c" + (env "d" * t)))^2 := by
    exact (congrArg (fun exponent : ℤ => (Real.cos (env "c" + (env "d" * t)))^exponent)
      (show (m + (2)) = m+(2:ℕ) by omega)).trans (zpow_add_int (Real.cos (env "c" + (env "d" * t))) m 2 dom0)
  try simp only [power0_1, power0_2]
  generalize (Real.cos (env "c" + (env "d" * t)))^m = W0
  have circle := Real.sin_sq_add_cos_sq (env "c" + (env "d" * t))
  generalize Real.sin (env "c" + (env "d" * t)) = S at *
  generalize Real.cos (env "c" + (env "d" * t)) = C at *
  field_simp [*]
  grind (splits := 0)

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_01_05Rule035PowerOfLinearInCosAndSinOverSinReductionListCopy with non-degeneracy conditions (numerically checked) -/
def rubi04_01_05Rule035PowerOfLinearInCosAndSinOverSinReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi04_01_05Rule035PowerOfLinearInCosAndSinOverSinReductionListCopyNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.5 trig^m (a cos+b sin)^n:35"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "n")) (.pow (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.pow (.var "a") (.int 2)) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.pow (.var "a") (.int 2)) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.app2 .add (.var "n") (.int 1)))),
    ("I2", (.app2 .mul (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.app2 .add (.var "n") (.int 2))) (.pow (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "n"]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0),
    .gt (.int (-1)) (.var "n"),
    .ne (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int 0)]
  priority := 13791
  description := "RUBI 4.1.5 #35"
  provenance := _root_.OSR.Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.5 trig^m (a cos+b sin)^n:35" "4 Trig functions/4.1 Sine/4.1.5 trig^m (a cos+b sin)^n.m#35"

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative OSR.Toolkit Filter Topology

set_option maxHeartbeats 1750000 in
theorem rubi04_01_05Rule035PowerOfLinearInCosAndSinOverSinReductionListCopyNondegenerate_holds_real_integer_exponents : rubi04_01_05Rule035PowerOfLinearInCosAndSinOverSinReductionListCopyNondegenerate.Holds .real := by
  refine two_integral_reduction_holds_on_open DerivativeLaws.real rubi04_01_05Rule035PowerOfLinearInCosAndSinOverSinReductionListCopyNondegenerate.body (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (rubi04_01_05Rule035PowerOfLinearInCosAndSinOverSinReductionListCopyNondegenerate.integrals[0]!).2 (rubi04_01_05Rule035PowerOfLinearInCosAndSinOverSinReductionListCopyNondegenerate.integrals[1]!).2 (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.pow (.var "a") (.int 2)) (.int (-1)))) (.app2 .mul (.int 1) (.pow (.pow (.var "a") (.int 2)) (.int (-1)))) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hn : intValue? (env "n") with _ | n
  · have h := hF.self_of_nhds
    simp [rubi04_01_05Rule035PowerOfLinearInCosAndSinOverSinReductionListCopyNondegenerate, FieldInterpretation.real, Defined, eval, hn] at h
  have en := (intValue?_eq_some_iff _ _).mp hn
  have idx0 : intValue? ((((n:ℝ) + 1) + -1) : ℝ) = some (n) :=
    (intValue?_eq_some_iff _ _).mpr (by ring)
  have idx1 : intValue? (((n:ℝ) + 1) : ℝ) = some (n + 1) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx2 : intValue? (((n:ℝ) + 2) : ℝ) = some (n + 2) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx3 : intValue? ((-1 + -1) : ℝ) = some (-2) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx4 : intValue? ((n:ℝ) : ℝ) = some (n) :=
    (intValue?_eq_some_iff _ _).mpr (by ring)
  have idx5 : intValue? (-1 : ℝ) = some (-1) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx6 : intValue? (-2 : ℝ) = some (-2) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx7 : intValue? (0 : ℝ) = some (0) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx8 : intValue? (1 : ℝ) = some (1) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx9 : intValue? (2 : ℝ) = some (2) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx10 : intValue? (3 : ℝ) = some (3) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  norm_num at idx0 idx1 idx2 idx3 idx4 idx5 idx6 idx7 idx8 idx9 idx10
  have guard0 := hcs (rubi04_01_05Rule035PowerOfLinearInCosAndSinOverSinReductionListCopyNondegenerate.conditions[0]!) (by simp [rubi04_01_05Rule035PowerOfLinearInCosAndSinOverSinReductionListCopyNondegenerate])
  norm_num [rubi04_01_05Rule035PowerOfLinearInCosAndSinOverSinReductionListCopyNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10] at guard0
  have guard1 := hcs (rubi04_01_05Rule035PowerOfLinearInCosAndSinOverSinReductionListCopyNondegenerate.conditions[1]!) (by simp [rubi04_01_05Rule035PowerOfLinearInCosAndSinOverSinReductionListCopyNondegenerate])
  norm_num [rubi04_01_05Rule035PowerOfLinearInCosAndSinOverSinReductionListCopyNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10] at guard1
  have bound1 : n < -1 := by exact_mod_cast guard1
  have guard2 := hcs (rubi04_01_05Rule035PowerOfLinearInCosAndSinOverSinReductionListCopyNondegenerate.conditions[2]!) (by simp [rubi04_01_05Rule035PowerOfLinearInCosAndSinOverSinReductionListCopyNondegenerate])
  norm_num [rubi04_01_05Rule035PowerOfLinearInCosAndSinOverSinReductionListCopyNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10] at guard2
  have h0 := hF.self_of_nhds
  norm_num [rubi04_01_05Rule035PowerOfLinearInCosAndSinOverSinReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10] at h0
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [rubi04_01_05Rule035PowerOfLinearInCosAndSinOverSinReductionListCopyNondegenerate, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, DerivativeLaws.real, FieldInterpretation.real, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10]
  all_goals try solve | grind -ring (splits := 5)
  have dom0 : ((env "a" * (Real.cos (env "c" + (env "d" * t)))) + (env "b" * (Real.sin (env "c" + (env "d" * t))))) ≠ 0 ∨ 0 ≤ n := by grind -ring
  have power0_1 : ((env "a" * (Real.cos (env "c" + (env "d" * t)))) + (env "b" * (Real.sin (env "c" + (env "d" * t)))))^(n + (1)) = ((env "a" * (Real.cos (env "c" + (env "d" * t)))) + (env "b" * (Real.sin (env "c" + (env "d" * t)))))^n * ((env "a" * (Real.cos (env "c" + (env "d" * t)))) + (env "b" * (Real.sin (env "c" + (env "d" * t)))))^1 := by
    exact (congrArg (fun exponent : ℤ => ((env "a" * (Real.cos (env "c" + (env "d" * t)))) + (env "b" * (Real.sin (env "c" + (env "d" * t)))))^exponent)
      (show (n + (1)) = n+(1:ℕ) by omega)).trans (zpow_add_int ((env "a" * (Real.cos (env "c" + (env "d" * t)))) + (env "b" * (Real.sin (env "c" + (env "d" * t))))) n 1 dom0)
  have power0_2 : ((env "a" * (Real.cos (env "c" + (env "d" * t)))) + (env "b" * (Real.sin (env "c" + (env "d" * t)))))^(n + (2)) = ((env "a" * (Real.cos (env "c" + (env "d" * t)))) + (env "b" * (Real.sin (env "c" + (env "d" * t)))))^n * ((env "a" * (Real.cos (env "c" + (env "d" * t)))) + (env "b" * (Real.sin (env "c" + (env "d" * t)))))^2 := by
    exact (congrArg (fun exponent : ℤ => ((env "a" * (Real.cos (env "c" + (env "d" * t)))) + (env "b" * (Real.sin (env "c" + (env "d" * t)))))^exponent)
      (show (n + (2)) = n+(2:ℕ) by omega)).trans (zpow_add_int ((env "a" * (Real.cos (env "c" + (env "d" * t)))) + (env "b" * (Real.sin (env "c" + (env "d" * t))))) n 2 dom0)
  try simp only [power0_1, power0_2]
  generalize ((env "a" * (Real.cos (env "c" + (env "d" * t)))) + (env "b" * (Real.sin (env "c" + (env "d" * t)))))^n = W0
  have circle := Real.sin_sq_add_cos_sq (env "c" + (env "d" * t))
  generalize Real.sin (env "c" + (env "d" * t)) = S at *
  generalize Real.cos (env "c" + (env "d" * t)) = C at *
  field_simp [*]
  grind (splits := 0)

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_01_05Rule036PowerOfLinearInCosAndSinOverCosReductionListCopy with non-degeneracy conditions (numerically checked) -/
def rubi04_01_05Rule036PowerOfLinearInCosAndSinOverCosReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi04_01_05Rule036PowerOfLinearInCosAndSinOverCosReductionListCopyNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.5 trig^m (a cos+b sin)^n:36"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "n")) (.pow (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.app2 .add (.var "n") (.int 1))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.pow (.var "b") (.int 2)) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.pow (.var "b") (.int 2)) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.app2 .add (.var "n") (.int 1)))),
    ("I2", (.app2 .mul (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.app2 .add (.var "n") (.int 2))) (.pow (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "n"]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0),
    .gt (.int (-1)) (.var "n"),
    .ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int 0)]
  priority := 12886
  description := "RUBI 4.1.5 #36"
  provenance := _root_.OSR.Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.5 trig^m (a cos+b sin)^n:36" "4 Trig functions/4.1 Sine/4.1.5 trig^m (a cos+b sin)^n.m#36"

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative OSR.Toolkit Filter Topology

set_option maxHeartbeats 1750000 in
theorem rubi04_01_05Rule036PowerOfLinearInCosAndSinOverCosReductionListCopyNondegenerate_holds_real_integer_exponents : rubi04_01_05Rule036PowerOfLinearInCosAndSinOverCosReductionListCopyNondegenerate.Holds .real := by
  refine two_integral_reduction_holds_on_open DerivativeLaws.real rubi04_01_05Rule036PowerOfLinearInCosAndSinOverCosReductionListCopyNondegenerate.body (.app2 .mul (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.app2 .add (.var "n") (.int 1))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (rubi04_01_05Rule036PowerOfLinearInCosAndSinOverCosReductionListCopyNondegenerate.integrals[0]!).2 (rubi04_01_05Rule036PowerOfLinearInCosAndSinOverCosReductionListCopyNondegenerate.integrals[1]!).2 (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.pow (.var "b") (.int 2)) (.int (-1)))) (.app2 .mul (.int 1) (.pow (.pow (.var "b") (.int 2)) (.int (-1)))) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hn : intValue? (env "n") with _ | n
  · have h := hF.self_of_nhds
    simp [rubi04_01_05Rule036PowerOfLinearInCosAndSinOverCosReductionListCopyNondegenerate, FieldInterpretation.real, Defined, eval, hn] at h
  have en := (intValue?_eq_some_iff _ _).mp hn
  have idx0 : intValue? ((((n:ℝ) + 1) + -1) : ℝ) = some (n) :=
    (intValue?_eq_some_iff _ _).mpr (by ring)
  have idx1 : intValue? (((n:ℝ) + 1) : ℝ) = some (n + 1) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx2 : intValue? (((n:ℝ) + 2) : ℝ) = some (n + 2) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx3 : intValue? ((-1 + -1) : ℝ) = some (-2) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx4 : intValue? ((n:ℝ) : ℝ) = some (n) :=
    (intValue?_eq_some_iff _ _).mpr (by ring)
  have idx5 : intValue? (-1 : ℝ) = some (-1) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx6 : intValue? (-2 : ℝ) = some (-2) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx7 : intValue? (0 : ℝ) = some (0) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx8 : intValue? (1 : ℝ) = some (1) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx9 : intValue? (2 : ℝ) = some (2) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx10 : intValue? (3 : ℝ) = some (3) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  norm_num at idx0 idx1 idx2 idx3 idx4 idx5 idx6 idx7 idx8 idx9 idx10
  have guard0 := hcs (rubi04_01_05Rule036PowerOfLinearInCosAndSinOverCosReductionListCopyNondegenerate.conditions[0]!) (by simp [rubi04_01_05Rule036PowerOfLinearInCosAndSinOverCosReductionListCopyNondegenerate])
  norm_num [rubi04_01_05Rule036PowerOfLinearInCosAndSinOverCosReductionListCopyNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10] at guard0
  have guard1 := hcs (rubi04_01_05Rule036PowerOfLinearInCosAndSinOverCosReductionListCopyNondegenerate.conditions[1]!) (by simp [rubi04_01_05Rule036PowerOfLinearInCosAndSinOverCosReductionListCopyNondegenerate])
  norm_num [rubi04_01_05Rule036PowerOfLinearInCosAndSinOverCosReductionListCopyNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10] at guard1
  have bound1 : n < -1 := by exact_mod_cast guard1
  have guard2 := hcs (rubi04_01_05Rule036PowerOfLinearInCosAndSinOverCosReductionListCopyNondegenerate.conditions[2]!) (by simp [rubi04_01_05Rule036PowerOfLinearInCosAndSinOverCosReductionListCopyNondegenerate])
  norm_num [rubi04_01_05Rule036PowerOfLinearInCosAndSinOverCosReductionListCopyNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10] at guard2
  have h0 := hF.self_of_nhds
  norm_num [rubi04_01_05Rule036PowerOfLinearInCosAndSinOverCosReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10] at h0
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [rubi04_01_05Rule036PowerOfLinearInCosAndSinOverCosReductionListCopyNondegenerate, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, DerivativeLaws.real, FieldInterpretation.real, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10]
  all_goals try solve | grind -ring (splits := 5)
  have dom0 : ((env "a" * (Real.cos (env "c" + (env "d" * t)))) + (env "b" * (Real.sin (env "c" + (env "d" * t))))) ≠ 0 ∨ 0 ≤ n := by grind -ring
  have power0_1 : ((env "a" * (Real.cos (env "c" + (env "d" * t)))) + (env "b" * (Real.sin (env "c" + (env "d" * t)))))^(n + (1)) = ((env "a" * (Real.cos (env "c" + (env "d" * t)))) + (env "b" * (Real.sin (env "c" + (env "d" * t)))))^n * ((env "a" * (Real.cos (env "c" + (env "d" * t)))) + (env "b" * (Real.sin (env "c" + (env "d" * t)))))^1 := by
    exact (congrArg (fun exponent : ℤ => ((env "a" * (Real.cos (env "c" + (env "d" * t)))) + (env "b" * (Real.sin (env "c" + (env "d" * t)))))^exponent)
      (show (n + (1)) = n+(1:ℕ) by omega)).trans (zpow_add_int ((env "a" * (Real.cos (env "c" + (env "d" * t)))) + (env "b" * (Real.sin (env "c" + (env "d" * t))))) n 1 dom0)
  have power0_2 : ((env "a" * (Real.cos (env "c" + (env "d" * t)))) + (env "b" * (Real.sin (env "c" + (env "d" * t)))))^(n + (2)) = ((env "a" * (Real.cos (env "c" + (env "d" * t)))) + (env "b" * (Real.sin (env "c" + (env "d" * t)))))^n * ((env "a" * (Real.cos (env "c" + (env "d" * t)))) + (env "b" * (Real.sin (env "c" + (env "d" * t)))))^2 := by
    exact (congrArg (fun exponent : ℤ => ((env "a" * (Real.cos (env "c" + (env "d" * t)))) + (env "b" * (Real.sin (env "c" + (env "d" * t)))))^exponent)
      (show (n + (2)) = n+(2:ℕ) by omega)).trans (zpow_add_int ((env "a" * (Real.cos (env "c" + (env "d" * t)))) + (env "b" * (Real.sin (env "c" + (env "d" * t))))) n 2 dom0)
  try simp only [power0_1, power0_2]
  generalize ((env "a" * (Real.cos (env "c" + (env "d" * t)))) + (env "b" * (Real.sin (env "c" + (env "d" * t)))))^n = W0
  have circle := Real.sin_sq_add_cos_sq (env "c" + (env "d" * t))
  generalize Real.sin (env "c" + (env "d" * t)) = S at *
  generalize Real.cos (env "c" + (env "d" * t)) = C at *
  field_simp [*]
  grind (splits := 0)

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_01_05Rule032OneOverProductOfCosAndLinearInCosAndSinExpansion with non-degeneracy conditions (numerically checked) -/
def rubi04_01_05Rule032OneOverProductOfCosAndLinearInCosAndSinExpansionNondegenerate : CalculusRule where
  id := "integration.rubi04_01_05Rule032OneOverProductOfCosAndLinearInCosAndSinExpansionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.5 trig^m (a cos+b sin)^n:32"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .mul (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.app2 .mul (.var "a") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "b") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "b") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app1 .tan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))),
    ("I2", (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d"]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 12652
  description := "RUBI 4.1.5 #32"
  provenance := _root_.OSR.Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.5 trig^m (a cos+b sin)^n:32" "4 Trig functions/4.1 Sine/4.1.5 trig^m (a cos+b sin)^n.m#32"

/-- integration.rubi04_01_05Rule037SinPowerTimesPowerOfLinearInCosAndSinExpansionListCopy with non-degeneracy conditions (numerically checked) -/
def rubi04_01_05Rule037SinPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi04_01_05Rule037SinPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.5 trig^m (a cos+b sin)^n:37"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "m")) (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "n")))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.pow (.pow (.var "a") (.int 2)) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "b")) (.pow (.pow (.var "a") (.int 2)) (.int (-1)))) (.var "I2"))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.pow (.var "a") (.int 2)) (.int (-1)))) (.var "I3")))
  integrals := [("I1", (.app2 .mul (.pow (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "m") (.int 2))) (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "n")))),
    ("I2", (.app2 .mul (.pow (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.app2 .add (.var "n") (.int 1))))),
    ("I3", (.app2 .mul (.pow (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "m")) (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.app2 .add (.var "n") (.int 2)))))]
  independent := ["a", "b", "c", "d", "m", "n"]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0),
    .gt (.int (-1)) (.var "n"),
    .gt (.int (-1)) (.var "m"),
    .ne (.pow (.var "a") (.int 2)) (.int 0)]
  priority := 13390
  description := "RUBI 4.1.5 #37"
  provenance := _root_.OSR.Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.5 trig^m (a cos+b sin)^n:37" "4 Trig functions/4.1 Sine/4.1.5 trig^m (a cos+b sin)^n.m#37"

/-- integration.rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopy with non-degeneracy conditions (numerically checked) -/
def rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.5 trig^m (a cos+b sin)^n:38"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "m")) (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "n")))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.pow (.pow (.var "b") (.int 2)) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.pow (.pow (.var "b") (.int 2)) (.int (-1)))) (.var "I2"))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.pow (.var "b") (.int 2)) (.int (-1)))) (.var "I3")))
  integrals := [("I1", (.app2 .mul (.pow (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "m") (.int 2))) (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "n")))),
    ("I2", (.app2 .mul (.pow (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.app2 .add (.var "n") (.int 1))))),
    ("I3", (.app2 .mul (.pow (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "m")) (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.app2 .add (.var "n") (.int 2)))))]
  independent := ["a", "b", "c", "d", "m", "n"]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0),
    .gt (.int (-1)) (.var "n"),
    .gt (.int (-1)) (.var "m"),
    .ne (.pow (.var "b") (.int 2)) (.int 0)]
  priority := 12747
  description := "RUBI 4.1.5 #38"
  provenance := _root_.OSR.Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.5 trig^m (a cos+b sin)^n:38" "4 Trig functions/4.1 Sine/4.1.5 trig^m (a cos+b sin)^n.m#38"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

theorem rubi04_01_05Rule027SinOverLinearInCosAndSinReduction_holds_real_integer_exponents : rubi04_01_05Rule027SinOverLinearInCosAndSinReduction.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_01_05Rule027SinOverLinearInCosAndSinReduction.conditions rubi04_01_05Rule027SinOverLinearInCosAndSinReduction.body rubi04_01_05Rule027SinOverLinearInCosAndSinReduction.result rubi04_01_05Rule027SinOverLinearInCosAndSinReduction.integrals
  intro env hc t hF
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2 : ℝ) = some (2) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hF0 := hF.self_of_nhds
  simp [rubi04_01_05Rule027SinOverLinearInCosAndSinReduction, Defined, eval, FieldInterpretation.real, i2, im1, Condition.Holds] at hc hF0
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_05Rule027SinOverLinearInCosAndSinReduction, List.mem_cons, List.not_mem_nil, or_false] at hi
    (try rcases hi with hi) <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rubi04_01_05Rule027SinOverLinearInCosAndSinReduction, Defined, eval, FieldInterpretation.real, i2, im1] at hw ⊢ <;> first | tauto | (apply ne_of_gt; positivity) | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by
      simp [rubi04_01_05Rule027SinOverLinearInCosAndSinReduction, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1] <;> first | tauto | (apply ne_of_gt; positivity) | (trace_state; sorry)
  · simp only [rubi04_01_05Rule027SinOverLinearInCosAndSinReduction, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    have hΦ1 := hΦ
    simp only [rubi04_01_05Rule027SinOverLinearInCosAndSinReduction, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1, List.map, List.mem_cons, List.not_mem_nil, or_false,
      Function.update, ite_eq_left, ite_eq_right] at hΦ1
    have hD := (((hasDerivAt_id t).const_mul (env "b" * (((env "a" ^ 2) + (env "b" ^ 2)))⁻¹)).add (hΦ1.const_mul ((-1 : ℝ) * env "a" * (((env "a" ^ 2) + (env "b" ^ 2)))⁻¹)))
    convert hD using 1
    · funext v
      simp [rubi04_01_05Rule027SinOverLinearInCosAndSinReduction, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1]
      all_goals first | ring1 | (trace_state; sorry)
    · simp [rubi04_01_05Rule027SinOverLinearInCosAndSinReduction, eval, FieldInterpretation.real, i2, im1] at hΦ1 ⊢
      all_goals first
      | ring1
      | ((try casesm* _ ∧ _); field_simp <;> ring1)
      | (simp only [Real.sinh_eq, Real.cosh_eq, Real.tanh_eq_sinh_div_cosh, Real.exp_neg, mul_add, two_mul,
          Real.exp_add, neg_add]; field_simp; ring1)
      | ((try casesm* _ ∧ _); field_simp; grind)
      | ((try casesm* _ ∧ _); grind)
      | ((try casesm* _ ∧ _); field_simp; simp only [Real.sq_sqrt, Real.sqrt_mul_self, pow_two, *] <;> ring1)
      | ((try casesm* _ ∧ _); rw [div_eq_iff (by positivity)] <;> field_simp <;> ring1)
      | ((try casesm* _ ∧ _); field_simp; rw [Real.sq_sqrt (by assumption)] <;> ring1)
      | ((try casesm* _ ∧ _); field_simp; rw [Real.sq_sqrt (by assumption), Real.sq_sqrt (by assumption)] <;> ring1)
      | (simp only [Real.cot_eq_cos_div_sin, Real.tan_eq_sin_div_cos, div_eq_zero_iff, not_or] at *; (try casesm* _ ∧ _); field_simp <;> ring1)
      | ((try obtain ⟨h1, h2⟩ := hF0); field_simp
         first
           | linear_combination (mul_inv_cancel₀ hc)
           | linear_combination (mul_inv_cancel₀ hc.1)
           | linear_combination (mul_inv_cancel₀ hc.2))
      | (trace_state; sorry)

theorem rubi04_01_05Rule027SinOverLinearInCosAndSinReduction_holds_complex_integer_exponents : rubi04_01_05Rule027SinOverLinearInCosAndSinReduction.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi04_01_05Rule027SinOverLinearInCosAndSinReduction.conditions rubi04_01_05Rule027SinOverLinearInCosAndSinReduction.body rubi04_01_05Rule027SinOverLinearInCosAndSinReduction.result rubi04_01_05Rule027SinOverLinearInCosAndSinReduction.integrals
  intro env hc t hF
  have im1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2 : ℂ) = some (2) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hF0 := hF.self_of_nhds
  simp [rubi04_01_05Rule027SinOverLinearInCosAndSinReduction, Defined, eval, FieldInterpretation.complex, i2, im1, Condition.Holds] at hc hF0
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_05Rule027SinOverLinearInCosAndSinReduction, List.mem_cons, List.not_mem_nil, or_false] at hi
    (try rcases hi with hi) <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rubi04_01_05Rule027SinOverLinearInCosAndSinReduction, Defined, eval, FieldInterpretation.complex, i2, im1] at hw ⊢ <;> first | tauto | (apply ne_of_gt; positivity) | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by
      simp [rubi04_01_05Rule027SinOverLinearInCosAndSinReduction, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, i2, im1] <;> first | tauto | (apply ne_of_gt; positivity) | (trace_state; sorry)
  · simp only [rubi04_01_05Rule027SinOverLinearInCosAndSinReduction, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    have hΦ1 := hΦ
    simp only [rubi04_01_05Rule027SinOverLinearInCosAndSinReduction, eval, assignmentWithIntegralValues, FieldInterpretation.complex, i2, im1, List.map, List.mem_cons, List.not_mem_nil, or_false,
      Function.update, ite_eq_left, ite_eq_right] at hΦ1
    have hD := (((hasDerivAt_id t).const_mul (env "b" * (((env "a" ^ 2) + (env "b" ^ 2)))⁻¹)).add (hΦ1.const_mul ((-1 : ℂ) * env "a" * (((env "a" ^ 2) + (env "b" ^ 2)))⁻¹)))
    convert hD using 1
    · funext v
      simp [rubi04_01_05Rule027SinOverLinearInCosAndSinReduction, eval, assignmentWithIntegralValues, FieldInterpretation.complex, i2, im1]
      all_goals first | ring1 | (trace_state; sorry)
    · simp [rubi04_01_05Rule027SinOverLinearInCosAndSinReduction, eval, FieldInterpretation.complex, i2, im1] at hΦ1 ⊢
      all_goals first
      | ring1
      | ((try casesm* _ ∧ _); field_simp <;> ring1)
      | (simp only [Complex.sinh_eq, Complex.cosh_eq, Complex.tanh_eq_sinh_div_cosh, Complex.exp_neg, mul_add, two_mul,
          Complex.exp_add, neg_add]; field_simp; ring1)
      | ((try casesm* _ ∧ _); field_simp; grind)
      | ((try casesm* _ ∧ _); grind)
      | ((try casesm* _ ∧ _); field_simp; simp only [Real.sq_sqrt, Real.sqrt_mul_self, pow_two, *] <;> ring1)
      | ((try casesm* _ ∧ _); rw [div_eq_iff (by positivity)] <;> field_simp <;> ring1)
      | ((try casesm* _ ∧ _); field_simp; rw [Real.sq_sqrt (by assumption)] <;> ring1)
      | ((try casesm* _ ∧ _); field_simp; rw [Real.sq_sqrt (by assumption), Real.sq_sqrt (by assumption)] <;> ring1)
      | (simp only [Complex.cot_eq_cos_div_sin, Complex.tan_eq_sin_div_cos, div_eq_zero_iff, not_or] at *; (try casesm* _ ∧ _); field_simp <;> ring1)
      | ((try obtain ⟨h1, h2⟩ := hF0); field_simp
         first
           | linear_combination (mul_inv_cancel₀ hc)
           | linear_combination (mul_inv_cancel₀ hc.1)
           | linear_combination (mul_inv_cancel₀ hc.2))
      | (trace_state; sorry)

theorem rubi04_01_05Rule028CosOverLinearInCosAndSinReduction_holds_real_integer_exponents : rubi04_01_05Rule028CosOverLinearInCosAndSinReduction.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_01_05Rule028CosOverLinearInCosAndSinReduction.conditions rubi04_01_05Rule028CosOverLinearInCosAndSinReduction.body rubi04_01_05Rule028CosOverLinearInCosAndSinReduction.result rubi04_01_05Rule028CosOverLinearInCosAndSinReduction.integrals
  intro env hc t hF
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2 : ℝ) = some (2) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hF0 := hF.self_of_nhds
  simp [rubi04_01_05Rule028CosOverLinearInCosAndSinReduction, Defined, eval, FieldInterpretation.real, i2, im1, Condition.Holds] at hc hF0
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_05Rule028CosOverLinearInCosAndSinReduction, List.mem_cons, List.not_mem_nil, or_false] at hi
    (try rcases hi with hi) <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rubi04_01_05Rule028CosOverLinearInCosAndSinReduction, Defined, eval, FieldInterpretation.real, i2, im1] at hw ⊢ <;> first | tauto | (apply ne_of_gt; positivity) | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by
      simp [rubi04_01_05Rule028CosOverLinearInCosAndSinReduction, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1] <;> first | tauto | (apply ne_of_gt; positivity) | (trace_state; sorry)
  · simp only [rubi04_01_05Rule028CosOverLinearInCosAndSinReduction, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    have hΦ1 := hΦ
    simp only [rubi04_01_05Rule028CosOverLinearInCosAndSinReduction, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1, List.map, List.mem_cons, List.not_mem_nil, or_false,
      Function.update, ite_eq_left, ite_eq_right] at hΦ1
    have hD := (((hasDerivAt_id t).const_mul (env "a" * (((env "a" ^ 2) + (env "b" ^ 2)))⁻¹)).add (hΦ1.const_mul (env "b" * (((env "a" ^ 2) + (env "b" ^ 2)))⁻¹)))
    convert hD using 1
    · funext v
      simp [rubi04_01_05Rule028CosOverLinearInCosAndSinReduction, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1]
      all_goals first | ring1 | (trace_state; sorry)
    · simp [rubi04_01_05Rule028CosOverLinearInCosAndSinReduction, eval, FieldInterpretation.real, i2, im1] at hΦ1 ⊢
      all_goals first
      | ring1
      | ((try casesm* _ ∧ _); field_simp <;> ring1)
      | (simp only [Real.sinh_eq, Real.cosh_eq, Real.tanh_eq_sinh_div_cosh, Real.exp_neg, mul_add, two_mul,
          Real.exp_add, neg_add]; field_simp; ring1)
      | ((try casesm* _ ∧ _); field_simp; grind)
      | ((try casesm* _ ∧ _); grind)
      | ((try casesm* _ ∧ _); field_simp; simp only [Real.sq_sqrt, Real.sqrt_mul_self, pow_two, *] <;> ring1)
      | ((try casesm* _ ∧ _); rw [div_eq_iff (by positivity)] <;> field_simp <;> ring1)
      | ((try casesm* _ ∧ _); field_simp; rw [Real.sq_sqrt (by assumption)] <;> ring1)
      | ((try casesm* _ ∧ _); field_simp; rw [Real.sq_sqrt (by assumption), Real.sq_sqrt (by assumption)] <;> ring1)
      | (simp only [Real.cot_eq_cos_div_sin, Real.tan_eq_sin_div_cos, div_eq_zero_iff, not_or] at *; (try casesm* _ ∧ _); field_simp <;> ring1)
      | ((try obtain ⟨h1, h2⟩ := hF0); field_simp
         first
           | linear_combination (mul_inv_cancel₀ hc)
           | linear_combination (mul_inv_cancel₀ hc.1)
           | linear_combination (mul_inv_cancel₀ hc.2))
      | (trace_state; sorry)

theorem rubi04_01_05Rule028CosOverLinearInCosAndSinReduction_holds_complex_integer_exponents : rubi04_01_05Rule028CosOverLinearInCosAndSinReduction.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi04_01_05Rule028CosOverLinearInCosAndSinReduction.conditions rubi04_01_05Rule028CosOverLinearInCosAndSinReduction.body rubi04_01_05Rule028CosOverLinearInCosAndSinReduction.result rubi04_01_05Rule028CosOverLinearInCosAndSinReduction.integrals
  intro env hc t hF
  have im1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2 : ℂ) = some (2) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hF0 := hF.self_of_nhds
  simp [rubi04_01_05Rule028CosOverLinearInCosAndSinReduction, Defined, eval, FieldInterpretation.complex, i2, im1, Condition.Holds] at hc hF0
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_05Rule028CosOverLinearInCosAndSinReduction, List.mem_cons, List.not_mem_nil, or_false] at hi
    (try rcases hi with hi) <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rubi04_01_05Rule028CosOverLinearInCosAndSinReduction, Defined, eval, FieldInterpretation.complex, i2, im1] at hw ⊢ <;> first | tauto | (apply ne_of_gt; positivity) | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by
      simp [rubi04_01_05Rule028CosOverLinearInCosAndSinReduction, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, i2, im1] <;> first | tauto | (apply ne_of_gt; positivity) | (trace_state; sorry)
  · simp only [rubi04_01_05Rule028CosOverLinearInCosAndSinReduction, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    have hΦ1 := hΦ
    simp only [rubi04_01_05Rule028CosOverLinearInCosAndSinReduction, eval, assignmentWithIntegralValues, FieldInterpretation.complex, i2, im1, List.map, List.mem_cons, List.not_mem_nil, or_false,
      Function.update, ite_eq_left, ite_eq_right] at hΦ1
    have hD := (((hasDerivAt_id t).const_mul (env "a" * (((env "a" ^ 2) + (env "b" ^ 2)))⁻¹)).add (hΦ1.const_mul (env "b" * (((env "a" ^ 2) + (env "b" ^ 2)))⁻¹)))
    convert hD using 1
    · funext v
      simp [rubi04_01_05Rule028CosOverLinearInCosAndSinReduction, eval, assignmentWithIntegralValues, FieldInterpretation.complex, i2, im1]
      all_goals first | ring1 | (trace_state; sorry)
    · simp [rubi04_01_05Rule028CosOverLinearInCosAndSinReduction, eval, FieldInterpretation.complex, i2, im1] at hΦ1 ⊢
      all_goals first
      | ring1
      | ((try casesm* _ ∧ _); field_simp <;> ring1)
      | (simp only [Complex.sinh_eq, Complex.cosh_eq, Complex.tanh_eq_sinh_div_cosh, Complex.exp_neg, mul_add, two_mul,
          Complex.exp_add, neg_add]; field_simp; ring1)
      | ((try casesm* _ ∧ _); field_simp; grind)
      | ((try casesm* _ ∧ _); grind)
      | ((try casesm* _ ∧ _); field_simp; simp only [Real.sq_sqrt, Real.sqrt_mul_self, pow_two, *] <;> ring1)
      | ((try casesm* _ ∧ _); rw [div_eq_iff (by positivity)] <;> field_simp <;> ring1)
      | ((try casesm* _ ∧ _); field_simp; rw [Real.sq_sqrt (by assumption)] <;> ring1)
      | ((try casesm* _ ∧ _); field_simp; rw [Real.sq_sqrt (by assumption), Real.sq_sqrt (by assumption)] <;> ring1)
      | (simp only [Complex.cot_eq_cos_div_sin, Complex.tan_eq_sin_div_cos, div_eq_zero_iff, not_or] at *; (try casesm* _ ∧ _); field_simp <;> ring1)
      | ((try obtain ⟨h1, h2⟩ := hF0); field_simp
         first
           | linear_combination (mul_inv_cancel₀ hc)
           | linear_combination (mul_inv_cancel₀ hc.1)
           | linear_combination (mul_inv_cancel₀ hc.2))
      | (trace_state; sorry)

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi04_01_05Rule032OneOverProductOfCosAndLinearInCosAndSinExpansionNondegenerate_holds_real_integer_exponents : rubi04_01_05Rule032OneOverProductOfCosAndLinearInCosAndSinExpansionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_01_05Rule032OneOverProductOfCosAndLinearInCosAndSinExpansionNondegenerate.conditions rubi04_01_05Rule032OneOverProductOfCosAndLinearInCosAndSinExpansionNondegenerate.body
    rubi04_01_05Rule032OneOverProductOfCosAndLinearInCosAndSinExpansionNondegenerate.result rubi04_01_05Rule032OneOverProductOfCosAndLinearInCosAndSinExpansionNondegenerate.integrals
  intro env hc t hF
  have hl : env "b" ≠ 0 := by
    have h := hc (.ne (.var "b") (.int 0)) (by simp [rubi04_01_05Rule032OneOverProductOfCosAndLinearInCosAndSinExpansionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_01_05Rule032OneOverProductOfCosAndLinearInCosAndSinExpansionNondegenerate.body →
      Real.cos (env "c" + env "d" * w) ≠ 0 ∧ env "a" * Real.cos (env "c" + env "d" * w) + env "b" *
          Real.sin (env "c" + env "d" * w) ≠ 0 := by
    intro w h
    simp [rubi04_01_05Rule032OneOverProductOfCosAndLinearInCosAndSinExpansionNondegenerate, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_05Rule032OneOverProductOfCosAndLinearInCosAndSinExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · filter_upwards [hF] with w hw
      have h := hD w hw
      simp [Defined, eval, FieldInterpretation.real] at h ⊢
      tauto
    · filter_upwards [hF] with w hw
      have h := hD w hw
      simp [Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one] at h ⊢
      tauto
  · filter_upwards with w
    simp [rubi04_01_05Rule032OneOverProductOfCosAndLinearInCosAndSinExpansionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, hl]
  · simp only [rubi04_01_05Rule032OneOverProductOfCosAndLinearInCosAndSinExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") (Real.tan (env "c" + env "d" * t)) t := by
      convert hΦ1 using 1
      simp [eval, FieldInterpretation.real]
    have hΦ2' : HasDerivAt (Φ "I2")
        ((env "b" * Real.cos (env "c" + env "d" * t) - env "a" *
            Real.sin (env "c" + env "d" * t)) *
            (env "a" * Real.cos (env "c" + env "d" * t) + env "b" *
            Real.sin (env "c" + env "d" * t))⁻¹) t := by
      convert hΦ2 using 1
      simp [eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
      try ring
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_01_05Rule032OneOverProductOfCosAndLinearInCosAndSinExpansionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_01_05Rule032OneOverProductOfCosAndLinearInCosAndSinExpansionNondegenerate.result) =
        fun w => (env "b")⁻¹ * Φ "I1" w + (env "b")⁻¹ * Φ "I2" w := by
      funext w
      simp [rubi04_01_05Rule032OneOverProductOfCosAndLinearInCosAndSinExpansionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_01_05Rule032OneOverProductOfCosAndLinearInCosAndSinExpansionNondegenerate.body =
        (Real.cos (env "c" + env "d" * t) *
            (env "a" * Real.cos (env "c" + env "d" * t) + env "b" *
            Real.sin (env "c" + env "d" * t)))⁻¹ := by
      simp [rubi04_01_05Rule032OneOverProductOfCosAndLinearInCosAndSinExpansionNondegenerate, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one]
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    obtain ⟨hB0, hD0⟩ := hD t hF.self_of_nhds
    have hsc := Real.sin_sq_add_cos_sq (env "c" + env "d" * t)
    rw [Real.tan_eq_sin_div_cos]
    generalize Real.sin (env "c" + env "d" * t) = S at hsc hB0 hD0 ⊢
    generalize Real.cos (env "c" + env "d" * t) = C at hsc hB0 hD0 ⊢
    generalize hE : env "a" * C + env "b" * S = D at hD0 ⊢
    have key : S * D + C * (env "b" * C - env "a" * S) = env "b" :=
        by rw [← hE]; linear_combination env "b" * hsc
    rw [show (env "b")⁻¹ * (S / C) + (env "b")⁻¹ * ((env "b" * C - env "a" * S) * D⁻¹) =
        (S * D + C * (env "b" * C - env "a" * S)) / (env "b" * C * D) by field_simp, key]
    field_simp

theorem rubi04_01_05Rule032OneOverProductOfCosAndLinearInCosAndSinExpansionNondegenerate_holds_complex_integer_exponents : rubi04_01_05Rule032OneOverProductOfCosAndLinearInCosAndSinExpansionNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi04_01_05Rule032OneOverProductOfCosAndLinearInCosAndSinExpansionNondegenerate.conditions rubi04_01_05Rule032OneOverProductOfCosAndLinearInCosAndSinExpansionNondegenerate.body
    rubi04_01_05Rule032OneOverProductOfCosAndLinearInCosAndSinExpansionNondegenerate.result rubi04_01_05Rule032OneOverProductOfCosAndLinearInCosAndSinExpansionNondegenerate.integrals
  intro env hc t hF
  have hl : env "b" ≠ 0 := by
    have h := hc (.ne (.var "b") (.int 0)) (by simp [rubi04_01_05Rule032OneOverProductOfCosAndLinearInCosAndSinExpansionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi04_01_05Rule032OneOverProductOfCosAndLinearInCosAndSinExpansionNondegenerate.body →
      Complex.cos (env "c" + env "d" * w) ≠ 0 ∧ env "a" * Complex.cos (env "c" + env "d" * w) +
          env "b" * Complex.sin (env "c" + env "d" * w) ≠ 0 := by
    intro w h
    simp [rubi04_01_05Rule032OneOverProductOfCosAndLinearInCosAndSinExpansionNondegenerate, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_05Rule032OneOverProductOfCosAndLinearInCosAndSinExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · filter_upwards [hF] with w hw
      have h := hD w hw
      simp [Defined, eval, FieldInterpretation.complex] at h ⊢
      tauto
    · filter_upwards [hF] with w hw
      have h := hD w hw
      simp [Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one] at h ⊢
      tauto
  · filter_upwards with w
    simp [rubi04_01_05Rule032OneOverProductOfCosAndLinearInCosAndSinExpansionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, hl]
  · simp only [rubi04_01_05Rule032OneOverProductOfCosAndLinearInCosAndSinExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") (Complex.tan (env "c" + env "d" * t)) t := by
      convert hΦ1 using 1
      simp [eval, FieldInterpretation.complex]
    have hΦ2' : HasDerivAt (Φ "I2")
        ((env "b" * Complex.cos (env "c" + env "d" * t) - env "a" *
            Complex.sin (env "c" + env "d" * t)) *
            (env "a" * Complex.cos (env "c" + env "d" * t) + env "b" *
            Complex.sin (env "c" + env "d" * t))⁻¹) t := by
      convert hΦ2 using 1
      simp [eval, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
      try ring
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi04_01_05Rule032OneOverProductOfCosAndLinearInCosAndSinExpansionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_01_05Rule032OneOverProductOfCosAndLinearInCosAndSinExpansionNondegenerate.result) =
        fun w => (env "b")⁻¹ * Φ "I1" w + (env "b")⁻¹ * Φ "I2" w := by
      funext w
      simp [rubi04_01_05Rule032OneOverProductOfCosAndLinearInCosAndSinExpansionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one]
    have hEF : eval FieldInterpretation.complex (Function.update env "x" t) rubi04_01_05Rule032OneOverProductOfCosAndLinearInCosAndSinExpansionNondegenerate.body =
        (Complex.cos (env "c" + env "d" * t) *
            (env "a" * Complex.cos (env "c" + env "d" * t) + env "b" *
            Complex.sin (env "c" + env "d" * t)))⁻¹ := by
      simp [rubi04_01_05Rule032OneOverProductOfCosAndLinearInCosAndSinExpansionNondegenerate, eval, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one]
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    obtain ⟨hB0, hD0⟩ := hD t hF.self_of_nhds
    have hsc := Complex.sin_sq_add_cos_sq (env "c" + env "d" * t)
    rw [Complex.tan_eq_sin_div_cos]
    generalize Complex.sin (env "c" + env "d" * t) = S at hsc hB0 hD0 ⊢
    generalize Complex.cos (env "c" + env "d" * t) = C at hsc hB0 hD0 ⊢
    generalize hE : env "a" * C + env "b" * S = D at hD0 ⊢
    have key : S * D + C * (env "b" * C - env "a" * S) = env "b" :=
        by rw [← hE]; linear_combination env "b" * hsc
    rw [show (env "b")⁻¹ * (S / C) + (env "b")⁻¹ * ((env "b" * C - env "a" * S) * D⁻¹) =
        (S * D + C * (env "b" * C - env "a" * S)) / (env "b" * C * D) by field_simp, key]
    field_simp

theorem rubi04_01_05Rule031OneOverProductOfSinAndLinearInCosAndSinExpansionListCopy_holds_real_integer_exponents : rubi04_01_05Rule031OneOverProductOfSinAndLinearInCosAndSinExpansionListCopy.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_01_05Rule031OneOverProductOfSinAndLinearInCosAndSinExpansionListCopy.conditions rubi04_01_05Rule031OneOverProductOfSinAndLinearInCosAndSinExpansionListCopy.body
    rubi04_01_05Rule031OneOverProductOfSinAndLinearInCosAndSinExpansionListCopy.result rubi04_01_05Rule031OneOverProductOfSinAndLinearInCosAndSinExpansionListCopy.integrals
  intro env hc t hF
  have hl : env "a" ≠ 0 := by
    have h := hc (.ne (.var "a") (.int 0)) (by simp [rubi04_01_05Rule031OneOverProductOfSinAndLinearInCosAndSinExpansionListCopy])
    simpa [Condition.Holds, Defined, eval] using h
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_01_05Rule031OneOverProductOfSinAndLinearInCosAndSinExpansionListCopy.body →
      Real.sin (env "c" + env "d" * w) ≠ 0 ∧ env "a" * Real.cos (env "c" + env "d" * w) + env "b" *
          Real.sin (env "c" + env "d" * w) ≠ 0 := by
    intro w h
    simp [rubi04_01_05Rule031OneOverProductOfSinAndLinearInCosAndSinExpansionListCopy, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_05Rule031OneOverProductOfSinAndLinearInCosAndSinExpansionListCopy, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · filter_upwards [hF] with w hw
      have h := hD w hw
      simp [Defined, eval, FieldInterpretation.real] at h ⊢
      tauto
    · filter_upwards [hF] with w hw
      have h := hD w hw
      simp [Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one] at h ⊢
      tauto
  · filter_upwards with w
    simp [rubi04_01_05Rule031OneOverProductOfSinAndLinearInCosAndSinExpansionListCopy, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, hl]
  · simp only [rubi04_01_05Rule031OneOverProductOfSinAndLinearInCosAndSinExpansionListCopy, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") (Real.cot (env "c" + env "d" * t)) t := by
      convert hΦ1 using 1
      simp [eval, FieldInterpretation.real]
    have hΦ2' : HasDerivAt (Φ "I2")
        ((env "b" * Real.cos (env "c" + env "d" * t) - env "a" *
            Real.sin (env "c" + env "d" * t)) *
            (env "a" * Real.cos (env "c" + env "d" * t) + env "b" *
            Real.sin (env "c" + env "d" * t))⁻¹) t := by
      convert hΦ2 using 1
      simp [eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
      try ring
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_01_05Rule031OneOverProductOfSinAndLinearInCosAndSinExpansionListCopy.integrals.map (·.1)) Φ
        "x" w) rubi04_01_05Rule031OneOverProductOfSinAndLinearInCosAndSinExpansionListCopy.result) =
        fun w => (env "a")⁻¹ * Φ "I1" w + -(env "a")⁻¹ * Φ "I2" w := by
      funext w
      simp [rubi04_01_05Rule031OneOverProductOfSinAndLinearInCosAndSinExpansionListCopy, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_01_05Rule031OneOverProductOfSinAndLinearInCosAndSinExpansionListCopy.body =
        (Real.sin (env "c" + env "d" * t) *
            (env "a" * Real.cos (env "c" + env "d" * t) + env "b" *
            Real.sin (env "c" + env "d" * t)))⁻¹ := by
      simp [rubi04_01_05Rule031OneOverProductOfSinAndLinearInCosAndSinExpansionListCopy, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one]
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    obtain ⟨hB0, hD0⟩ := hD t hF.self_of_nhds
    have hsc := Real.sin_sq_add_cos_sq (env "c" + env "d" * t)
    rw [Real.cot_eq_cos_div_sin]
    generalize Real.sin (env "c" + env "d" * t) = S at hsc hB0 hD0 ⊢
    generalize Real.cos (env "c" + env "d" * t) = C at hsc hB0 hD0 ⊢
    generalize hE : env "a" * C + env "b" * S = D at hD0 ⊢
    have key : C * D - S * (env "b" * C - env "a" * S) = env "a" :=
        by rw [← hE]; linear_combination env "a" * hsc
    rw [show (env "a")⁻¹ * (C / S) + -(env "a")⁻¹ * ((env "b" * C - env "a" * S) * D⁻¹) =
        (C * D - S * (env "b" * C - env "a" * S)) / (env "a" * S * D) by field_simp; try ring, key]
    field_simp

theorem rubi04_01_05Rule031OneOverProductOfSinAndLinearInCosAndSinExpansionListCopy_holds_complex_integer_exponents : rubi04_01_05Rule031OneOverProductOfSinAndLinearInCosAndSinExpansionListCopy.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi04_01_05Rule031OneOverProductOfSinAndLinearInCosAndSinExpansionListCopy.conditions rubi04_01_05Rule031OneOverProductOfSinAndLinearInCosAndSinExpansionListCopy.body
    rubi04_01_05Rule031OneOverProductOfSinAndLinearInCosAndSinExpansionListCopy.result rubi04_01_05Rule031OneOverProductOfSinAndLinearInCosAndSinExpansionListCopy.integrals
  intro env hc t hF
  have hl : env "a" ≠ 0 := by
    have h := hc (.ne (.var "a") (.int 0)) (by simp [rubi04_01_05Rule031OneOverProductOfSinAndLinearInCosAndSinExpansionListCopy])
    simpa [Condition.Holds, Defined, eval] using h
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi04_01_05Rule031OneOverProductOfSinAndLinearInCosAndSinExpansionListCopy.body →
      Complex.sin (env "c" + env "d" * w) ≠ 0 ∧ env "a" * Complex.cos (env "c" + env "d" * w) +
          env "b" * Complex.sin (env "c" + env "d" * w) ≠ 0 := by
    intro w h
    simp [rubi04_01_05Rule031OneOverProductOfSinAndLinearInCosAndSinExpansionListCopy, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_05Rule031OneOverProductOfSinAndLinearInCosAndSinExpansionListCopy, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · filter_upwards [hF] with w hw
      have h := hD w hw
      simp [Defined, eval, FieldInterpretation.complex] at h ⊢
      tauto
    · filter_upwards [hF] with w hw
      have h := hD w hw
      simp [Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one] at h ⊢
      tauto
  · filter_upwards with w
    simp [rubi04_01_05Rule031OneOverProductOfSinAndLinearInCosAndSinExpansionListCopy, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, hl]
  · simp only [rubi04_01_05Rule031OneOverProductOfSinAndLinearInCosAndSinExpansionListCopy, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") (Complex.cot (env "c" + env "d" * t)) t := by
      convert hΦ1 using 1
      simp [eval, FieldInterpretation.complex]
    have hΦ2' : HasDerivAt (Φ "I2")
        ((env "b" * Complex.cos (env "c" + env "d" * t) - env "a" *
            Complex.sin (env "c" + env "d" * t)) *
            (env "a" * Complex.cos (env "c" + env "d" * t) + env "b" *
            Complex.sin (env "c" + env "d" * t))⁻¹) t := by
      convert hΦ2 using 1
      simp [eval, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
      try ring
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi04_01_05Rule031OneOverProductOfSinAndLinearInCosAndSinExpansionListCopy.integrals.map (·.1)) Φ
        "x" w) rubi04_01_05Rule031OneOverProductOfSinAndLinearInCosAndSinExpansionListCopy.result) =
        fun w => (env "a")⁻¹ * Φ "I1" w + -(env "a")⁻¹ * Φ "I2" w := by
      funext w
      simp [rubi04_01_05Rule031OneOverProductOfSinAndLinearInCosAndSinExpansionListCopy, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one]
    have hEF : eval FieldInterpretation.complex (Function.update env "x" t) rubi04_01_05Rule031OneOverProductOfSinAndLinearInCosAndSinExpansionListCopy.body =
        (Complex.sin (env "c" + env "d" * t) *
            (env "a" * Complex.cos (env "c" + env "d" * t) + env "b" *
            Complex.sin (env "c" + env "d" * t)))⁻¹ := by
      simp [rubi04_01_05Rule031OneOverProductOfSinAndLinearInCosAndSinExpansionListCopy, eval, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one]
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    obtain ⟨hB0, hD0⟩ := hD t hF.self_of_nhds
    have hsc := Complex.sin_sq_add_cos_sq (env "c" + env "d" * t)
    rw [Complex.cot_eq_cos_div_sin]
    generalize Complex.sin (env "c" + env "d" * t) = S at hsc hB0 hD0 ⊢
    generalize Complex.cos (env "c" + env "d" * t) = C at hsc hB0 hD0 ⊢
    generalize hE : env "a" * C + env "b" * S = D at hD0 ⊢
    have key : C * D - S * (env "b" * C - env "a" * S) = env "a" :=
        by rw [← hE]; linear_combination env "a" * hsc
    rw [show (env "a")⁻¹ * (C / S) + -(env "a")⁻¹ * ((env "b" * C - env "a" * S) * D⁻¹) =
        (C * D - S * (env "b" * C - env "a" * S)) / (env "a" * S * D) by field_simp; try ring, key]
    field_simp

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi04_01_05Rule037SinPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate_holds_real_integer_exponents : rubi04_01_05Rule037SinPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_01_05Rule037SinPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate.conditions rubi04_01_05Rule037SinPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate.body
    rubi04_01_05Rule037SinPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate.result rubi04_01_05Rule037SinPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate.integrals
  intro env hc t hF
  have hk2 : env "a" ≠ 0 := by
    have h := hc (.ne (.pow (.var "a") (.int 2)) (.int 0)) (by simp [rubi04_01_05Rule037SinPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two, sub_eq_add_neg] using h
  rcases hkkm : intValue? (env "m") with _ | km
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_05Rule037SinPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkkm] at h
  rcases hkkn : intValue? (env "n") with _ | kn
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_05Rule037SinPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkkm, hkkn] at h
  have emp2 : intValue? (env "m" + 2) = some (km + 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkkm]; push_cast; ring)
  have emp1 : intValue? (env "m" + 1) = some (km + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkkm]; push_cast; ring)
  have enp1 : intValue? (env "n" + 1) = some (kn + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkkn]; push_cast; ring)
  have enp2 : intValue? (env "n" + 2) = some (kn + 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkkn]; push_cast; ring)
  have ho0 : km + 2 < 0 → km < 0 := by omega
  have ho1 : km + 1 < 0 → km < 0 := by omega
  have ho2 : kn + 1 < 0 → kn < 0 := by omega
  have ho3 : kn + 2 < 0 → kn < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_01_05Rule037SinPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate.body →
      (km < 0 → Real.sin (env "c" + env "d" * w) ≠ 0) ∧
          (kn < 0 → env "a" * Real.cos (env "c" + env "d" * w) + env "b" *
          Real.sin (env "c" + env "d" * w) ≠ 0) := by
    intro w h
    simp [rubi04_01_05Rule037SinPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkkm, hkkn] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_05Rule037SinPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl <;>
    · filter_upwards [hF] with w hw
      have h := hD w hw
      simp [Defined, eval, FieldInterpretation.real, hkkm, hkkn, emp2, emp1, enp1, enp2] at h ⊢
      tauto
  · filter_upwards with w
    simp [rubi04_01_05Rule037SinPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hk2]
  · simp only [rubi04_01_05Rule037SinPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2, hΦ3⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((Real.sin (env "c" + env "d" * t)) ^ (km + 2) *
        (env "a" * Real.cos (env "c" + env "d" * t) + env "b" *
        Real.sin (env "c" + env "d" * t)) ^ kn) t := by
      convert hΦ1 using 1
      simp [eval, FieldInterpretation.real, hkkn, emp2, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hΦ2' : HasDerivAt (Φ "I2") ((Real.sin (env "c" + env "d" * t)) ^ (km + 1) *
        (env "a" * Real.cos (env "c" + env "d" * t) + env "b" *
        Real.sin (env "c" + env "d" * t)) ^ (kn + 1)) t := by
      convert hΦ2 using 1
      simp [eval, FieldInterpretation.real, emp1, enp1, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hΦ3' : HasDerivAt (Φ "I3") ((Real.sin (env "c" + env "d" * t)) ^ km *
        (env "a" * Real.cos (env "c" + env "d" * t) + env "b" *
        Real.sin (env "c" + env "d" * t)) ^ (kn + 2)) t := by
      convert hΦ3 using 1
      simp [eval, FieldInterpretation.real, hkkm, enp2, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_01_05Rule037SinPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_01_05Rule037SinPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate.result) = fun w => (env "a" ^ 2 + env "b" ^ 2) * (env "a" ^ 2)⁻¹ *
            Φ "I1" w + -(2 * env "b" * (env "a" ^ 2)⁻¹) * Φ "I2" w + (env "a" ^ 2)⁻¹ * Φ "I3" w :=
            by
      funext w
      simp [rubi04_01_05Rule037SinPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_01_05Rule037SinPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate.body =
        (Real.sin (env "c" + env "d" * t)) ^ km *
        (env "a" * Real.cos (env "c" + env "d" * t) + env "b" *
        Real.sin (env "c" + env "d" * t)) ^ kn := by
      simp [rubi04_01_05Rule037SinPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate, eval, FieldInterpretation.real, hkkm, hkkn]
    rw [hfun, hEF]
    refine (((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).add (hΦ3'.const_mul _)).congr_deriv ?_
    obtain ⟨hS0, hT0⟩ := hD t hF.self_of_nhds
    have eX0 : (Real.sin (env "c" + env "d" * t)) ^ (km + 2) =
        (Real.sin (env "c" + env "d" * t)) ^ (km) * (Real.sin (env "c" + env "d" * t)) ^ 2 := by
      have := zpow_add_natCast_of_ne_zero_or_nonneg (Real.sin (env "c" + env "d" *
          t)) (km) 2 ((by by_cases hk : km < 0; exacts [Or.inl (hS0 hk), Or.inr (by omega)]))
      rwa [show km + ((2 : ℕ) : ℤ) = km + 2 by push_cast; ring] at this
    have eX1 : (Real.sin (env "c" + env "d" * t)) ^ (km + 1) =
        (Real.sin (env "c" + env "d" * t)) ^ (km) * (Real.sin (env "c" + env "d" * t)) ^ 1 := by
      have := zpow_add_natCast_of_ne_zero_or_nonneg (Real.sin (env "c" + env "d" *
          t)) (km) 1 ((by by_cases hk : km < 0; exacts [Or.inl (hS0 hk), Or.inr (by omega)]))
      rwa [show km + ((1 : ℕ) : ℤ) = km + 1 by push_cast; ring] at this
    have eX2 : (env "a" * Real.cos (env "c" + env "d" * t) + env "b" *
        Real.sin (env "c" + env "d" * t)) ^ (kn + 1) =
        (env "a" * Real.cos (env "c" + env "d" * t) + env "b" *
        Real.sin (env "c" + env "d" * t)) ^ (kn) *
        (env "a" * Real.cos (env "c" + env "d" * t) + env "b" *
        Real.sin (env "c" + env "d" * t)) ^ 1 := by
      have := zpow_add_natCast_of_ne_zero_or_nonneg (env "a" * Real.cos (env "c" + env "d" * t) + env "b" *
          Real.sin (env "c" + env "d" *
          t)) (kn) 1 ((by by_cases hk : kn < 0; exacts [Or.inl (hT0 hk), Or.inr (by omega)]))
      rwa [show kn + ((1 : ℕ) : ℤ) = kn + 1 by push_cast; ring] at this
    have eX3 : (env "a" * Real.cos (env "c" + env "d" * t) + env "b" *
        Real.sin (env "c" + env "d" * t)) ^ (kn + 2) =
        (env "a" * Real.cos (env "c" + env "d" * t) + env "b" *
        Real.sin (env "c" + env "d" * t)) ^ (kn) *
        (env "a" * Real.cos (env "c" + env "d" * t) + env "b" *
        Real.sin (env "c" + env "d" * t)) ^ 2 := by
      have := zpow_add_natCast_of_ne_zero_or_nonneg (env "a" * Real.cos (env "c" + env "d" * t) + env "b" *
          Real.sin (env "c" + env "d" *
          t)) (kn) 2 ((by by_cases hk : kn < 0; exacts [Or.inl (hT0 hk), Or.inr (by omega)]))
      rwa [show kn + ((2 : ℕ) : ℤ) = kn + 2 by push_cast; ring] at this
    rw [eX0, eX1, eX2, eX3]
    rw [pow_one, pow_one]
    have hP := Real.sin_sq_add_cos_sq (env "c" + env "d" * t)
    generalize (Real.sin (env "c" + env "d" * t)) ^ km = G0
    generalize (env "a" * Real.cos (env "c" + env "d" * t) + env "b" *
        Real.sin (env "c" + env "d" * t)) ^ kn = G1
    generalize Real.sin (env "c" + env "d" * t) = S at hP ⊢
    generalize Real.cos (env "c" + env "d" * t) = C at hP ⊢
    field_simp
    linear_combination (G0 * G1 * env "a" ^ 2) * hP

theorem rubi04_01_05Rule037SinPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate_holds_complex_integer_exponents : rubi04_01_05Rule037SinPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi04_01_05Rule037SinPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate.conditions rubi04_01_05Rule037SinPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate.body
    rubi04_01_05Rule037SinPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate.result rubi04_01_05Rule037SinPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate.integrals
  intro env hc t hF
  have hk2 : env "a" ≠ 0 := by
    have h := hc (.ne (.pow (.var "a") (.int 2)) (.int 0)) (by simp [rubi04_01_05Rule037SinPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two, sub_eq_add_neg] using h
  rcases hkkm : intValue? (env "m") with _ | km
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_05Rule037SinPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.complex, hkkm] at h
  rcases hkkn : intValue? (env "n") with _ | kn
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_05Rule037SinPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.complex, hkkm, hkkn] at h
  have emp2 : intValue? (env "m" + 2) = some (km + 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkkm]; push_cast; ring)
  have emp1 : intValue? (env "m" + 1) = some (km + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkkm]; push_cast; ring)
  have enp1 : intValue? (env "n" + 1) = some (kn + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkkn]; push_cast; ring)
  have enp2 : intValue? (env "n" + 2) = some (kn + 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkkn]; push_cast; ring)
  have ho0 : km + 2 < 0 → km < 0 := by omega
  have ho1 : km + 1 < 0 → km < 0 := by omega
  have ho2 : kn + 1 < 0 → kn < 0 := by omega
  have ho3 : kn + 2 < 0 → kn < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi04_01_05Rule037SinPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate.body →
      (km < 0 → Complex.sin (env "c" + env "d" * w) ≠ 0) ∧
          (kn < 0 → env "a" * Complex.cos (env "c" + env "d" * w) + env "b" *
          Complex.sin (env "c" + env "d" * w) ≠ 0) := by
    intro w h
    simp [rubi04_01_05Rule037SinPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.complex, hkkm, hkkn] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_05Rule037SinPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl <;>
    · filter_upwards [hF] with w hw
      have h := hD w hw
      simp [Defined, eval, FieldInterpretation.complex, hkkm, hkkn, emp2, emp1, enp1, enp2] at h ⊢
      tauto
  · filter_upwards with w
    simp [rubi04_01_05Rule037SinPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two, hk2]
  · simp only [rubi04_01_05Rule037SinPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2, hΦ3⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((Complex.sin (env "c" + env "d" * t)) ^ (km + 2) *
        (env "a" * Complex.cos (env "c" + env "d" * t) + env "b" *
        Complex.sin (env "c" + env "d" * t)) ^ kn) t := by
      convert hΦ1 using 1
      simp [eval, FieldInterpretation.complex, hkkn, emp2, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hΦ2' : HasDerivAt (Φ "I2") ((Complex.sin (env "c" + env "d" * t)) ^ (km + 1) *
        (env "a" * Complex.cos (env "c" + env "d" * t) + env "b" *
        Complex.sin (env "c" + env "d" * t)) ^ (kn + 1)) t := by
      convert hΦ2 using 1
      simp [eval, FieldInterpretation.complex, emp1, enp1, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hΦ3' : HasDerivAt (Φ "I3") ((Complex.sin (env "c" + env "d" * t)) ^ km *
        (env "a" * Complex.cos (env "c" + env "d" * t) + env "b" *
        Complex.sin (env "c" + env "d" * t)) ^ (kn + 2)) t := by
      convert hΦ3 using 1
      simp [eval, FieldInterpretation.complex, hkkm, enp2, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi04_01_05Rule037SinPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_01_05Rule037SinPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate.result) = fun w => (env "a" ^ 2 + env "b" ^ 2) * (env "a" ^ 2)⁻¹ *
            Φ "I1" w + -(2 * env "b" * (env "a" ^ 2)⁻¹) * Φ "I2" w + (env "a" ^ 2)⁻¹ * Φ "I3" w :=
            by
      funext w
      simp [rubi04_01_05Rule037SinPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.complex (Function.update env "x" t) rubi04_01_05Rule037SinPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate.body =
        (Complex.sin (env "c" + env "d" * t)) ^ km *
        (env "a" * Complex.cos (env "c" + env "d" * t) + env "b" *
        Complex.sin (env "c" + env "d" * t)) ^ kn := by
      simp [rubi04_01_05Rule037SinPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate, eval, FieldInterpretation.complex, hkkm, hkkn]
    rw [hfun, hEF]
    refine (((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).add (hΦ3'.const_mul _)).congr_deriv ?_
    obtain ⟨hS0, hT0⟩ := hD t hF.self_of_nhds
    have eX0 : (Complex.sin (env "c" + env "d" * t)) ^ (km + 2) =
        (Complex.sin (env "c" + env "d" * t)) ^ (km) * (Complex.sin (env "c" + env "d" * t)) ^ 2 :=
        by
      have := zpow_add_natCast_of_ne_zero_or_nonneg (Complex.sin (env "c" + env "d" *
          t)) (km) 2 ((by by_cases hk : km < 0; exacts [Or.inl (hS0 hk), Or.inr (by omega)]))
      rwa [show km + ((2 : ℕ) : ℤ) = km + 2 by push_cast; ring] at this
    have eX1 : (Complex.sin (env "c" + env "d" * t)) ^ (km + 1) =
        (Complex.sin (env "c" + env "d" * t)) ^ (km) * (Complex.sin (env "c" + env "d" * t)) ^ 1 :=
        by
      have := zpow_add_natCast_of_ne_zero_or_nonneg (Complex.sin (env "c" + env "d" *
          t)) (km) 1 ((by by_cases hk : km < 0; exacts [Or.inl (hS0 hk), Or.inr (by omega)]))
      rwa [show km + ((1 : ℕ) : ℤ) = km + 1 by push_cast; ring] at this
    have eX2 : (env "a" * Complex.cos (env "c" + env "d" * t) + env "b" *
        Complex.sin (env "c" + env "d" * t)) ^ (kn + 1) =
        (env "a" * Complex.cos (env "c" + env "d" * t) + env "b" *
        Complex.sin (env "c" + env "d" * t)) ^ (kn) *
        (env "a" * Complex.cos (env "c" + env "d" * t) + env "b" *
        Complex.sin (env "c" + env "d" * t)) ^ 1 := by
      have := zpow_add_natCast_of_ne_zero_or_nonneg (env "a" * Complex.cos (env "c" + env "d" * t) + env "b" *
          Complex.sin (env "c" + env "d" *
          t)) (kn) 1 ((by by_cases hk : kn < 0; exacts [Or.inl (hT0 hk), Or.inr (by omega)]))
      rwa [show kn + ((1 : ℕ) : ℤ) = kn + 1 by push_cast; ring] at this
    have eX3 : (env "a" * Complex.cos (env "c" + env "d" * t) + env "b" *
        Complex.sin (env "c" + env "d" * t)) ^ (kn + 2) =
        (env "a" * Complex.cos (env "c" + env "d" * t) + env "b" *
        Complex.sin (env "c" + env "d" * t)) ^ (kn) *
        (env "a" * Complex.cos (env "c" + env "d" * t) + env "b" *
        Complex.sin (env "c" + env "d" * t)) ^ 2 := by
      have := zpow_add_natCast_of_ne_zero_or_nonneg (env "a" * Complex.cos (env "c" + env "d" * t) + env "b" *
          Complex.sin (env "c" + env "d" *
          t)) (kn) 2 ((by by_cases hk : kn < 0; exacts [Or.inl (hT0 hk), Or.inr (by omega)]))
      rwa [show kn + ((2 : ℕ) : ℤ) = kn + 2 by push_cast; ring] at this
    rw [eX0, eX1, eX2, eX3]
    rw [pow_one, pow_one]
    have hP := Complex.sin_sq_add_cos_sq (env "c" + env "d" * t)
    generalize (Complex.sin (env "c" + env "d" * t)) ^ km = G0
    generalize (env "a" * Complex.cos (env "c" + env "d" * t) + env "b" *
        Complex.sin (env "c" + env "d" * t)) ^ kn = G1
    generalize Complex.sin (env "c" + env "d" * t) = S at hP ⊢
    generalize Complex.cos (env "c" + env "d" * t) = C at hP ⊢
    field_simp
    linear_combination (G0 * G1 * env "a" ^ 2) * hP

theorem rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate_holds_real_integer_exponents : rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate.conditions rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate.body
    rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate.result rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate.integrals
  intro env hc t hF
  have hk2 : env "b" ≠ 0 := by
    have h := hc (.ne (.pow (.var "b") (.int 2)) (.int 0)) (by simp [rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two, sub_eq_add_neg] using h
  rcases hkkm : intValue? (env "m") with _ | km
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkkm] at h
  rcases hkkn : intValue? (env "n") with _ | kn
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkkm, hkkn] at h
  have emp2 : intValue? (env "m" + 2) = some (km + 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkkm]; push_cast; ring)
  have emp1 : intValue? (env "m" + 1) = some (km + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkkm]; push_cast; ring)
  have enp1 : intValue? (env "n" + 1) = some (kn + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkkn]; push_cast; ring)
  have enp2 : intValue? (env "n" + 2) = some (kn + 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkkn]; push_cast; ring)
  have ho0 : km + 2 < 0 → km < 0 := by omega
  have ho1 : km + 1 < 0 → km < 0 := by omega
  have ho2 : kn + 1 < 0 → kn < 0 := by omega
  have ho3 : kn + 2 < 0 → kn < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate.body →
      (km < 0 → Real.cos (env "c" + env "d" * w) ≠ 0) ∧
          (kn < 0 → env "a" * Real.cos (env "c" + env "d" * w) + env "b" *
          Real.sin (env "c" + env "d" * w) ≠ 0) := by
    intro w h
    simp [rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkkm, hkkn] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl <;>
    · filter_upwards [hF] with w hw
      have h := hD w hw
      simp [Defined, eval, FieldInterpretation.real, hkkm, hkkn, emp2, emp1, enp1, enp2] at h ⊢
      tauto
  · filter_upwards with w
    simp [rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hk2]
  · simp only [rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2, hΦ3⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((Real.cos (env "c" + env "d" * t)) ^ (km + 2) *
        (env "a" * Real.cos (env "c" + env "d" * t) + env "b" *
        Real.sin (env "c" + env "d" * t)) ^ kn) t := by
      convert hΦ1 using 1
      simp [eval, FieldInterpretation.real, hkkn, emp2, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hΦ2' : HasDerivAt (Φ "I2") ((Real.cos (env "c" + env "d" * t)) ^ (km + 1) *
        (env "a" * Real.cos (env "c" + env "d" * t) + env "b" *
        Real.sin (env "c" + env "d" * t)) ^ (kn + 1)) t := by
      convert hΦ2 using 1
      simp [eval, FieldInterpretation.real, emp1, enp1, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hΦ3' : HasDerivAt (Φ "I3") ((Real.cos (env "c" + env "d" * t)) ^ km *
        (env "a" * Real.cos (env "c" + env "d" * t) + env "b" *
        Real.sin (env "c" + env "d" * t)) ^ (kn + 2)) t := by
      convert hΦ3 using 1
      simp [eval, FieldInterpretation.real, hkkm, enp2, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate.result) = fun w => (env "a" ^ 2 + env "b" ^ 2) * (env "b" ^ 2)⁻¹ *
            Φ "I1" w + -(2 * env "a" * (env "b" ^ 2)⁻¹) * Φ "I2" w + (env "b" ^ 2)⁻¹ * Φ "I3" w :=
            by
      funext w
      simp [rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate.body =
        (Real.cos (env "c" + env "d" * t)) ^ km *
        (env "a" * Real.cos (env "c" + env "d" * t) + env "b" *
        Real.sin (env "c" + env "d" * t)) ^ kn := by
      simp [rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate, eval, FieldInterpretation.real, hkkm, hkkn]
    rw [hfun, hEF]
    refine (((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).add (hΦ3'.const_mul _)).congr_deriv ?_
    obtain ⟨hS0, hT0⟩ := hD t hF.self_of_nhds
    have eX0 : (Real.cos (env "c" + env "d" * t)) ^ (km + 2) =
        (Real.cos (env "c" + env "d" * t)) ^ (km) * (Real.cos (env "c" + env "d" * t)) ^ 2 := by
      have := zpow_add_natCast_of_ne_zero_or_nonneg (Real.cos (env "c" + env "d" *
          t)) (km) 2 ((by by_cases hk : km < 0; exacts [Or.inl (hS0 hk), Or.inr (by omega)]))
      rwa [show km + ((2 : ℕ) : ℤ) = km + 2 by push_cast; ring] at this
    have eX1 : (Real.cos (env "c" + env "d" * t)) ^ (km + 1) =
        (Real.cos (env "c" + env "d" * t)) ^ (km) * (Real.cos (env "c" + env "d" * t)) ^ 1 := by
      have := zpow_add_natCast_of_ne_zero_or_nonneg (Real.cos (env "c" + env "d" *
          t)) (km) 1 ((by by_cases hk : km < 0; exacts [Or.inl (hS0 hk), Or.inr (by omega)]))
      rwa [show km + ((1 : ℕ) : ℤ) = km + 1 by push_cast; ring] at this
    have eX2 : (env "a" * Real.cos (env "c" + env "d" * t) + env "b" *
        Real.sin (env "c" + env "d" * t)) ^ (kn + 1) =
        (env "a" * Real.cos (env "c" + env "d" * t) + env "b" *
        Real.sin (env "c" + env "d" * t)) ^ (kn) *
        (env "a" * Real.cos (env "c" + env "d" * t) + env "b" *
        Real.sin (env "c" + env "d" * t)) ^ 1 := by
      have := zpow_add_natCast_of_ne_zero_or_nonneg (env "a" * Real.cos (env "c" + env "d" * t) + env "b" *
          Real.sin (env "c" + env "d" *
          t)) (kn) 1 ((by by_cases hk : kn < 0; exacts [Or.inl (hT0 hk), Or.inr (by omega)]))
      rwa [show kn + ((1 : ℕ) : ℤ) = kn + 1 by push_cast; ring] at this
    have eX3 : (env "a" * Real.cos (env "c" + env "d" * t) + env "b" *
        Real.sin (env "c" + env "d" * t)) ^ (kn + 2) =
        (env "a" * Real.cos (env "c" + env "d" * t) + env "b" *
        Real.sin (env "c" + env "d" * t)) ^ (kn) *
        (env "a" * Real.cos (env "c" + env "d" * t) + env "b" *
        Real.sin (env "c" + env "d" * t)) ^ 2 := by
      have := zpow_add_natCast_of_ne_zero_or_nonneg (env "a" * Real.cos (env "c" + env "d" * t) + env "b" *
          Real.sin (env "c" + env "d" *
          t)) (kn) 2 ((by by_cases hk : kn < 0; exacts [Or.inl (hT0 hk), Or.inr (by omega)]))
      rwa [show kn + ((2 : ℕ) : ℤ) = kn + 2 by push_cast; ring] at this
    rw [eX0, eX1, eX2, eX3]
    rw [pow_one, pow_one]
    have hP := Real.sin_sq_add_cos_sq (env "c" + env "d" * t)
    generalize (Real.cos (env "c" + env "d" * t)) ^ km = G0
    generalize (env "a" * Real.cos (env "c" + env "d" * t) + env "b" *
        Real.sin (env "c" + env "d" * t)) ^ kn = G1
    generalize Real.sin (env "c" + env "d" * t) = S at hP ⊢
    generalize Real.cos (env "c" + env "d" * t) = C at hP ⊢
    field_simp
    linear_combination (G0 * G1 * env "b" ^ 2) * hP

theorem rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate_holds_complex_integer_exponents : rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate.conditions rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate.body
    rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate.result rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate.integrals
  intro env hc t hF
  have hk2 : env "b" ≠ 0 := by
    have h := hc (.ne (.pow (.var "b") (.int 2)) (.int 0)) (by simp [rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two, sub_eq_add_neg] using h
  rcases hkkm : intValue? (env "m") with _ | km
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.complex, hkkm] at h
  rcases hkkn : intValue? (env "n") with _ | kn
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.complex, hkkm, hkkn] at h
  have emp2 : intValue? (env "m" + 2) = some (km + 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkkm]; push_cast; ring)
  have emp1 : intValue? (env "m" + 1) = some (km + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkkm]; push_cast; ring)
  have enp1 : intValue? (env "n" + 1) = some (kn + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkkn]; push_cast; ring)
  have enp2 : intValue? (env "n" + 2) = some (kn + 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkkn]; push_cast; ring)
  have ho0 : km + 2 < 0 → km < 0 := by omega
  have ho1 : km + 1 < 0 → km < 0 := by omega
  have ho2 : kn + 1 < 0 → kn < 0 := by omega
  have ho3 : kn + 2 < 0 → kn < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate.body →
      (km < 0 → Complex.cos (env "c" + env "d" * w) ≠ 0) ∧
          (kn < 0 → env "a" * Complex.cos (env "c" + env "d" * w) + env "b" *
          Complex.sin (env "c" + env "d" * w) ≠ 0) := by
    intro w h
    simp [rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.complex, hkkm, hkkn] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl <;>
    · filter_upwards [hF] with w hw
      have h := hD w hw
      simp [Defined, eval, FieldInterpretation.complex, hkkm, hkkn, emp2, emp1, enp1, enp2] at h ⊢
      tauto
  · filter_upwards with w
    simp [rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two, hk2]
  · simp only [rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2, hΦ3⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((Complex.cos (env "c" + env "d" * t)) ^ (km + 2) *
        (env "a" * Complex.cos (env "c" + env "d" * t) + env "b" *
        Complex.sin (env "c" + env "d" * t)) ^ kn) t := by
      convert hΦ1 using 1
      simp [eval, FieldInterpretation.complex, hkkn, emp2, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hΦ2' : HasDerivAt (Φ "I2") ((Complex.cos (env "c" + env "d" * t)) ^ (km + 1) *
        (env "a" * Complex.cos (env "c" + env "d" * t) + env "b" *
        Complex.sin (env "c" + env "d" * t)) ^ (kn + 1)) t := by
      convert hΦ2 using 1
      simp [eval, FieldInterpretation.complex, emp1, enp1, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hΦ3' : HasDerivAt (Φ "I3") ((Complex.cos (env "c" + env "d" * t)) ^ km *
        (env "a" * Complex.cos (env "c" + env "d" * t) + env "b" *
        Complex.sin (env "c" + env "d" * t)) ^ (kn + 2)) t := by
      convert hΦ3 using 1
      simp [eval, FieldInterpretation.complex, hkkm, enp2, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate.result) = fun w => (env "a" ^ 2 + env "b" ^ 2) * (env "b" ^ 2)⁻¹ *
            Φ "I1" w + -(2 * env "a" * (env "b" ^ 2)⁻¹) * Φ "I2" w + (env "b" ^ 2)⁻¹ * Φ "I3" w :=
            by
      funext w
      simp [rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.complex (Function.update env "x" t) rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate.body =
        (Complex.cos (env "c" + env "d" * t)) ^ km *
        (env "a" * Complex.cos (env "c" + env "d" * t) + env "b" *
        Complex.sin (env "c" + env "d" * t)) ^ kn := by
      simp [rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate, eval, FieldInterpretation.complex, hkkm, hkkn]
    rw [hfun, hEF]
    refine (((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).add (hΦ3'.const_mul _)).congr_deriv ?_
    obtain ⟨hS0, hT0⟩ := hD t hF.self_of_nhds
    have eX0 : (Complex.cos (env "c" + env "d" * t)) ^ (km + 2) =
        (Complex.cos (env "c" + env "d" * t)) ^ (km) * (Complex.cos (env "c" + env "d" * t)) ^ 2 :=
        by
      have := zpow_add_natCast_of_ne_zero_or_nonneg (Complex.cos (env "c" + env "d" *
          t)) (km) 2 ((by by_cases hk : km < 0; exacts [Or.inl (hS0 hk), Or.inr (by omega)]))
      rwa [show km + ((2 : ℕ) : ℤ) = km + 2 by push_cast; ring] at this
    have eX1 : (Complex.cos (env "c" + env "d" * t)) ^ (km + 1) =
        (Complex.cos (env "c" + env "d" * t)) ^ (km) * (Complex.cos (env "c" + env "d" * t)) ^ 1 :=
        by
      have := zpow_add_natCast_of_ne_zero_or_nonneg (Complex.cos (env "c" + env "d" *
          t)) (km) 1 ((by by_cases hk : km < 0; exacts [Or.inl (hS0 hk), Or.inr (by omega)]))
      rwa [show km + ((1 : ℕ) : ℤ) = km + 1 by push_cast; ring] at this
    have eX2 : (env "a" * Complex.cos (env "c" + env "d" * t) + env "b" *
        Complex.sin (env "c" + env "d" * t)) ^ (kn + 1) =
        (env "a" * Complex.cos (env "c" + env "d" * t) + env "b" *
        Complex.sin (env "c" + env "d" * t)) ^ (kn) *
        (env "a" * Complex.cos (env "c" + env "d" * t) + env "b" *
        Complex.sin (env "c" + env "d" * t)) ^ 1 := by
      have := zpow_add_natCast_of_ne_zero_or_nonneg (env "a" * Complex.cos (env "c" + env "d" * t) + env "b" *
          Complex.sin (env "c" + env "d" *
          t)) (kn) 1 ((by by_cases hk : kn < 0; exacts [Or.inl (hT0 hk), Or.inr (by omega)]))
      rwa [show kn + ((1 : ℕ) : ℤ) = kn + 1 by push_cast; ring] at this
    have eX3 : (env "a" * Complex.cos (env "c" + env "d" * t) + env "b" *
        Complex.sin (env "c" + env "d" * t)) ^ (kn + 2) =
        (env "a" * Complex.cos (env "c" + env "d" * t) + env "b" *
        Complex.sin (env "c" + env "d" * t)) ^ (kn) *
        (env "a" * Complex.cos (env "c" + env "d" * t) + env "b" *
        Complex.sin (env "c" + env "d" * t)) ^ 2 := by
      have := zpow_add_natCast_of_ne_zero_or_nonneg (env "a" * Complex.cos (env "c" + env "d" * t) + env "b" *
          Complex.sin (env "c" + env "d" *
          t)) (kn) 2 ((by by_cases hk : kn < 0; exacts [Or.inl (hT0 hk), Or.inr (by omega)]))
      rwa [show kn + ((2 : ℕ) : ℤ) = kn + 2 by push_cast; ring] at this
    rw [eX0, eX1, eX2, eX3]
    rw [pow_one, pow_one]
    have hP := Complex.sin_sq_add_cos_sq (env "c" + env "d" * t)
    generalize (Complex.cos (env "c" + env "d" * t)) ^ km = G0
    generalize (env "a" * Complex.cos (env "c" + env "d" * t) + env "b" *
        Complex.sin (env "c" + env "d" * t)) ^ kn = G1
    generalize Complex.sin (env "c" + env "d" * t) = S at hP ⊢
    generalize Complex.cos (env "c" + env "d" * t) = C at hP ⊢
    field_simp
    linear_combination (G0 * G1 * env "b" ^ 2) * hP

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.1.5 #26: splitting into three integrals. -/
theorem rubi04_01_05Rule026CosPowerTimesPowerOfLinearInCosAndSinExpansion_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_05Rule026CosPowerTimesPowerOfLinearInCosAndSinExpansion.conditions
      rubi04_01_05Rule026CosPowerTimesPowerOfLinearInCosAndSinExpansion.body rubi04_01_05Rule026CosPowerTimesPowerOfLinearInCosAndSinExpansion.result
      rubi04_01_05Rule026CosPowerTimesPowerOfLinearInCosAndSinExpansion.integrals := by
  intro env hcs t hF
  simp [rubi04_01_05Rule026CosPowerTimesPowerOfLinearInCosAndSinExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  simp only [K.pow_two] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hl1, hl2⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hl2 := ord.2 _ hl2
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.cos (c + d * x)) (m + 2) :=
    hba.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a * I.cos (c + d * x) + b * I.sin (c + d * x)) (n + (-2)) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (I.cos (c + d * x)) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd4 : ∀ᶠ x in 𝓝 t, P.powDefined (a * I.cos (c + d * x) + b * I.sin (c + d * x)) (n + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 h3 => ?_⟩
  refine (((h1.const_mul _).fun_add (h2.const_mul _)).fun_add (h3.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a * I.cos (c + d * t) + b * I.sin (c + d * t)) (n + (-2)) = P.pow
    (a * I.cos (c + d * t) + b * I.sin (c + d * t)) n /
    (a * I.cos (c + d * t) + b * I.sin (c + d * t)) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbb0 n (n + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (a * I.cos (c + d * t) + b * I.sin (c + d * t)) (n + (-1)) = P.pow
    (a * I.cos (c + d * t) + b * I.sin (c + d * t)) n /
    (a * I.cos (c + d * t) + b * I.sin (c + d * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbb0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp3 : P.pow (I.cos (c + d * t)) (m + 2) = P.pow (I.cos (c + d * t)) m * (I.cos (c + d * t))
    ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 2 (by push_cast; ring)
  have hp4 : P.pow (I.cos (c + d * t)) (m + 1) = P.pow (I.cos (c + d * t)) m * (I.cos (c + d * t))
    ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2, hp3, hp4]
  clear hba hbb hd1 hd2 hd3 hd4 h1 h2 h3 hp1 hp2 hp3 hp4
  generalize P.pow (a * I.cos (c + d * t) + b * I.sin (c + d * t)) (n + (-2)) = W1 at *
  generalize P.pow (a * I.cos (c + d * t) + b * I.sin (c + d * t)) (n + (-1)) = W2 at *
  generalize P.pow (a * I.cos (c + d * t) + b * I.sin (c + d * t)) n = W3 at *
  generalize P.pow (I.cos (c + d * t)) (m + 2) = W4 at *
  generalize P.pow (I.cos (c + d * t)) (m + 1) = W5 at *
  generalize P.pow (I.cos (c + d * t)) m = W6 at *
  have hsc6 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn1 at *
  generalize I.cos (c + d * t) = cs1 at *
  generalize hz2 : a * cs1 + b * sn1 = z2 at *
  generalize hw1 : a ^ 2 + b ^ 2 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rubi04_01_05Rule026CosPowerTimesPowerOfLinearInCosAndSinExpansion_holds_real : rubi04_01_05Rule026CosPowerTimesPowerOfLinearInCosAndSinExpansion.HoldsForAllExponents .real :=
  rubi04_01_05Rule026CosPowerTimesPowerOfLinearInCosAndSinExpansion_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_01_05Rule026CosPowerTimesPowerOfLinearInCosAndSinExpansion_holds_complex : rubi04_01_05Rule026CosPowerTimesPowerOfLinearInCosAndSinExpansion.HoldsForAllExponents .complex :=
  rubi04_01_05Rule026CosPowerTimesPowerOfLinearInCosAndSinExpansion_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.1.5 #37: splitting into three integrals. -/
theorem rubi04_01_05Rule037SinPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_05Rule037SinPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate.conditions
      rubi04_01_05Rule037SinPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate.body rubi04_01_05Rule037SinPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate.result
      rubi04_01_05Rule037SinPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_05Rule037SinPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hn1, hl1, hl2, hn2⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hl2 := ord.2 _ hl2
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.sin (c + d * x)) (m + 2) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.sin (c + d * x)) (m + 1) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (a * I.cos (c + d * x) + b * I.sin (c + d * x)) (n + 1) :=
    hb2.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd4 : ∀ᶠ x in 𝓝 t, P.powDefined (a * I.cos (c + d * x) + b * I.sin (c + d * x)) (n + 2) :=
    hb2.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hg1 : ¬a = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 h3 => ⟨by tauto, ?_⟩⟩
  refine (((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).fun_add
    (h3.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a * I.cos (c + d * t) + b * I.sin (c + d * t)) (n + 1) = P.pow
    (a * I.cos (c + d * t) + b * I.sin (c + d * t)) n *
    (a * I.cos (c + d * t) + b * I.sin (c + d * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb20 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (a * I.cos (c + d * t) + b * I.sin (c + d * t)) (n + 2) = P.pow
    (a * I.cos (c + d * t) + b * I.sin (c + d * t)) n *
    (a * I.cos (c + d * t) + b * I.sin (c + d * t)) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb20 _ _ 2 (by push_cast; ring)
  have hp3 : P.pow (I.sin (c + d * t)) (m + 2) = P.pow (I.sin (c + d * t)) m * (I.sin (c + d * t))
    ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb10 _ _ 2 (by push_cast; ring)
  have hp4 : P.pow (I.sin (c + d * t)) (m + 1) = P.pow (I.sin (c + d * t)) m * (I.sin (c + d * t))
    ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb10 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2, hp3, hp4]
  clear hb1 hb2 hd1 hd2 hd3 hd4 h1 h2 h3 hp1 hp2 hp3 hp4
  generalize P.pow (a * I.cos (c + d * t) + b * I.sin (c + d * t)) (n + 1) = W1 at *
  generalize P.pow (a * I.cos (c + d * t) + b * I.sin (c + d * t)) (n + 2) = W2 at *
  generalize P.pow (a * I.cos (c + d * t) + b * I.sin (c + d * t)) n = W3 at *
  generalize P.pow (I.sin (c + d * t)) (m + 2) = W4 at *
  generalize P.pow (I.sin (c + d * t)) (m + 1) = W5 at *
  generalize P.pow (I.sin (c + d * t)) m = W6 at *
  have hsc6 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn1 at *
  generalize I.cos (c + d * t) = cs1 at *
  generalize hz2 : a * cs1 + b * sn1 = z2 at *
  generalize hw1 : a ^ 2 + b ^ 2 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rubi04_01_05Rule037SinPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate_holds_real : rubi04_01_05Rule037SinPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_05Rule037SinPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_01_05Rule037SinPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate_holds_complex : rubi04_01_05Rule037SinPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate.HoldsForAllExponents .complex :=
  rubi04_01_05Rule037SinPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

/-- 4.1.5 #38: splitting into three integrals. -/
theorem rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate.conditions
      rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate.body rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate.result
      rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hn1, hl1, hl2, hn2⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hl2 := ord.2 _ hl2
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.cos (c + d * x)) (m + 2) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.cos (c + d * x)) (m + 1) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (a * I.cos (c + d * x) + b * I.sin (c + d * x)) (n + 1) :=
    hb2.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd4 : ∀ᶠ x in 𝓝 t, P.powDefined (a * I.cos (c + d * x) + b * I.sin (c + d * x)) (n + 2) :=
    hb2.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hg1 : ¬b = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 h3 => ⟨by tauto, ?_⟩⟩
  refine (((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).fun_add
    (h3.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a * I.cos (c + d * t) + b * I.sin (c + d * t)) (n + 1) = P.pow
    (a * I.cos (c + d * t) + b * I.sin (c + d * t)) n *
    (a * I.cos (c + d * t) + b * I.sin (c + d * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb20 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (a * I.cos (c + d * t) + b * I.sin (c + d * t)) (n + 2) = P.pow
    (a * I.cos (c + d * t) + b * I.sin (c + d * t)) n *
    (a * I.cos (c + d * t) + b * I.sin (c + d * t)) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb20 _ _ 2 (by push_cast; ring)
  have hp3 : P.pow (I.cos (c + d * t)) (m + 2) = P.pow (I.cos (c + d * t)) m * (I.cos (c + d * t))
    ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb10 _ _ 2 (by push_cast; ring)
  have hp4 : P.pow (I.cos (c + d * t)) (m + 1) = P.pow (I.cos (c + d * t)) m * (I.cos (c + d * t))
    ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb10 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2, hp3, hp4]
  clear hb1 hb2 hd1 hd2 hd3 hd4 h1 h2 h3 hp1 hp2 hp3 hp4
  generalize P.pow (a * I.cos (c + d * t) + b * I.sin (c + d * t)) (n + 1) = W1 at *
  generalize P.pow (a * I.cos (c + d * t) + b * I.sin (c + d * t)) (n + 2) = W2 at *
  generalize P.pow (a * I.cos (c + d * t) + b * I.sin (c + d * t)) n = W3 at *
  generalize P.pow (I.cos (c + d * t)) (m + 2) = W4 at *
  generalize P.pow (I.cos (c + d * t)) (m + 1) = W5 at *
  generalize P.pow (I.cos (c + d * t)) m = W6 at *
  have hsc6 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn1 at *
  generalize I.cos (c + d * t) = cs1 at *
  generalize hz2 : a * cs1 + b * sn1 = z2 at *
  generalize hw1 : a ^ 2 + b ^ 2 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate_holds_real : rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate_holds_complex : rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate.HoldsForAllExponents .complex :=
  rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

/-- 4.1.5 #29: splitting into two integrals. -/
theorem rubi04_01_05Rule029SinPowerOverLinearInCosAndSinReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_05Rule029SinPowerOverLinearInCosAndSinReductionNondegenerate.conditions
      rubi04_01_05Rule029SinPowerOverLinearInCosAndSinReductionNondegenerate.body rubi04_01_05Rule029SinPowerOverLinearInCosAndSinReductionNondegenerate.result
      rubi04_01_05Rule029SinPowerOverLinearInCosAndSinReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_05Rule029SinPowerOverLinearInCosAndSinReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hn1, hl1, ⟨hn2, hn3⟩, hn4⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hb2.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.sin (c + d * x)) (m + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.sin (c + d * x)) (m + (-2)) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp_div (f := fun v => I.sin (c + d * v)) hd1.self_of_nhds
    (hasDerivAt_fun_comp (f := fun v => c + d * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _))).const_mul _).mul_const _).fun_neg).fun_add (h1.const_mul _)).fun_add
    (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (I.sin (c + d * t)) (m + (-1)) = P.pow (I.sin (c + d * t)) m /
    (I.sin (c + d * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb10 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  have hp2 : P.pow (I.sin (c + d * t)) (m + (-2)) = P.pow (I.sin (c + d * t)) m /
    (I.sin (c + d * t)) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb10 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  simp only [hp1, hp2]
  clear hb1 hb2 hd1 hd2 h1 h2 hp1 hp2
  generalize P.pow (I.sin (c + d * t)) (m + (-1)) = W1 at *
  generalize P.pow (I.sin (c + d * t)) (m + (-2)) = W2 at *
  generalize P.pow (I.sin (c + d * t)) m = W3 at *
  have hsc3 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn1 at *
  generalize I.cos (c + d * t) = cs1 at *
  generalize hz2 : a * cs1 + b * sn1 = z2 at *
  generalize hw1 : a ^ 2 + b ^ 2 = w1 at *
  generalize hw2 : m + -1 = w2 at *
  field_simp
  subst hw1 hw2 hz2
  grind

theorem rubi04_01_05Rule029SinPowerOverLinearInCosAndSinReductionNondegenerate_holds_real : rubi04_01_05Rule029SinPowerOverLinearInCosAndSinReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_05Rule029SinPowerOverLinearInCosAndSinReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_01_05Rule029SinPowerOverLinearInCosAndSinReductionNondegenerate_holds_complex : rubi04_01_05Rule029SinPowerOverLinearInCosAndSinReductionNondegenerate.HoldsForAllExponents .complex :=
  rubi04_01_05Rule029SinPowerOverLinearInCosAndSinReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

/-- 4.1.5 #30: splitting into two integrals. -/
theorem rubi04_01_05Rule030CosPowerOverLinearInCosAndSinReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_05Rule030CosPowerOverLinearInCosAndSinReductionNondegenerate.conditions
      rubi04_01_05Rule030CosPowerOverLinearInCosAndSinReductionNondegenerate.body rubi04_01_05Rule030CosPowerOverLinearInCosAndSinReductionNondegenerate.result
      rubi04_01_05Rule030CosPowerOverLinearInCosAndSinReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_05Rule030CosPowerOverLinearInCosAndSinReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hn1, hl1, ⟨hn2, hn3⟩, hn4⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hb2.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.cos (c + d * x)) (m + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.cos (c + d * x)) (m + (-2)) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => I.cos (c + d * v)) hd1.self_of_nhds
    (hasDerivAt_fun_comp (f := fun v => c + d * v) (fc.cos _) (((hasDerivAt_id' t).const_mul _).const_add
    _))).const_mul _).mul_const _).fun_add (h1.const_mul _)).fun_add (h2.const_mul _)).congr_deriv
    ?_
  have hp1 : P.pow (I.cos (c + d * t)) (m + (-1)) = P.pow (I.cos (c + d * t)) m /
    (I.cos (c + d * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb10 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  have hp2 : P.pow (I.cos (c + d * t)) (m + (-2)) = P.pow (I.cos (c + d * t)) m /
    (I.cos (c + d * t)) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb10 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  simp only [hp1, hp2]
  clear hb1 hb2 hd1 hd2 h1 h2 hp1 hp2
  generalize P.pow (I.cos (c + d * t)) (m + (-1)) = W1 at *
  generalize P.pow (I.cos (c + d * t)) (m + (-2)) = W2 at *
  generalize P.pow (I.cos (c + d * t)) m = W3 at *
  have hsc3 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn1 at *
  generalize I.cos (c + d * t) = cs1 at *
  generalize hz2 : a * cs1 + b * sn1 = z2 at *
  generalize hw1 : a ^ 2 + b ^ 2 = w1 at *
  generalize hw2 : m + -1 = w2 at *
  field_simp
  subst hw1 hw2 hz2
  grind

theorem rubi04_01_05Rule030CosPowerOverLinearInCosAndSinReductionNondegenerate_holds_real : rubi04_01_05Rule030CosPowerOverLinearInCosAndSinReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_05Rule030CosPowerOverLinearInCosAndSinReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_01_05Rule030CosPowerOverLinearInCosAndSinReductionNondegenerate_holds_complex : rubi04_01_05Rule030CosPowerOverLinearInCosAndSinReductionNondegenerate.HoldsForAllExponents .complex :=
  rubi04_01_05Rule030CosPowerOverLinearInCosAndSinReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

/-- 4.1.5 #33: splitting into two integrals. -/
theorem rubi04_01_05Rule033SinPowerOverLinearInCosAndSinReductionListCopyNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_05Rule033SinPowerOverLinearInCosAndSinReductionListCopyNondegenerate.conditions
      rubi04_01_05Rule033SinPowerOverLinearInCosAndSinReductionListCopyNondegenerate.body rubi04_01_05Rule033SinPowerOverLinearInCosAndSinReductionListCopyNondegenerate.result
      rubi04_01_05Rule033SinPowerOverLinearInCosAndSinReductionListCopyNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_05Rule033SinPowerOverLinearInCosAndSinReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hn1, hl1, ⟨hn2, hn3⟩, hn4⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hb2.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.sin (c + d * x)) (m + 1) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.sin (c + d * x)) (m + 2) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hg1 : ¬a ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => I.sin (c + d * v)) hd1.self_of_nhds
    (hasDerivAt_fun_comp (f := fun v => c + d * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _))).mul_const _).fun_add ((h1.const_mul _).fun_neg)).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (I.sin (c + d * t)) (m + 1) = P.pow (I.sin (c + d * t)) m * (I.sin (c + d * t))
    ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb10 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (I.sin (c + d * t)) (m + 2) = P.pow (I.sin (c + d * t)) m * (I.sin (c + d * t))
    ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb10 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hb1 hb2 hd1 hd2 h1 h2 hp1 hp2
  generalize P.pow (I.sin (c + d * t)) (m + 1) = W1 at *
  generalize P.pow (I.sin (c + d * t)) (m + 2) = W2 at *
  generalize P.pow (I.sin (c + d * t)) m = W3 at *
  have hsc3 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn1 at *
  generalize I.cos (c + d * t) = cs1 at *
  generalize hz2 : a * cs1 + b * sn1 = z2 at *
  generalize hw1 : a ^ 2 + b ^ 2 = w1 at *
  generalize hw2 : m + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz2
  grind

theorem rubi04_01_05Rule033SinPowerOverLinearInCosAndSinReductionListCopyNondegenerate_holds_real : rubi04_01_05Rule033SinPowerOverLinearInCosAndSinReductionListCopyNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_05Rule033SinPowerOverLinearInCosAndSinReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_01_05Rule033SinPowerOverLinearInCosAndSinReductionListCopyNondegenerate_holds_complex : rubi04_01_05Rule033SinPowerOverLinearInCosAndSinReductionListCopyNondegenerate.HoldsForAllExponents .complex :=
  rubi04_01_05Rule033SinPowerOverLinearInCosAndSinReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

/-- 4.1.5 #34: splitting into two integrals. -/
theorem rubi04_01_05Rule034CosPowerOverLinearInCosAndSinReductionListCopyNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_05Rule034CosPowerOverLinearInCosAndSinReductionListCopyNondegenerate.conditions
      rubi04_01_05Rule034CosPowerOverLinearInCosAndSinReductionListCopyNondegenerate.body rubi04_01_05Rule034CosPowerOverLinearInCosAndSinReductionListCopyNondegenerate.result
      rubi04_01_05Rule034CosPowerOverLinearInCosAndSinReductionListCopyNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_05Rule034CosPowerOverLinearInCosAndSinReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hn1, hl1, ⟨hn2, hn3⟩, hn4⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hb2.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.cos (c + d * x)) (m + 1) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.cos (c + d * x)) (m + 2) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hg1 : ¬b ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => I.cos (c + d * v)) hd1.self_of_nhds
    (hasDerivAt_fun_comp (f := fun v => c + d * v) (fc.cos _) (((hasDerivAt_id' t).const_mul _).const_add
    _))).mul_const _).fun_neg).fun_add ((h1.const_mul _).fun_neg)).fun_add
    (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (I.cos (c + d * t)) (m + 1) = P.pow (I.cos (c + d * t)) m * (I.cos (c + d * t))
    ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb10 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (I.cos (c + d * t)) (m + 2) = P.pow (I.cos (c + d * t)) m * (I.cos (c + d * t))
    ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb10 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hb1 hb2 hd1 hd2 h1 h2 hp1 hp2
  generalize P.pow (I.cos (c + d * t)) (m + 1) = W1 at *
  generalize P.pow (I.cos (c + d * t)) (m + 2) = W2 at *
  generalize P.pow (I.cos (c + d * t)) m = W3 at *
  have hsc3 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn1 at *
  generalize I.cos (c + d * t) = cs1 at *
  generalize hz2 : a * cs1 + b * sn1 = z2 at *
  generalize hw1 : a ^ 2 + b ^ 2 = w1 at *
  generalize hw2 : m + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz2
  grind

theorem rubi04_01_05Rule034CosPowerOverLinearInCosAndSinReductionListCopyNondegenerate_holds_real : rubi04_01_05Rule034CosPowerOverLinearInCosAndSinReductionListCopyNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_05Rule034CosPowerOverLinearInCosAndSinReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_01_05Rule034CosPowerOverLinearInCosAndSinReductionListCopyNondegenerate_holds_complex : rubi04_01_05Rule034CosPowerOverLinearInCosAndSinReductionListCopyNondegenerate.HoldsForAllExponents .complex :=
  rubi04_01_05Rule034CosPowerOverLinearInCosAndSinReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

/-- 4.1.5 #35: splitting into two integrals. -/
theorem rubi04_01_05Rule035PowerOfLinearInCosAndSinOverSinReductionListCopyNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_05Rule035PowerOfLinearInCosAndSinOverSinReductionListCopyNondegenerate.conditions
      rubi04_01_05Rule035PowerOfLinearInCosAndSinOverSinReductionListCopyNondegenerate.body rubi04_01_05Rule035PowerOfLinearInCosAndSinOverSinReductionListCopyNondegenerate.result
      rubi04_01_05Rule035PowerOfLinearInCosAndSinOverSinReductionListCopyNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_05Rule035PowerOfLinearInCosAndSinOverSinReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hn1, hl1, ⟨hn2, hn3⟩, hn4⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hb2.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a * I.cos (c + d * x) + b * I.sin (c + d * x)) (n + 1) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a * I.cos (c + d * x) + b * I.sin (c + d * x)) (n + 2) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hg1 : ¬a ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => a * I.cos (c + d * v) + b * I.sin (c + d * v))
    hd1.self_of_nhds (((hasDerivAt_fun_comp (f := fun v => c + d * v) (fc.cos _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_add
    ((hasDerivAt_fun_comp (f := fun v => c + d * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _))).mul_const _).fun_neg).fun_add ((h1.const_mul _).fun_neg)).fun_add
    (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a * I.cos (c + d * t) + b * I.sin (c + d * t)) (n + 1) = P.pow
    (a * I.cos (c + d * t) + b * I.sin (c + d * t)) n *
    (a * I.cos (c + d * t) + b * I.sin (c + d * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb10 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (a * I.cos (c + d * t) + b * I.sin (c + d * t)) (n + 2) = P.pow
    (a * I.cos (c + d * t) + b * I.sin (c + d * t)) n *
    (a * I.cos (c + d * t) + b * I.sin (c + d * t)) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb10 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hb1 hb2 hd1 hd2 h1 h2 hp1 hp2
  generalize P.pow (a * I.cos (c + d * t) + b * I.sin (c + d * t)) (n + 1) = W1 at *
  generalize P.pow (a * I.cos (c + d * t) + b * I.sin (c + d * t)) (n + 2) = W2 at *
  generalize P.pow (a * I.cos (c + d * t) + b * I.sin (c + d * t)) n = W3 at *
  have hsc3 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn1 at *
  generalize I.cos (c + d * t) = cs1 at *
  generalize hz1 : a * cs1 + b * sn1 = z1 at *
  generalize hw1 : a ^ 2 + b ^ 2 = w1 at *
  generalize hw2 : n + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz1
  grind

theorem rubi04_01_05Rule035PowerOfLinearInCosAndSinOverSinReductionListCopyNondegenerate_holds_real : rubi04_01_05Rule035PowerOfLinearInCosAndSinOverSinReductionListCopyNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_05Rule035PowerOfLinearInCosAndSinOverSinReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_01_05Rule035PowerOfLinearInCosAndSinOverSinReductionListCopyNondegenerate_holds_complex : rubi04_01_05Rule035PowerOfLinearInCosAndSinOverSinReductionListCopyNondegenerate.HoldsForAllExponents .complex :=
  rubi04_01_05Rule035PowerOfLinearInCosAndSinOverSinReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

/-- 4.1.5 #36: splitting into two integrals. -/
theorem rubi04_01_05Rule036PowerOfLinearInCosAndSinOverCosReductionListCopyNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_05Rule036PowerOfLinearInCosAndSinOverCosReductionListCopyNondegenerate.conditions
      rubi04_01_05Rule036PowerOfLinearInCosAndSinOverCosReductionListCopyNondegenerate.body rubi04_01_05Rule036PowerOfLinearInCosAndSinOverCosReductionListCopyNondegenerate.result
      rubi04_01_05Rule036PowerOfLinearInCosAndSinOverCosReductionListCopyNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_05Rule036PowerOfLinearInCosAndSinOverCosReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hn1, hl1, ⟨hn2, hn3⟩, hn4⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hb2.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a * I.cos (c + d * x) + b * I.sin (c + d * x)) (n + 1) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a * I.cos (c + d * x) + b * I.sin (c + d * x)) (n + 2) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hg1 : ¬b ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => a * I.cos (c + d * v) + b * I.sin (c + d * v))
    hd1.self_of_nhds (((hasDerivAt_fun_comp (f := fun v => c + d * v) (fc.cos _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_add
    ((hasDerivAt_fun_comp (f := fun v => c + d * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _))).mul_const _).fun_add ((h1.const_mul _).fun_neg)).fun_add
    (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a * I.cos (c + d * t) + b * I.sin (c + d * t)) (n + 1) = P.pow
    (a * I.cos (c + d * t) + b * I.sin (c + d * t)) n *
    (a * I.cos (c + d * t) + b * I.sin (c + d * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb10 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (a * I.cos (c + d * t) + b * I.sin (c + d * t)) (n + 2) = P.pow
    (a * I.cos (c + d * t) + b * I.sin (c + d * t)) n *
    (a * I.cos (c + d * t) + b * I.sin (c + d * t)) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb10 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hb1 hb2 hd1 hd2 h1 h2 hp1 hp2
  generalize P.pow (a * I.cos (c + d * t) + b * I.sin (c + d * t)) (n + 1) = W1 at *
  generalize P.pow (a * I.cos (c + d * t) + b * I.sin (c + d * t)) (n + 2) = W2 at *
  generalize P.pow (a * I.cos (c + d * t) + b * I.sin (c + d * t)) n = W3 at *
  have hsc3 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn1 at *
  generalize I.cos (c + d * t) = cs1 at *
  generalize hz1 : a * cs1 + b * sn1 = z1 at *
  generalize hw1 : a ^ 2 + b ^ 2 = w1 at *
  generalize hw2 : n + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz1
  grind

theorem rubi04_01_05Rule036PowerOfLinearInCosAndSinOverCosReductionListCopyNondegenerate_holds_real : rubi04_01_05Rule036PowerOfLinearInCosAndSinOverCosReductionListCopyNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_05Rule036PowerOfLinearInCosAndSinOverCosReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_01_05Rule036PowerOfLinearInCosAndSinOverCosReductionListCopyNondegenerate_holds_complex : rubi04_01_05Rule036PowerOfLinearInCosAndSinOverCosReductionListCopyNondegenerate.HoldsForAllExponents .complex :=
  rubi04_01_05Rule036PowerOfLinearInCosAndSinOverCosReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_01_05Rule031OneOverProductOfSinAndLinearInCosAndSinExpansionListCopy_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_05Rule031OneOverProductOfSinAndLinearInCosAndSinExpansionListCopy.conditions rubi04_01_05Rule031OneOverProductOfSinAndLinearInCosAndSinExpansionListCopy.body rubi04_01_05Rule031OneOverProductOfSinAndLinearInCosAndSinExpansionListCopy.result rubi04_01_05Rule031OneOverProductOfSinAndLinearInCosAndSinExpansionListCopy.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_05Rule031OneOverProductOfSinAndLinearInCosAndSinExpansionListCopy) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_05Rule031OneOverProductOfSinAndLinearInCosAndSinExpansionListCopy, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "a" = a, env "b" = b at *
  have H3 := hc
  have hn1 : I.sin (c + d * x) ≠ 0 := fun h => hF (by linear_combination (a * I.cos (c + d * x) + b * I.sin (c + d * x)) * h)
  have hn3 : a * I.cos (c + d * x) + b * I.sin (c + d * x) ≠ 0 := fun h => hF (by linear_combination I.sin (c + d * x) * h)
  have hn4 : a * I.cos (c + d * x) + b * I.sin (c + d * x) ≠ 0 := fun h => hn3 (by linear_combination h)
  refine ⟨⟨(L.fn.cot_of _ hn1), hn4⟩, ⟨H3, H3⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((1) / a) (L.fn.cot_eq (c + d * x)) ?_
  refine eq_of_eq_add_mul_sub ((1) / (I.sin (c + d * x) * (a * I.cos (c + d * x) + b * I.sin (c + d * x)))) (L.fn.cos_sq_eq (c + d * x)) ?_
  generalize I.sin (c + d * x) = X1 at *
  generalize I.cos (c + d * x) = X2 at *
  generalize I.fn .cot (c + d * x) = X3 at *
  generalize eD1 : a * X2 + b * X1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_01_05Rule031OneOverProductOfSinAndLinearInCosAndSinExpansionListCopy_holds_real : rubi04_01_05Rule031OneOverProductOfSinAndLinearInCosAndSinExpansionListCopy.HoldsForAllExponents .real := rubi04_01_05Rule031OneOverProductOfSinAndLinearInCosAndSinExpansionListCopy_holds_of_laws InterpretationLaws.real

theorem rubi04_01_05Rule031OneOverProductOfSinAndLinearInCosAndSinExpansionListCopy_holds_complex : rubi04_01_05Rule031OneOverProductOfSinAndLinearInCosAndSinExpansionListCopy.HoldsForAllExponents .complex := rubi04_01_05Rule031OneOverProductOfSinAndLinearInCosAndSinExpansionListCopy_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_01_05Rule029SinPowerOverLinearInCosAndSinReduction_holds_complex_integer_exponents : rubi04_01_05Rule029SinPowerOverLinearInCosAndSinReduction.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_01_05Rule029SinPowerOverLinearInCosAndSinReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2)))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.int 0))]
    (by simp [rubi04_01_05Rule029SinPowerOverLinearInCosAndSinReduction, rubi04_01_05Rule029SinPowerOverLinearInCosAndSinReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0)) (by simp [rubi04_01_05Rule029SinPowerOverLinearInCosAndSinReduction])
      have h1 := h (.gt (.var "m") (.int 1)) (by simp [rubi04_01_05Rule029SinPowerOverLinearInCosAndSinReduction])
      have h2 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_01_05Rule029SinPowerOverLinearInCosAndSinReduction])
      have h3 := h (.ne (.var "a") (.int 0)) (by simp [rubi04_01_05Rule029SinPowerOverLinearInCosAndSinReduction])
      have h4 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_05Rule029SinPowerOverLinearInCosAndSinReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_05Rule029SinPowerOverLinearInCosAndSinReductionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_01_05Rule029SinPowerOverLinearInCosAndSinReduction_holds_complex : rubi04_01_05Rule029SinPowerOverLinearInCosAndSinReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_01_05Rule029SinPowerOverLinearInCosAndSinReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2)))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.int 0))]
    (by simp [rubi04_01_05Rule029SinPowerOverLinearInCosAndSinReduction, rubi04_01_05Rule029SinPowerOverLinearInCosAndSinReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0)) (by simp [rubi04_01_05Rule029SinPowerOverLinearInCosAndSinReduction])
      have h1 := h (.gt (.var "m") (.int 1)) (by simp [rubi04_01_05Rule029SinPowerOverLinearInCosAndSinReduction])
      have h2 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_01_05Rule029SinPowerOverLinearInCosAndSinReduction])
      have h3 := h (.ne (.var "a") (.int 0)) (by simp [rubi04_01_05Rule029SinPowerOverLinearInCosAndSinReduction])
      have h4 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_05Rule029SinPowerOverLinearInCosAndSinReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_05Rule029SinPowerOverLinearInCosAndSinReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_01_05Rule029SinPowerOverLinearInCosAndSinReduction_holds_real : rubi04_01_05Rule029SinPowerOverLinearInCosAndSinReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_01_05Rule029SinPowerOverLinearInCosAndSinReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2)))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.int 0))]
    (by simp [rubi04_01_05Rule029SinPowerOverLinearInCosAndSinReduction, rubi04_01_05Rule029SinPowerOverLinearInCosAndSinReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0)) (by simp [rubi04_01_05Rule029SinPowerOverLinearInCosAndSinReduction])
      have h1 := h (.gt (.var "m") (.int 1)) (by simp [rubi04_01_05Rule029SinPowerOverLinearInCosAndSinReduction])
      have h2 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_01_05Rule029SinPowerOverLinearInCosAndSinReduction])
      have h3 := h (.ne (.var "a") (.int 0)) (by simp [rubi04_01_05Rule029SinPowerOverLinearInCosAndSinReduction])
      have h4 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_05Rule029SinPowerOverLinearInCosAndSinReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_05Rule029SinPowerOverLinearInCosAndSinReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi04_01_05Rule029SinPowerOverLinearInCosAndSinReduction_holds_real_integer_exponents : rubi04_01_05Rule029SinPowerOverLinearInCosAndSinReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_05Rule029SinPowerOverLinearInCosAndSinReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2)))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.int 0))]
    (by simp [rubi04_01_05Rule029SinPowerOverLinearInCosAndSinReduction, rubi04_01_05Rule029SinPowerOverLinearInCosAndSinReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0)) (by simp [rubi04_01_05Rule029SinPowerOverLinearInCosAndSinReduction])
      have h1 := h (.gt (.var "m") (.int 1)) (by simp [rubi04_01_05Rule029SinPowerOverLinearInCosAndSinReduction])
      have h2 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_01_05Rule029SinPowerOverLinearInCosAndSinReduction])
      have h3 := h (.ne (.var "a") (.int 0)) (by simp [rubi04_01_05Rule029SinPowerOverLinearInCosAndSinReduction])
      have h4 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_05Rule029SinPowerOverLinearInCosAndSinReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_05Rule029SinPowerOverLinearInCosAndSinReductionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_01_05Rule030CosPowerOverLinearInCosAndSinReduction_holds_complex_integer_exponents : rubi04_01_05Rule030CosPowerOverLinearInCosAndSinReduction.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_01_05Rule030CosPowerOverLinearInCosAndSinReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2)))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.int 0))]
    (by simp [rubi04_01_05Rule030CosPowerOverLinearInCosAndSinReduction, rubi04_01_05Rule030CosPowerOverLinearInCosAndSinReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0)) (by simp [rubi04_01_05Rule030CosPowerOverLinearInCosAndSinReduction])
      have h1 := h (.gt (.var "m") (.int 1)) (by simp [rubi04_01_05Rule030CosPowerOverLinearInCosAndSinReduction])
      have h2 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_01_05Rule030CosPowerOverLinearInCosAndSinReduction])
      have h3 := h (.ne (.var "a") (.int 0)) (by simp [rubi04_01_05Rule030CosPowerOverLinearInCosAndSinReduction])
      have h4 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_05Rule030CosPowerOverLinearInCosAndSinReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_05Rule030CosPowerOverLinearInCosAndSinReductionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_01_05Rule030CosPowerOverLinearInCosAndSinReduction_holds_complex : rubi04_01_05Rule030CosPowerOverLinearInCosAndSinReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_01_05Rule030CosPowerOverLinearInCosAndSinReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2)))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.int 0))]
    (by simp [rubi04_01_05Rule030CosPowerOverLinearInCosAndSinReduction, rubi04_01_05Rule030CosPowerOverLinearInCosAndSinReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0)) (by simp [rubi04_01_05Rule030CosPowerOverLinearInCosAndSinReduction])
      have h1 := h (.gt (.var "m") (.int 1)) (by simp [rubi04_01_05Rule030CosPowerOverLinearInCosAndSinReduction])
      have h2 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_01_05Rule030CosPowerOverLinearInCosAndSinReduction])
      have h3 := h (.ne (.var "a") (.int 0)) (by simp [rubi04_01_05Rule030CosPowerOverLinearInCosAndSinReduction])
      have h4 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_05Rule030CosPowerOverLinearInCosAndSinReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_05Rule030CosPowerOverLinearInCosAndSinReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_01_05Rule030CosPowerOverLinearInCosAndSinReduction_holds_real : rubi04_01_05Rule030CosPowerOverLinearInCosAndSinReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_01_05Rule030CosPowerOverLinearInCosAndSinReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2)))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.int 0))]
    (by simp [rubi04_01_05Rule030CosPowerOverLinearInCosAndSinReduction, rubi04_01_05Rule030CosPowerOverLinearInCosAndSinReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0)) (by simp [rubi04_01_05Rule030CosPowerOverLinearInCosAndSinReduction])
      have h1 := h (.gt (.var "m") (.int 1)) (by simp [rubi04_01_05Rule030CosPowerOverLinearInCosAndSinReduction])
      have h2 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_01_05Rule030CosPowerOverLinearInCosAndSinReduction])
      have h3 := h (.ne (.var "a") (.int 0)) (by simp [rubi04_01_05Rule030CosPowerOverLinearInCosAndSinReduction])
      have h4 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_05Rule030CosPowerOverLinearInCosAndSinReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_05Rule030CosPowerOverLinearInCosAndSinReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi04_01_05Rule030CosPowerOverLinearInCosAndSinReduction_holds_real_integer_exponents : rubi04_01_05Rule030CosPowerOverLinearInCosAndSinReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_05Rule030CosPowerOverLinearInCosAndSinReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2)))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.int 0))]
    (by simp [rubi04_01_05Rule030CosPowerOverLinearInCosAndSinReduction, rubi04_01_05Rule030CosPowerOverLinearInCosAndSinReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0)) (by simp [rubi04_01_05Rule030CosPowerOverLinearInCosAndSinReduction])
      have h1 := h (.gt (.var "m") (.int 1)) (by simp [rubi04_01_05Rule030CosPowerOverLinearInCosAndSinReduction])
      have h2 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_01_05Rule030CosPowerOverLinearInCosAndSinReduction])
      have h3 := h (.ne (.var "a") (.int 0)) (by simp [rubi04_01_05Rule030CosPowerOverLinearInCosAndSinReduction])
      have h4 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_05Rule030CosPowerOverLinearInCosAndSinReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_05Rule030CosPowerOverLinearInCosAndSinReductionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_01_05Rule032OneOverProductOfCosAndLinearInCosAndSinExpansion_holds_complex_integer_exponents : rubi04_01_05Rule032OneOverProductOfCosAndLinearInCosAndSinExpansion.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_01_05Rule032OneOverProductOfCosAndLinearInCosAndSinExpansionNondegenerate) rfl []
    (by simp [rubi04_01_05Rule032OneOverProductOfCosAndLinearInCosAndSinExpansion, rubi04_01_05Rule032OneOverProductOfCosAndLinearInCosAndSinExpansionNondegenerate]) (by simp)
    rubi04_01_05Rule032OneOverProductOfCosAndLinearInCosAndSinExpansionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_01_05Rule032OneOverProductOfCosAndLinearInCosAndSinExpansion_holds_real_integer_exponents : rubi04_01_05Rule032OneOverProductOfCosAndLinearInCosAndSinExpansion.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_05Rule032OneOverProductOfCosAndLinearInCosAndSinExpansionNondegenerate) rfl []
    (by simp [rubi04_01_05Rule032OneOverProductOfCosAndLinearInCosAndSinExpansion, rubi04_01_05Rule032OneOverProductOfCosAndLinearInCosAndSinExpansionNondegenerate]) (by simp)
    rubi04_01_05Rule032OneOverProductOfCosAndLinearInCosAndSinExpansionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_01_05Rule033SinPowerOverLinearInCosAndSinReductionListCopy_holds_complex : rubi04_01_05Rule033SinPowerOverLinearInCosAndSinReductionListCopy.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_01_05Rule033SinPowerOverLinearInCosAndSinReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi04_01_05Rule033SinPowerOverLinearInCosAndSinReductionListCopy, rubi04_01_05Rule033SinPowerOverLinearInCosAndSinReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0)) (by simp [rubi04_01_05Rule033SinPowerOverLinearInCosAndSinReductionListCopy])
      have h1 := h (.gt (.int (-1)) (.var "m")) (by simp [rubi04_01_05Rule033SinPowerOverLinearInCosAndSinReductionListCopy])
      have h2 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_01_05Rule033SinPowerOverLinearInCosAndSinReductionListCopy])
      have h3 := h (.ne (.var "a") (.int 0)) (by simp [rubi04_01_05Rule033SinPowerOverLinearInCosAndSinReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_05Rule033SinPowerOverLinearInCosAndSinReductionListCopyNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_01_05Rule033SinPowerOverLinearInCosAndSinReductionListCopy_holds_real : rubi04_01_05Rule033SinPowerOverLinearInCosAndSinReductionListCopy.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_01_05Rule033SinPowerOverLinearInCosAndSinReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi04_01_05Rule033SinPowerOverLinearInCosAndSinReductionListCopy, rubi04_01_05Rule033SinPowerOverLinearInCosAndSinReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0)) (by simp [rubi04_01_05Rule033SinPowerOverLinearInCosAndSinReductionListCopy])
      have h1 := h (.gt (.int (-1)) (.var "m")) (by simp [rubi04_01_05Rule033SinPowerOverLinearInCosAndSinReductionListCopy])
      have h2 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_01_05Rule033SinPowerOverLinearInCosAndSinReductionListCopy])
      have h3 := h (.ne (.var "a") (.int 0)) (by simp [rubi04_01_05Rule033SinPowerOverLinearInCosAndSinReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_05Rule033SinPowerOverLinearInCosAndSinReductionListCopyNondegenerate_holds_real

theorem OSR.Rubi.rubi04_01_05Rule033SinPowerOverLinearInCosAndSinReductionListCopy_holds_real_integer_exponents : rubi04_01_05Rule033SinPowerOverLinearInCosAndSinReductionListCopy.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_05Rule033SinPowerOverLinearInCosAndSinReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi04_01_05Rule033SinPowerOverLinearInCosAndSinReductionListCopy, rubi04_01_05Rule033SinPowerOverLinearInCosAndSinReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0)) (by simp [rubi04_01_05Rule033SinPowerOverLinearInCosAndSinReductionListCopy])
      have h1 := h (.gt (.int (-1)) (.var "m")) (by simp [rubi04_01_05Rule033SinPowerOverLinearInCosAndSinReductionListCopy])
      have h2 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_01_05Rule033SinPowerOverLinearInCosAndSinReductionListCopy])
      have h3 := h (.ne (.var "a") (.int 0)) (by simp [rubi04_01_05Rule033SinPowerOverLinearInCosAndSinReductionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_05Rule033SinPowerOverLinearInCosAndSinReductionListCopyNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_01_05Rule034CosPowerOverLinearInCosAndSinReductionListCopy_holds_complex : rubi04_01_05Rule034CosPowerOverLinearInCosAndSinReductionListCopy.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_01_05Rule034CosPowerOverLinearInCosAndSinReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi04_01_05Rule034CosPowerOverLinearInCosAndSinReductionListCopy, rubi04_01_05Rule034CosPowerOverLinearInCosAndSinReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0)) (by simp [rubi04_01_05Rule034CosPowerOverLinearInCosAndSinReductionListCopy])
      have h1 := h (.gt (.int (-1)) (.var "m")) (by simp [rubi04_01_05Rule034CosPowerOverLinearInCosAndSinReductionListCopy])
      have h2 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_01_05Rule034CosPowerOverLinearInCosAndSinReductionListCopy])
      have h3 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_05Rule034CosPowerOverLinearInCosAndSinReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_05Rule034CosPowerOverLinearInCosAndSinReductionListCopyNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_01_05Rule034CosPowerOverLinearInCosAndSinReductionListCopy_holds_real : rubi04_01_05Rule034CosPowerOverLinearInCosAndSinReductionListCopy.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_01_05Rule034CosPowerOverLinearInCosAndSinReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi04_01_05Rule034CosPowerOverLinearInCosAndSinReductionListCopy, rubi04_01_05Rule034CosPowerOverLinearInCosAndSinReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0)) (by simp [rubi04_01_05Rule034CosPowerOverLinearInCosAndSinReductionListCopy])
      have h1 := h (.gt (.int (-1)) (.var "m")) (by simp [rubi04_01_05Rule034CosPowerOverLinearInCosAndSinReductionListCopy])
      have h2 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_01_05Rule034CosPowerOverLinearInCosAndSinReductionListCopy])
      have h3 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_05Rule034CosPowerOverLinearInCosAndSinReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_05Rule034CosPowerOverLinearInCosAndSinReductionListCopyNondegenerate_holds_real

theorem OSR.Rubi.rubi04_01_05Rule034CosPowerOverLinearInCosAndSinReductionListCopy_holds_real_integer_exponents : rubi04_01_05Rule034CosPowerOverLinearInCosAndSinReductionListCopy.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_05Rule034CosPowerOverLinearInCosAndSinReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi04_01_05Rule034CosPowerOverLinearInCosAndSinReductionListCopy, rubi04_01_05Rule034CosPowerOverLinearInCosAndSinReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0)) (by simp [rubi04_01_05Rule034CosPowerOverLinearInCosAndSinReductionListCopy])
      have h1 := h (.gt (.int (-1)) (.var "m")) (by simp [rubi04_01_05Rule034CosPowerOverLinearInCosAndSinReductionListCopy])
      have h2 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_01_05Rule034CosPowerOverLinearInCosAndSinReductionListCopy])
      have h3 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_05Rule034CosPowerOverLinearInCosAndSinReductionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_05Rule034CosPowerOverLinearInCosAndSinReductionListCopyNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_01_05Rule035PowerOfLinearInCosAndSinOverSinReductionListCopy_holds_complex : rubi04_01_05Rule035PowerOfLinearInCosAndSinOverSinReductionListCopy.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_01_05Rule035PowerOfLinearInCosAndSinOverSinReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [rubi04_01_05Rule035PowerOfLinearInCosAndSinOverSinReductionListCopy, rubi04_01_05Rule035PowerOfLinearInCosAndSinOverSinReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0)) (by simp [rubi04_01_05Rule035PowerOfLinearInCosAndSinOverSinReductionListCopy])
      have h1 := h (.gt (.int (-1)) (.var "n")) (by simp [rubi04_01_05Rule035PowerOfLinearInCosAndSinOverSinReductionListCopy])
      have h2 := h (.ne (.var "a") (.int 0)) (by simp [rubi04_01_05Rule035PowerOfLinearInCosAndSinOverSinReductionListCopy])
      have h3 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_01_05Rule035PowerOfLinearInCosAndSinOverSinReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_05Rule035PowerOfLinearInCosAndSinOverSinReductionListCopyNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_01_05Rule035PowerOfLinearInCosAndSinOverSinReductionListCopy_holds_real : rubi04_01_05Rule035PowerOfLinearInCosAndSinOverSinReductionListCopy.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_01_05Rule035PowerOfLinearInCosAndSinOverSinReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [rubi04_01_05Rule035PowerOfLinearInCosAndSinOverSinReductionListCopy, rubi04_01_05Rule035PowerOfLinearInCosAndSinOverSinReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0)) (by simp [rubi04_01_05Rule035PowerOfLinearInCosAndSinOverSinReductionListCopy])
      have h1 := h (.gt (.int (-1)) (.var "n")) (by simp [rubi04_01_05Rule035PowerOfLinearInCosAndSinOverSinReductionListCopy])
      have h2 := h (.ne (.var "a") (.int 0)) (by simp [rubi04_01_05Rule035PowerOfLinearInCosAndSinOverSinReductionListCopy])
      have h3 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_01_05Rule035PowerOfLinearInCosAndSinOverSinReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_05Rule035PowerOfLinearInCosAndSinOverSinReductionListCopyNondegenerate_holds_real

theorem OSR.Rubi.rubi04_01_05Rule035PowerOfLinearInCosAndSinOverSinReductionListCopy_holds_real_integer_exponents : rubi04_01_05Rule035PowerOfLinearInCosAndSinOverSinReductionListCopy.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_05Rule035PowerOfLinearInCosAndSinOverSinReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [rubi04_01_05Rule035PowerOfLinearInCosAndSinOverSinReductionListCopy, rubi04_01_05Rule035PowerOfLinearInCosAndSinOverSinReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0)) (by simp [rubi04_01_05Rule035PowerOfLinearInCosAndSinOverSinReductionListCopy])
      have h1 := h (.gt (.int (-1)) (.var "n")) (by simp [rubi04_01_05Rule035PowerOfLinearInCosAndSinOverSinReductionListCopy])
      have h2 := h (.ne (.var "a") (.int 0)) (by simp [rubi04_01_05Rule035PowerOfLinearInCosAndSinOverSinReductionListCopy])
      have h3 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_01_05Rule035PowerOfLinearInCosAndSinOverSinReductionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_05Rule035PowerOfLinearInCosAndSinOverSinReductionListCopyNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_01_05Rule036PowerOfLinearInCosAndSinOverCosReductionListCopy_holds_complex : rubi04_01_05Rule036PowerOfLinearInCosAndSinOverCosReductionListCopy.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_01_05Rule036PowerOfLinearInCosAndSinOverCosReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [rubi04_01_05Rule036PowerOfLinearInCosAndSinOverCosReductionListCopy, rubi04_01_05Rule036PowerOfLinearInCosAndSinOverCosReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0)) (by simp [rubi04_01_05Rule036PowerOfLinearInCosAndSinOverCosReductionListCopy])
      have h1 := h (.gt (.int (-1)) (.var "n")) (by simp [rubi04_01_05Rule036PowerOfLinearInCosAndSinOverCosReductionListCopy])
      have h2 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_01_05Rule036PowerOfLinearInCosAndSinOverCosReductionListCopy])
      have h3 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_05Rule036PowerOfLinearInCosAndSinOverCosReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_05Rule036PowerOfLinearInCosAndSinOverCosReductionListCopyNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_01_05Rule036PowerOfLinearInCosAndSinOverCosReductionListCopy_holds_real : rubi04_01_05Rule036PowerOfLinearInCosAndSinOverCosReductionListCopy.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_01_05Rule036PowerOfLinearInCosAndSinOverCosReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [rubi04_01_05Rule036PowerOfLinearInCosAndSinOverCosReductionListCopy, rubi04_01_05Rule036PowerOfLinearInCosAndSinOverCosReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0)) (by simp [rubi04_01_05Rule036PowerOfLinearInCosAndSinOverCosReductionListCopy])
      have h1 := h (.gt (.int (-1)) (.var "n")) (by simp [rubi04_01_05Rule036PowerOfLinearInCosAndSinOverCosReductionListCopy])
      have h2 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_01_05Rule036PowerOfLinearInCosAndSinOverCosReductionListCopy])
      have h3 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_05Rule036PowerOfLinearInCosAndSinOverCosReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_05Rule036PowerOfLinearInCosAndSinOverCosReductionListCopyNondegenerate_holds_real

theorem OSR.Rubi.rubi04_01_05Rule036PowerOfLinearInCosAndSinOverCosReductionListCopy_holds_real_integer_exponents : rubi04_01_05Rule036PowerOfLinearInCosAndSinOverCosReductionListCopy.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_05Rule036PowerOfLinearInCosAndSinOverCosReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [rubi04_01_05Rule036PowerOfLinearInCosAndSinOverCosReductionListCopy, rubi04_01_05Rule036PowerOfLinearInCosAndSinOverCosReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0)) (by simp [rubi04_01_05Rule036PowerOfLinearInCosAndSinOverCosReductionListCopy])
      have h1 := h (.gt (.int (-1)) (.var "n")) (by simp [rubi04_01_05Rule036PowerOfLinearInCosAndSinOverCosReductionListCopy])
      have h2 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_01_05Rule036PowerOfLinearInCosAndSinOverCosReductionListCopy])
      have h3 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_05Rule036PowerOfLinearInCosAndSinOverCosReductionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_05Rule036PowerOfLinearInCosAndSinOverCosReductionListCopyNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_01_05Rule037SinPowerTimesPowerOfLinearInCosAndSinExpansionListCopy_holds_complex_integer_exponents : rubi04_01_05Rule037SinPowerTimesPowerOfLinearInCosAndSinExpansionListCopy.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_01_05Rule037SinPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate) rfl [(.ne (.pow (.var "a") (.int 2)) (.int 0))]
    (by simp [rubi04_01_05Rule037SinPowerTimesPowerOfLinearInCosAndSinExpansionListCopy, rubi04_01_05Rule037SinPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0)) (by simp [rubi04_01_05Rule037SinPowerTimesPowerOfLinearInCosAndSinExpansionListCopy])
      have h1 := h (.ne (.var "a") (.int 0)) (by simp [rubi04_01_05Rule037SinPowerTimesPowerOfLinearInCosAndSinExpansionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_05Rule037SinPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_01_05Rule037SinPowerTimesPowerOfLinearInCosAndSinExpansionListCopy_holds_complex : rubi04_01_05Rule037SinPowerTimesPowerOfLinearInCosAndSinExpansionListCopy.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_01_05Rule037SinPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate) rfl [(.ne (.pow (.var "a") (.int 2)) (.int 0))]
    (by simp [rubi04_01_05Rule037SinPowerTimesPowerOfLinearInCosAndSinExpansionListCopy, rubi04_01_05Rule037SinPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0)) (by simp [rubi04_01_05Rule037SinPowerTimesPowerOfLinearInCosAndSinExpansionListCopy])
      have h1 := h (.ne (.var "a") (.int 0)) (by simp [rubi04_01_05Rule037SinPowerTimesPowerOfLinearInCosAndSinExpansionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_05Rule037SinPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_01_05Rule037SinPowerTimesPowerOfLinearInCosAndSinExpansionListCopy_holds_real : rubi04_01_05Rule037SinPowerTimesPowerOfLinearInCosAndSinExpansionListCopy.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_01_05Rule037SinPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate) rfl [(.ne (.pow (.var "a") (.int 2)) (.int 0))]
    (by simp [rubi04_01_05Rule037SinPowerTimesPowerOfLinearInCosAndSinExpansionListCopy, rubi04_01_05Rule037SinPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0)) (by simp [rubi04_01_05Rule037SinPowerTimesPowerOfLinearInCosAndSinExpansionListCopy])
      have h1 := h (.ne (.var "a") (.int 0)) (by simp [rubi04_01_05Rule037SinPowerTimesPowerOfLinearInCosAndSinExpansionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_05Rule037SinPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate_holds_real

theorem OSR.Rubi.rubi04_01_05Rule037SinPowerTimesPowerOfLinearInCosAndSinExpansionListCopy_holds_real_integer_exponents : rubi04_01_05Rule037SinPowerTimesPowerOfLinearInCosAndSinExpansionListCopy.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_05Rule037SinPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate) rfl [(.ne (.pow (.var "a") (.int 2)) (.int 0))]
    (by simp [rubi04_01_05Rule037SinPowerTimesPowerOfLinearInCosAndSinExpansionListCopy, rubi04_01_05Rule037SinPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0)) (by simp [rubi04_01_05Rule037SinPowerTimesPowerOfLinearInCosAndSinExpansionListCopy])
      have h1 := h (.ne (.var "a") (.int 0)) (by simp [rubi04_01_05Rule037SinPowerTimesPowerOfLinearInCosAndSinExpansionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_05Rule037SinPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopy_holds_complex_integer_exponents : rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopy.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate) rfl [(.ne (.pow (.var "b") (.int 2)) (.int 0))]
    (by simp [rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopy, rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0)) (by simp [rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopy])
      have h1 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopy_holds_complex : rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopy.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate) rfl [(.ne (.pow (.var "b") (.int 2)) (.int 0))]
    (by simp [rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopy, rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0)) (by simp [rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopy])
      have h1 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopy_holds_real : rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopy.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate) rfl [(.ne (.pow (.var "b") (.int 2)) (.int 0))]
    (by simp [rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopy, rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0)) (by simp [rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopy])
      have h1 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate_holds_real

theorem OSR.Rubi.rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopy_holds_real_integer_exponents : rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopy.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate) rfl [(.ne (.pow (.var "b") (.int 2)) (.int 0))]
    (by simp [rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopy, rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0)) (by simp [rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopy])
      have h1 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate_holds_real_integer_exponents
