module

public import OSR.Rubi.Chapter04.Section04_01_02_01.StatedRules001To102
public import OSR.Toolkit.General
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.Sine
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.Decide
import OSR.FractionalPower.RealCounterexample
import OSR.IntegrationFindings
import OSR.LinearCombinationOfIntegrals
import OSR.Rubi.Chapter04.Section04.Lemmas
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.TrigonometricValues
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.2.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_nine _root_.OSR.Toolkit.intValue_complex_eight _root_.OSR.Toolkit.intValue_complex_seven _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_five _root_.OSR.Toolkit.intValue_complex_four _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_fourteen _root_.OSR.Toolkit.intValue_complex_thirteen _root_.OSR.Toolkit.intValue_complex_twelve _root_.OSR.Toolkit.intValue_complex_eleven _root_.OSR.Toolkit.intValue_complex_ten _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_neg_nine _root_.OSR.Toolkit.intValue_complex_neg_eight _root_.OSR.Toolkit.intValue_complex_neg_seven _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_five _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_fourteen _root_.OSR.Toolkit.intValue_complex_neg_thirteen _root_.OSR.Toolkit.intValue_complex_neg_twelve _root_.OSR.Toolkit.intValue_complex_neg_eleven _root_.OSR.Toolkit.intValue_complex_neg_ten _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.complex_one_add_sinh_one_ne_zero _root_.OSR.Toolkit.complex_one_add_sin_one_ne_zero _root_.OSR.Toolkit.complex_one_add_cosh_one_ne_zero _root_.OSR.Toolkit.complex_one_add_cos_one_ne_zero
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
       all_goals first | (apply _root_.OSR.Rubi.Section04_07_08.eventually_ne_zero_of_continuousAt; fun_prop; norm_num) | filter_upwards with w; simp))

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_complex_neg_three
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem rubi04_01_02_01Rule100PowerOfLinearInSinTimesPowerOfLinearInCscRewriting_holds_real_integer_exponents : rubi04_01_02_01Rule100PowerOfLinearInSinTimesPowerOfLinearInCscRewriting.Holds .real := by
  apply Section04.rewriting_holds_of_pointwise_eq
  intro env guards t h
  norm_num [rubi04_01_02_01Rule100PowerOfLinearInSinTimesPowerOfLinearInCscRewriting, Defined, eval, FieldInterpretation.real, RealFunctions.csc] at h ⊢
  obtain ⟨weight,hs,k,hk,hz⟩ := h
  have prod : env "d" + env "c" * Real.sin (env "e" + env "f" * t) = (env "c" + env "d" * (Real.sin (env "e" + env "f" * t))⁻¹) * Real.sin (env "e" + env "f" * t) := by
    field_simp [hs]
    ring
  have hn := Section04.ne_zero_of_neg_exponent_of_eq_mul hs prod hz
  refine ⟨⟨⟨weight,⟨k,hk,hn⟩⟩,⟨k,hk,fun _ => hs⟩,?_⟩,?_⟩
  · simpa [hk] using zpow_ne_zero k hs
  · simp only [hk]
    exact Section04.mul_zpow_div_zpow_of_eq_mul _ _ _ _ k hs prod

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
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section
open OSR.Toolkit
open OSR OSR.Calculus OSR.IntegrationFindings

def rubi04_01_02_01Rule093SinPowerOverLinearInSinExpansionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi04_01_02_01Rule093SinPowerOverLinearInSinExpansionListCopyNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n:90"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.var "a") (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "d") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")) (.pow (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))) (.int (-1))))),
    ("I2", (.app2 .mul (.pow (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.int 1))) (.pow (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))) (.int (-1)))))]
  independent := ["a", "b", "d", "e", "f", "n"]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.var "d") (.int 0),
    .or (.gt (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (.eq (.var "a") (.int 0))]
  priority := 13111
  description := "RUBI 4.1.2.1 #90"
  provenance := _root_.OSR.Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n:90" "4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n.m#90"

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

/-- The added alternative makes the quadratic residual denominator locally
nonzero wherever the original reciprocal is defined. -/
theorem rubi04_01_02_01Rule093SinPowerOverLinearInSinExpansionListCopyNondegenerate_holds_real_integer_exponents_second_proof : rubi04_01_02_01Rule093SinPowerOverLinearInSinExpansionListCopyNondegenerate.Holds .real := by
  refine two_integral_expansion_holds_with_definedness (I := FieldInterpretation.real) rubi04_01_02_01Rule093SinPowerOverLinearInSinExpansionListCopyNondegenerate.body
    (rubi04_01_02_01Rule093SinPowerOverLinearInSinExpansionListCopyNondegenerate.integrals[0]!).2 (rubi04_01_02_01Rule093SinPowerOverLinearInSinExpansionListCopyNondegenerate.integrals[1]!).2
    (.var "a") (.app2 .mul (.app2 .mul (.int (-1)) (.var "b"))
      (.pow (.var "d") (.int (-1)))) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hn : intValue? (env "n") with _ | n
  · have h := hF.self_of_nhds
    simp [rubi04_01_02_01Rule093SinPowerOverLinearInSinExpansionListCopyNondegenerate, FieldInterpretation.real, Defined, eval, hn] at h
  have en := (intValue?_eq_some_iff _ _).mp hn
  have i0 : intValue? (0 : ℝ) = some 0 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i1 : intValue? (1 : ℝ) = some 1 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have in0 : intValue? (n : ℝ) = some n := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have in1 : intValue? ((n : ℝ) + 1) = some (n + 1) :=
    (intValue?_eq_some_iff _ _).2 (by push_cast; ring)
  have guard0 := hcs (rubi04_01_02_01Rule093SinPowerOverLinearInSinExpansionListCopyNondegenerate.conditions[0]!) (by simp [rubi04_01_02_01Rule093SinPowerOverLinearInSinExpansionListCopyNondegenerate])
  have guard1 := hcs (rubi04_01_02_01Rule093SinPowerOverLinearInSinExpansionListCopyNondegenerate.conditions[1]!) (by simp [rubi04_01_02_01Rule093SinPowerOverLinearInSinExpansionListCopyNondegenerate])
  have guard2 := hcs (rubi04_01_02_01Rule093SinPowerOverLinearInSinExpansionListCopyNondegenerate.conditions[2]!) (by simp [rubi04_01_02_01Rule093SinPowerOverLinearInSinExpansionListCopyNondegenerate])
  norm_num [rubi04_01_02_01Rule093SinPowerOverLinearInSinExpansionListCopyNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real,
    en, i0, i1, i2, im1, in0, in1] at guard0 guard1 guard2
  have h0 := hF.self_of_nhds
  norm_num [rubi04_01_02_01Rule093SinPowerOverLinearInSinExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.real,
    en, i0, i1, i2, im1, in0, in1] at h0
  rcases h0 with ⟨hpow, hden⟩
  have hd : env "d" ≠ 0 := guard1
  let S := Real.sin (env "e" + env "f" * t)
  have hquad : env "a" ^ 2 - env "b" ^ 2 * S ^ 2 ≠ 0 := by
    rcases guard2 with hpos | ha
    · have hs : S ^ 2 ≤ 1 := by
        exact Real.sin_sq_le_one _
      nlinarith
    · rw [ha]
      intro hz
      have hb : env "b" ≠ 0 := by
        intro hb
        apply guard0
        rw [ha, hb]
        norm_num
      have hS : S ≠ 0 := by
        intro hs
        apply hden
        dsimp only [S] at hs
        rw [ha, hs]
        ring
      have hmul : env "b" ^ 2 * S ^ 2 ≠ 0 :=
        mul_ne_zero (pow_ne_zero 2 hb) (pow_ne_zero 2 hS)
      apply hmul
      nlinarith [hz]
  have hquad_nhds : ∀ᶠ w in 𝓝 t,
      env "a" ^ 2 - env "b" ^ 2 * Real.sin (env "e" + env "f" * w) ^ 2 ≠ 0 := by
    let q : ℝ → ℝ := fun w => env "a" ^ 2 - env "b" ^ 2 *
      Real.sin (env "e" + env "f" * w) ^ 2
    have hcont : ContinuousAt q t := by
      dsimp [q]
      fun_prop
    exact hcont.eventually_ne (by simpa [q, S] using hquad)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · trivial
  · norm_num [Defined, eval, FieldInterpretation.real, im1, hd]
  · filter_upwards [hF, hquad_nhds] with w hw hq
    norm_num [rubi04_01_02_01Rule093SinPowerOverLinearInSinExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.real,
      en, i0, i1, i2, im1, in0, in1] at hw ⊢
    grind
  · filter_upwards [hF, hquad_nhds] with w hw hq
    norm_num [rubi04_01_02_01Rule093SinPowerOverLinearInSinExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.real,
      en, i0, i1, i2, im1, in0, in1] at hw ⊢
    grind
  · norm_num [rubi04_01_02_01Rule093SinPowerOverLinearInSinExpansionListCopyNondegenerate, eval, FieldInterpretation.real,
      en, i0, i1, i2, im1, in0, in1]
    have hbase : env "d" * S ≠ 0 ∨ 0 ≤ n := by
      by_cases hn : n < 0
      · left
        exact mul_ne_zero hd (hpow hn).2
      · right
        omega
    have hshift : (env "d" * S) ^ (1 + n) =
        (env "d" * S) ^ n * (env "d" * S) ^ (1 : ℕ) := by
      exact (congrArg (fun k : ℤ => (env "d" * S) ^ k)
        (show 1 + n = n + (1 : ℕ) by omega)).trans
        (Toolkit.zpow_add_int (env "d" * S) n 1 hbase)
    change (env "d" * S) ^ n / (env "a" + env "b" * S) = _
    dsimp only [S] at hquad ⊢
    dsimp only [S] at hshift
    rw [show n + 1 = 1 + n by omega, hshift]
    have hden' : Real.sin (env "e" + env "f" * t) * env "b" + env "a" ≠ 0 := by
      intro hz
      apply hden
      linear_combination hz
    have hquad' : -(Real.sin (env "e" + env "f" * t) ^ 2 * env "b" ^ 2) +
        env "a" ^ 2 ≠ 0 := by
      intro hz
      apply hquad
      linear_combination hz
    have hinv : (Real.sin (env "e" + env "f" * t) * env "b" + env "a")⁻¹ =
        (env "a" - Real.sin (env "e" + env "f" * t) * env "b") *
          (-(Real.sin (env "e" + env "f" * t) ^ 2 * env "b" ^ 2) + env "a" ^ 2)⁻¹ := by
      field_simp [hden', hquad']
      ring
    have hquadEq : env "a" ^ 2 +
        -(env "b" ^ 2 * Real.sin (env "e" + env "f" * t) ^ 2) =
        -(Real.sin (env "e" + env "f" * t) ^ 2 * env "b" ^ 2) + env "a" ^ 2 := by
      ring
    rw [hquadEq]
    simp only [div_eq_mul_inv]
    rw [show env "a" + env "b" * Real.sin (env "e" + env "f" * t) =
      Real.sin (env "e" + env "f" * t) * env "b" + env "a" by ring, hinv]
    field_simp [hd]
    ring

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜}

theorem rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyWithoutDivision_holds_of_laws_integer_exponents (C : DerivativeLaws I) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) :
    rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyWithoutDivision.HoldsIn I := by
  show ReductionHolds I "x" rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyWithoutDivision.conditions rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyWithoutDivision.body rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyWithoutDivision.result rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyWithoutDivision.integrals
  refine two_integral_expansion_holds_of_pointwise_eq C _ (Toolkit.productOfLinearInSinePowers (Toolkit.exponentMinusOne "m") (.var "n")) (Toolkit.productOfLinearInSinePowers (Toolkit.exponentMinusOne "m") (Toolkit.exponentPlusOne "n"))
    (Toolkit.linearRemainderAfterDivision "c" "d" "a" "b") (Toolkit.quotientOfVariables "d" "b") (by decide) (by decide) ?_
  intro env hcs t hF
  have hd := hcs (.ne (.var "d") (.int 0)) (by simp [rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyWithoutDivision])
  norm_num [Condition.Holds, Defined, eval] at hd
  have h := hF.self_of_nhds
  rcases hm : I.toInt? (env "m") with _ | m
  · simp [rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyWithoutDivision, Toolkit.productOfLinearInSinePowers, Toolkit.linearInSineOfEPlusFTimesX, Toolkit.linearEPlusFTimesX, Toolkit.linearExpression, Defined, eval, hm] at h
  rcases hn : I.toInt? (env "n") with _ | n
  · simp [rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyWithoutDivision, Toolkit.productOfLinearInSinePowers, Toolkit.linearInSineOfEPlusFTimesX, Toolkit.linearEPlusFTimesX, Toolkit.linearExpression, Defined, eval, hn] at h
  have em := (I.toInt?_eq _ _).mp hm
  have pos := hcs (.gt (.var "m") (.int 0)) (by simp [rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyWithoutDivision])
  have hpos : 0 < m := Toolkit.int_lt_of_interpretation_lt hlt (by simpa [Condition.Holds, Defined, eval, em] using pos)
  norm_num [rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyWithoutDivision, Toolkit.productOfLinearInSinePowers, Toolkit.linearInSineOfEPlusFTimesX, Toolkit.linearEPlusFTimesX, Toolkit.linearExpression, Defined, eval, hm, hn] at h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyWithoutDivision, Toolkit.productOfLinearInSinePowers, Toolkit.linearInSineOfEPlusFTimesX, Toolkit.linearEPlusFTimesX, Toolkit.linearExpression, Toolkit.linearRemainderAfterDivision, Toolkit.quotientOfVariables, Toolkit.exponentMinusOne, Toolkit.exponentPlusOne, Defined, IsDifferentiable, eval,
    Expr.varList, hm, hn, Toolkit.toInt_sub_one hm, Toolkit.toInt_add_one hn, Toolkit.toInt_neg_one, hd]
  all_goals try solve | grind -ring
  rw [Toolkit.zpow_succ_of_ne_zero _ n (by grind), ← Toolkit.zpow_pred_mul_self _ m hpos.ne' (by omega)]
  generalize I.sin (env "e" + env "f" * t) = y
  have eq := Toolkit.linear_eq_remainder_add_ratio_mul_linear (env "c") _ (env "a") (env "b") y hd
  linear_combination
    (env "a" + env "b" * y)^(m + -1) * (env "c" + env "d" * y)^n * eq

theorem rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyWithoutDivision_holds_real_integer_exponents : rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyWithoutDivision.Holds .real :=
  rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyWithoutDivision_holds_of_laws_integer_exponents DerivativeLaws.real FieldInterpretation.real_lt_ratCast_iff

theorem rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyWithoutDivision_holds_complex_integer_exponents : rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyWithoutDivision.Holds .complex :=
  rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyWithoutDivision_holds_of_laws_integer_exponents DerivativeLaws.complex FieldInterpretation.complex_lt_ratCast_iff

theorem rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionWithoutDivision_holds_real_integer_exponents : rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionWithoutDivision.Holds .real :=
  rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyWithoutDivision_holds_of_laws_integer_exponents DerivativeLaws.real FieldInterpretation.real_lt_ratCast_iff

theorem rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionWithoutDivision_holds_complex_integer_exponents : rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionWithoutDivision.Holds .complex :=
  rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyWithoutDivision_holds_of_laws_integer_exponents DerivativeLaws.complex FieldInterpretation.complex_lt_ratCast_iff

end

section
open Calculus

def rubi04_01_02_01Rule091TwoPowersOfLinearInSinReduction : CalculusRule := { rubi04_01_02_01Rule091TwoPowersOfLinearInSinReductionCopy with
  conditions := [(.ne (Toolkit.sumExpression (Toolkit.productExpression (Toolkit.variableExpression "b") (Toolkit.variableExpression "c")) (Toolkit.productExpression (Toolkit.productExpression (Toolkit.integerExpression (-1)) (Toolkit.variableExpression "a")) (Toolkit.variableExpression "d"))) (Toolkit.integerExpression 0)), (.ne (Toolkit.sumExpression (Toolkit.powerExpression
    (Toolkit.variableExpression "a") (Toolkit.integerExpression 2)) (Toolkit.productExpression (Toolkit.integerExpression (-1)) (Toolkit.powerExpression (Toolkit.variableExpression "b") (Toolkit.integerExpression 2)))) (Toolkit.integerExpression 0)), (.ne (Toolkit.sumExpression (Toolkit.powerExpression (Toolkit.variableExpression "c") (Toolkit.integerExpression 2)) (Toolkit.productExpression (Toolkit.integerExpression (-1))
    (Toolkit.powerExpression (Toolkit.variableExpression "d") (Toolkit.integerExpression 2)))) (Toolkit.integerExpression 0)), (.gt (Toolkit.variableExpression "m") (Toolkit.integerExpression 0)), (.gt (Toolkit.integerExpression 2) (Toolkit.variableExpression "m")), (.gt (Toolkit.variableExpression "n") (Toolkit.integerExpression (-1))), (.gt (Toolkit.integerExpression 2)
    (Toolkit.variableExpression "n")), (.ne (Toolkit.sumExpression (Toolkit.variableExpression "m") (Toolkit.variableExpression "n")) (Toolkit.integerExpression 0)), (.or (Condition.int (Toolkit.variableExpression "m")) (Condition.int (Toolkit.productExpression (Toolkit.integerExpression 2) (Toolkit.variableExpression "m")))), (.or
    (Condition.int (Toolkit.variableExpression "m")) (Condition.int (Toolkit.productExpression (Toolkit.integerExpression 2) (Toolkit.variableExpression "n")))),
    .ne (.var "b") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0)] }

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_zero _root_.OSR.Toolkit.intValue_one _root_.OSR.Toolkit.intValue_two _root_.OSR.Toolkit.intValue_three _root_.OSR.Toolkit.intValue_four _root_.OSR.Toolkit.intValue_five _root_.OSR.Toolkit.intValue_six _root_.OSR.Toolkit.intValue_seven _root_.OSR.Toolkit.intValue_eight _root_.OSR.Toolkit.intValue_nine _root_.OSR.Toolkit.intValue_ten _root_.OSR.Toolkit.intValue_eleven _root_.OSR.Toolkit.intValue_twelve _root_.OSR.Toolkit.intValue_neg_one _root_.OSR.Toolkit.intValue_neg_two _root_.OSR.Toolkit.intValue_neg_three _root_.OSR.Toolkit.intValue_neg_four _root_.OSR.Toolkit.intValue_neg_five _root_.OSR.Toolkit.intValue_neg_six _root_.OSR.Toolkit.intValue_neg_seven _root_.OSR.Toolkit.intValue_neg_eight _root_.OSR.Toolkit.intValue_neg_nine _root_.OSR.Toolkit.intValue_neg_ten _root_.OSR.Toolkit.intValue_neg_eleven _root_.OSR.Toolkit.intValue_neg_twelve _root_.OSR.Toolkit.intValue_ofNat _root_.OSR.Toolkit.intValue_neg_ofNat
open Calculus
open Filter Topology
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopy with non-degeneracy conditions (numerically checked) -/
def rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n:89"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "d") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.pow (.var "d") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "n") (.int 1))))),
    ("I2", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n"))))]
  independent := ["a", "b", "c", "d", "e", "f", "n", "m"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .int (.var "m"),
    .gt (.var "m") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 13020
  description := "RUBI 4.1.2.1 #89"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n:89" "4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n.m#89"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyNondegenerate_holds_real_integer_exponents : rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyNondegenerate.conditions rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyNondegenerate.body
    rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyNondegenerate.result rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyNondegenerate.integrals
  intro env hc t hF
  have hd : env "d" ≠ 0 := by
    have h := hc (.ne (.var "d") (.int 0)) (by simp [rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two] using h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h
  rcases hkk : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkk] at h
  have hmpos : 0 < m := by
    have h := hc (.gt (.var "m") (.int 0)) (by simp [rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyNondegenerate])
    have h' : (0 : ℝ) < env "m" := by simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
    rw [(intValue?_eq_some_iff _ _).1 hkm] at h'
    exact_mod_cast h'
  have emm1 : intValue? (env "m" + -1) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have enp1 : intValue? (env "n" + 1) = some (k + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have ho0 : ¬ m - 1 < 0 := by omega
  have ho1 : ¬ m < 1 := by omega
  have ho2 : ¬ m < 0 := by omega
  have ho3 : k + 1 < 0 → k < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyNondegenerate.body →
      (k < 0 → env "c" + env "d" * Real.sin (env "e" + env "f" * w) ≠ 0) := by
    intro w h
    simp [rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkk] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;>
    · filter_upwards [hF] with w hw
      have h := hD w hw
      simp [Defined, eval, FieldInterpretation.real, hkk, emm1, enp1] at h ⊢
      tauto
  · filter_upwards with w
    simp [rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, hd]
  · simp only [rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "a" + env "b" * Real.sin (env "e" + env "f" * t)) ^ (m -
        1) * (env "c" + env "d" * Real.sin (env "e" + env "f" * t)) ^ (k + 1)) t := by
      convert hΦ1 using 1
      simp [eval, FieldInterpretation.real, emm1, enp1, sub_eq_add_neg, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "a" + env "b" * Real.sin (env "e" + env "f" * t)) ^ (m -
        1) * (env "c" + env "d" * Real.sin (env "e" + env "f" * t)) ^ k) t := by
      convert hΦ2 using 1
      simp [eval, FieldInterpretation.real, hkk, emm1, sub_eq_add_neg, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyNondegenerate.result) = fun w => env "b" * (env "d")⁻¹ * Φ "I1" w +
            -((env "b" * env "c" - env "a" * env "d") * (env "d")⁻¹) * Φ "I2" w := by
      funext w
      simp [rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
      try ring
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyNondegenerate.body =
        (env "a" + env "b" * Real.sin (env "e" + env "f" * t)) ^ m *
        (env "c" + env "d" * Real.sin (env "e" + env "f" * t)) ^ k := by
      simp [rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyNondegenerate, eval, FieldInterpretation.real, hkm, hkk]
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    obtain hC0 := hD t hF.self_of_nhds
    have eX0 : (env "a" + env "b" * Real.sin (env "e" + env "f" * t)) ^ (m) =
        (env "a" + env "b" * Real.sin (env "e" + env "f" * t)) ^ (m - 1) *
        (env "a" + env "b" * Real.sin (env "e" + env "f" * t)) ^ 1 := by
      have := zpow_add_natCast_of_ne_zero_or_nonneg (env "a" + env "b" * Real.sin (env "e" + env "f" * t)) (m -
          1) 1 ((Or.inr (by omega)))
      rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
    have eX1 : (env "c" + env "d" * Real.sin (env "e" + env "f" * t)) ^ (k + 1) =
        (env "c" + env "d" * Real.sin (env "e" + env "f" * t)) ^ (k) *
        (env "c" + env "d" * Real.sin (env "e" + env "f" * t)) ^ 1 := by
      have := zpow_add_natCast_of_ne_zero_or_nonneg (env "c" + env "d" *
          Real.sin (env "e" + env "f" *
          t)) (k) 1 ((by by_cases hk : k < 0; exacts [Or.inl (hC0 hk), Or.inr (by omega)]))
      rwa [show k + ((1 : ℕ) : ℤ) = k + 1 by push_cast; ring] at this
    rw [eX0, eX1]
    rw [pow_one, pow_one]
    generalize (env "a" + env "b" * Real.sin (env "e" + env "f" * t)) ^ (m - 1) = G0
    generalize (env "c" + env "d" * Real.sin (env "e" + env "f" * t)) ^ k = G1
    field_simp
    ring

theorem rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyNondegenerate_holds_complex_integer_exponents : rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyNondegenerate.conditions rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyNondegenerate.body
    rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyNondegenerate.result rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyNondegenerate.integrals
  intro env hc t hF
  have hd : env "d" ≠ 0 := by
    have h := hc (.ne (.var "d") (.int 0)) (by simp [rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two] using h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.complex, hkm] at h
  rcases hkk : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, hkk] at h
  have hmpos : 0 < m := by
    have h := hc (.gt (.var "m") (.int 0)) (by simp [rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.complex] at h
    have h' := h.2
    rw [(intValue?_eq_some_iff _ _).1 hkm] at h'
    have h'' : (0 : ℝ) < m := by simpa using h'
    exact_mod_cast h''
  have emm1 : intValue? (env "m" + -1) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have enp1 : intValue? (env "n" + 1) = some (k + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have ho0 : ¬ m - 1 < 0 := by omega
  have ho1 : ¬ m < 1 := by omega
  have ho2 : ¬ m < 0 := by omega
  have ho3 : k + 1 < 0 → k < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyNondegenerate.body →
      (k < 0 → env "c" + env "d" * Complex.sin (env "e" + env "f" * w) ≠ 0) := by
    intro w h
    simp [rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, hkk] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;>
    · filter_upwards [hF] with w hw
      have h := hD w hw
      simp [Defined, eval, FieldInterpretation.complex, hkk, emm1, enp1] at h ⊢
      tauto
  · filter_upwards with w
    simp [rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, hd]
  · simp only [rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "a" + env "b" *
        Complex.sin (env "e" + env "f" * t)) ^ (m - 1) *
        (env "c" + env "d" * Complex.sin (env "e" + env "f" * t)) ^ (k + 1)) t := by
      convert hΦ1 using 1
      simp [eval, FieldInterpretation.complex, emm1, enp1, sub_eq_add_neg, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "a" + env "b" *
        Complex.sin (env "e" + env "f" * t)) ^ (m - 1) *
        (env "c" + env "d" * Complex.sin (env "e" + env "f" * t)) ^ k) t := by
      convert hΦ2 using 1
      simp [eval, FieldInterpretation.complex, hkk, emm1, sub_eq_add_neg, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyNondegenerate.result) = fun w => env "b" * (env "d")⁻¹ * Φ "I1" w +
            -((env "b" * env "c" - env "a" * env "d") * (env "d")⁻¹) * Φ "I2" w := by
      funext w
      simp [rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
      try ring
    have hEF : eval FieldInterpretation.complex (Function.update env "x" t) rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyNondegenerate.body =
        (env "a" + env "b" * Complex.sin (env "e" + env "f" * t)) ^ m *
        (env "c" + env "d" * Complex.sin (env "e" + env "f" * t)) ^ k := by
      simp [rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyNondegenerate, eval, FieldInterpretation.complex, hkm, hkk]
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    obtain hC0 := hD t hF.self_of_nhds
    have eX0 : (env "a" + env "b" * Complex.sin (env "e" + env "f" * t)) ^ (m) =
        (env "a" + env "b" * Complex.sin (env "e" + env "f" * t)) ^ (m - 1) *
        (env "a" + env "b" * Complex.sin (env "e" + env "f" * t)) ^ 1 := by
      have := zpow_add_natCast_of_ne_zero_or_nonneg (env "a" + env "b" * Complex.sin (env "e" + env "f" * t)) (m -
          1) 1 ((Or.inr (by omega)))
      rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
    have eX1 : (env "c" + env "d" * Complex.sin (env "e" + env "f" * t)) ^ (k + 1) =
        (env "c" + env "d" * Complex.sin (env "e" + env "f" * t)) ^ (k) *
        (env "c" + env "d" * Complex.sin (env "e" + env "f" * t)) ^ 1 := by
      have := zpow_add_natCast_of_ne_zero_or_nonneg (env "c" + env "d" *
          Complex.sin (env "e" + env "f" *
          t)) (k) 1 ((by by_cases hk : k < 0; exacts [Or.inl (hC0 hk), Or.inr (by omega)]))
      rwa [show k + ((1 : ℕ) : ℤ) = k + 1 by push_cast; ring] at this
    rw [eX0, eX1]
    rw [pow_one, pow_one]
    generalize (env "a" + env "b" * Complex.sin (env "e" + env "f" * t)) ^ (m - 1) = G0
    generalize (env "c" + env "d" * Complex.sin (env "e" + env "f" * t)) ^ k = G1
    field_simp
    ring

end

section
open OSR OSR.Toolkit

theorem rubi04_01_02_01Rule093SinPowerOverLinearInSinExpansionListCopyNondegenerate_holds_real_integer_exponents : rubi04_01_02_01Rule093SinPowerOverLinearInSinExpansionListCopyNondegenerate.Holds .real := by
  show rubi04_01_02_01Rule093SinPowerOverLinearInSinExpansionListCopyNondegenerateCopy.Holds .real
  exact rubi04_01_02_01Rule093SinPowerOverLinearInSinExpansionListCopyNondegenerate_holds_real_integer_exponents_second_proof

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 4.1.2.1 #92: rewriting as the same integral. -/
theorem rubi04_01_02_01Rule095TwoPowersOfLinearInSinUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_01Rule095TwoPowersOfLinearInSinUnevaluated.conditions
      rubi04_01_02_01Rule095TwoPowersOfLinearInSinUnevaluated.body rubi04_01_02_01Rule095TwoPowersOfLinearInSinUnevaluated.result
      rubi04_01_02_01Rule095TwoPowersOfLinearInSinUnevaluated.integrals := by
  intro env hcs t hF
  simp [rubi04_01_02_01Rule095TwoPowersOfLinearInSinUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_two] at *
  tauto

theorem rubi04_01_02_01Rule095TwoPowersOfLinearInSinUnevaluated_holds_real : rubi04_01_02_01Rule095TwoPowersOfLinearInSinUnevaluated.HoldsForAllExponents .real :=
  rubi04_01_02_01Rule095TwoPowersOfLinearInSinUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi04_01_02_01Rule095TwoPowersOfLinearInSinUnevaluated_holds_complex : rubi04_01_02_01Rule095TwoPowersOfLinearInSinUnevaluated.HoldsForAllExponents .complex :=
  rubi04_01_02_01Rule095TwoPowersOfLinearInSinUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- 4.1.2.1 #96: pulling the integer power through. -/
theorem rubi04_01_02_01Rule101PowerOfLinearInSinTimesPowerOfLinearInCscRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_01Rule101PowerOfLinearInSinTimesPowerOfLinearInCscRewriting.conditions
      rubi04_01_02_01Rule101PowerOfLinearInSinTimesPowerOfLinearInCscRewriting.body rubi04_01_02_01Rule101PowerOfLinearInSinTimesPowerOfLinearInCscRewriting.result
      rubi04_01_02_01Rule101PowerOfLinearInSinTimesPowerOfLinearInCscRewriting.integrals := by
  intro env hcs t hF
  simp [rubi04_01_02_01Rule101PowerOfLinearInSinTimesPowerOfLinearInCscRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "String" = String, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨-, ⟨M0, hi_m⟩⟩ := hcs
  have hi_m := (I.toInt?_eq _ _).1 hi_m
  subst hi_m
  obtain ⟨h1, h2, h3⟩ := hF
  have hs : ∀ᶠ x in 𝓝 t, I.sin (e + f * x) ≠ 0 := by
    filter_upwards [h2] with x h
    exact fc.csc_ne _ h
  have z1 : ∀ x, I.sin (e + f * x) ≠ 0 → I.fn .csc (e + f * x) ≠ 0 := by
    intro x s0
    simp [fc.csc_eq, *]
  have e1 : ∀ x, I.sin (e + f * x) ≠ 0 → 
      b + a * I.fn .csc (e + f * x) = (a + b * I.sin (e + f * x)) * I.fn .csc (e + f * x) := by
    intro x s0
    simp only [fc.csc_eq]
    field_simp
    ring
  simp only [K.pow_int]
  refine ⟨?_, fun Φ h => ?_⟩
  · constructorm* _ ∧ _
    all_goals
      filter_upwards [hs, h1, h3] with x s0 h1x h3x
      first
        | exact fc.csc_of _ s0
        | exact h3x
        | (rw [e1 x s0]; exact K.int_defined _ _ (mul_ne_zero (K.ne_zero _ _ h1x) (z1 x s0)))
        | exact K.int_defined _ _ (by simp [fc.csc_eq, *])
        | exact Or.inl (zpow_ne_zero _ (by simp [fc.csc_eq, *]))
  have s0 := hs.self_of_nhds
  have h1t := K.ne_zero _ _ h1.self_of_nhds
  have h3t := K.ne_zero _ _ h3.self_of_nhds
  refine h.congr_deriv ?_
  rw [e1 t s0]
  generalize P.pow (c + d * I.fn .csc (e + f * t)) n = W at *
  generalize a + b * I.sin (e + f * t) = B1 at *
  clear h
  simp only [fc.csc_eq] at *
  generalize I.sin (e + f * t) = sn at *
  simp only [mul_zpow, inv_zpow]
  field_simp

theorem rubi04_01_02_01Rule101PowerOfLinearInSinTimesPowerOfLinearInCscRewriting_holds_real : rubi04_01_02_01Rule101PowerOfLinearInSinTimesPowerOfLinearInCscRewriting.HoldsForAllExponents .real :=
  rubi04_01_02_01Rule101PowerOfLinearInSinTimesPowerOfLinearInCscRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_01_02_01Rule101PowerOfLinearInSinTimesPowerOfLinearInCscRewriting_holds_complex : rubi04_01_02_01Rule101PowerOfLinearInSinTimesPowerOfLinearInCscRewriting.HoldsForAllExponents .complex :=
  rubi04_01_02_01Rule101PowerOfLinearInSinTimesPowerOfLinearInCscRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

/-- 4.1.2.1 #97: pulling the integer power through. -/
theorem rubi04_01_02_01Rule102PowerOfLinearInCosTimesPowerOfLinearInSecRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_01Rule102PowerOfLinearInCosTimesPowerOfLinearInSecRewriting.conditions
      rubi04_01_02_01Rule102PowerOfLinearInCosTimesPowerOfLinearInSecRewriting.body rubi04_01_02_01Rule102PowerOfLinearInCosTimesPowerOfLinearInSecRewriting.result
      rubi04_01_02_01Rule102PowerOfLinearInCosTimesPowerOfLinearInSecRewriting.integrals := by
  intro env hcs t hF
  simp [rubi04_01_02_01Rule102PowerOfLinearInCosTimesPowerOfLinearInSecRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "String" = String, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨-, ⟨M0, hi_m⟩⟩ := hcs
  have hi_m := (I.toInt?_eq _ _).1 hi_m
  subst hi_m
  obtain ⟨h1, h2, h3⟩ := hF
  have hc : ∀ᶠ x in 𝓝 t, I.cos (e + f * x) ≠ 0 := by
    filter_upwards [h2] with x h
    exact fc.sec_ne _ h
  have z1 : ∀ x, I.cos (e + f * x) ≠ 0 → I.fn .sec (e + f * x) ≠ 0 := by
    intro x c0
    simp [fc.sec_eq, *]
  have e1 : ∀ x, I.cos (e + f * x) ≠ 0 → 
      b + a * I.fn .sec (e + f * x) = (a + b * I.cos (e + f * x)) * I.fn .sec (e + f * x) := by
    intro x c0
    simp only [fc.sec_eq]
    field_simp
    ring
  simp only [K.pow_int]
  refine ⟨?_, fun Φ h => ?_⟩
  · constructorm* _ ∧ _
    all_goals
      filter_upwards [hc, h1, h3] with x c0 h1x h3x
      first
        | exact fc.sec_of _ c0
        | exact h3x
        | (rw [e1 x c0]; exact K.int_defined _ _ (mul_ne_zero (K.ne_zero _ _ h1x) (z1 x c0)))
        | exact K.int_defined _ _ (by simp [fc.sec_eq, *])
        | exact Or.inl (zpow_ne_zero _ (by simp [fc.sec_eq, *]))
  have c0 := hc.self_of_nhds
  have h1t := K.ne_zero _ _ h1.self_of_nhds
  have h3t := K.ne_zero _ _ h3.self_of_nhds
  refine h.congr_deriv ?_
  rw [e1 t c0]
  generalize P.pow (c + d * I.fn .sec (e + f * t)) n = W at *
  generalize a + b * I.cos (e + f * t) = B1 at *
  clear h
  simp only [fc.sec_eq] at *
  generalize I.cos (e + f * t) = cs at *
  simp only [mul_zpow, inv_zpow]
  field_simp

theorem rubi04_01_02_01Rule102PowerOfLinearInCosTimesPowerOfLinearInSecRewriting_holds_real : rubi04_01_02_01Rule102PowerOfLinearInCosTimesPowerOfLinearInSecRewriting.HoldsForAllExponents .real :=
  rubi04_01_02_01Rule102PowerOfLinearInCosTimesPowerOfLinearInSecRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_01_02_01Rule102PowerOfLinearInCosTimesPowerOfLinearInSecRewriting_holds_complex : rubi04_01_02_01Rule102PowerOfLinearInCosTimesPowerOfLinearInSecRewriting.HoldsForAllExponents .complex :=
  rubi04_01_02_01Rule102PowerOfLinearInCosTimesPowerOfLinearInSecRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Rubi.rubi04_01_02_01Rule015SinPowerTimesLinearInSinExpansion
  _root_.OSR.Rubi.rubi04_01_02_01Rule050TwoPowersOfLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_01Rule027PowerOfLinearInSinTimesSquareOfLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_01Rule016PowerOfLinearInSinTimesLinearInSinClosedForm
  _root_.OSR.Rubi.rubi04_01_02_01Rule017PowerOfLinearInSinTimesLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_01Rule023PowerOfLinearInSinTimesLinearInSinExpansion
  _root_.OSR.Rubi.rubi04_01_02_01Rule025SinSquaredTimesPowerOfLinearInSinReductionListCopy
  _root_.OSR.Rubi.rubi04_01_02_01Rule056SinPowerTimesSquareOfLinearInSinExpansion
  _root_.OSR.Rubi.rubi04_01_02_01Rule057PowerOfLinearInSinTimesSquareOfLinearInSinReductionListCopy
  _root_.OSR.Rubi.rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopy
  _root_.OSR.Rubi.rubi04_01_02_01Rule009TwoPowersOfLinearInSinClosedForm
  _root_.OSR.Rubi.rubi04_01_02_01Rule093SinPowerOverLinearInSinExpansionListCopy
  _root_.OSR.Rubi.rubi04_01_02_01Rule028PowerOfLinearInSinTimesSquareOfLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_01Rule058PowerOfLinearInSinTimesSquareOfLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_01Rule018PowerOfLinearInSinTimesLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_01Rule026SinSquaredTimesPowerOfLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_01Rule029TwoPowersOfLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_01Rule030TwoPowersOfLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_01Rule060TwoPowersOfLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReduction
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem Section04_01_02_01.real_sq_sub_sq_mul_sin_sq_ne_zero (a b z : ℝ) (h : a + b * FieldInterpretation.real.sin z ≠ 0)
    (hab : FieldInterpretation.real.lt 0 (a ^ 2 + -b ^ 2) ∨ a = 0) :
    ¬a ^ 2 + -(b ^ 2 * FieldInterpretation.real.sin z ^ 2) = 0 := by
  rcases hab with hab | rfl
  · have h1 : 0 < a ^ 2 + -b ^ 2 := hab
    have h2 : FieldInterpretation.real.sin z ^ 2 ≤ 1 := Real.sin_sq_le_one z
    nlinarith [mul_nonneg (sq_nonneg b) (sub_nonneg.2 h2)]
  · intro h1
    exact h (by simpa using h1)

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Rubi.rubi04_01_02_01Rule015SinPowerTimesLinearInSinExpansion
  _root_.OSR.Rubi.rubi04_01_02_01Rule050TwoPowersOfLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_01Rule027PowerOfLinearInSinTimesSquareOfLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_01Rule016PowerOfLinearInSinTimesLinearInSinClosedForm
  _root_.OSR.Rubi.rubi04_01_02_01Rule017PowerOfLinearInSinTimesLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_01Rule023PowerOfLinearInSinTimesLinearInSinExpansion
  _root_.OSR.Rubi.rubi04_01_02_01Rule025SinSquaredTimesPowerOfLinearInSinReductionListCopy
  _root_.OSR.Rubi.rubi04_01_02_01Rule056SinPowerTimesSquareOfLinearInSinExpansion
  _root_.OSR.Rubi.rubi04_01_02_01Rule057PowerOfLinearInSinTimesSquareOfLinearInSinReductionListCopy
  _root_.OSR.Rubi.rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopy
  _root_.OSR.Rubi.rubi04_01_02_01Rule009TwoPowersOfLinearInSinClosedForm
  _root_.OSR.Rubi.rubi04_01_02_01Rule093SinPowerOverLinearInSinExpansionListCopy
  _root_.OSR.Rubi.rubi04_01_02_01Rule028PowerOfLinearInSinTimesSquareOfLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_01Rule058PowerOfLinearInSinTimesSquareOfLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_01Rule018PowerOfLinearInSinTimesLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_01Rule026SinSquaredTimesPowerOfLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_01Rule029TwoPowersOfLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_01Rule030TwoPowersOfLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_01Rule060TwoPowersOfLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReduction
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 4.1.2.1 #89: splitting into two integrals. -/
theorem rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyNondegenerate.conditions
      rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyNondegenerate.body
      rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyNondegenerate.result rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hn1, -, -, hn2⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb1m := hb1.mono fun x h => K.defined_add_neg_one h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).add (h2.const_mul _)).congr_deriv ?_
  rw [K.pow_add_neg_one _ hb10, K.pow_add_one _ hb20]
  generalize P.pow (a + b * I.sin (e + f * t)) m = U
  generalize P.pow (c + d * I.sin (e + f * t)) n = V
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : a + b * sn = z1 at *
  generalize hz2 : c + d * sn = z2 at *
  clear trig
  generalize hw1 : b * c + -(a * d) = w1 at *
  field_simp
  subst hw1 hz1 hz2
  clear hn1 hn2 hb10 hb20
  grind

theorem rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyNondegenerate_holds_real : rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives

theorem rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyNondegenerate_holds_complex : rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyNondegenerate.HoldsForAllExponents .complex :=
  rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives

omit [CharZero 𝕜] in
/-- 4.1.2.1 #90: splitting into two integrals. -/
theorem rubi04_01_02_01Rule093SinPowerOverLinearInSinExpansionListCopyNondegenerateCopy_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (split : ∀ a b z, a + b * I.sin z ≠ 0 → (I.lt 0 (a ^ 2 + -b ^ 2) ∨ a = 0) →
      ¬a ^ 2 + -(b ^ 2 * I.sin z ^ 2) = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_01Rule093SinPowerOverLinearInSinExpansionListCopyNondegenerateCopy.conditions
      rubi04_01_02_01Rule093SinPowerOverLinearInSinExpansionListCopyNondegenerateCopy.body
      rubi04_01_02_01Rule093SinPowerOverLinearInSinExpansionListCopyNondegenerateCopy.result rubi04_01_02_01Rule093SinPowerOverLinearInSinExpansionListCopyNondegenerateCopy.integrals := by
  intro env hcs t hF
  simp [rubi04_01_02_01Rule093SinPowerOverLinearInSinExpansionListCopyNondegenerateCopy, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, hd, hab⟩ := hcs
  obtain ⟨hb1, hb2⟩ := hF
  have hq : ∀ᶠ x in 𝓝 t, ¬a ^ 2 + -(b ^ 2 * I.sin (e + f * x) ^ 2) = 0 :=
    hb2.mono fun x h => split _ _ _ (K.ne_zero_of_ne_zero_or_powDefined_neg_one h) hab
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hb2.self_of_nhds
  have hq0 := hq.self_of_nhds
  have hq1 := hq.mono fun x h => (Or.inl h : _ ∨
    P.powDefined (a ^ 2 + -(b ^ 2 * I.sin (e + f * x) ^ 2)) (-1))
  refine ⟨⟨⟨hb1, hq1⟩, hb1.mono fun x h => K.defined_add_one h, hq1⟩, fun Φ h1 h2 =>
    ⟨Or.inl hd, ?_⟩⟩
  refine ((h1.const_mul _).add (h2.const_mul _).neg).congr_deriv ?_
  rw [K.pow_add_one _ hb10]
  generalize P.pow (d * I.sin (e + f * t)) n = U
  generalize I.sin (e + f * t) = sn at *
  generalize hw : a ^ 2 + -(b ^ 2 * sn ^ 2) = w at *
  generalize hz : a + b * sn = z at *
  field_simp
  rw [← hw, ← hz]
  ring

theorem rubi04_01_02_01Rule093SinPowerOverLinearInSinExpansionListCopyNondegenerate_holds_real : rubi04_01_02_01Rule093SinPowerOverLinearInSinExpansionListCopyNondegenerate.HoldsForAllExponents .real := by
  show rubi04_01_02_01Rule093SinPowerOverLinearInSinExpansionListCopyNondegenerateCopy.HoldsForAllExponents .real
  exact rubi04_01_02_01Rule093SinPowerOverLinearInSinExpansionListCopyNondegenerateCopy_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Section04_01_02_01.real_sq_sub_sq_mul_sin_sq_ne_zero

omit [CharZero 𝕜] in
/-- 4.1.2.1 #100: rewriting as another integral. -/
theorem rubi04_01_02_01Rule100PowerOfLinearInSinTimesPowerOfLinearInCscRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (tri : (∀ z, I.tan z = I.sin z * (I.cos z)⁻¹) ∧ (∀ z, I.fn .sec z = (I.cos z)⁻¹) ∧
      (∀ z, I.fn .csc z = (I.sin z)⁻¹) ∧ (∀ z, I.cos z ≠ 0 → I.fnDefined .sec z) ∧
      ∀ z, I.tanDefined z → I.cos z ≠ 0)
    (csc : ∀ z, I.fnDefined .csc z → I.sin z ≠ 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_01Rule100PowerOfLinearInSinTimesPowerOfLinearInCscRewriting.conditions rubi04_01_02_01Rule100PowerOfLinearInSinTimesPowerOfLinearInCscRewriting.body
      rubi04_01_02_01Rule100PowerOfLinearInSinTimesPowerOfLinearInCscRewriting.result rubi04_01_02_01Rule100PowerOfLinearInSinTimesPowerOfLinearInCscRewriting.integrals := by
  intro env hcs t hF
  simp [rubi04_01_02_01Rule100PowerOfLinearInSinTimesPowerOfLinearInCscRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨k, hk⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hk
  obtain ⟨hb1, hb2, hb3⟩ := hF
  have hs : ∀ᶠ x in 𝓝 t, I.sin (e + f * x) ≠ 0 := hb2.mono fun x h => csc _ h
  have e1 (z : 𝕜) (h : I.sin z ≠ 0) :
      c + d * I.fn .csc z = (d + c * I.sin z) * (I.sin z)⁻¹ := by
    rw [tri.2.2.1]
    field_simp
    ring
  refine ⟨⟨⟨hb1, (hb3.and hs).mono fun x h => K.int_defined _ k
      (left_ne_zero_of_mul (e1 _ h.2 ▸ K.ne_zero _ _ h.1))⟩, hs.mono fun x h => K.int_defined _ k h,
    hs.mono fun x h => Or.inl (by rw [K.pow_int]; exact zpow_ne_zero k h)⟩, fun Φ h1 => ?_⟩
  refine h1.congr_deriv ?_
  rw [e1 _ hs.self_of_nhds]
  simp only [K.pow_int, mul_zpow, inv_zpow]
  ring

theorem rubi04_01_02_01Rule100PowerOfLinearInSinTimesPowerOfLinearInCscRewriting_holds_real : rubi04_01_02_01Rule100PowerOfLinearInSinTimesPowerOfLinearInCscRewriting.HoldsForAllExponents .real :=
  rubi04_01_02_01Rule100PowerOfLinearInSinTimesPowerOfLinearInCscRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_quotients Toolkit.real_sin_ne_zero_of_csc_defined

theorem rubi04_01_02_01Rule100PowerOfLinearInSinTimesPowerOfLinearInCscRewriting_holds_complex : rubi04_01_02_01Rule100PowerOfLinearInSinTimesPowerOfLinearInCscRewriting.HoldsForAllExponents .complex :=
  rubi04_01_02_01Rule100PowerOfLinearInSinTimesPowerOfLinearInCscRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_quotients Toolkit.complex_sin_ne_zero_of_csc_defined

/-- #90 fails over `ℂ`: at `a = 2`, `b = d = f = 1`, `n = 0` and `sin (e + f x) = 2` the integrand
  is `1/4`,
but the integrals divide by `a ^ 2 - b ^ 2 sin ^ 2 = 0`. -/
theorem rubi04_01_02_01Rule093SinPowerOverLinearInSinExpansionListCopyNondegenerate_not_holds_complex : ¬rubi04_01_02_01Rule093SinPowerOverLinearInSinExpansionListCopyNondegenerate.HoldsForAllExponents .complex := by
  show ¬rubi04_01_02_01Rule093SinPowerOverLinearInSinExpansionListCopyNondegenerateCopy.HoldsForAllExponents .complex
  intro h
  obtain ⟨z, hz⟩ := Complex.sin_surjective 2
  let env : String → ℂ := fun s => if s = "a" then 2 else if s = "e" then z else
    if s = "n" then 0 else 1
  have hcs : ∀ c ∈ rubi04_01_02_01Rule093SinPowerOverLinearInSinExpansionListCopyNondegenerateCopy.conditions,
      ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex env c := by
    simp [rubi04_01_02_01Rule093SinPowerOverLinearInSinExpansionListCopyNondegenerateCopy, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.complex,
      FieldInterpretation.complex, env]
    norm_num
  have hs : ∀ᶠ v in 𝓝 (0 : ℂ), Complex.sin (z + v) ≠ 0 :=
    ContinuousAt.eventually_ne (by fun_prop) (by simp [hz])
  have hb : ∀ᶠ v in 𝓝 (0 : ℂ), 2 + Complex.sin (z + v) ≠ 0 :=
    ContinuousAt.eventually_ne (by fun_prop) (by simp [hz])
  have hF : ∀ᶠ v in 𝓝 (0 : ℂ), DefinedWithPowers FieldInterpretation.complex PowerExtension.complex
      (Function.update env "x" v) rubi04_01_02_01Rule093SinPowerOverLinearInSinExpansionListCopyNondegenerateCopy.body := by
    simp [rubi04_01_02_01Rule093SinPowerOverLinearInSinExpansionListCopyNondegenerateCopy, DefinedWithPowers, evalWithPowers, PowerExtension.complex, FieldInterpretation.complex, env,
      Function.update]
    exact ⟨hs.mono fun _ h => Or.inr ⟨h, 0, by simp⟩, hb.mono fun _ h => Or.inr
      (Or.inr ⟨h, -1, by simp⟩)⟩
  have hI := ((h env hcs 0 hF).1 _ List.mem_cons_self).self_of_nhds
  simp [rubi04_01_02_01Rule093SinPowerOverLinearInSinExpansionListCopyNondegenerateCopy, DefinedWithPowers, evalWithPowers, PowerExtension.complex, FieldInterpretation.complex, env,
    Function.update, hz] at hI

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 4.1.2.1 #89: splitting into two integrals. -/
theorem rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyWithoutDivision_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyWithoutDivision.conditions
      rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyWithoutDivision.body rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyWithoutDivision.result
      rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyWithoutDivision.integrals := by
  intro env hcs t hF
  simp [rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyWithoutDivision, Toolkit.productOfLinearInSinePowers, Toolkit.linearInSineOfEPlusFTimesX, Toolkit.linearEPlusFTimesX,
    Toolkit.exponentPlusOne, Toolkit.exponentMinusOne, Toolkit.linearRemainderCombinationOfIntegrals,
    Toolkit.linearRemainderAfterDivision, Toolkit.quotientOfVariables, Toolkit.linearExpression, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hn1, hi1, ho1, hn2⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.sin (e + f * x)) (m + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * I.sin (e + f * x)) (n + 1) :=
    hb2.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.sin (e + f * t)) (m + (-1)) = P.pow (a + b * I.sin (e + f * t)) m /
    (a + b * I.sin (e + f * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb10 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  have hp2 : P.pow (c + d * I.sin (e + f * t)) (n + 1) = P.pow (c + d * I.sin (e + f * t)) n *
    (c + d * I.sin (e + f * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb20 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hb1 hb2 hd1 hd2 h1 h2 hp1 hp2
  generalize P.pow (a + b * I.sin (e + f * t)) (m + (-1)) = W1 at *
  generalize P.pow (c + d * I.sin (e + f * t)) (n + 1) = W2 at *
  generalize P.pow (a + b * I.sin (e + f * t)) m = W3 at *
  generalize P.pow (c + d * I.sin (e + f * t)) n = W4 at *
  have hsc4 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  generalize hz1 : a + b * sn1 = z1 at *
  generalize hz2 : c + d * sn1 = z2 at *
  generalize hw1 : b * c + -(a * d) = w1 at *
  field_simp
  subst hw1 hz1 hz2
  grind

theorem rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyWithoutDivision_holds_real : rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyWithoutDivision.HoldsForAllExponents .real :=
  rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyWithoutDivision_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real StrictOrderLaws.real

theorem rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyWithoutDivision_holds_complex : rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyWithoutDivision.HoldsForAllExponents .complex :=
  rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyWithoutDivision_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex StrictOrderLaws.complex

omit [CharZero 𝕜] in
/-- 4.1.2.1 #92: splitting into two integrals. -/
theorem rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionWithoutDivision_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionWithoutDivision.conditions
      rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionWithoutDivision.body rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionWithoutDivision.result
      rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionWithoutDivision.integrals := by
  intro env hcs t hF
  simp [rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionWithoutDivision, Toolkit.productOfLinearInSinePowers, Toolkit.linearInSineOfEPlusFTimesX, Toolkit.linearEPlusFTimesX,
    Toolkit.exponentPlusOne, Toolkit.exponentMinusOne, Toolkit.linearRemainderCombinationOfIntegrals,
    Toolkit.linearRemainderAfterDivision, Toolkit.quotientOfVariables, Toolkit.linearExpression, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hn1, hi1, ho1, hn2⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.sin (e + f * x)) (m + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * I.sin (e + f * x)) (n + 1) :=
    hb2.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.sin (e + f * t)) (m + (-1)) = P.pow (a + b * I.sin (e + f * t)) m /
    (a + b * I.sin (e + f * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb10 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  have hp2 : P.pow (c + d * I.sin (e + f * t)) (n + 1) = P.pow (c + d * I.sin (e + f * t)) n *
    (c + d * I.sin (e + f * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb20 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hb1 hb2 hd1 hd2 h1 h2 hp1 hp2
  generalize P.pow (a + b * I.sin (e + f * t)) (m + (-1)) = W1 at *
  generalize P.pow (c + d * I.sin (e + f * t)) (n + 1) = W2 at *
  generalize P.pow (a + b * I.sin (e + f * t)) m = W3 at *
  generalize P.pow (c + d * I.sin (e + f * t)) n = W4 at *
  have hsc4 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  generalize hz1 : a + b * sn1 = z1 at *
  generalize hz2 : c + d * sn1 = z2 at *
  generalize hw1 : b * c + -(a * d) = w1 at *
  field_simp
  subst hw1 hz1 hz2
  grind

theorem rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionWithoutDivision_holds_real : rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionWithoutDivision.HoldsForAllExponents .real :=
  rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionWithoutDivision_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real StrictOrderLaws.real

theorem rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionWithoutDivision_holds_complex : rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionWithoutDivision.HoldsForAllExponents .complex :=
  rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionWithoutDivision_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    StrictOrderLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample
local macro "real_near" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _, _⟩, _, _, _, _⟩ := $h
             (repeat' apply And.intro) <;> first
              | nlinarith
              | exact Or.inl (RealCounterexample.real_root_ne_zero (by nlinarith))
              | exact Or.inl (by nlinarith)
              | exact Or.inl ⟨RealCounterexample.real_root_ne_zero (by nlinarith), RealCounterexample.real_root_ne_zero (by nlinarith)⟩
              | exact Or.inl (RealCounterexample.real_pow_ne_zero _ (by nlinarith))
              | positivity))

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_01_02_01Rule090SinToThreeHalvesOverSqrtOfLinearInSinExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_01Rule090SinToThreeHalvesOverSqrtOfLinearInSinExpansion.conditions rubi04_01_02_01Rule090SinToThreeHalvesOverSqrtOfLinearInSinExpansion.body rubi04_01_02_01Rule090SinToThreeHalvesOverSqrtOfLinearInSinExpansion.result rubi04_01_02_01Rule090SinToThreeHalvesOverSqrtOfLinearInSinExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_02_01Rule090SinToThreeHalvesOverSqrtOfLinearInSinExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "f" = f, env "a" = a, env "b" = b at *
  obtain ⟨H1, H2, H3, H4⟩ := hc
  obtain ⟨H5, H6, H7⟩ := hF
  replace H5 := H5.resolve_left (InterpretationLaws.not_exists_int_and_of_not_dvd 3 2 (by decide) (by norm_num))
  have hn1 := L.ne_zero_of_root_ne_zero H6 H7
  have hr1 := L.root_of_half _ _ 2 H5 (by push_cast; ring)
  have hp1 := L.pow_eq_of_half_integer_exponent (v := d * I.sin (e + f * x)) (e := 3 * 2⁻¹) (r := I.root (d * I.sin
      (e + f * x)) 2 * (d * I.sin (e + f * x))) 1 H5
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, and_true]
  refine ⟨⟨⟨hr1, H6, H7⟩, hr1, H6, H7⟩, ⟨mul_ne_zero (by norm_num) (H4), mul_ne_zero (by norm_num)
      (H4)⟩, ?_⟩
  generalize I.sin (e + f * x) = X1 at *
  generalize I.root (d * X1) 2 = X2 at *
  generalize I.root (a + b * X1) 2 = X3 at *
  field_simp
  ring

theorem rubi04_01_02_01Rule090SinToThreeHalvesOverSqrtOfLinearInSinExpansion_holds_real : rubi04_01_02_01Rule090SinToThreeHalvesOverSqrtOfLinearInSinExpansion.HoldsForAllExponents .real := rubi04_01_02_01Rule090SinToThreeHalvesOverSqrtOfLinearInSinExpansion_holds_of_laws InterpretationLaws.real

theorem rubi04_01_02_01Rule090SinToThreeHalvesOverSqrtOfLinearInSinExpansion_holds_complex : rubi04_01_02_01Rule090SinToThreeHalvesOverSqrtOfLinearInSinExpansion.HoldsForAllExponents .complex := rubi04_01_02_01Rule090SinToThreeHalvesOverSqrtOfLinearInSinExpansion_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopy_holds_complex_integer_exponents : rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopy.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyNondegenerate) rfl []
    (by simp [rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopy, rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyNondegenerate]) (by simp)
    rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopy_holds_complex : rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopy.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyNondegenerate) rfl []
    (by simp [rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopy, rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyNondegenerate]) (by simp)
    rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopy_holds_real : rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopy.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyNondegenerate) rfl []
    (by simp [rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopy, rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyNondegenerate]) (by simp)
    rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyNondegenerate_holds_real

theorem OSR.Rubi.rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopy_holds_real_integer_exponents : rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopy.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyNondegenerate) rfl []
    (by simp [rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopy, rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyNondegenerate]) (by simp)
    rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyNondegenerate_holds_real_integer_exponents
