module

public import OSR.FractionalPower.Functions
public import OSR.Toolkit.RubiProvenance
public import OSR.Rubi.Chapter03.Section03_01_02.StatedRules001To011
public import OSR.Toolkit.Provenance
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.IntegrationFindings
import OSR.Toolkit.LinearSplitRules
import OSR.Toolkit.General
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.LogarithmProducts
import OSR.Toolkit.Sine
import OSR.Toolkit.Tangent
import OSR.Toolkit.Trigonometric
import OSR.Toolkit.TrigonometricValues
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 3.1.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- ∫ (d x)^m (a + b log(c x^n)), when d (m + 1) ≠ 0 -/
def rubi03_01_02Rule004XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi03_01_02Rule004XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate"; legacyId := some "rubi:3 Logarithms/3.1.2 (d x)^m (a+b log(c x^n))^p:4"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "n")) (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .mul (.var "d") (.pow (.app2 .add (.var "m") (.int 1)) (.int 2))) (.int (-1)))))
  independent := ["a", "b", "c", "d", "m", "n"]
  conditions := [.ne (.var "m") (.int (-1)),
    .ne (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int 0),
    .ne (.app2 .mul (.var "d") (.pow (.app2 .add (.var "m") (.int 1)) (.int 2))) (.int 0)]
  priority := 9132
  description := "∫ (d x)^m (a + b log(c x^n)), when d (m + 1) ≠ 0"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.1.2 (d x)^m (a+b log(c x^n))^p:4" "3 Logarithms/3.1.2 (d x)^m (a+b log(c x^n))^p.m#4"

end

section
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

/-- `integration.rubi03_01_02Rule004XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate` over ℝ in the extension. -/
theorem rubi03_01_02Rule004XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate_holds_real_with_heads_aux (P : FractionalPower.PowerExtension FieldInterpretation.real) (K : FractionalPower.PowerDerivativeLaws FieldInterpretation.real P) :
    FractionalPower.AntiderivativeHoldsForAllExponents FieldInterpretation.real P "x" rubi03_01_02Rule004XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate.conditions rubi03_01_02Rule004XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate.body
      rubi03_01_02Rule004XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate.result := by
  intro env hcs t hF
  simp [rubi03_01_02Rule004XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate, FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d,
    env "m" = m, env "n" = n at *
  simp only [FieldInterpretation.real] at *
  obtain ⟨-, ⟨hd, hm⟩, -, h2⟩ := hcs
  obtain ⟨hD, hN, hL⟩ := hF
  have hD0 := hD.self_of_nhds; have hN0 := hN.self_of_nhds; have hL0 := hL.self_of_nhds
  have hDn := K.ne_zero _ _ hD0; have ht := K.ne_zero _ _ hN0
  have hcn : c ≠ 0 := by rintro rfl; simp at hL0
  have hTn : P.pow t n ≠ 0 := by rintro h; rw [h] at hL0; simp at hL0
  refine ⟨⟨⟨⟨hD.mono fun v hv => K.defined_add_one hv, hN, hL⟩, Or.inl ⟨hd, hm⟩⟩,
    hD.mono fun v hv => K.defined_add_one hv, Or.inl ⟨hd, h2⟩⟩, ?_⟩
  have hi1 := K.mul_pow_neg_one (mul_ne_zero hd hm)
  have hi2 := K.mul_pow_neg_one (mul_ne_zero hd h2)
  have D1 := K.hasDerivAt_const_mul_pow_sub_one (c := d) (K.defined_add_one hD0)
  have L := ((K.hasDerivAt_pow_sub_one hN0).const_mul c).log (mul_ne_zero hcn hTn)
  convert (((D1.mul ((L.const_mul b).const_add a)).mul_const (P.pow (d * (m + 1)) (-1))).add
    (((D1.const_mul (b * n)).mul_const (P.pow (d * P.pow (m + 1) 2) (-1))).neg)) using 1
  generalize P.pow (d * (m + 1)) (-1) = Di1 at hi1 ⊢
  generalize P.pow (d * P.pow (m + 1) 2) (-1) = Di2 at hi2 ⊢
  rw [K.pow_two] at hi2
  simp only [add_sub_cancel_right]
  rw [K.pow_add_one m hDn]
  rw [K.pow_eq_sub_one_mul n ht] at hTn ⊢
  have hT1 : P.pow t (n - 1) ≠ 0 := left_ne_zero_of_mul hTn
  rw [show c * (n * P.pow t (n - 1)) / (c * (P.pow t (n - 1) * t)) = n / t by field_simp]
  generalize Real.log (c * (P.pow t (n - 1) * t)) = Lg
  generalize P.pow (d * t) m = U
  field_simp
  linear_combination (-(U * (a + b * Lg)) - U * b * n * d * (m + 1) * Di2) * hi1 + (U * b * n * d * Di1) * hi2

theorem rubi03_01_02Rule004XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate_holds_real : rubi03_01_02Rule004XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate.HoldsForAllExponents .real :=
  rubi03_01_02Rule004XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate_holds_real_with_heads_aux FractionalPower.PowerExtension.real FractionalPower.PowerDerivativeLaws.real

end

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
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

set_option maxHeartbeats 1200000 in
theorem rubi03_01_02Rule010XPowerTimesPowerOfLinearInLogOfXPowerSubstitutionRaisingExponent_holds_real_integer_exponents : rubi03_01_02Rule010XPowerTimesPowerOfLinearInLogOfXPowerSubstitutionRaisingExponent.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi03_01_02Rule010XPowerTimesPowerOfLinearInLogOfXPowerSubstitutionRaisingExponent.conditions rubi03_01_02Rule010XPowerTimesPowerOfLinearInLogOfXPowerSubstitutionRaisingExponent.body rubi03_01_02Rule010XPowerTimesPowerOfLinearInLogOfXPowerSubstitutionRaisingExponent.result rubi03_01_02Rule010XPowerTimesPowerOfLinearInLogOfXPowerSubstitutionRaisingExponent.integrals
  refine reductionHolds_of_derivative_add_mul_pointwise DerivativeLaws.real _ Toolkit.logarithmPowerRaisingBoundaryTerm Toolkit.dxPowerMTimesLogarithmTermPowerPPlusOne Toolkit.logarithmPowerRaisingCoefficient (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  have guard := hcs (.ne Toolkit.bTimesNTimesPPlusOne (.int 0)) (by simp [rubi03_01_02Rule010XPowerTimesPowerOfLinearInLogOfXPowerSubstitutionRaisingExponent])
  have h := hF.self_of_nhds
  rcases hm : FieldInterpretation.real.toInt? (env "m") with _ | m
  · simp [rubi03_01_02Rule010XPowerTimesPowerOfLinearInLogOfXPowerSubstitutionRaisingExponent, Toolkit.dxPowerMTimesPowerOfLogarithmTerm, Toolkit.aPlusBTimesLogarithmOfCTimesPowerN, Defined, eval, hm] at h
  rcases hn : FieldInterpretation.real.toInt? (env "n") with _ | n
  · simp [rubi03_01_02Rule010XPowerTimesPowerOfLinearInLogOfXPowerSubstitutionRaisingExponent, Toolkit.dxPowerMTimesPowerOfLogarithmTerm, Toolkit.aPlusBTimesLogarithmOfCTimesPowerN, Defined, eval, hn] at h
  rcases hp : FieldInterpretation.real.toInt? (env "p") with _ | p
  · simp [rubi03_01_02Rule010XPowerTimesPowerOfLinearInLogOfXPowerSubstitutionRaisingExponent, Toolkit.dxPowerMTimesPowerOfLogarithmTerm, Toolkit.aPlusBTimesLogarithmOfCTimesPowerN, Defined, eval, hp] at h
  have em := (FieldInterpretation.real.toInt?_eq _ _).mp hm
  have en := (FieldInterpretation.real.toInt?_eq _ _).mp hn
  have ep := (FieldInterpretation.real.toInt?_eq _ _).mp hp
  have logDef : ∀ z, FieldInterpretation.real.lnDefined z ↔ 0 < z := fun _ => Iff.rfl
  have logOk : ∀ z, DerivativeLaws.real.lnOk z ↔ 0 < z := fun _ => Iff.rfl
  norm_num [Condition.Holds, Toolkit.bTimesNTimesPPlusOne, Toolkit.exponentPlusOne, Defined, eval, en, ep] at guard
  norm_num [rubi03_01_02Rule010XPowerTimesPowerOfLinearInLogOfXPowerSubstitutionRaisingExponent, Toolkit.dxPowerMTimesPowerOfLogarithmTerm, Toolkit.aPlusBTimesLogarithmOfCTimesPowerN, Defined, eval, hm, hn, hp, logDef] at h
  have hn0 : n ≠ 0 := by grind
  have hpos : 0 < env "c" * t^n := by grind
  have hc : env "c" ≠ 0 := left_ne_zero_of_mul hpos.ne'
  have ht : t ≠ 0 := by
    intro eq
    simp [eq, zero_zpow _ hn0] at hpos
  have hD : m < 0 → env "d" * t ≠ 0 := by grind
  have hL : p < 0 → env "a" + env "b" * FieldInterpretation.real.ln (env "c" * t^n) ≠ 0 := by grind
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [rubi03_01_02Rule010XPowerTimesPowerOfLinearInLogOfXPowerSubstitutionRaisingExponent, Toolkit.dxPowerMTimesPowerOfLogarithmTerm, Toolkit.aPlusBTimesLogarithmOfCTimesPowerN, Toolkit.dxPowerMTimesLogarithmTermPowerPPlusOne, Toolkit.logarithmPowerRaisingCoefficient, Toolkit.logarithmPowerRaisingBoundaryTerm, Toolkit.bTimesNTimesPPlusOne, Toolkit.exponentPlusOne,
    IsDifferentiable, Defined, eval, derivativeExpr, Expr.varList, hm, hn, hp, Toolkit.toInt_add_one hp, Toolkit.toInt_sub_one hn, Toolkit.toInt_sub_one hm,
    Toolkit.toInt_neg_one, logDef, logOk, hpos]
  all_goals try simp only [em, en, ep, Int.cast_ne_zero]
  all_goals try solve | grind -ring
  rw [Toolkit.zpow_succ_of_ne_zero _ p hL]
  have hlog : t * ((t^n)⁻¹ * (env "c")⁻¹ * (env "c" * ((n : ℝ) * t^(n + -1)))) = n := by
    rw [show n + -1 = n - 1 by omega, zpow_sub_one₀ ht]
    field_simp
  have hden : env "b" * n * ((p : ℝ)+1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero guard.1.1 (Int.cast_ne_zero.mpr hn0)) guard.2
  rw [mul_right_comm _ ((_+_)⁻¹ * (_⁻¹ * _⁻¹)), ← add_mul, ← mul_inv_rev (env "b") (n : ℝ), ← mul_inv_rev (env "b" * n) ((p : ℝ)+1),
    ← div_eq_mul_inv, eq_div_iff hden]
  generalize env "a" + env "b" * FieldInterpretation.real.ln (env "c" * t^n) = L
  linear_combination -(L^p * L) * Toolkit.intCast_mul_zpow_pred_mul_self _ m hD -
    (env "d" * t)^m * ((p : ℝ)+1) * L^p * env "b" * hlog

/-- On the lower side of the cut the limit differs from the principal value. -/
theorem Section03_01_02.not_continuousAt_log_neg_one : ¬ ContinuousAt Complex.log (-1) := by
  intro h
  have : (𝓝[{z : ℂ | z.im < 0}] (-1 : ℂ)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (by rw [Complex.closure_setOfPred_im_lt]; simp)
  have below := Complex.tendsto_log_nhdsWithin_im_neg_of_re_neg_of_im_zero (z := -1)
    (by norm_num) (by norm_num)
  have eq := tendsto_nhds_unique (h.tendsto.mono_left nhdsWithin_le_nhds) below
  have hi := congrArg Complex.im eq
  norm_num [Complex.log_neg_one] at hi
  linarith [Real.pi_pos]

/-- counterexample over ℂ: the witness is in the proof (no finding was recorded for it before core v2). -/
theorem rubi03_01_02Rule010XPowerTimesPowerOfLinearInLogOfXPowerSubstitutionRaisingExponent_not_holds_complex_integer_exponents : ¬ rubi03_01_02Rule010XPowerTimesPowerOfLinearInLogOfXPowerSubstitutionRaisingExponent.Holds .complex := by
  show ¬ ReductionHolds FieldInterpretation.complex "x" rubi03_01_02Rule010XPowerTimesPowerOfLinearInLogOfXPowerSubstitutionRaisingExponent.conditions rubi03_01_02Rule010XPowerTimesPowerOfLinearInLogOfXPowerSubstitutionRaisingExponent.body rubi03_01_02Rule010XPowerTimesPowerOfLinearInLogOfXPowerSubstitutionRaisingExponent.result rubi03_01_02Rule010XPowerTimesPowerOfLinearInLogOfXPowerSubstitutionRaisingExponent.integrals
  intro h
  let env : String → ℂ := fun s => if s = "m" then -1 else if s = "a" ∨ s = "p" then 0 else 1
  have hz : FieldInterpretation.complex.toInt? (0 : ℂ) = some 0 := (FieldInterpretation.complex.toInt?_eq _ _).mpr (by simp)
  have ho : FieldInterpretation.complex.toInt? (1 : ℂ) = some 1 := (FieldInterpretation.complex.toInt?_eq _ _).mpr (by simp)
  have hdef : ∀ z, FieldInterpretation.complex.lnDefined z ↔ z ≠ 0 := fun _ => Iff.rfl
  have log : FieldInterpretation.complex.ln = Complex.log := rfl
  have hh := h env (by norm_num [rubi03_01_02Rule010XPowerTimesPowerOfLinearInLogOfXPowerSubstitutionRaisingExponent, Condition.Holds, Toolkit.bTimesNTimesPPlusOne, Toolkit.exponentPlusOne, Defined, eval, env]) (-1) (by
    filter_upwards [eventually_ne_nhds (by norm_num : (-1 : ℂ) ≠ 0)] with w hw
    norm_num [rubi03_01_02Rule010XPowerTimesPowerOfLinearInLogOfXPowerSubstitutionRaisingExponent, Toolkit.dxPowerMTimesPowerOfLogarithmTerm, Toolkit.aPlusBTimesLogarithmOfCTimesPowerN, Defined, eval, env, hz, ho, Toolkit.toInt_neg_one, hdef, hw])
  let z := eval FieldInterpretation.complex (Function.update env "x" (-1)) Toolkit.dxPowerMTimesLogarithmTermPowerPPlusOne
  have hder := (hh.2 (fun _ w => z*w) (by
    intro i hi
    simp only [rubi03_01_02Rule010XPowerTimesPowerOfLinearInLogOfXPowerSubstitutionRaisingExponent, List.mem_singleton] at hi
    subst i
    simpa using (hasDerivAt_id' (-1 : ℂ)).const_mul z)).2
  apply Section03_01_02.not_continuousAt_log_neg_one
  apply hder.continuousAt.congr_of_eventuallyEq
  filter_upwards [eventually_ne_nhds (by norm_num : (-1 : ℂ) ≠ 0)] with w hw
  norm_num [rubi03_01_02Rule010XPowerTimesPowerOfLinearInLogOfXPowerSubstitutionRaisingExponent, assignmentWithIntegralValues, Toolkit.logarithmPowerRaisingBoundaryTerm, Toolkit.dxPowerMTimesLogarithmTermPowerPPlusOne, Toolkit.dxPowerMTimesPowerOfLogarithmTerm, Toolkit.aPlusBTimesLogarithmOfCTimesPowerN, Toolkit.bTimesNTimesPPlusOne, Toolkit.logarithmPowerRaisingCoefficient, Toolkit.exponentPlusOne,
    eval, env, hz, ho, Toolkit.toInt_neg_one, hw, log]

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜}

theorem rubi03_01_02Rule011XPowerTimesPowerOfLinearInLogOfXPowerRewritingSplitNumerator_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) : rubi03_01_02Rule011XPowerTimesPowerOfLinearInLogOfXPowerRewritingSplitNumerator.HoldsIn I := by
  refine Toolkit.rewriting_holds_with_common_factor (.pow (.app2 .mul (.var "d") (.pow (.var "x") (.var "q"))) (.var "m"))
    (.pow (.var "x") (.app2 .mul (.var "m") (.var "q"))) (.pow (.var "d") (.var "m"))
    (Toolkit.powerPOfAPlusBTimesLogarithmOfCTimesPowerN (.var "x")) rubi03_01_02Rule011XPowerTimesPowerOfLinearInLogOfXPowerRewritingSplitNumerator.conditions (by decide) ?_
  intro env _ t h
  rcases hm : I.toInt? (env "m") with _ | m
  · simp [Defined, eval, hm] at h
  rcases hq : I.toInt? (env "q") with _ | q
  · simp [Defined, eval, hq] at h
  have read : I.toInt? (env "m" * env "q") = some (m*q) := (I.toInt?_eq _ _).mpr (by
    rw [(I.toInt?_eq _ _).mp hm, (I.toInt?_eq _ _).mp hq]; simp)
  norm_num [Defined, eval, hm, hq] at h
  norm_num [Defined, eval, hm, hq, read, mul_zpow]
  have hn : m*q < 0 → t ≠ 0 := by
    intro hneg ht
    rcases mul_neg_iff.mp hneg with h1 | h1
    · exact h.1 h1.2 ht
    · exact (h.2 h1.1).2 (by rw [ht, zero_zpow _ h1.2.ne'])
  rw [mul_comm m q, zpow_mul]
  grind

theorem rubi03_01_02Rule011XPowerTimesPowerOfLinearInLogOfXPowerRewritingSplitNumerator_holds_real_integer_exponents : rubi03_01_02Rule011XPowerTimesPowerOfLinearInLogOfXPowerRewritingSplitNumerator.Holds .real := rubi03_01_02Rule011XPowerTimesPowerOfLinearInLogOfXPowerRewritingSplitNumerator_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi03_01_02Rule011XPowerTimesPowerOfLinearInLogOfXPowerRewritingSplitNumerator_holds_complex_integer_exponents : rubi03_01_02Rule011XPowerTimesPowerOfLinearInLogOfXPowerRewritingSplitNumerator.Holds .complex := rubi03_01_02Rule011XPowerTimesPowerOfLinearInLogOfXPowerRewritingSplitNumerator_holds_of_laws_integer_exponents FieldInterpretation.complex

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus Filter Topology

noncomputable def rubi03_01_02Rule001LinearInLogOfXPowerOverXClosedFormNondegenerate.sampleAssignment (s : String) : ℂ := if s="m" then 0 else 1

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- ∫ (a + b log(c x^n))/x, when 2 b n ≠ 0 -/
def rubi03_01_02Rule001LinearInLogOfXPowerOverXClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi03_01_02Rule001LinearInLogOfXPowerOverXClosedFormNondegenerate"; legacyId := some "rubi:3 Logarithms/3.1.2 (d x)^m (a+b log(c x^n))^p:1"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.pow (.var "x") (.int (-1))))
  result := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.int 2)) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "n")) (.int (-1))))
  independent := ["a", "b", "c", "n"]
  conditions := [.ne (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "n")) (.int 0)]
  priority := 9131
  description := "∫ (a + b log(c x^n))/x, when 2 b n ≠ 0"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.1.2 (d x)^m (a+b log(c x^n))^p:1" "3 Logarithms/3.1.2 (d x)^m (a+b log(c x^n))^p.m#1"

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus Filter Topology

/-- counterexample: The source is defined near −1, but the boundary values of the proposed primitive above and below the branch cut differ. -/
theorem rubi03_01_02Rule001LinearInLogOfXPowerOverXClosedFormNondegenerate_not_holds_complex_integer_exponents : ¬ rubi03_01_02Rule001LinearInLogOfXPowerOverXClosedFormNondegenerate.Holds .complex := by
  intro valid
  have guard : ∀ c ∈ rubi03_01_02Rule001LinearInLogOfXPowerOverXClosedFormNondegenerate.conditions, c.Holds FieldInterpretation.complex rubi03_01_02Rule001LinearInLogOfXPowerOverXClosedFormNondegenerate.sampleAssignment := by
    norm_num [rubi03_01_02Rule001LinearInLogOfXPowerOverXClosedFormNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.complex, rubi03_01_02Rule001LinearInLogOfXPowerOverXClosedFormNondegenerate.sampleAssignment, Complex.I_sq]
  have source : ∀ᶠ u in 𝓝 (-1:ℂ), Defined FieldInterpretation.complex (Function.update rubi03_01_02Rule001LinearInLogOfXPowerOverXClosedFormNondegenerate.sampleAssignment "x" u) rubi03_01_02Rule001LinearInLogOfXPowerOverXClosedFormNondegenerate.body := by
    filter_upwards [eventually_ne_nhds (by norm_num : (-1:ℂ) ≠ 0)] with u hu
    norm_num [rubi03_01_02Rule001LinearInLogOfXPowerOverXClosedFormNondegenerate, Defined, eval, FieldInterpretation.complex, rubi03_01_02Rule001LinearInLogOfXPowerOverXClosedFormNondegenerate.sampleAssignment, hu]
  have hc := (valid rubi03_01_02Rule001LinearInLogOfXPowerOverXClosedFormNondegenerate.sampleAssignment guard _ source).2.continuousAt
  norm_num [rubi03_01_02Rule001LinearInLogOfXPowerOverXClosedFormNondegenerate, eval, FieldInterpretation.complex, rubi03_01_02Rule001LinearInLogOfXPowerOverXClosedFormNondegenerate.sampleAssignment, Complex.I_sq] at hc
  let P (p : ℂ × ℂ) := (1 + p.2) ^ 2 * (1 / 2)
  have eq := Toolkit.equal_values_across_log_cut P (by dsimp [P]; fun_prop) hc
  dsimp only [P] at eq
  apply mul_ne_zero (show (Real.pi:ℂ) ≠ 0 by exact_mod_cast Real.pi_ne_zero) Complex.I_ne_zero
  linear_combination (1/2:ℂ)*eq

noncomputable def rubi03_01_02Rule004XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate.sampleAssignment (s : String) : ℂ := if s="m" then 0 else 1

/-- counterexample: The source is defined near −1, but the boundary values of the proposed primitive above and below the branch cut differ. -/
theorem rubi03_01_02Rule004XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate_not_holds_complex_integer_exponents : ¬ rubi03_01_02Rule004XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate.Holds .complex := by
  intro valid
  have guard : ∀ c ∈ rubi03_01_02Rule004XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate.conditions, c.Holds FieldInterpretation.complex rubi03_01_02Rule004XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate.sampleAssignment := by
    norm_num [rubi03_01_02Rule004XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.complex, rubi03_01_02Rule004XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate.sampleAssignment, Complex.I_sq]
  have source : ∀ᶠ u in 𝓝 (-1:ℂ), Defined FieldInterpretation.complex (Function.update rubi03_01_02Rule004XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate.sampleAssignment "x" u) rubi03_01_02Rule004XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate.body := by
    filter_upwards [eventually_ne_nhds (by norm_num : (-1:ℂ) ≠ 0)] with u hu
    norm_num [rubi03_01_02Rule004XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate, Defined, eval, FieldInterpretation.complex, rubi03_01_02Rule004XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate.sampleAssignment, hu]
  have hc := (valid rubi03_01_02Rule004XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate.sampleAssignment guard _ source).2.continuousAt
  norm_num [rubi03_01_02Rule004XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate, eval, FieldInterpretation.complex, rubi03_01_02Rule004XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate.sampleAssignment, Complex.I_sq] at hc
  let P (p : ℂ × ℂ) := p.1 * (1 + p.2) + -p.1
  have eq := Toolkit.equal_values_across_log_cut P (by dsimp [P]; fun_prop) hc
  dsimp only [P] at eq
  apply mul_ne_zero (show (Real.pi:ℂ) ≠ 0 by exact_mod_cast Real.pi_ne_zero) Complex.I_ne_zero
  linear_combination (-1/2:ℂ)*eq

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus Filter Topology
open OSR.Toolkit

def rubi03_01_02Rule003XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate.sampleAssignment (s : String) : ℂ := if s="n" ∨ s="b" ∨ s="d" ∨ s="c" ∨ s="a" then 1 else 0

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- rubi03_01_02Rule003XPowerTimesLinearInLogOfXPowerClosedForm with NeQ[Multiply[d, Add[m, 1]], 0] (numerically checked) -/
def rubi03_01_02Rule003XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi03_01_02Rule003XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate"; legacyId := some "rubi:3 Logarithms/3.1.2 (d x)^m (a+b log(c x^n))^p:3"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1))))
  independent := ["a", "b", "c", "d", "m", "n"]
  conditions := [.ne (.var "m") (.int (-1)),
    .eq (.app2 .add (.app2 .mul (.var "a") (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "n"))) (.int 0),
    .ne (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int 0)]
  priority := 9016
  description := "rubi03_01_02Rule003XPowerTimesLinearInLogOfXPowerClosedForm with NeQ[Multiply[d, Add[m, 1]], 0] (numerically checked)"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.1.2 (d x)^m (a+b log(c x^n))^p:3" "3 Logarithms/3.1.2 (d x)^m (a+b log(c x^n))^p.m#3"

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus Filter Topology
open OSR.Toolkit

/-- counterexample: At −1 the source is defined on a neighbourhood. The complex logarithm has limiting values πi and −πi on the two lips. The resulting primitive takes different limiting values there. -/
theorem rubi03_01_02Rule003XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate_not_holds_complex_integer_exponents : ¬ rubi03_01_02Rule003XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate.Holds .complex := by
  have cs : ∀ g ∈ rubi03_01_02Rule003XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate.conditions, g.Holds FieldInterpretation.complex rubi03_01_02Rule003XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate.sampleAssignment := by
    norm_num [rubi03_01_02Rule003XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate, rubi03_01_02Rule003XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate.sampleAssignment, Condition.Holds, Defined, eval, FieldInterpretation.complex]
  have dom : ∀ᶠ w in 𝓝 (-1:ℂ), Defined FieldInterpretation.complex (Function.update rubi03_01_02Rule003XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate.sampleAssignment "x" w) rubi03_01_02Rule003XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate.body := by
    filter_upwards [eventually_ne_nhds (by norm_num : (-1:ℂ) ≠ 0)] with w hw
    norm_num [rubi03_01_02Rule003XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate, rubi03_01_02Rule003XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate.sampleAssignment, Defined, eval, FieldInterpretation.complex, hw]
  intro valid
  have hc := (valid rubi03_01_02Rule003XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate.sampleAssignment cs _ dom).2.continuousAt
  norm_num [rubi03_01_02Rule003XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate, rubi03_01_02Rule003XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate.sampleAssignment,assignmentWithIntegralValues, eval, FieldInterpretation.complex] at hc
  let P (p : ℂ × ℂ) := p.1 * p.2
  have eq := Toolkit.equal_values_across_log_cut P (by dsimp [P]; fun_prop) hc
  dsimp only [P] at eq
  have nonzero := mul_ne_zero (show (Real.pi:ℂ) ≠ 0 by exact_mod_cast Real.pi_ne_zero) Complex.I_ne_zero
  generalize (Real.pi:ℂ)*Complex.I = u at eq nonzero
  apply nonzero
  linear_combination (-1/2:ℂ)*eq

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_zero _root_.OSR.Toolkit.intValue_neg_one
open OSR OSR.Calculus Filter Topology

theorem Section03_01_02.rule009_applies_with_nonzero_integrand_real : ∃ (env : String → ℝ) (t : ℝ),
    (∀ guard ∈ rubi03_01_02Rule009XPowerTimesPowerOfLinearInLogSubstitution.conditions, guard.Holds .real env) ∧
    (∀ᶠ z in 𝓝 t, Defined .real (Function.update env "x" z) rubi03_01_02Rule009XPowerTimesPowerOfLinearInLogSubstitution.body) ∧
    eval .real (Function.update env "x" t) rubi03_01_02Rule009XPowerTimesPowerOfLinearInLogSubstitution.body ≠ 0 := by
  refine ⟨Toolkit.sampleValuesMNegOnePZeroElseOne,1,?_,?_,?_⟩
  · norm_num [rubi03_01_02Rule009XPowerTimesPowerOfLinearInLogSubstitution, Toolkit.variableExpression, Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.sampleValuesMNegOnePZeroElseOne]
  · filter_upwards [lt_mem_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    norm_num [rubi03_01_02Rule009XPowerTimesPowerOfLinearInLogSubstitution, Toolkit.logarithmOfCTimesX, Toolkit.aPlusBTimesExpression, Toolkit.variableExpression, Toolkit.productExpression, Toolkit.sumExpression, Toolkit.powerExpression, Defined, eval, FieldInterpretation.real, Toolkit.sampleValuesMNegOnePZeroElseOne,hz,hz.ne']
  · norm_num [rubi03_01_02Rule009XPowerTimesPowerOfLinearInLogSubstitution, Toolkit.logarithmOfCTimesX, Toolkit.aPlusBTimesExpression, Toolkit.variableExpression, Toolkit.productExpression, Toolkit.sumExpression, Toolkit.powerExpression, eval, FieldInterpretation.real, Toolkit.sampleValuesMNegOnePZeroElseOne]

/-- At -1 the OSR logarithm is defined throughout a neighbourhood. The
substituted primitive can be the identity and then the output is log itself. -/
theorem rubi03_01_02Rule009XPowerTimesPowerOfLinearInLogSubstitution_not_holds_complex_integer_exponents : ¬ rubi03_01_02Rule009XPowerTimesPowerOfLinearInLogSubstitution.Holds .complex := by
  intro valid
  have guards : ∀ g ∈ rubi03_01_02Rule009XPowerTimesPowerOfLinearInLogSubstitution.conditions, g.Holds .complex Toolkit.sampleValuesMNegOnePZeroElseOne := by
    norm_num [rubi03_01_02Rule009XPowerTimesPowerOfLinearInLogSubstitution,Toolkit.variableExpression,Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.sampleValuesMNegOnePZeroElseOne]
  have dom : ∀ᶠ z in 𝓝 (-1:ℂ), Defined .complex (Function.update Toolkit.sampleValuesMNegOnePZeroElseOne "x" z) rubi03_01_02Rule009XPowerTimesPowerOfLinearInLogSubstitution.body := by
    filter_upwards [isOpen_ne.mem_nhds (neg_ne_zero.mpr (one_ne_zero : (1:ℂ)≠0))] with z hz
    norm_num [rubi03_01_02Rule009XPowerTimesPowerOfLinearInLogSubstitution,Toolkit.logarithmOfCTimesX,Toolkit.aPlusBTimesExpression,Toolkit.variableExpression,Toolkit.productExpression,Toolkit.sumExpression,Toolkit.powerExpression,Defined,eval,FieldInterpretation.complex,Toolkit.sampleValuesMNegOnePZeroElseOne,hz]
  have hs := (valid Toolkit.sampleValuesMNegOnePZeroElseOne guards (-1) dom).2 (fun _ z => z)
  have d := (hs (by
    intro i hi
    simp only [rubi03_01_02Rule009XPowerTimesPowerOfLinearInLogSubstitution, List.mem_singleton] at hi
    subst i
    simpa [rubi03_01_02Rule009XPowerTimesPowerOfLinearInLogSubstitution,Toolkit.logarithmOfCTimesX,Toolkit.mPlusOneExpression,Toolkit.aPlusBTimesExpression,Toolkit.variableExpression,Toolkit.productExpression,Toolkit.sumExpression,Toolkit.powerExpression,substitutedValueAt,eval,FieldInterpretation.complex,Toolkit.sampleValuesMNegOnePZeroElseOne] using
      (hasDerivAt_id' (Complex.log (-1))))).2
  have hc : ContinuousAt Complex.log (-1) := by
    simpa [rubi03_01_02Rule009XPowerTimesPowerOfLinearInLogSubstitution,Toolkit.logarithmOfCTimesX,Toolkit.mPlusOneExpression,Toolkit.aPlusBTimesExpression,Toolkit.variableExpression,Toolkit.productExpression,Toolkit.sumExpression,Toolkit.powerExpression,substitutedValueAt,assignmentWithSubstitutedIntegralValues,eval,FieldInterpretation.complex,Toolkit.sampleValuesMNegOnePZeroElseOne] using d.continuousAt
  exact CalculusAudit.not_continuousAt_log_of_neg_real (by norm_num) (by norm_num) hc

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology

theorem rubi03_01_02Rule009XPowerTimesPowerOfLinearInLogSubstitution_holds_real_integer_exponents : rubi03_01_02Rule009XPowerTimesPowerOfLinearInLogSubstitution.Holds .real := by
  intro env guards t source
  have hm := guards _ (show rubi03_01_02Rule009XPowerTimesPowerOfLinearInLogSubstitution.conditions[0]! ∈ rubi03_01_02Rule009XPowerTimesPowerOfLinearInLogSubstitution.conditions by simp [rubi03_01_02Rule009XPowerTimesPowerOfLinearInLogSubstitution])
  norm_num [rubi03_01_02Rule009XPowerTimesPowerOfLinearInLogSubstitution, Toolkit.variableExpression, Condition.Holds, Defined, eval, FieldInterpretation.real] at hm
  obtain ⟨m,hm⟩ := hm
  have atPoint := source.self_of_nhds
  norm_num [rubi03_01_02Rule009XPowerTimesPowerOfLinearInLogSubstitution, Toolkit.logarithmOfCTimesX, Toolkit.aPlusBTimesExpression, Toolkit.variableExpression, Toolkit.productExpression, Toolkit.sumExpression, Toolkit.powerExpression, Defined,eval,FieldInterpretation.real,hm] at atPoint
  obtain ⟨_,pos,p,hp,hbase⟩ := atPoint
  have hc : env "c" ≠ 0 := (mul_ne_zero_iff.mp pos.ne').1
  have em := (intValue?_eq_some_iff _ _).1 hm
  have hm1 : intValue? (env "m"+1)=some (m+1) := (intValue?_eq_some_iff _ _).2 (by rw [em];simp)
  let center := Real.log (env "c"*t)
  have hcval : substitutedValueAt FieldInterpretation.real env rubi03_01_02Rule009XPowerTimesPowerOfLinearInLogSubstitution.substs "x" "I1" t = center := by
    simp [rubi03_01_02Rule009XPowerTimesPowerOfLinearInLogSubstitution,Toolkit.logarithmOfCTimesX,Toolkit.variableExpression,Toolkit.productExpression,substitutedValueAt,eval,FieldInterpretation.real,center]
  constructor
  · intro j hj
    simp only [rubi03_01_02Rule009XPowerTimesPowerOfLinearInLogSubstitution, List.mem_singleton] at hj
    subst j
    constructor
    · filter_upwards [source] with z hz
      norm_num [rubi03_01_02Rule009XPowerTimesPowerOfLinearInLogSubstitution,Toolkit.logarithmOfCTimesX,Toolkit.aPlusBTimesExpression,Toolkit.variableExpression,Toolkit.productExpression,Toolkit.sumExpression,Toolkit.powerExpression,Defined,eval,FieldInterpretation.real] at hz ⊢
      tauto
    · change ∀ᶠ u in 𝓝 (substitutedValueAt FieldInterpretation.real env rubi03_01_02Rule009XPowerTimesPowerOfLinearInLogSubstitution.substs "x" "I1" t),
          Defined FieldInterpretation.real (Function.update env "x" u) rubi03_01_02Rule009XPowerTimesPowerOfLinearInLogSubstitution.integrals[0]!.2
      rw [hcval]
      by_cases pn : p<0
      · have openBase := (show ContinuousAt (fun u : ℝ => env "a"+env "b"*u) center by fun_prop).eventually_ne (hbase pn)
        filter_upwards [openBase] with u hu
        norm_num [rubi03_01_02Rule009XPowerTimesPowerOfLinearInLogSubstitution,Toolkit.aPlusBTimesExpression,Toolkit.mPlusOneExpression,Toolkit.variableExpression,Toolkit.productExpression,Toolkit.sumExpression,Toolkit.powerExpression,Defined,eval,FieldInterpretation.real,hp,hu]
      · filter_upwards with u
        norm_num [rubi03_01_02Rule009XPowerTimesPowerOfLinearInLogSubstitution,Toolkit.aPlusBTimesExpression,Toolkit.mPlusOneExpression,Toolkit.variableExpression,Toolkit.productExpression,Toolkit.sumExpression,Toolkit.powerExpression,Defined,eval,FieldInterpretation.real,hp,pn]
  · intro Φ slopes
    have d := slopes _ (show rubi03_01_02Rule009XPowerTimesPowerOfLinearInLogSubstitution.integrals[0]! ∈ rubi03_01_02Rule009XPowerTimesPowerOfLinearInLogSubstitution.integrals by simp [rubi03_01_02Rule009XPowerTimesPowerOfLinearInLogSubstitution])
    change HasDerivAt (Φ "I1") (eval FieldInterpretation.real (Function.update env "x" (substitutedValueAt FieldInterpretation.real env rubi03_01_02Rule009XPowerTimesPowerOfLinearInLogSubstitution.substs "x" "I1" t)) rubi03_01_02Rule009XPowerTimesPowerOfLinearInLogSubstitution.integrals[0]!.2) (substitutedValueAt FieldInterpretation.real env rubi03_01_02Rule009XPowerTimesPowerOfLinearInLogSubstitution.substs "x" "I1" t) at d
    rw [hcval] at d
    norm_num [rubi03_01_02Rule009XPowerTimesPowerOfLinearInLogSubstitution,Toolkit.aPlusBTimesExpression,Toolkit.mPlusOneExpression,Toolkit.variableExpression,Toolkit.productExpression,Toolkit.sumExpression,Toolkit.powerExpression,eval,FieldInterpretation.real,hp] at d
    refine ⟨?_,?_⟩
    · filter_upwards with z
      norm_num [rubi03_01_02Rule009XPowerTimesPowerOfLinearInLogSubstitution,Toolkit.mPlusOneExpression,Toolkit.variableExpression,Toolkit.productExpression,Toolkit.sumExpression,Toolkit.powerExpression,assignmentWithSubstitutedIntegralValues,Defined,eval,FieldInterpretation.real,hm1,hc]
      exact zpow_ne_zero _ hc
    · change HasDerivAt (fun z => eval .real (assignmentWithSubstitutedIntegralValues .real env ["I1"] rubi03_01_02Rule009XPowerTimesPowerOfLinearInLogSubstitution.substs Φ "x" z) rubi03_01_02Rule009XPowerTimesPowerOfLinearInLogSubstitution.result)
            (eval .real (Function.update env "x" t) rubi03_01_02Rule009XPowerTimesPowerOfLinearInLogSubstitution.body) t
      norm_num [rubi03_01_02Rule009XPowerTimesPowerOfLinearInLogSubstitution,Toolkit.logarithmOfCTimesX,Toolkit.aPlusBTimesExpression,Toolkit.mPlusOneExpression,Toolkit.variableExpression,Toolkit.productExpression,Toolkit.sumExpression,Toolkit.powerExpression,assignmentWithSubstitutedIntegralValues,substitutedValueAt,eval,FieldInterpretation.real,hm,hp,hm1]
      simpa only [mul_inv_rev, inv_zpow] using
        (Toolkit.hasDerivAt_comp_real_log_const_mul m (env "c") t ((env "a"+env "b"*center)^p) pos (Φ "I1") (by simpa only [← em] using d))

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
open OSR OSR.Calculus OSR.Toolkit OSR.Rubi OSR.IntegrationFindings Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi03_01_02Rule002PowerOfLinearInLogOfXPowerOverXSubstitution with non-degeneracy conditions (numerically checked) -/
def rubi03_01_02Rule002PowerOfLinearInLogOfXPowerOverXSubstitutionNondegenerate : CalculusRule where
  id := "integration.rubi03_01_02Rule002PowerOfLinearInLogOfXPowerOverXSubstitutionNondegenerate"; legacyId := some "rubi:3 Logarithms/3.1.2 (d x)^m (a+b log(c x^n))^p:2"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p")) (.pow (.var "x") (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "b") (.var "n")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.pow (.var "x") (.var "p")))]
  substs := [("I1", (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))]
  independent := ["a", "b", "c", "n", "p"]
  conditions := [.ne (.app2 .mul (.var "b") (.var "n")) (.int 0)]
  priority := 19644
  description := "RUBI 3.1.2 #2"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.1.2 (d x)^m (a+b log(c x^n))^p:2" "3 Logarithms/3.1.2 (d x)^m (a+b log(c x^n))^p.m#2"

/-- integration.rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitution with non-degeneracy conditions (numerically checked) -/
def rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitutionNondegenerate : CalculusRule where
  id := "integration.rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitutionNondegenerate"; legacyId := some "rubi:3 Logarithms/3.1.2 (d x)^m (a+b log(c x^n))^p:7"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app1 .ln (.app2 .mul (.var "c") (.var "x"))) (.int (-1)))))]
  substs := [("I1", (.pow (.var "x") (.var "n")))]
  independent := ["c", "m", "n"]
  conditions := [.eq (.var "m") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))),
    .ne (.var "n") (.int 0)]
  priority := 19390
  description := "RUBI 3.1.2 #7"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.1.2 (d x)^m (a+b log(c x^n))^p:7" "3 Logarithms/3.1.2 (d x)^m (a+b log(c x^n))^p.m#7"

/-- rubi03_01_02Rule006XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopy with NeQ[Multiply[b, d, n, Add[p, 1]], 0]; NeQ[Multiply[b, n, Add[p, 1]], 0] (numerically checked) -/
def rubi03_01_02Rule006XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi03_01_02Rule006XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate"; legacyId := some "rubi:3 Logarithms/3.1.2 (d x)^m (a+b log(c x^n))^p:6"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.app2 .add (.var "p") (.int 1)))))]
  independent := ["a", "b", "c", "d", "m", "n", "p"]
  conditions := [.ne (.var "m") (.int (-1)),
    .gt (.int (-1)) (.var "p"),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0),
    .ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0)]
  priority := 9075
  description := "rubi03_01_02Rule006XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopy with NeQ[Multiply[b, d, n, Add[p, 1]], 0]; NeQ[Multiply[b, n, Add[p, 1]], 0] (numerically checked)"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.1.2 (d x)^m (a+b log(c x^n))^p:6" "3 Logarithms/3.1.2 (d x)^m (a+b log(c x^n))^p.m#6"

/-- rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopy with NeQ[Multiply[d, Add[m, 1]], 0]; NeQ[Add[m, 1], 0] (numerically checked) -/
def rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate"; legacyId := some "rubi:3 Logarithms/3.1.2 (d x)^m (a+b log(c x^n))^p:5"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "n")) (.var "p")) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))))]
  independent := ["a", "b", "c", "d", "m", "n", "p"]
  conditions := [.ne (.var "m") (.int (-1)),
    .gt (.var "p") (.int 0),
    .ne (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int 0),
    .ne (.app2 .add (.var "m") (.int 1)) (.int 0)]
  priority := 9102
  description := "rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopy with NeQ[Multiply[d, Add[m, 1]], 0]; NeQ[Add[m, 1], 0] (numerically checked)"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.1.2 (d x)^m (a+b log(c x^n))^p:5" "3 Logarithms/3.1.2 (d x)^m (a+b log(c x^n))^p.m#5"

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
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi03_01_02Rule002PowerOfLinearInLogOfXPowerOverXSubstitutionNondegenerate_holds_real_integer_exponents : rubi03_01_02Rule002PowerOfLinearInLogOfXPowerOverXSubstitutionNondegenerate.Holds .real := by
  show SubstitutionHolds FieldInterpretation.real "x" rubi03_01_02Rule002PowerOfLinearInLogOfXPowerOverXSubstitutionNondegenerate.conditions
    rubi03_01_02Rule002PowerOfLinearInLogOfXPowerOverXSubstitutionNondegenerate.body rubi03_01_02Rule002PowerOfLinearInLogOfXPowerOverXSubstitutionNondegenerate.result rubi03_01_02Rule002PowerOfLinearInLogOfXPowerOverXSubstitutionNondegenerate.integrals
    rubi03_01_02Rule002PowerOfLinearInLogOfXPowerOverXSubstitutionNondegenerate.substs
  intro env hc t hF
  have hbn : env "b" * env "n" ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.var "b") (.var "n")) (.int 0))
      (by simp [rubi03_01_02Rule002PowerOfLinearInLogOfXPowerOverXSubstitutionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hkn : intValue? (env "n") with _ | n
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_02Rule002PowerOfLinearInLogOfXPowerOverXSubstitutionNondegenerate, Defined, eval, FieldInterpretation.real, hkn] at h
  rcases hkp : intValue? (env "p") with _ | p
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_02Rule002PowerOfLinearInLogOfXPowerOverXSubstitutionNondegenerate, Defined, eval, FieldInterpretation.real, hkn, hkp] at h
  have hn : env "n" = (n : ℝ) := (intValue?_eq_some_iff _ _).1 hkn
  have ivm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi03_01_02Rule002PowerOfLinearInLogOfXPowerOverXSubstitutionNondegenerate.body ↔
      (n < 0 → w ≠ 0) ∧ 0 < env "c" * w ^ n ∧
      (p < 0 → env "a" + env "b" * Real.log (env "c" * w ^ n) ≠ 0) ∧ w ≠ 0 := by
    intro w
    simp [rubi03_01_02Rule002PowerOfLinearInLogOfXPowerOverXSubstitutionNondegenerate, Defined, eval, FieldInterpretation.real, hkn, hkp, ivm1]
    tauto
  have ht := (hD t).1 hF.self_of_nhds
  have hnear : ∀ᶠ u : ℝ in 𝓝 (env "a" + env "b" * Real.log (env "c" * t ^ n)),
      p < 0 → u ≠ 0 := by
    by_cases hp : p < 0
    · filter_upwards [eventually_ne_nhds (ht.2.2.1 hp)] with u hu
      exact fun _ => hu
    · exact Eventually.of_forall fun _ h => (hp h).elim
  refine ⟨?_, ?_⟩
  · intro i hi
    simp only [rubi03_01_02Rule002PowerOfLinearInLogOfXPowerOverXSubstitutionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    constructor
    · filter_upwards [hF] with w hw
      intro g hg
      simp only [rubi03_01_02Rule002PowerOfLinearInLogOfXPowerOverXSubstitutionNondegenerate, List.lookup_cons, beq_self_eq_true,
        Option.some.injEq] at hg
      subst g
      have h := (hD w).1 hw
      simpa [Defined, eval, FieldInterpretation.real, hkn] using ⟨h.1, h.2.1⟩
    · simpa [rubi03_01_02Rule002PowerOfLinearInLogOfXPowerOverXSubstitutionNondegenerate, substitutedValueAt, List.lookup, Defined, eval, FieldInterpretation.real, hkn, hkp]
        using hnear
  · intro Φ hΦ
    refine ⟨?_, ?_⟩
    · filter_upwards with w
      simp [rubi03_01_02Rule002PowerOfLinearInLogOfXPowerOverXSubstitutionNondegenerate, Defined, eval, FieldInterpretation.real, assignmentWithSubstitutedIntegralValues, ivm1, hbn]
    · simp only [rubi03_01_02Rule002PowerOfLinearInLogOfXPowerOverXSubstitutionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
      have hΦ' : HasDerivAt (Φ "I1")
          ((env "a" + env "b" * Real.log (env "c" * t ^ n)) ^ p)
          (env "a" + env "b" * Real.log (env "c" * t ^ n)) := by
        simpa [rubi03_01_02Rule002PowerOfLinearInLogOfXPowerOverXSubstitutionNondegenerate, substitutedValueAt, List.lookup, eval, FieldInterpretation.real, hkn, hkp] using hΦ
      have hG : HasDerivAt (fun w => env "a" + env "b" * Real.log (env "c" * w ^ n))
          (env "b" * ((n : ℝ) / t)) t :=
        ((Toolkit.hasDerivAt_log_monomial (env "c") t n ht.2.1).const_mul
          (env "b")).const_add (env "a")
      have h := (hΦ'.comp t hG).const_mul (env "b" * env "n")⁻¹
      have hfun : (fun w => eval FieldInterpretation.real
          (assignmentWithSubstitutedIntegralValues FieldInterpretation.real env (rubi03_01_02Rule002PowerOfLinearInLogOfXPowerOverXSubstitutionNondegenerate.integrals.map (·.1))
            rubi03_01_02Rule002PowerOfLinearInLogOfXPowerOverXSubstitutionNondegenerate.substs Φ "x" w) rubi03_01_02Rule002PowerOfLinearInLogOfXPowerOverXSubstitutionNondegenerate.result) =
          fun w => (env "b" * env "n")⁻¹ * Φ "I1"
            (env "a" + env "b" * Real.log (env "c" * w ^ n)) := by
        funext w
        simp [rubi03_01_02Rule002PowerOfLinearInLogOfXPowerOverXSubstitutionNondegenerate, assignmentWithSubstitutedIntegralValues, substitutedValueAt, List.lookup, eval, FieldInterpretation.real, hkn, ivm1]
      rw [hfun]
      apply h.congr_deriv
      simp [rubi03_01_02Rule002PowerOfLinearInLogOfXPowerOverXSubstitutionNondegenerate, eval, FieldInterpretation.real, hkn, hkp, ivm1]
      rw [hn] at hbn ⊢
      have hnb : (n : ℝ) * env "b" ≠ 0 := by simpa [mul_comm] using hbn
      field_simp [hbn, hnb, ht.2.2.2]
      apply (div_eq_iff hnb).2
      ring

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

/-- The nonzero denominator does not remove the logarithm's branch cut. -/
theorem rubi03_01_02Rule002PowerOfLinearInLogOfXPowerOverXSubstitutionNondegenerate_not_holds_complex_integer_exponents : ¬ rubi03_01_02Rule002PowerOfLinearInLogOfXPowerOverXSubstitutionNondegenerate.Holds .complex := by
  show ¬ SubstitutionHolds FieldInterpretation.complex "x" rubi03_01_02Rule002PowerOfLinearInLogOfXPowerOverXSubstitutionNondegenerate.conditions
    rubi03_01_02Rule002PowerOfLinearInLogOfXPowerOverXSubstitutionNondegenerate.body rubi03_01_02Rule002PowerOfLinearInLogOfXPowerOverXSubstitutionNondegenerate.result rubi03_01_02Rule002PowerOfLinearInLogOfXPowerOverXSubstitutionNondegenerate.integrals
    rubi03_01_02Rule002PowerOfLinearInLogOfXPowerOverXSubstitutionNondegenerate.substs
  let env : String → ℂ := fun s => if s = "b" ∨ s = "c" ∨ s = "n" then 1 else 0
  have hc : ∀ c ∈ rubi03_01_02Rule002PowerOfLinearInLogOfXPowerOverXSubstitutionNondegenerate.conditions, c.Holds FieldInterpretation.complex env := by
    simp [rubi03_01_02Rule002PowerOfLinearInLogOfXPowerOverXSubstitutionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.complex, env]
  have hF : ∀ᶠ v : ℂ in 𝓝 (-1 : ℂ),
      Defined FieldInterpretation.complex (Function.update env "x" v) rubi03_01_02Rule002PowerOfLinearInLogOfXPowerOverXSubstitutionNondegenerate.body := by
    filter_upwards [eventually_ne_nhds (by norm_num : (-1 : ℂ) ≠ 0)] with v hv
    simp [rubi03_01_02Rule002PowerOfLinearInLogOfXPowerOverXSubstitutionNondegenerate, Defined, eval, FieldInterpretation.complex, env, Toolkit.intValue_complex_zero, Toolkit.intValue_complex_one, Toolkit.intValue_complex_neg_one, hv]
  intro h
  let Φ : String → ℂ → ℂ := fun _ w => w
  have hΦ : ∀ i ∈ rubi03_01_02Rule002PowerOfLinearInLogOfXPowerOverXSubstitutionNondegenerate.integrals, HasDerivAt (Φ i.1)
      (eval FieldInterpretation.complex (Function.update env "x"
        (substitutedValueAt FieldInterpretation.complex env rubi03_01_02Rule002PowerOfLinearInLogOfXPowerOverXSubstitutionNondegenerate.substs "x" i.1 (-1))) i.2)
      (substitutedValueAt FieldInterpretation.complex env rubi03_01_02Rule002PowerOfLinearInLogOfXPowerOverXSubstitutionNondegenerate.substs "x" i.1 (-1)) := by
    simp [rubi03_01_02Rule002PowerOfLinearInLogOfXPowerOverXSubstitutionNondegenerate, Φ, substitutedValueAt, List.lookup, eval, FieldInterpretation.complex, env, Toolkit.intValue_complex_zero, Toolkit.intValue_complex_one]
    exact hasDerivAt_id' _
  have hderiv := ((h env hc (-1) hF).2 Φ hΦ).2
  have hfun : (fun v => eval FieldInterpretation.complex
      (assignmentWithSubstitutedIntegralValues FieldInterpretation.complex env (rubi03_01_02Rule002PowerOfLinearInLogOfXPowerOverXSubstitutionNondegenerate.integrals.map (·.1))
        rubi03_01_02Rule002PowerOfLinearInLogOfXPowerOverXSubstitutionNondegenerate.substs Φ "x" v) rubi03_01_02Rule002PowerOfLinearInLogOfXPowerOverXSubstitutionNondegenerate.result) = Complex.log := by
    funext v
    simp [rubi03_01_02Rule002PowerOfLinearInLogOfXPowerOverXSubstitutionNondegenerate, assignmentWithSubstitutedIntegralValues, substitutedValueAt, List.lookup, eval, FieldInterpretation.complex, env, Φ, Toolkit.intValue_complex_one, Toolkit.intValue_complex_neg_one]
  rw [hfun] at hderiv
  have hne : (fun (_ l : ℂ) => l) (-1) (Real.pi * Complex.I) ≠
      (fun (_ l : ℂ) => l) (-1) (-(Real.pi * Complex.I)) := by
    intro heq
    have him := congrArg Complex.im heq
    simp at him
    linarith [Real.pi_pos]
  exact not_continuousAt_comp_log_of_jump (fun _ l => l) (by fun_prop) hne hderiv.continuousAt

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitutionNondegenerate_holds_real_integer_exponents : rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitutionNondegenerate.Holds .real := by
  show SubstitutionHolds FieldInterpretation.real "x" rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitutionNondegenerate.conditions
    rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitutionNondegenerate.body rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitutionNondegenerate.result rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitutionNondegenerate.integrals
    rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitutionNondegenerate.substs
  intro env hc t hF
  have hne : env "n" ≠ 0 := by
    have h := hc (.ne (.var "n") (.int 0)) (by simp [rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitutionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have heq : env "m" = env "n" - 1 := by
    have h := hc (.eq (.var "m") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))
      (by simp [rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitutionNondegenerate])
    simpa [Condition.Holds, Defined, eval, sub_eq_add_neg] using h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitutionNondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h
  rcases hkn : intValue? (env "n") with _ | n
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitutionNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkn] at h
  have hm : env "m" = (m : ℝ) := (intValue?_eq_some_iff _ _).1 hkm
  have hn : env "n" = (n : ℝ) := (intValue?_eq_some_iff _ _).1 hkn
  have hmn : m = n - 1 := by
    have h : (m : ℝ) = (n : ℝ) - 1 := by simpa [hm, hn] using heq
    exact_mod_cast h
  have ivm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitutionNondegenerate.body ↔
      (m < 0 → w ≠ 0) ∧ (n < 0 → w ≠ 0) ∧ 0 < env "c" * w ^ n ∧
        Real.log (env "c" * w ^ n) ≠ 0 := by
    intro w
    simp [rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitutionNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkn, ivm1]
    tauto
  have ht := (hD t).1 hF.self_of_nhds
  have hn0 : n ≠ 0 := by
    intro h
    apply hne
    rw [hn, h]
    norm_num
  have ht0 : t ≠ 0 := by
    intro h
    have hp := ht.2.2.1
    rw [h, zero_zpow n hn0, mul_zero] at hp
    exact lt_irrefl 0 hp
  have hlin : ContinuousAt (fun u : ℝ => env "c" * u) (t ^ n) := by fun_prop
  have hlog : ContinuousAt (fun u : ℝ => Real.log (env "c" * u)) (t ^ n) :=
    (Real.continuousAt_log ht.2.2.1.ne').comp hlin
  have hnear : ∀ᶠ u : ℝ in 𝓝 (t ^ n),
      0 < env "c" * u ∧ Real.log (env "c" * u) ≠ 0 := by
    filter_upwards [hlin.tendsto.eventually (isOpen_Ioi.mem_nhds ht.2.2.1),
      hlog.tendsto.eventually (eventually_ne_nhds ht.2.2.2)] with u hu hv
    exact ⟨hu, hv⟩
  refine ⟨?_, ?_⟩
  · intro i hi
    simp only [rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitutionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    constructor
    · filter_upwards [hF] with w hw
      intro g hg
      simp only [rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitutionNondegenerate, List.lookup_cons, beq_self_eq_true,
        Option.some.injEq] at hg
      subst g
      have hw' := (hD w).1 hw
      simpa [Defined, eval, FieldInterpretation.real, hkn] using hw'.2.1
    · simpa [rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitutionNondegenerate, substitutedValueAt, List.lookup, Defined, eval, FieldInterpretation.real, hkn, ivm1]
        using hnear
  · intro Φ hΦ
    refine ⟨?_, ?_⟩
    · filter_upwards with w
      simp [rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitutionNondegenerate, Defined, eval, FieldInterpretation.real, assignmentWithSubstitutedIntegralValues, ivm1, hne]
    · simp only [rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitutionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
      have hΦ' : HasDerivAt (Φ "I1") (Real.log (env "c" * t ^ n))⁻¹ (t ^ n) := by
        simpa [rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitutionNondegenerate, substitutedValueAt, List.lookup, eval, FieldInterpretation.real, hkn, ivm1] using hΦ
      have hG : HasDerivAt (fun w : ℝ => w ^ n) ((n : ℝ) * t ^ (n - 1)) t :=
        hasDerivAt_zpow n t (Or.inl ht0)
      have h := (hΦ'.comp t hG).const_mul (env "n")⁻¹
      have hfun : (fun w => eval FieldInterpretation.real
          (assignmentWithSubstitutedIntegralValues FieldInterpretation.real env (rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitutionNondegenerate.integrals.map (·.1))
            rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitutionNondegenerate.substs Φ "x" w) rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitutionNondegenerate.result) =
          fun w => (env "n")⁻¹ * Φ "I1" (w ^ n) := by
        funext w
        simp [rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitutionNondegenerate, assignmentWithSubstitutedIntegralValues, substitutedValueAt, List.lookup, eval, FieldInterpretation.real, hkn, ivm1]
      rw [hfun]
      apply h.congr_deriv
      simp [rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitutionNondegenerate, eval, FieldInterpretation.real, hkm, hkn, ivm1]
      rw [hn] at hne ⊢
      rw [hmn]
      field_simp [hne]

theorem rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitutionNondegenerate_holds_complex_integer_exponents : rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitutionNondegenerate.Holds .complex := by
  show SubstitutionHolds FieldInterpretation.complex "x" rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitutionNondegenerate.conditions
    rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitutionNondegenerate.body rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitutionNondegenerate.result rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitutionNondegenerate.integrals
    rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitutionNondegenerate.substs
  intro env hc t hF
  have hne : env "n" ≠ 0 := by
    have h := hc (.ne (.var "n") (.int 0)) (by simp [rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitutionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have heq : env "m" = env "n" - 1 := by
    have h := hc (.eq (.var "m") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))
      (by simp [rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitutionNondegenerate])
    simpa [Condition.Holds, Defined, eval, sub_eq_add_neg] using h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitutionNondegenerate, Defined, eval, FieldInterpretation.complex, hkm] at h
  rcases hkn : intValue? (env "n") with _ | n
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitutionNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, hkn] at h
  have hm : env "m" = (m : ℂ) := (intValue?_eq_some_iff _ _).1 hkm
  have hn : env "n" = (n : ℂ) := (intValue?_eq_some_iff _ _).1 hkn
  have hmn : m = n - 1 := by
    have h : (m : ℂ) = (n : ℂ) - 1 := by simpa [hm, hn] using heq
    exact_mod_cast h
  have ivm1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitutionNondegenerate.body ↔
      (m < 0 → w ≠ 0) ∧ (n < 0 → w ≠ 0) ∧ env "c" * w ^ n ≠ 0 ∧
        Complex.log (env "c" * w ^ n) ≠ 0 := by
    intro w
    simp [rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitutionNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, hkn, ivm1]
    tauto
  have ht := (hD t).1 hF.self_of_nhds
  have hn0 : n ≠ 0 := by
    intro h
    apply hne
    rw [hn, h]
    norm_num
  have ht0 : t ≠ 0 := by
    intro h
    apply ht.2.2.1
    rw [h, zero_zpow n hn0, mul_zero]
  have hpoint1 : env "c" * t ^ n ≠ 1 := by
    intro h
    apply ht.2.2.2
    rw [h, Complex.log_one]
  have hlin : ContinuousAt (fun u : ℂ => env "c" * u) (t ^ n) := by fun_prop
  have hnear : ∀ᶠ u : ℂ in 𝓝 (t ^ n),
      env "c" * u ≠ 0 ∧ Complex.log (env "c" * u) ≠ 0 := by
    filter_upwards [hlin.tendsto.eventually (eventually_ne_nhds ht.2.2.1),
      hlin.tendsto.eventually (eventually_ne_nhds hpoint1)] with u hu0 hu1
    refine ⟨hu0, ?_⟩
    intro hlog
    apply hu1
    have h := Complex.exp_log hu0
    rw [hlog, Complex.exp_zero] at h
    exact h.symm
  refine ⟨?_, ?_⟩
  · intro i hi
    simp only [rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitutionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    constructor
    · filter_upwards [hF] with w hw
      intro g hg
      simp only [rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitutionNondegenerate, List.lookup_cons, beq_self_eq_true,
        Option.some.injEq] at hg
      subst g
      have hw' := (hD w).1 hw
      simpa [Defined, eval, FieldInterpretation.complex, hkn] using hw'.2.1
    · simpa [rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitutionNondegenerate, substitutedValueAt, List.lookup, Defined, eval, FieldInterpretation.complex, hkn, ivm1]
        using hnear
  · intro Φ hΦ
    refine ⟨?_, ?_⟩
    · filter_upwards with w
      simp [rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitutionNondegenerate, Defined, eval, FieldInterpretation.complex, assignmentWithSubstitutedIntegralValues, ivm1, hne]
    · simp only [rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitutionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
      have hΦ' : HasDerivAt (Φ "I1") (Complex.log (env "c" * t ^ n))⁻¹ (t ^ n) := by
        simpa [rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitutionNondegenerate, substitutedValueAt, List.lookup, eval, FieldInterpretation.complex, hkn, ivm1] using hΦ
      have hG : HasDerivAt (fun w : ℂ => w ^ n) ((n : ℂ) * t ^ (n - 1)) t :=
        hasDerivAt_zpow n t (Or.inl ht0)
      have h := (hΦ'.comp t hG).const_mul (env "n")⁻¹
      have hfun : (fun w => eval FieldInterpretation.complex
          (assignmentWithSubstitutedIntegralValues FieldInterpretation.complex env (rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitutionNondegenerate.integrals.map (·.1))
            rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitutionNondegenerate.substs Φ "x" w) rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitutionNondegenerate.result) =
          fun w => (env "n")⁻¹ * Φ "I1" (w ^ n) := by
        funext w
        simp [rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitutionNondegenerate, assignmentWithSubstitutedIntegralValues, substitutedValueAt, List.lookup, eval, FieldInterpretation.complex, hkn, ivm1]
      rw [hfun]
      apply h.congr_deriv
      simp [rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitutionNondegenerate, eval, FieldInterpretation.complex, hkm, hkn, ivm1]
      rw [hn] at hne ⊢
      rw [hmn]
      field_simp [hne]

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **3.1.2 #8.** -/
theorem rubi03_01_02Rule008XPowerOverLogOfXPowerRewriting_holds_of_laws_integer_exponents [CharZero 𝕜] (I : FieldInterpretation 𝕜) (hln : ¬ I.lnDefined 0) :
    ReductionHolds I "x" rubi03_01_02Rule008XPowerOverLogOfXPowerRewriting.conditions rubi03_01_02Rule008XPowerOverLogOfXPowerRewriting.body
      rubi03_01_02Rule008XPowerOverLogOfXPowerRewriting.result rubi03_01_02Rule008XPowerOverLogOfXPowerRewriting.integrals := by
  intro env hc t hF
  have heq := hc (.eq (.var "m") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))
    (by simp [rubi03_01_02Rule008XPowerOverLogOfXPowerRewriting])
  rcases hkm : I.toInt? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_02Rule008XPowerOverLogOfXPowerRewriting, Defined, eval, hkm] at h
  rcases hkn : I.toInt? (env "n") with _ | n
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_02Rule008XPowerOverLogOfXPowerRewriting, Defined, eval, hkn] at h
  have hmn : m = n - 1 := by
    have h := heq.2.2
    simp [eval] at h
    rw [Toolkit.eq_intCast_of_toInt hkm, Toolkit.eq_intCast_of_toInt hkn] at h
    have h' : ((m : ℤ) : 𝕜) = ((n - 1 : ℤ) : 𝕜) := by push_cast; linear_combination h
    exact_mod_cast h'
  have hw0 : ∀ w, Defined I (Function.update env "x" w) rubi03_01_02Rule008XPowerOverLogOfXPowerRewriting.body → w ≠ 0 := by
    intro w h hw
    subst hw
    simp [rubi03_01_02Rule008XPowerOverLogOfXPowerRewriting, Defined, eval, hkm, hkn] at h
    obtain ⟨hm, ⟨-, hl⟩, -⟩ := h
    have hn : n ≠ 0 := by omega
    rw [zero_zpow n hn, mul_zero] at hl
    exact hln hl
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi03_01_02Rule008XPowerOverLogOfXPowerRewriting, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h0 := hw0 w hw
    refine ⟨?_, hw.2⟩
    simp [Defined, eval, hkm, h0]
  · filter_upwards [hF] with w hw
    have h0 := hw0 w hw
    have h1 := hw.1
    simp [rubi03_01_02Rule008XPowerOverLogOfXPowerRewriting, Defined, eval, assignmentWithIntegralValues, hkm, h0, Toolkit.toInt_neg_one] at h1 ⊢
    refine ⟨fun hm hd => ?_, zpow_ne_zero m h0⟩
    simp [hd] at h1
    omega
  · simp only [rubi03_01_02Rule008XPowerOverLogOfXPowerRewriting, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hfun : (fun v => eval I (assignmentWithIntegralValues env (rubi03_01_02Rule008XPowerOverLogOfXPowerRewriting.integrals.map (·.1)) Φ "x" v)
        rubi03_01_02Rule008XPowerOverLogOfXPowerRewriting.result) =ᶠ[𝓝 t] fun v => env "d" ^ m * Φ "I1" v := by
      filter_upwards [hF] with w hw
      have h0 := hw0 w hw
      simp [rubi03_01_02Rule008XPowerOverLogOfXPowerRewriting, eval, assignmentWithIntegralValues, hkm, Toolkit.toInt_neg_one]
      rw [mul_zpow]
      field_simp [zpow_ne_zero m h0]
      try simp
    refine ((hΦ.const_mul _).congr_deriv ?_).congr_of_eventuallyEq hfun
    simp [rubi03_01_02Rule008XPowerOverLogOfXPowerRewriting, eval, hkm, Toolkit.toInt_neg_one]
    rw [mul_zpow]
    ring

theorem rubi03_01_02Rule008XPowerOverLogOfXPowerRewriting_holds_real_integer_exponents : rubi03_01_02Rule008XPowerOverLogOfXPowerRewriting.Holds .real :=
  rubi03_01_02Rule008XPowerOverLogOfXPowerRewriting_holds_of_laws_integer_exponents FieldInterpretation.real (by simp [FieldInterpretation.real])

theorem rubi03_01_02Rule008XPowerOverLogOfXPowerRewriting_holds_complex_integer_exponents : rubi03_01_02Rule008XPowerOverLogOfXPowerRewriting.Holds .complex :=
  rubi03_01_02Rule008XPowerOverLogOfXPowerRewriting_holds_of_laws_integer_exponents FieldInterpretation.complex (by simp [FieldInterpretation.complex])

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
open OSR OSR.Calculus OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **3.1.2 #5** with `d (m + 1) ≠ 0` and `p > 0`, over ℝ: integration by parts, from `x (n/x) = n`. -/
theorem rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate_holds_real_integer_exponents : rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate.conditions rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate.body
    rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate.result rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate.integrals
  intro env hc t hF
  have hm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hW1 : (env "d" * (env "m" + 1)) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int 0)) (by simp [rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hW2 : (env "m" + 1) ≠ 0 := by
    have h := hc (.ne (.app2 .add (.var "m") (.int 1)) (.int 0)) (by simp [rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hg := hc (.gt (.var "p") (.int 0)) (by simp [rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate])
  rcases hkm : intValue? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h
  rcases hkp : intValue? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkp] at h
  rcases hkn : intValue? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkp, hkn] at h
  have hm : env "m" = (k : ℝ) := (intValue?_eq_some_iff _ _).1 hkm
  have hp : env "p" = (q : ℝ) := (intValue?_eq_some_iff _ _).1 hkp
  have hn : env "n" = (j : ℝ) := (intValue?_eq_some_iff _ _).1 hkn
  have hq : 0 < q := by
    simp only [Condition.Holds, Defined, eval, FieldInterpretation.real, true_and] at hg
    rw [hp] at hg
    exact_mod_cast hg
  have hkm1 : intValue? (env "m" + 1) = some (k + 1) := (intValue?_eq_some_iff _ _).2 (by rw [hm]; push_cast; ring)
  have hkp1 : intValue? (env "p" + 1) = some (q + 1) := (intValue?_eq_some_iff _ _).2 (by rw [hp]; push_cast; ring)
  have hkp0 : intValue? (env "p" + -1 * 1) = some (q - 1) := (intValue?_eq_some_iff _ _).2 (by rw [hp]; push_cast; ring)
  have hkp0' : intValue? (env "p" + -1) = some (q - 1) := (intValue?_eq_some_iff _ _).2 (by rw [hp]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate.body →
      (k < 0 → env "d" * w ≠ 0) ∧ (j < 0 → w ≠ 0) ∧ 0 < env "c" * w ^ j ∧ (q < 0 → (env "a" + env "b" * Real.log (env "c" * w ^ j)) ≠ 0) := by
    intro w h
    simp [rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkp, hkn] at h
    first | exact ⟨fun hk => by simpa using h.1 hk, h.2.1.1, h.2.1.2, h.2.2⟩ | (trace_state; sorry)
  have ht := hD t hF.self_of_nhds
  have hW1' := hW1
  have hW2' := hW2
  simp only [ne_eq, mul_eq_zero, not_or] at hW1' hW2'
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨h1, h2, h3, h4⟩ := hD w hw
    simp [Defined, eval, FieldInterpretation.real, hkm, hkn, hkp1, hkp0, hkp0']
    first
      | exact ⟨fun hk => by simpa using h1 hk, ⟨h2, h3⟩, fun h => absurd h (by omega)⟩
      | exact ⟨fun hk => by simpa using h1 hk, ⟨h2, h3⟩, fun h => h4 (by omega)⟩
      | exact ⟨⟨⟨fun hk => by simpa using h1 (by omega), ⟨h2, h3⟩, h4⟩, hW1'⟩, hW2⟩
      | exact ⟨⟨⟨fun hk => by simpa using h1 (by omega), ⟨h2, h3⟩, fun h => h4 (by omega)⟩, hW1'⟩, hW2'⟩
  · filter_upwards [hF] with w hw
    obtain ⟨h1, h2, h3, h4⟩ := hD w hw
    simp [rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, assignmentWithIntegralValues, hkm1, hkn, hkp1, hkp, hm1]
    first
      | exact ⟨fun hk => by simpa using h1 hk, ⟨h2, h3⟩, fun h => absurd h (by omega)⟩
      | exact ⟨fun hk => by simpa using h1 hk, ⟨h2, h3⟩, fun h => h4 (by omega)⟩
      | exact ⟨⟨⟨fun hk => by simpa using h1 (by omega), ⟨h2, h3⟩, h4⟩, hW1'⟩, hW2⟩
      | exact ⟨⟨⟨fun hk => by simpa using h1 (by omega), ⟨h2, h3⟩, fun h => h4 (by omega)⟩, hW1'⟩, hW2'⟩
  · simp only [rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    obtain ⟨hdt, -, hc0, hL⟩ := ht
    set u1 := (env "d" * (env "m" + 1))⁻¹ with hu1_def
    set u2 := (env "m" + 1)⁻¹ with hu2_def
    have hU1 : env "d" * (env "m" + 1) * u1 = 1 := by rw [hu1_def]; exact mul_inv_cancel₀ hW1
    have hU2 : (env "m" + 1) * u2 = 1 := by rw [hu2_def]; exact mul_inv_cancel₀ hW2
    have hΦ' : HasDerivAt (Φ "I1") ((env "d" * t) ^ k * (env "a" + env "b" * Real.log (env "c" * t ^ j)) ^ (q - 1)) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, hkm, hkn, hkp1, hkp0, hkp0']
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate.body = (env "d" * t) ^ k * (env "a" + env "b" * Real.log (env "c" * t ^ j)) ^ q := by
      simp [rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate, eval, FieldInterpretation.real, hkm, hkp, hkn]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate.integrals.map (·.1)) Φ "x" w) rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate.result) =
        fun w => (env "d" * w) ^ (k + 1) * (env "a" + env "b" * Real.log (env "c" * w ^ j)) ^ q * u1 + -1 * env "b" * env "n" * env "p" * u2 * Φ "I1" w := by
      funext w
      simp [rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate, eval, FieldInterpretation.real, assignmentWithIntegralValues, hkm1, hkn, hkp1, hkp, hm1, hu1_def, hu2_def]
      try first | ring1 | simp
    rw [hfun, hEF]
    have hz : (env "d" * t) ≠ 0 ∨ 0 ≤ k + 1 := by
      by_cases h : k < 0
      · exact Or.inl (hdt h)
      · exact Or.inr (by omega)
    have hz0 : (env "d" * t) ≠ 0 ∨ 0 ≤ k := by
      by_cases h : k < 0
      · exact Or.inl (hdt h)
      · exact Or.inr (by omega)
    have hd1 : HasDerivAt (fun w => (env "a" + env "b" * Real.log (env "c" * w ^ j))) (env "b" * ((j : ℝ) / t)) t :=
      ((Toolkit.hasDerivAt_log_monomial _ t j hc0).const_mul _).const_add _
    have hPd : HasDerivAt (fun w => (env "d" * w) ^ (k + 1)) (((k + 1 : ℤ) : ℝ) * (env "d" * t) ^ (k + 1 - 1) * (env "d" * 1)) t :=
      HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ hz) ((hasDerivAt_id' t).const_mul (env "d"))
    have hLd := (hasDerivAt_zpow q _ (Or.inr hq.le)).comp t hd1
    refine (((hPd.mul hLd).mul_const u1).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right]
    rw [Toolkit.zpow_add_one_of _ _ hz0]
    have htX := mul_intCast_div_self_of_monomial_pos _ t j hc0
    have hLq : (env "a" + env "b" * Real.log (env "c" * t ^ j)) ^ q = (env "a" + env "b" * Real.log (env "c" * t ^ j)) ^ (q - 1) * (env "a" + env "b" * Real.log (env "c" * t ^ j)) := by
      rw [← Toolkit.zpow_add_one_of _ _ (Or.inr (by omega)), sub_add_cancel]
    rw [hLq]
    generalize (env "d" * t) ^ k = Pk
    generalize (env "a" + env "b" * Real.log (env "c" * t ^ j)) ^ (q - 1) = Lq1
    generalize (j : ℝ) / t = X at htX ⊢
    clear_value u1 u2
    simp only [hm, hp, hn] at hU1 hU2 ⊢
    push_cast
    linear_combination (Pk * Lq1 * (env "a" + env "b" * Real.log (env "c" * t ^ j)) + Pk * Lq1 * (q : ℝ) * env "b" * (j : ℝ) * u2) * hU1 +
      (-(Pk * Lq1 * (q : ℝ) * env "b" * (j : ℝ) * env "d" * u1)) * hU2 + (Pk * Lq1 * (q : ℝ) * env "b" * env "d" * u1) * htX

/-- **3.1.2 #6** with `b d n (p + 1) ≠ 0` and `p < -1`, over ℝ: integration by parts, from `x (n/x) = n`. -/
theorem rubi03_01_02Rule006XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate_holds_real_integer_exponents : rubi03_01_02Rule006XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi03_01_02Rule006XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate.conditions rubi03_01_02Rule006XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate.body
    rubi03_01_02Rule006XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate.result rubi03_01_02Rule006XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate.integrals
  intro env hc t hF
  have hm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hW1 : (env "b" * env "d" * env "n" * (env "p" + 1)) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0)) (by simp [rubi03_01_02Rule006XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hW2 : (env "b" * env "n" * (env "p" + 1)) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0)) (by simp [rubi03_01_02Rule006XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hg := hc (.gt (.int (-1)) (.var "p")) (by simp [rubi03_01_02Rule006XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate])
  rcases hkm : intValue? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_02Rule006XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h
  rcases hkp : intValue? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_02Rule006XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkp] at h
  rcases hkn : intValue? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_02Rule006XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkp, hkn] at h
  have hm : env "m" = (k : ℝ) := (intValue?_eq_some_iff _ _).1 hkm
  have hp : env "p" = (q : ℝ) := (intValue?_eq_some_iff _ _).1 hkp
  have hn : env "n" = (j : ℝ) := (intValue?_eq_some_iff _ _).1 hkn
  have hq : q < -1 := by
    simp only [Condition.Holds, Defined, eval, FieldInterpretation.real, true_and] at hg
    rw [hp] at hg
    exact_mod_cast hg
  have hkm1 : intValue? (env "m" + 1) = some (k + 1) := (intValue?_eq_some_iff _ _).2 (by rw [hm]; push_cast; ring)
  have hkp1 : intValue? (env "p" + 1) = some (q + 1) := (intValue?_eq_some_iff _ _).2 (by rw [hp]; push_cast; ring)
  have hkp0 : intValue? (env "p" + -1 * 1) = some (q - 1) := (intValue?_eq_some_iff _ _).2 (by rw [hp]; push_cast; ring)
  have hkp0' : intValue? (env "p" + -1) = some (q - 1) := (intValue?_eq_some_iff _ _).2 (by rw [hp]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi03_01_02Rule006XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate.body →
      (k < 0 → env "d" * w ≠ 0) ∧ (j < 0 → w ≠ 0) ∧ 0 < env "c" * w ^ j ∧ (q < 0 → (env "a" + env "b" * Real.log (env "c" * w ^ j)) ≠ 0) := by
    intro w h
    simp [rubi03_01_02Rule006XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkp, hkn] at h
    first | exact ⟨fun hk => by simpa using h.1 hk, h.2.1.1, h.2.1.2, h.2.2⟩ | (trace_state; sorry)
  have ht := hD t hF.self_of_nhds
  have hW1' := hW1
  have hW2' := hW2
  simp only [ne_eq, mul_eq_zero, not_or] at hW1' hW2'
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi03_01_02Rule006XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨h1, h2, h3, h4⟩ := hD w hw
    simp [Defined, eval, FieldInterpretation.real, hkm, hkn, hkp1, hkp0, hkp0']
    first
      | exact ⟨fun hk => by simpa using h1 hk, ⟨h2, h3⟩, fun h => absurd h (by omega)⟩
      | exact ⟨fun hk => by simpa using h1 hk, ⟨h2, h3⟩, fun h => h4 (by omega)⟩
      | exact ⟨⟨⟨fun hk => by simpa using h1 (by omega), ⟨h2, h3⟩, h4⟩, hW1'⟩, hW2⟩
      | exact ⟨⟨⟨fun hk => by simpa using h1 (by omega), ⟨h2, h3⟩, fun h => h4 (by omega)⟩, hW1'⟩, hW2'⟩
  · filter_upwards [hF] with w hw
    obtain ⟨h1, h2, h3, h4⟩ := hD w hw
    simp [rubi03_01_02Rule006XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, assignmentWithIntegralValues, hkm1, hkn, hkp1, hkp, hm1]
    first
      | exact ⟨fun hk => by simpa using h1 hk, ⟨h2, h3⟩, fun h => absurd h (by omega)⟩
      | exact ⟨fun hk => by simpa using h1 hk, ⟨h2, h3⟩, fun h => h4 (by omega)⟩
      | exact ⟨⟨⟨fun hk => by simpa using h1 (by omega), ⟨h2, h3⟩, h4⟩, hW1'⟩, hW2⟩
      | exact ⟨⟨⟨fun hk => by simpa using h1 (by omega), ⟨h2, h3⟩, fun h => h4 (by omega)⟩, hW1'⟩, hW2'⟩
  · simp only [rubi03_01_02Rule006XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    obtain ⟨hdt, -, hc0, hL⟩ := ht
    set u1 := (env "b" * env "d" * env "n" * (env "p" + 1))⁻¹ with hu1_def
    set u2 := (env "b" * env "n" * (env "p" + 1))⁻¹ with hu2_def
    have hU1 : env "b" * env "d" * env "n" * (env "p" + 1) * u1 = 1 := by rw [hu1_def]; exact mul_inv_cancel₀ hW1
    have hU2 : env "b" * env "n" * (env "p" + 1) * u2 = 1 := by rw [hu2_def]; exact mul_inv_cancel₀ hW2
    have hΦ' : HasDerivAt (Φ "I1") ((env "d" * t) ^ k * (env "a" + env "b" * Real.log (env "c" * t ^ j)) ^ (q + 1)) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, hkm, hkn, hkp1, hkp0, hkp0']
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi03_01_02Rule006XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate.body = (env "d" * t) ^ k * (env "a" + env "b" * Real.log (env "c" * t ^ j)) ^ q := by
      simp [rubi03_01_02Rule006XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate, eval, FieldInterpretation.real, hkm, hkp, hkn]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi03_01_02Rule006XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate.integrals.map (·.1)) Φ "x" w) rubi03_01_02Rule006XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate.result) =
        fun w => (env "d" * w) ^ (k + 1) * (env "a" + env "b" * Real.log (env "c" * w ^ j)) ^ (q + 1) * u1 + -1 * (env "m" + 1) * u2 * Φ "I1" w := by
      funext w
      simp [rubi03_01_02Rule006XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate, eval, FieldInterpretation.real, assignmentWithIntegralValues, hkm1, hkn, hkp1, hkp, hm1, hu1_def, hu2_def]
      try first | ring1 | simp
    rw [hfun, hEF]
    have hz : (env "d" * t) ≠ 0 ∨ 0 ≤ k + 1 := by
      by_cases h : k < 0
      · exact Or.inl (hdt h)
      · exact Or.inr (by omega)
    have hz0 : (env "d" * t) ≠ 0 ∨ 0 ≤ k := by
      by_cases h : k < 0
      · exact Or.inl (hdt h)
      · exact Or.inr (by omega)
    have hd1 : HasDerivAt (fun w => (env "a" + env "b" * Real.log (env "c" * w ^ j))) (env "b" * ((j : ℝ) / t)) t :=
      ((Toolkit.hasDerivAt_log_monomial _ t j hc0).const_mul _).const_add _
    have hPd : HasDerivAt (fun w => (env "d" * w) ^ (k + 1)) (((k + 1 : ℤ) : ℝ) * (env "d" * t) ^ (k + 1 - 1) * (env "d" * 1)) t :=
      HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ hz) ((hasDerivAt_id' t).const_mul (env "d"))
    have hLd := (hasDerivAt_zpow (q + 1) _ (Or.inl (hL (by omega)))).comp t hd1
    refine (((hPd.mul hLd).mul_const u1).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right]
    rw [Toolkit.zpow_add_one_of _ _ hz0]
    have htX := mul_intCast_div_self_of_monomial_pos _ t j hc0
    generalize (env "d" * t) ^ k = Pk
    generalize (env "a" + env "b" * Real.log (env "c" * t ^ j)) ^ q = Y
    generalize (env "a" + env "b" * Real.log (env "c" * t ^ j)) ^ (q + 1) = Lq1
    generalize (j : ℝ) / t = X at htX ⊢
    clear_value u1 u2
    simp only [hm, hp, hn] at hU1 hU2 ⊢
    push_cast
    linear_combination (Pk * Y + Pk * Lq1 * ((k : ℝ) + 1) * u2) * hU1 +
      (-(Pk * Lq1 * ((k : ℝ) + 1) * env "d" * u1)) * hU2 + (Pk * Y * ((q : ℝ) + 1) * env "b" * env "d" * u1) * htX

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **3.1.2 #3** with `d (m + 1) ≠ 0` and `a (m + 1) = b n`, over ℝ: the derivative of
`b (d x)^(m+1) log (c xⁿ) / (d (m + 1))` is `(d x)^m (b log (c xⁿ) + b n/(m + 1))`. -/
theorem rubi03_01_02Rule003XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate_holds_real_integer_exponents : rubi03_01_02Rule003XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate.Holds .real := by
  show AntiderivativeHoldsUnderConditions FieldInterpretation.real "x" rubi03_01_02Rule003XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate.conditions rubi03_01_02Rule003XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate.body rubi03_01_02Rule003XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate.result
  intro env hc t hF
  have hm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hW : env "d" * (env "m" + 1) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int 0)) (by simp [rubi03_01_02Rule003XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hrel : env "a" * (env "m" + 1) + -1 * env "b" * env "n" = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "a") (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "n"))) (.int 0)) (by simp [rubi03_01_02Rule003XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate])
    simp [Condition.Holds, Defined, eval] at h
    linear_combination h
  rcases hkm : intValue? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_02Rule003XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h
  rcases hkn : intValue? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_02Rule003XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkn] at h
  have h_m : env "m" = (k : ℝ) := (intValue?_eq_some_iff _ _).1 hkm
  have h_n : env "n" = (j : ℝ) := (intValue?_eq_some_iff _ _).1 hkn
  have e1 : intValue? (env "m" + 1) = some (k + 1) := (intValue?_eq_some_iff _ _).2 (by rw [h_m]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi03_01_02Rule003XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate.body →
      (k < 0 → ¬env "d" = 0 ∧ ¬w = 0) ∧ (j < 0 → ¬w = 0) ∧ 0 < env "c" * w ^ j := by
    intro w h
    simpa [rubi03_01_02Rule003XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkn] using h
  have hW' := hW
  simp only [ne_eq, mul_eq_zero, not_or] at hW'
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    obtain ⟨h1, h2, h3⟩ := hD w hw
    simp [rubi03_01_02Rule003XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate, Defined, eval, FieldInterpretation.real, e1, hkn, hm1]
    first
      | exact ⟨⟨fun h => h1 (by omega), h2, h3⟩, hW'⟩
      | exact ⟨⟨⟨fun h => h1 (by omega), h2, h3⟩, hW'⟩, hW'⟩
      | (trace_state; sorry)
  · obtain ⟨hk0, -, hc0⟩ := hD t hF.self_of_nhds
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi03_01_02Rule003XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate.body =
        (env "d" * t) ^ k * (env "a" + env "b" * Real.log (env "c" * t ^ j)) := by
      simp [rubi03_01_02Rule003XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate, eval, FieldInterpretation.real, hkm, hkn]
    set u := (env "d" * (env "m" + 1))⁻¹ with hu_def
    have hU : env "d" * (env "m" + 1) * u = 1 := by rw [hu_def]; exact mul_inv_cancel₀ hW
    have hfun : (fun w => eval FieldInterpretation.real (Function.update env "x" w) rubi03_01_02Rule003XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate.result) =
        fun w => env "b" * (env "d" * w) ^ (k + 1) * Real.log (env "c" * w ^ j) * u := by
      funext w
      simp [rubi03_01_02Rule003XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate, eval, FieldInterpretation.real, e1, hkn, hm1, hu_def]
    rw [hfun, hEF]
    have hz : env "d" * t ≠ 0 ∨ 0 ≤ k + 1 := by
      by_cases h : k < 0
      · exact Or.inl (mul_ne_zero (hk0 h).1 (hk0 h).2)
      · exact Or.inr (by omega)
    have hz0 : env "d" * t ≠ 0 ∨ 0 ≤ k := by
      by_cases h : k < 0
      · exact Or.inl (mul_ne_zero (hk0 h).1 (hk0 h).2)
      · exact Or.inr (by omega)
    have hlog : HasDerivAt (fun w => Real.log (env "c" * w ^ j)) ((j : ℝ) / t) t :=
      Toolkit.hasDerivAt_log_monomial _ t j hc0
    have hP : HasDerivAt (fun w => (env "d" * w) ^ (k + 1)) (((k + 1 : ℤ) : ℝ) * (env "d" * t) ^ (k + 1 - 1) * (env "d" * 1)) t :=
      HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ hz) ((hasDerivAt_id' t).const_mul (env "d"))
    refine ((((hP.const_mul (env "b")).mul hlog).mul_const u)).congr_deriv ?_
    simp only [add_sub_cancel_right]
    rw [Toolkit.zpow_add_one_of _ _ hz0]
    have htX := mul_intCast_div_self_of_monomial_pos _ t j hc0
    generalize (env "d" * t) ^ k = P
    generalize Real.log (env "c" * t ^ j) = Lg
    generalize (j : ℝ) / t = X at htX ⊢
    clear_value u
    simp only [h_m, h_n] at hU hrel ⊢
    push_cast
    linear_combination P * ((env "b" * Lg + env "a") * hU + (env "b" * env "d" * u) * htX - (u * env "d") * hrel)

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

theorem rubi03_01_02Rule001LinearInLogOfXPowerOverXClosedFormNondegenerate_holds_real_integer_exponents : rubi03_01_02Rule001LinearInLogOfXPowerOverXClosedFormNondegenerate.Holds .real := by
  show AntiderivativeHoldsUnderConditions FieldInterpretation.real "x" rubi03_01_02Rule001LinearInLogOfXPowerOverXClosedFormNondegenerate.conditions rubi03_01_02Rule001LinearInLogOfXPowerOverXClosedFormNondegenerate.body rubi03_01_02Rule001LinearInLogOfXPowerOverXClosedFormNondegenerate.result
  intro env hc t hF
  have hm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have h2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hN0 := hc (.ne (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "n")) (.int 0)) (by simp [rubi03_01_02Rule001LinearInLogOfXPowerOverXClosedFormNondegenerate])
  simp [Condition.Holds, Defined, eval, FieldInterpretation.real, h2] at hN0
  rcases hk_n : intValue? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_02Rule001LinearInLogOfXPowerOverXClosedFormNondegenerate, Defined, eval, FieldInterpretation.real, hm1, hk_n] at h
  have h_n : env "n" = (j : ℝ) := (intValue?_eq_some_iff _ _).1 hk_n
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    simp [rubi03_01_02Rule001LinearInLogOfXPowerOverXClosedFormNondegenerate, Defined, eval, FieldInterpretation.real, hk_n, hm1] at hw
    simp [rubi03_01_02Rule001LinearInLogOfXPowerOverXClosedFormNondegenerate, Defined, eval, FieldInterpretation.real, hk_n, h2, hm1, hN0]
    first | exact hw.1 | exact hw.1.2 | tauto | (trace_state; sorry)
  · have hw := hF.self_of_nhds
    simp [rubi03_01_02Rule001LinearInLogOfXPowerOverXClosedFormNondegenerate, Defined, eval, FieldInterpretation.real, hk_n, hm1] at hw
    have hpos : 0 < env "c" * t ^ j := by first | exact hw.1 | exact hw.1.2 | tauto
    have ht0 : t ≠ 0 := by first | exact hw.2 | tauto
    have hL := Toolkit.hasDerivAt_log_monomial _ t j hpos
    have hfun : (fun w => eval FieldInterpretation.real (Function.update env "x" w) rubi03_01_02Rule001LinearInLogOfXPowerOverXClosedFormNondegenerate.result) =
        fun w => (env "a" + env "b" * Real.log (env "c" * w ^ j)) ^ 2 * (2 * env "b" * env "n")⁻¹ := by
      funext w
      simp [rubi03_01_02Rule001LinearInLogOfXPowerOverXClosedFormNondegenerate, eval, FieldInterpretation.real, hk_n, h2, hm1]
    rw [hfun]
    refine ((((hL.const_mul (env "b")).const_add (env "a")).pow 2).mul_const _).congr_deriv ?_
    simp [rubi03_01_02Rule001LinearInLogOfXPowerOverXClosedFormNondegenerate, eval, FieldInterpretation.real, hk_n, hm1]
    simp only [h_n] at *
    obtain ⟨hb, hj⟩ := hN0
    have hb' : env "b" * (env "b")⁻¹ = 1 := mul_inv_cancel₀ hb
    have hj' : (j : ℝ) * (j : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hj
    have ht' : t * t⁻¹ = 1 := mul_inv_cancel₀ ht0
    rw [div_eq_mul_inv]
    generalize env "a" + env "b" * Real.log (env "c" * t ^ j) = A
    linear_combination (A * t⁻¹) * ((j : ℝ) * (j : ℝ)⁻¹) * hb' + (A * t⁻¹) * hj'

theorem rubi03_01_02Rule004XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate_holds_real_integer_exponents : rubi03_01_02Rule004XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate.Holds .real := by
  show AntiderivativeHoldsUnderConditions FieldInterpretation.real "x" rubi03_01_02Rule004XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate.conditions rubi03_01_02Rule004XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate.body rubi03_01_02Rule004XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate.result
  intro env hc t hF
  have hm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have h2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hN0 := hc (.ne (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int 0)) (by simp [rubi03_01_02Rule004XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate])
  simp [Condition.Holds, Defined, eval, FieldInterpretation.real, h2] at hN0
  have hN1 := hc (.ne (.app2 .mul (.var "d") (.pow (.app2 .add (.var "m") (.int 1)) (.int 2))) (.int 0)) (by simp [rubi03_01_02Rule004XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate])
  simp [Condition.Holds, Defined, eval, FieldInterpretation.real, h2] at hN1
  rcases hk_m : intValue? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_02Rule004XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate, Defined, eval, FieldInterpretation.real, hm1, hk_m] at h
  have h_m : env "m" = (k : ℝ) := (intValue?_eq_some_iff _ _).1 hk_m
  rcases hk_n : intValue? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_02Rule004XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate, Defined, eval, FieldInterpretation.real, hm1, hk_m, hk_n] at h
  have h_n : env "n" = (j : ℝ) := (intValue?_eq_some_iff _ _).1 hk_n
  have e1 : intValue? (env "m" + 1) = some (k + 1) := (intValue?_eq_some_iff _ _).2 (by rw [h_m]; push_cast; ring)
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    simp [rubi03_01_02Rule004XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate, Defined, eval, FieldInterpretation.real, hk_m, hk_n, hm1] at hw
    simp [rubi03_01_02Rule004XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate, Defined, eval, FieldInterpretation.real, hk_n, e1, h2, hm1, hN0, hN1]
    first | exact ⟨⟨⟨fun h => (hw.1 (by omega)).2, hw.2.1, hw.2.2⟩, fun h => (hw.1 (by omega)).2⟩⟩ | exact ⟨⟨fun h => (hw.1 (by omega)).2, hw.2.1, hw.2.2⟩, fun h => (hw.1 (by omega)).2⟩ | (trace_state; sorry)
  · have hw := hF.self_of_nhds
    simp [rubi03_01_02Rule004XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate, Defined, eval, FieldInterpretation.real, hk_m, hk_n, hm1] at hw
    have hpos : 0 < env "c" * t ^ j := by first | exact hw.2.2 | exact hw.2 | tauto
    have hY0 : env "d" * t ≠ 0 ∨ 0 ≤ k := by
      by_cases h : k < 0
      · left
        have h' := hw.1 h
        first | exact h' | exact mul_ne_zero h'.1 h'.2 | tauto
      · right; omega
    have hY1 : env "d" * t ≠ 0 ∨ 0 ≤ k + 1 := by
      rcases hY0 with h | h
      · exact Or.inl h
      · exact Or.inr (by omega)
    have hL := Toolkit.hasDerivAt_log_monomial _ t j hpos
    have hZ := Toolkit.mul_intCast_div_self_of_monomial_pos _ t j hpos
    set W1 := (env "d" * (env "m" + 1))⁻¹ with hW1_def
    set W2 := (env "d" * (env "m" + 1) ^ 2)⁻¹ with hW2_def
    have hU1 : env "d" * (env "m" + 1) * W1 = 1 := by rw [hW1_def]; exact mul_inv_cancel₀ (by simpa using hN0)
    have hU2 : env "d" * (env "m" + 1) ^ 2 * W2 = 1 := by rw [hW2_def]; exact mul_inv_cancel₀ (by simpa using hN1)
    have hfun : (fun w => eval FieldInterpretation.real (Function.update env "x" w) rubi03_01_02Rule004XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate.result) =
        fun w => (env "d" * w) ^ (k + 1) * (env "a" + env "b" * Real.log (env "c" * w ^ j)) * W1 +
          -1 * env "b" * env "n" * (env "d" * w) ^ (k + 1) * W2 := by
      funext w
      simp [rubi03_01_02Rule004XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate, eval, FieldInterpretation.real, hk_n, e1, h2, hm1, hW1_def, hW2_def, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
      try first | ring1 | simp
    rw [hfun]
    have hY := HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ hY1) ((hasDerivAt_id' t).const_mul (env "d"))
    have hA := (hL.const_mul (env "b")).const_add (env "a")
    refine (((hY.mul hA).mul_const W1).add ((hY.const_mul (-1 * env "b" * env "n")).mul_const W2)).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi03_01_02Rule004XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate.body =
        (env "d" * t) ^ k * (env "a" + env "b" * Real.log (env "c" * t ^ j)) := by
      simp [rubi03_01_02Rule004XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate, eval, FieldInterpretation.real, hk_m, hk_n]
    rw [hEF, Toolkit.real_zpow_succ_of _ _ hY0]
    generalize (j : ℝ) / t = Z at hZ ⊢
    generalize (env "d" * t) ^ k = Em
    generalize Real.log (env "c" * t ^ j) = L
    clear_value W1 W2
    simp only [h_m, h_n] at hU1 hU2 ⊢
    push_cast
    linear_combination (Em * W1 * env "b" * env "d") * hZ +
      (Em * (L * env "b" + env "a") + Em * env "b" * env "d" * (j : ℝ) * ((k : ℝ) + 1) * W2) * hU1 +
      (-Em * env "b" * env "d" * (j : ℝ) * W1) * hU2

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 3.1.2 #5: lowering `p` by 1. -/
theorem rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (lc : LogDerivativeLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate.conditions
      rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate.body rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate.result
      rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env
    "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, ⟨hbb, hbc⟩, hbd⟩ := hF
  obtain ⟨hn1, ho1, hn2, hn3⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := lc.ln_ne _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.ln (c * P.pow x n)) (p + (-1)) :=
    hbd.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => d * v) hd2.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => a + b * I.ln (c * P.pow v n)) hbd.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => c * P.pow v n) (lc.ln _ hbc.self_of_nhds)
    ((K.hasDerivAt_comp_div (f := fun v => v) hbb.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).const_mul _).const_add _))).mul_const _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.ln (c * P.pow t n)) (p + (-1)) = P.pow (a + b * I.ln (c * P.pow t n))
    p / (a + b * I.ln (c * P.pow t n)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbd0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbd0)).symm
  have hp2 : P.pow (d * t) (m + 1) = P.pow (d * t) m * (d * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hbd hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * I.ln (c * P.pow t n)) (p + (-1)) = W1 at *
  generalize P.pow (a + b * I.ln (c * P.pow t n)) p = W2 at *
  generalize P.pow (d * t) (m + 1) = W3 at *
  generalize I.ln (c * P.pow t n) = ln1 at *
  generalize P.pow (d * t) m = W4 at *
  generalize P.pow t n = W5 at *
  have hba_d : d ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz4 : a + b * ln1 = z4 at *
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz4
  grind

theorem rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate_holds_real : rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate.HoldsForAllExponents .real :=
  rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real LogDerivativeLaws.real StrictOrderLaws.real

/-- 3.1.2 #6: raising `p` by 1. -/
theorem rubi03_01_02Rule006XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (lc : LogDerivativeLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi03_01_02Rule006XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate.conditions
      rubi03_01_02Rule006XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate.body rubi03_01_02Rule006XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate.result
      rubi03_01_02Rule006XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi03_01_02Rule006XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env
    "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, ⟨hbb, hbc⟩, hbd⟩ := hF
  obtain ⟨hn1, hl1, ⟨⟨⟨hn2, hn3⟩, hn4⟩, hn5⟩, ⟨hn6, hn7⟩, hn8⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := lc.ln_ne _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.ln (c * P.pow x n)) (p + 1) :=
    hbd.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => d * v) hd2.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => a + b * I.ln (c * P.pow v n)) hd1.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => c * P.pow v n) (lc.ln _ hbc.self_of_nhds)
    ((K.hasDerivAt_comp_div (f := fun v => v) hbb.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).const_mul _).const_add _))).mul_const _).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.ln (c * P.pow t n)) (p + 1) = P.pow (a + b * I.ln (c * P.pow t n)) p
    * (a + b * I.ln (c * P.pow t n)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbd0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (d * t) (m + 1) = P.pow (d * t) m * (d * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hbd hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * I.ln (c * P.pow t n)) (p + 1) = W1 at *
  generalize P.pow (a + b * I.ln (c * P.pow t n)) p = W2 at *
  generalize P.pow (d * t) (m + 1) = W3 at *
  generalize I.ln (c * P.pow t n) = ln1 at *
  generalize P.pow (d * t) m = W4 at *
  generalize P.pow t n = W5 at *
  have hba_d : d ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz4 : a + b * ln1 = z4 at *
  generalize hw1 : p + 1 = w1 at *
  field_simp
  subst hw1 hz4
  grind

theorem rubi03_01_02Rule006XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate_holds_real : rubi03_01_02Rule006XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate.HoldsForAllExponents .real :=
  rubi03_01_02Rule006XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real LogDerivativeLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

/-- 3.1.2 #3: closed form. -/
theorem rubi03_01_02Rule003XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (lc : LogDerivativeLaws I) :
    AntiderivativeHoldsForAllExponents I P "x" rubi03_01_02Rule003XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate.conditions
      rubi03_01_02Rule003XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate.body rubi03_01_02Rule003XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate.result := by
  intro env hcs t hF
  simp [rubi03_01_02Rule003XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨hn1, he1, hn2, hn3⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := lc.ln_ne _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, ?_⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => d * v) hd1.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    (hasDerivAt_fun_comp (f := fun v => c * P.pow v n) (lc.ln _ hbc.self_of_nhds)
    ((K.hasDerivAt_comp_div (f := fun v => v) hbb.self_of_nhds (hasDerivAt_id' t)).const_mul
    _))).mul_const _).congr_deriv ?_
  have hp1 : P.pow (d * t) (m + 1) = P.pow (d * t) m * (d * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbc hd1 hp1
  generalize P.pow (d * t) (m + 1) = W1 at *
  generalize I.ln (c * P.pow t n) = ln1 at *
  generalize P.pow (d * t) m = W2 at *
  generalize P.pow t n = W3 at *
  have hba_d : d ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1
  grind

theorem rubi03_01_02Rule003XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate_holds_real : rubi03_01_02Rule003XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate.HoldsForAllExponents .real :=
  rubi03_01_02Rule003XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real LogDerivativeLaws.real

/-- 3.1.2 #2: rewriting as another integral. -/
theorem rubi03_01_02Rule002PowerOfLinearInLogOfXPowerOverXSubstitutionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (lc : LogDerivativeLaws I) :
    SubstitutionHoldsForAllExponents I P "x" rubi03_01_02Rule002PowerOfLinearInLogOfXPowerOverXSubstitutionNondegenerate.conditions
      rubi03_01_02Rule002PowerOfLinearInLogOfXPowerOverXSubstitutionNondegenerate.body rubi03_01_02Rule002PowerOfLinearInLogOfXPowerOverXSubstitutionNondegenerate.result
      rubi03_01_02Rule002PowerOfLinearInLogOfXPowerOverXSubstitutionNondegenerate.integrals rubi03_01_02Rule002PowerOfLinearInLogOfXPowerOverXSubstitutionNondegenerate.substs := by
  intro env hcs t hF
  simp [rubi03_01_02Rule002PowerOfLinearInLogOfXPowerOverXSubstitutionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨⟨hba, hbb⟩, hbc⟩, hbd⟩ := hF
  obtain ⟨hn1, hn2⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := lc.ln_ne _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbd.self_of_nhds
  have hu1 : ∀ᶠ x in 𝓝 (a + b * I.ln (c * P.pow t n)), P.powDefined x p :=
    K.defined_nhds _ _ hbc.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((hasDerivAt_fun_comp (f := fun v => a + b * I.ln (c * P.pow v n)) h1
    (((hasDerivAt_fun_comp (f := fun v => c * P.pow v n) (lc.ln _ hbb.self_of_nhds)
    ((K.hasDerivAt_comp_div (f := fun v => v) hba.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).const_mul _).const_add _)).const_mul _).congr_deriv ?_
  clear hu1 hba hbb hbc hbd h1
  generalize P.pow (a + b * I.ln (c * P.pow t n)) p = W1 at *
  generalize I.ln (c * P.pow t n) = ln1 at *
  generalize P.pow t n = W2 at *
  generalize hz3 : a + b * ln1 = z3 at *
  field_simp
  subst hz3
  grind

theorem rubi03_01_02Rule002PowerOfLinearInLogOfXPowerOverXSubstitutionNondegenerate_holds_real : rubi03_01_02Rule002PowerOfLinearInLogOfXPowerOverXSubstitutionNondegenerate.HoldsForAllExponents .real :=
  rubi03_01_02Rule002PowerOfLinearInLogOfXPowerOverXSubstitutionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real LogDerivativeLaws.real

omit [CharZero 𝕜] in
/-- 3.1.2 #7: rewriting as another integral. -/
theorem rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitutionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (lc : LogDerivativeLaws I) :
    SubstitutionHoldsForAllExponents I P "x" rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitutionNondegenerate.conditions
      rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitutionNondegenerate.body rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitutionNondegenerate.result
      rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitutionNondegenerate.integrals rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitutionNondegenerate.substs := by
  intro env hcs t hF
  simp [rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitutionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers] at hcs hF ⊢
  generalize env "c" = c, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, ⟨hbb, hbc⟩, hbd⟩ := hF
  obtain ⟨he1, hn1⟩ := hcs
  subst he1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := lc.ln_ne _ hbc.self_of_nhds
  have hbd0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbd.self_of_nhds
  have hu1 : ∀ᶠ x in 𝓝 (P.pow t n), I.lnDefined (c * x) :=
    ((hasDerivAt_id' (P.pow t n)).const_mul _).continuousAt.eventually
      (lc.nhds _ hbc.self_of_nhds)
  have hu2 : ∀ᶠ x in 𝓝 (P.pow t n), ¬I.ln (c * x) = 0 ∨ P.powDefined (I.ln (c * x)) (-1) :=
    Filter.Eventually.mono ((hasDerivAt_fun_comp (f := fun x => c * x) (lc.ln _ hbc.self_of_nhds)
      ((hasDerivAt_id' (P.pow t n)).const_mul _)).continuousAt.eventually_ne hbd0) fun _ hw =>
      Or.inl hw
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((hasDerivAt_fun_comp (f := fun v => P.pow v n) h1 (K.hasDerivAt_comp_div (f := fun v => v)
    hbb.self_of_nhds (hasDerivAt_id' t))).const_mul _).congr_deriv ?_
  have hp1 : P.pow t (n + (-1)) = P.pow t n / t ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbb0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  simp only [hp1]
  clear hu1 hu2 hba hbb hbc hbd h1 hp1
  generalize I.ln (c * P.pow t n) = ln1 at *
  generalize P.pow t (n + (-1)) = W1 at *
  generalize P.pow t n = W2 at *
  field_simp

theorem rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitutionNondegenerate_holds_real : rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitutionNondegenerate.HoldsForAllExponents .real :=
  rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitutionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real LogDerivativeLaws.real

/-- 3.1.2 #10: raising `p` by 1. -/
theorem rubi03_01_02Rule010XPowerTimesPowerOfLinearInLogOfXPowerSubstitutionRaisingExponent_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_01_02Rule010XPowerTimesPowerOfLinearInLogOfXPowerSubstitutionRaisingExponent.conditions
      rubi03_01_02Rule010XPowerTimesPowerOfLinearInLogOfXPowerSubstitutionRaisingExponent.body rubi03_01_02Rule010XPowerTimesPowerOfLinearInLogOfXPowerSubstitutionRaisingExponent.result
      rubi03_01_02Rule010XPowerTimesPowerOfLinearInLogOfXPowerSubstitutionRaisingExponent.integrals := by
  intro env hcs t hF
  simp [rubi03_01_02Rule010XPowerTimesPowerOfLinearInLogOfXPowerSubstitutionRaisingExponent, Toolkit.logarithmPowerRaisingCoefficient, Toolkit.logarithmPowerRaisingBoundaryTerm, Toolkit.dxPowerMTimesLogarithmTermPowerPPlusOne, Toolkit.bTimesNTimesPPlusOne,
    Toolkit.dxPowerMTimesPowerOfLogarithmTerm, Toolkit.aPlusBTimesLogarithmOfCTimesPowerN, Toolkit.exponentPlusOne, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues]
    at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env
    "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, ⟨hbb, hbc⟩, hbd⟩ := hF
  obtain ⟨⟨hn1, hn2⟩, hn3⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := lc.ln_ne _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.ln (c * P.pow x n)) (p + 1) :=
    hbd.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((hasDerivAt_id' t).fun_mul ((K.hasDerivAt_comp_div (f := fun v => d * v) hba.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => a + b * I.ln (c * P.pow v n)) hd1.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => c * P.pow v n) (lc.ln _ hbc.self_of_nhds)
    ((K.hasDerivAt_comp_div (f := fun v => v) hbb.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).const_mul _).const_add _)))).mul_const _).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.ln (c * P.pow t n)) (p + 1) = P.pow (a + b * I.ln (c * P.pow t n)) p
    * (a + b * I.ln (c * P.pow t n)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbd0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbc hbd hd1 h1 hp1
  generalize P.pow (a + b * I.ln (c * P.pow t n)) (p + 1) = W1 at *
  generalize P.pow (a + b * I.ln (c * P.pow t n)) p = W2 at *
  generalize I.ln (c * P.pow t n) = ln1 at *
  generalize P.pow (d * t) m = W3 at *
  generalize P.pow t n = W4 at *
  have hba_d : d ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz4 : a + b * ln1 = z4 at *
  generalize hw1 : p + 1 = w1 at *
  field_simp
  subst hw1 hz4
  grind

theorem rubi03_01_02Rule010XPowerTimesPowerOfLinearInLogOfXPowerSubstitutionRaisingExponent_holds_real : rubi03_01_02Rule010XPowerTimesPowerOfLinearInLogOfXPowerSubstitutionRaisingExponent.HoldsForAllExponents .real :=
  rubi03_01_02Rule010XPowerTimesPowerOfLinearInLogOfXPowerSubstitutionRaisingExponent_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real LogDerivativeLaws.real

/-- 3.1.2 #11, the form with a power weight, fails at `c = d = -1`, `n = q = 1`, `m = 1/2`, `a = p
  = 1`,
`b = 0` and `x = -1`: the integrand contains `(-x) ^ (1/2)`, the new integral `x ^ (1/2)`. -/
theorem rubi03_01_02Rule011XPowerTimesPowerOfLinearInLogOfXPowerRewritingSplitNumerator_not_holds_real : ¬rubi03_01_02Rule011XPowerTimesPowerOfLinearInLogOfXPowerRewritingSplitNumerator.HoldsForAllExponents .real := by
  intro h
  let env : String → ℝ := fun s => if s = "c" ∨ s = "d" then -1 else if s = "m" then 2⁻¹ else
    if s = "b" then 0 else 1
  have hcs : ∀ c ∈ rubi03_01_02Rule011XPowerTimesPowerOfLinearInLogOfXPowerRewritingSplitNumerator.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real env c := by
    simp [rubi03_01_02Rule011XPowerTimesPowerOfLinearInLogOfXPowerRewritingSplitNumerator]
  have hx0 : ∀ᶠ x in 𝓝 (-1 : ℝ), x ≠ 0 := isOpen_ne.mem_nhds (by norm_num)
  have hx1 : ∀ᶠ x in 𝓝 (-1 : ℝ), 0 < -x :=
    (isOpen_lt continuous_const continuous_neg).mem_nhds (by norm_num)
  have hF : ∀ᶠ v in 𝓝 (-1 : ℝ), DefinedWithPowers FieldInterpretation.real PowerExtension.real
      (Function.update env "x" v) rubi03_01_02Rule011XPowerTimesPowerOfLinearInLogOfXPowerRewritingSplitNumerator.body := by
    filter_upwards [hx0, hx1] with x h0 h1
    have e1 : PowerExtension.real.pow x 1 = x := PowerDerivativeLaws.real.pow_one x
    have d1 := PowerDerivativeLaws.real.defined_one h0
    have d2 : PowerExtension.real.powDefined (-x) 2⁻¹ := Or.inl h1
    have d3 := PowerDerivativeLaws.real.defined_one (one_ne_zero (α := ℝ))
    have d4 : FieldInterpretation.real.lnDefined (-x) := h1
    simp [rubi03_01_02Rule011XPowerTimesPowerOfLinearInLogOfXPowerRewritingSplitNumerator, Toolkit.powerPOfAPlusBTimesLogarithmOfCTimesPowerN, Toolkit.aPlusBTimesLogarithmOfCTimesPowerN, DefinedWithPowers, evalWithPowers, env,
      Function.update, e1]
    exact ⟨⟨d1, d2⟩, ⟨d1, d4⟩, d3⟩
  have hI := ((h env hcs (-1) hF).1 _ List.mem_cons_self).self_of_nhds
  simp [rubi03_01_02Rule011XPowerTimesPowerOfLinearInLogOfXPowerRewritingSplitNumerator, Toolkit.powerPOfAPlusBTimesLogarithmOfCTimesPowerN, Toolkit.aPlusBTimesLogarithmOfCTimesPowerN, DefinedWithPowers, evalWithPowers, env,
    Function.update] at hI
  rcases hI.1 with h | ⟨-, k, hk⟩
  · linarith
  · have h2 : (2 * k : ℝ) = 1 := by rw [← hk]; norm_num
    have h3 : 2 * k = 1 := by exact_mod_cast h2
    omega

/-- 3.1.2 #11, the form with a power weight, fails over `ℂ` at `c = d = -1`, `n = q = 1`, `m =
  1/2`, `a = p = 1`,
`b = 0` and `x = -1`: the integrand contains `(-x) ^ (1/2)`, the new integral `x ^ (1/2)`. -/
theorem rubi03_01_02Rule011XPowerTimesPowerOfLinearInLogOfXPowerRewritingSplitNumerator_not_holds_complex : ¬rubi03_01_02Rule011XPowerTimesPowerOfLinearInLogOfXPowerRewritingSplitNumerator.HoldsForAllExponents .complex := by
  intro h
  let env : String → ℂ := fun s => if s = "c" ∨ s = "d" then -1 else if s = "m" then 2⁻¹ else
    if s = "b" then 0 else 1
  have hcs : ∀ c ∈ rubi03_01_02Rule011XPowerTimesPowerOfLinearInLogOfXPowerRewritingSplitNumerator.conditions, ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex env c :=
    by
    simp [rubi03_01_02Rule011XPowerTimesPowerOfLinearInLogOfXPowerRewritingSplitNumerator]
  have hx0 : ∀ᶠ x in 𝓝 (-1 : ℂ), x ≠ 0 := isOpen_ne.mem_nhds (by norm_num)
  have hx1 : ∀ᶠ x in 𝓝 (-1 : ℂ), 0 < (-x).re :=
    (isOpen_lt continuous_const (Complex.continuous_re.comp continuous_neg)).mem_nhds (by norm_num)
  have hF : ∀ᶠ v in 𝓝 (-1 : ℂ), DefinedWithPowers FieldInterpretation.complex PowerExtension.complex
      (Function.update env "x" v) rubi03_01_02Rule011XPowerTimesPowerOfLinearInLogOfXPowerRewritingSplitNumerator.body := by
    filter_upwards [hx0, hx1] with x h0 h1
    have e1 : PowerExtension.complex.pow x 1 = x := PowerDerivativeLaws.complex.pow_one x
    have d1 := PowerDerivativeLaws.complex.defined_one h0
    have d2 : PowerExtension.complex.powDefined (-x) 2⁻¹ := Or.inl (Or.inl h1)
    have d3 := PowerDerivativeLaws.complex.defined_one (one_ne_zero (α := ℂ))
    have d4 : FieldInterpretation.complex.lnDefined (-x) := neg_ne_zero.2 h0
    simp [rubi03_01_02Rule011XPowerTimesPowerOfLinearInLogOfXPowerRewritingSplitNumerator, Toolkit.powerPOfAPlusBTimesLogarithmOfCTimesPowerN, Toolkit.aPlusBTimesLogarithmOfCTimesPowerN, DefinedWithPowers, evalWithPowers, env,
      Function.update, e1]
    exact ⟨⟨d1, d2⟩, ⟨d1, d4⟩, d3⟩
  have hI := ((h env hcs (-1) hF).1 _ List.mem_cons_self).self_of_nhds
  simp [rubi03_01_02Rule011XPowerTimesPowerOfLinearInLogOfXPowerRewritingSplitNumerator, Toolkit.powerPOfAPlusBTimesLogarithmOfCTimesPowerN, Toolkit.aPlusBTimesLogarithmOfCTimesPowerN, DefinedWithPowers, evalWithPowers, env,
    Function.update] at hI
  rcases hI.1 with h | ⟨-, k, hk⟩
  · simp [Complex.mem_slitPlane_iff] at h; linarith
  · have h2 : (2 * k : ℂ) = 1 := by rw [← hk]; norm_num
    have h3 : 2 * k = 1 := by exact_mod_cast h2
    omega

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitution_holds_complex_integer_exponents : rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitution.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitutionNondegenerate) rfl []
    (by simp [rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitution, rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitutionNondegenerate]) (by simp)
    rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitutionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitution_holds_real : rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitution.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitutionNondegenerate) rfl []
    (by simp [rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitution, rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitutionNondegenerate]) (by simp)
    rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitutionNondegenerate_holds_real

theorem OSR.Rubi.rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitution_holds_real_integer_exponents : rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitution.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitutionNondegenerate) rfl []
    (by simp [rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitution, rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitutionNondegenerate]) (by simp)
    rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitutionNondegenerate_holds_real_integer_exponents
