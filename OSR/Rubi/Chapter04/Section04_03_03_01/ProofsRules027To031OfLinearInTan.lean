module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_03_03_01.StatedRules001To031
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter04.Section04.Lemmas
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.LogarithmProducts
import OSR.Toolkit.MonomialCarry
import OSR.Toolkit.Sine
import OSR.Toolkit.Tangent
import OSR.Toolkit.TrigonometricValues

@[expose] public section
noncomputable section

/-! # Rubi section 4.3.3.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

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
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem rubi04_03_03_01Rule027PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion_integrand_eq_result_algebraically {K : Type} [Field K] (a b A B w z : K)
    (g : a^2+b^2 ≠ 0) (hn : a+b*z ≠ 0) :
    ((w * (A + (B * z))) * ((a + (b * z)))⁻¹) = (((1 * (((a ^ 2) + (b ^ 2)))⁻¹) * (w * (((a * A) + (b * B)) + ((-1 * ((A * b) + ((-1 * a) * B))) * z)))) + (((b * ((A * b) + ((-1 * a) * B))) * (((a ^ 2) + (b ^ 2)))⁻¹) * ((w * (1 + (z ^ 2))) * ((a + (b * z)))⁻¹))) := by
  generalize hL : a+b*z = L at hn ⊢
  generalize hP : a^2+b^2 = P at g ⊢
  field_simp [g,hn]
  subst L P
  ring

theorem rubi04_03_03_01Rule027PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion_holds_real_integer_exponents : rubi04_03_03_01Rule027PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion.Holds .real := by
  apply Toolkit.holds_const_mul_integral_add_const_mul_integral rubi04_03_03_01Rule027PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion.body (rubi04_03_03_01Rule027PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion.integrals[0]!).2 (rubi04_03_03_01Rule027PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion.integrals[1]!).2 (Section04.leftFactorOfFirstSummand rubi04_03_03_01Rule027PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion.result) (Section04.leftFactorOfSecondSummand rubi04_03_03_01Rule027PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion.result) (by decide) (by decide)
  intro env guards t h
  have g := guards _ (show rubi04_03_03_01Rule027PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion.conditions[1]! ∈ rubi04_03_03_01Rule027PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion.conditions by simp [rubi04_03_03_01Rule027PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion])
  norm_num [rubi04_03_03_01Rule027PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion, Condition.Holds, Defined, eval, FieldInterpretation.real] at g
  norm_num [rubi04_03_03_01Rule027PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion, Section04.leftFactorOfFirstSummand, Section04.leftFactorOfSecondSummand, Toolkit.leftFactorOrZero, Defined, eval, FieldInterpretation.real, g] at h ⊢
  have hn := h.2.2
  and_intros <;> try first | exact hn | exact h.1.1.1 | exact h.1.1.2
  obtain ⟨n, hInt, _⟩ := h.1.1.2
  simp only [hInt]
  convert rubi04_03_03_01Rule027PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion_integrand_eq_result_algebraically (env "a") (env "b") (env "A") (env "B") ((env "c" + env "d" * Real.tan (env "e" + env "f"*t)) ^ n) (Real.tan (env "e" + env "f"*t)) g hn using 1
  ring

theorem rubi04_03_03_01Rule027PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion_holds_complex_integer_exponents : rubi04_03_03_01Rule027PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion.Holds .complex := by
  apply Toolkit.holds_const_mul_integral_add_const_mul_integral rubi04_03_03_01Rule027PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion.body (rubi04_03_03_01Rule027PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion.integrals[0]!).2 (rubi04_03_03_01Rule027PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion.integrals[1]!).2 (Section04.leftFactorOfFirstSummand rubi04_03_03_01Rule027PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion.result) (Section04.leftFactorOfSecondSummand rubi04_03_03_01Rule027PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion.result) (by decide) (by decide)
  intro env guards t h
  have g := guards _ (show rubi04_03_03_01Rule027PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion.conditions[1]! ∈ rubi04_03_03_01Rule027PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion.conditions by simp [rubi04_03_03_01Rule027PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion])
  norm_num [rubi04_03_03_01Rule027PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion, Condition.Holds, Defined, eval, FieldInterpretation.complex] at g
  norm_num [rubi04_03_03_01Rule027PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion, Section04.leftFactorOfFirstSummand, Section04.leftFactorOfSecondSummand, Toolkit.leftFactorOrZero, Defined, eval, FieldInterpretation.complex, g] at h ⊢
  have hn := h.2.2
  and_intros <;> try first | exact hn | exact h.1.1.1 | exact h.1.1.2
  obtain ⟨n, hInt, _⟩ := h.1.1.2
  simp only [hInt]
  convert rubi04_03_03_01Rule027PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion_integrand_eq_result_algebraically (env "a") (env "b") (env "A") (env "B") ((env "c" + env "d" * Complex.tan (env "e" + env "f"*t)) ^ n) (Complex.tan (env "e" + env "f"*t)) g hn using 1
  ring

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
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp]
  _root_.OSR.Rubi.rubi04_03_03_01Rule004PowerOfLinearInTanTimesTwoFactorsOfLinearInTanReduction
  _root_.OSR.Rubi.rubi04_03_03_01Rule019TwoPowersOfLinearInTanTimesLinearInTanReductionListCopy
  _root_.OSR.Rubi.rubi04_03_03_01Rule005PowerOfLinearInTanTimesTwoFactorsOfLinearInTanReduction
  _root_.OSR.Toolkit.conditionBCPlusADNonzero
  _root_.OSR.Rubi.rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion
  _root_.OSR.Rubi.rubi04_03_03_01Rule018SquareOfLinearInTanTimesPowerOfLinearInTanTimesLinearInTanReduction
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 4.3.3.1 #27: splitting into two integrals. -/
theorem rubi04_03_03_01Rule027PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (tand : ∀ a b t, I.tanDefined (a + b * t) →
      HasDerivAt (fun v => I.tan (a + b * v)) ((1 + I.tan (a + b * t) ^ 2) * b) t) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_03_01Rule027PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion.conditions rubi04_03_03_01Rule027PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion.body
      rubi04_03_03_01Rule027PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion.result rubi04_03_03_01Rule027PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion.integrals := by
  intro env hcs t hF
  simp [rubi04_03_03_01Rule027PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "f" = f, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨⟨hb1, hb2⟩, hb3⟩, hb4, hb5⟩ := hF
  obtain ⟨hn1, hn2, hn3⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb50 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hb5.self_of_nhds
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).add (h2.const_mul _)).congr_deriv ?_
  generalize P.pow (c + d * I.tan (e + f * t)) n = V
  generalize I.tan (e + f * t) = tn at *
  generalize hz2 : c + d * tn = z2 at *
  generalize hz5 : a + b * tn = z5 at *
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : a ^ 2 + b ^ 2 = w2 at *
  generalize hw3 : c ^ 2 + d ^ 2 = w3 at *
  field_simp
  subst hw1 hw2 hw3 hz2 hz5
  clear hn1 hn2 hn3 hb20 hb50
  grind

theorem rubi04_03_03_01Rule027PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion_holds_real : rubi04_03_03_01Rule027PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion.HoldsForAllExponents .real :=
  rubi04_03_03_01Rule027PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.hasDerivAt_real_fieldInterpretation_tan_linear

theorem rubi04_03_03_01Rule027PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion_holds_complex : rubi04_03_03_01Rule027PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_03_03_01Rule027PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.hasDerivAt_complex_fieldInterpretation_tan_linear

end

/-! Integrands that are monomials in two functions of the argument. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi04_03_03_01Rule031TwoPowersOfLinearInTanTimesLinearInTanSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P rubi04_03_03_01Rule031TwoPowersOfLinearInTanTimesLinearInTanSubstitution.x rubi04_03_03_01Rule031TwoPowersOfLinearInTanTimesLinearInTanSubstitution.conditions rubi04_03_03_01Rule031TwoPowersOfLinearInTanTimesLinearInTanSubstitution.body rubi04_03_03_01Rule031TwoPowersOfLinearInTanTimesLinearInTanSubstitution.result
      rubi04_03_03_01Rule031TwoPowersOfLinearInTanTimesLinearInTanSubstitution.integrals rubi04_03_03_01Rule031TwoPowersOfLinearInTanTimesLinearInTanSubstitution.substs :=
  substitutionHoldsForAllExponents_of_trig_pair (by decide) (.tan A) fun env hc => by
    have h0f : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 4) rfl))
    have h0B : env "B" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 8) rfl))
    have he : env "A" ^ 2 + env "B" ^ 2 = 0 := by simpa [evalWithPowers, K.pow_two] using (hc _
      (List.mem_of_getElem? (i := 2) rfl)).2.2
    have h0A : env "A" ≠ 0 := fun h => h0B (by simpa [h] using he)
    have fr := TrigSubstitutionFrame.of_linear_argument (x := "x") (N := "I1") (e := "e") ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ h0f one_ne_zero .one (.mul (.pow_int (z := 2) K (.var (m := "A") (by decide) (by
      decide)) h0A (.int 2) (by
          push_cast
          ring))
      (.inv K (.var (m := "f") (by decide) (by decide)) h0f))
    refine ⟨_, _, _, _, fr.trig_function_unscaled _, fun v hF => ?_⟩
    set u := env "e" + env "f" * v
    have hcos : I.cos u ≠ 0 := fr.cos_ne_zero_of_tan_occurs A (by decide) hF
    have hφ0 := (fr.arg _ (.update v)).2.trans (congrArg (fun w => env "e" + env "f" * w)
      (Function.update_self ..))
    have hq0 := (TrigPair.tan (P := P) A).square u hcos
    have hr1 : (env "A" + env "B" * I.tan u) * (env "A" - env "B" * I.tan u) = env "A" ^ 2 * I.cos
      u ^ (-2 : ℤ) := by
      linear_combination -I.tan u ^ 2 * he + env "A" ^ 2 * hq0
    have hr0 : (env "A" + env "B" * I.tan u) ≠ 0 :=
      left_ne_zero_of_mul (hr1 ▸ mul_ne_zero (pow_ne_zero 2 h0A) (zpow_ne_zero _ hcos))
    refine ⟨hcos, hcos, (env "A" + env "B" * I.tan u), (env "A"), 1, hr0, h0A, one_ne_zero, by rw
      [zpow_zero, zpow_zero], fun N ha hb hc' ht hφ => ⟨0, 2, ?_, ?_⟩⟩
    · rw [ha, hb]; field_simp
    have S := fr.substitutedVariableValue_of_eq v (1 * I.tan u) (I.tan u) (by rw [one_mul, one_mul])
    have hy : Function.update env "x" (1 * I.tan u) "x" = I.tan u := (Function.update_self
      ..).trans (one_mul _)
    have hT : evalWithPowers I P (Function.update env "x" v) (.app1 .tan (.app2 .add (.var "e") (.app2 .mul
      (.var "f") (.var "x")))) = I.tan u := congrArg (I.tan) hφ
    have hq := (TrigPair.tan (P := P) A).square u hcos
    rw [← hc'] at hq
    have g1 : (env "A" + ((((-1 : ℤ) : 𝕜) * env "B") * (1 * I.tan u))) = N.monomial (-1) 2 (-2) 0 :=
      N.mon_of_mul ha (by
          rw [hb]
          push_cast
          simp only [zpow_ofNat]
          linear_combination -I.tan u ^ 2 * he)
      hq
    have g2 : (env "A" + (env "B" * I.tan u)) = N.monomial 1 0 0 0 := N.eq_monomial_first_base ha
    have vg2 : evalWithPowers I P (Function.update env "x" v) (.app2 .add (.var "A") (.app2 .mul (.var "B")
      (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) = _ := (congrArg (fun
      w => (env "A" + (env "B" * I.tan w))) hφ).trans g2
    exact MonomialQuotientValue.congr (.div_factor_right (.mul_monomial_right vg2 (.of_equalValues (.app2 _ (.pow (.app2 _ (S.var (by
      decide)) (.app2 _ (S.var (by decide)) (.expression_to_variable (hT.trans hy.symm)))) (S.var (by decide)) (by
      decide)) (.pow (.app2 _ (S.var (by decide)) (.app2 _ (S.var (by decide)) (.expression_to_variable (hT.trans
      hy.symm)))) (S.var (by decide)) (by decide))))) (.pow K ⟨⟨trivial, ⟨⟨trivial, trivial⟩,
      trivial⟩⟩, g1⟩ (.lit (-1)))) (by ring) (by ring) (by ring) (by ring)

theorem rubi04_03_03_01Rule031TwoPowersOfLinearInTanTimesLinearInTanSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi04_03_03_01Rule031TwoPowersOfLinearInTanTimesLinearInTanSubstitution .complex := .of_off_all_cuts (by decide) <|
  rubi04_03_03_01Rule031TwoPowersOfLinearInTanTimesLinearInTanSubstitution_holds_of_laws PowerDerivativeLaws.complex TrigAndExpLaws.complex

end

end OSR.Rubi
