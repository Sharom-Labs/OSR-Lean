module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_01_04.StatedRules001To024
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter04.Section04.Lemmas
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.MonomialCarry
import OSR.Toolkit.NonzeroLinears
import OSR.Toolkit.ReductionRules
import OSR.Toolkit.Secant
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.5.1.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem rubi04_05_01_04Rule006CotPowerTimesLinearInCscExpansion_holds_real_integer_exponents : rubi04_05_01_04Rule006CotPowerTimesLinearInCscExpansion.Holds .real := by
  apply Toolkit.holds_const_mul_integral_add_const_mul_integral rubi04_05_01_04Rule006CotPowerTimesLinearInCscExpansion.body (rubi04_05_01_04Rule006CotPowerTimesLinearInCscExpansion.integrals[0]!).2 (rubi04_05_01_04Rule006CotPowerTimesLinearInCscExpansion.integrals[1]!).2 (Section04.leftFactorOfFirstSummand rubi04_05_01_04Rule006CotPowerTimesLinearInCscExpansion.result) (Section04.leftFactorOfSecondSummand rubi04_05_01_04Rule006CotPowerTimesLinearInCscExpansion.result) (by decide) (by decide)
  intro env guards t h
  norm_num [rubi04_05_01_04Rule006CotPowerTimesLinearInCscExpansion, Section04.leftFactorOfFirstSummand, Section04.leftFactorOfSecondSummand, Toolkit.leftFactorOrZero, Defined, eval, FieldInterpretation.real] at h ⊢
  obtain ⟨⟨hs,hi⟩,_⟩ := h
  and_intros <;> first | exact hs | exact hi | ring

end

section
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem rubi04_05_01_04Rule005LinearInCscOverCotRewriting_holds_real_integer_exponents : rubi04_05_01_04Rule005LinearInCscOverCotRewriting.Holds .real := by
  apply Toolkit.holds_of_pointwise_integrand FieldInterpretation.real
  intro env guards w hw
  have i1 : intValue? (-1 : ℝ) = some (-1 : ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2 : ℝ) = some (2 : ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  normalise [rubi04_05_01_04Rule005LinearInCscOverCotRewriting, Defined, eval, FieldInterpretation.real, i1, i2, RealFunctions.sec, RealFunctions.csc, Real.tan_eq_sin_div_cos, Real.cot_eq_cos_div_sin] at hw ⊢
  simpa only [inv_div] using Toolkit.cancel_cotangent_quotient (env "a") (env "b") _ _ hw.1 (div_ne_zero hw.2.1 hw.2.2)

end

section
open OSR OSR.Calculus

/-- `rubi4514r4` with the condition `d ≠ 0`. -/
def rubi04_05_01_04Rule004CotPowerTimesLinearInCscReductionNondegenerate : CalculusRule :=
  { rubi04_05_01_04Rule004CotPowerTimesLinearInCscReduction with
    id := rubi04_05_01_04Rule004CotPowerTimesLinearInCscReduction.id ++ "Nondegenerate"
    conditions := [.gt (.int (-1)) (.var "m")] ++ [.ne (.var "d") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.5.1.4 #4: raising `m` by 2. -/
theorem rubi04_05_01_04Rule004CotPowerTimesLinearInCscReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_04Rule004CotPowerTimesLinearInCscReductionNondegenerate.conditions
      rubi04_05_01_04Rule004CotPowerTimesLinearInCscReductionNondegenerate.body
        rubi04_05_01_04Rule004CotPowerTimesLinearInCscReductionNondegenerate.result
      rubi04_05_01_04Rule004CotPowerTimesLinearInCscReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_05_01_04Rule004CotPowerTimesLinearInCscReductionNondegenerate, rubi04_05_01_04Rule004CotPowerTimesLinearInCscReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨hl1, hn1⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hba0 := fc.cot_ne _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := fc.csc_ne _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e * I.fn UnaryOperation.cot (c + d * x)) (m + 2) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (e * I.fn UnaryOperation.cot (c + d * x)) (m + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬e = 0 := by grind
  have hg2 : ¬m + 1 = 0 := by grind
  have hg3 : ¬e ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => e * I.fn UnaryOperation.cot (c + d * v)) hd2.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => c + d * v) (Toolkit.hasDerivAt_fieldInterpretation_cot fc hba0) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _)).fun_mul (((hasDerivAt_fun_comp (f := fun v => c + d * v) (Toolkit.hasDerivAt_fieldInterpretation_csc fc hba0)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).const_add _)).mul_const
    _).fun_neg).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (e * I.fn UnaryOperation.cot (c + d * t)) (m + 1) = P.pow (e * I.fn UnaryOperation.cot (c + d * t)) m
    * (e * I.fn UnaryOperation.cot (c + d * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (e * I.fn UnaryOperation.cot (c + d * t)) (m + 2) = P.pow (e * I.fn UnaryOperation.cot (c + d * t)) m
    * (e * I.fn UnaryOperation.cot (c + d * t)) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hd1 hd2 h1 hp1 hp2
  simp only [fc.cot_eq, fc.csc_eq] at *
  generalize P.pow (e * (I.cos (c + d * t) * (I.sin (c + d * t))⁻¹)) (m + 1) = W1 at *
  generalize P.pow (e * (I.cos (c + d * t) * (I.sin (c + d * t))⁻¹)) (m + 2) = W2 at *
  generalize P.pow (e * (I.cos (c + d * t) * (I.sin (c + d * t))⁻¹)) m = W3 at *
  have hsc3 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn1 at *
  generalize I.cos (c + d * t) = cs1 at *
  have hbb_e : e ≠ 0 := by
    rintro rfl
    simp at hbb0
  have hbb_cs1 : cs1 ≠ 0 := by
    rintro rfl
    simp at hbb0
  have hbb_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hbb0
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1
  grind

theorem rubi04_05_01_04Rule004CotPowerTimesLinearInCscReductionNondegenerate_holds_real : rubi04_05_01_04Rule004CotPowerTimesLinearInCscReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_05_01_04Rule004CotPowerTimesLinearInCscReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_05_01_04Rule004CotPowerTimesLinearInCscReductionNondegenerate_holds_off_all_cuts : rubi04_05_01_04Rule004CotPowerTimesLinearInCscReductionNondegenerate.HoldsOffAllCuts
  .complex :=
  rubi04_05_01_04Rule004CotPowerTimesLinearInCscReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_05_01_04Rule004CotPowerTimesLinearInCscReductionNondegenerate_holds_complex : rubi04_05_01_04Rule004CotPowerTimesLinearInCscReductionNondegenerate.HoldsForAllExponents
  .complex := .of_off_all_cuts (by decide) rubi04_05_01_04Rule004CotPowerTimesLinearInCscReductionNondegenerate_holds_off_all_cuts

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp]
  _root_.OSR.Rubi.rubi04_05_01_04Rule003CotPowerTimesLinearInCscReductionListCopy
  _root_.OSR.Rubi.rubi04_05_01_04Rule010CotPowerTimesPowerOfLinearInCscRewriting
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 4.5.1.4 #6: splitting into two integrals. -/
theorem rubi04_05_01_04Rule006CotPowerTimesLinearInCscExpansion_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_04Rule006CotPowerTimesLinearInCscExpansion.conditions rubi04_05_01_04Rule006CotPowerTimesLinearInCscExpansion.body
      rubi04_05_01_04Rule006CotPowerTimesLinearInCscExpansion.result rubi04_05_01_04Rule006CotPowerTimesLinearInCscExpansion.integrals := by
  intro env _ t hF
  simp [rubi04_05_01_04Rule006CotPowerTimesLinearInCscExpansion, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hbk := hb3.mono fun x h => cotd _ h
  refine ⟨by tauto, fun Φ h1 h2 => ?_⟩
  refine ((h1.const_mul _).add (h2.const_mul _)).congr_deriv ?_
  generalize P.pow (e * I.fn UnaryOperation.cot (c + d * t)) m = V
  have hsc := cscr (c + d * t) hb3.self_of_nhds
  generalize I.fn .csc (c + d * t) = cn at *
  generalize I.fn .cot (c + d * t) = kn at *
  generalize hz2 : e * kn = z2 at *
  field_simp

theorem rubi04_05_01_04Rule006CotPowerTimesLinearInCscExpansion_holds_real : rubi04_05_01_04Rule006CotPowerTimesLinearInCscExpansion.HoldsForAllExponents .real :=
  rubi04_05_01_04Rule006CotPowerTimesLinearInCscExpansion_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_cot_defined_of_csc_defined Toolkit.real_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_real_csc_linear_and_cot_linear

theorem rubi04_05_01_04Rule006CotPowerTimesLinearInCscExpansion_holds_complex : rubi04_05_01_04Rule006CotPowerTimesLinearInCscExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_05_01_04Rule006CotPowerTimesLinearInCscExpansion_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_cot_defined_of_csc_defined Toolkit.complex_csc_sq_eq_one_add_cot_sq
    Toolkit.hasDerivAt_complex_csc_linear_and_cot_linear

end

/-! Integrands that are monomials in two functions of the argument. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi04_05_01_04Rule007CotPowerTimesPowerOfLinearInCscSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P rubi04_05_01_04Rule007CotPowerTimesPowerOfLinearInCscSubstitution.x rubi04_05_01_04Rule007CotPowerTimesPowerOfLinearInCscSubstitution.conditions rubi04_05_01_04Rule007CotPowerTimesPowerOfLinearInCscSubstitution.body rubi04_05_01_04Rule007CotPowerTimesPowerOfLinearInCscSubstitution.result
      rubi04_05_01_04Rule007CotPowerTimesPowerOfLinearInCscSubstitution.integrals rubi04_05_01_04Rule007CotPowerTimesPowerOfLinearInCscSubstitution.substs :=
  substitutionHoldsForAllExponents_of_trig_pair (by decide) (.csc A) fun env hc => by
    have h0d : env "d" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have h0b : env "b" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 5) rfl))
    obtain ⟨jm, hm⟩ := exists_odd_int_eq_parameter K (m := "m") (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have h0m : env "m" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 3) rfl))
    have fr := TrigSubstitutionFrame.of_linear_argument (x := "x") (N := "I1") (e := "c") ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ h0d one_ne_zero .one (.mul (.mul (.int (-1)) (.pow_int (z := jm) K (.int (-1)) (by
      norm_num) (.mul (.add (.var (m := "m") (by decide) (by decide)) (.mul (.int (-1)) (.int 1)))
      (.inv K (.int 2) (by norm_num))) (by
          rw [hm]
          push_cast
          ring)))
      (.inv K (.mul (.var (m := "d") (by decide) (by decide)) (.pow_int (z := 2 * jm) K (.var (m :=
      "b") (by decide) (by decide)) h0b (.add (.var (m := "m") (by decide) (by decide)) (.mul (.int
      (-1)) (.int 1))) (by
          rw [hm]
          push_cast
          ring)))
      (mul_ne_zero h0d (zpow_ne_zero _ h0b))))
    refine ⟨_, _, _, _, fr.scaled_trig_function (.var (m := "b") (by decide) (by decide)) h0b _, fun v hF =>
      ?_⟩
    set u := env "c" + env "d" * v
    have hcos : I.cos u ≠ 0 := left_ne_zero_of_mul (A.cot_eq _ ▸ fr.ne_zero_of_trig_pow_occurs K (o₂ := .cot) (G :=
      I.fn .cot) (fun _ _ => rfl) "m" (by decide) hF)
    have hsin : I.sin u ≠ 0 := fr.sin_ne_zero_of_csc_occurs A (by decide) hF
    refine ⟨hsin, (A.cot_eq u ▸ mul_ne_zero hcos (inv_ne_zero hsin)), -1, env "b", (I.fn .csc) u,
      (neg_ne_zero.2 one_ne_zero), h0b, (A.csc_eq u ▸ inv_ne_zero hsin), rfl, fun N ha hb hc' ht hφ
      => ⟨-jm, -2 * jm + 1, ?_, ?_⟩⟩
    · rw [show N.a ^ (-jm : ℤ) = (-1) ^ (jm : ℤ) from (by rw [ha, zpow_neg, ← inv_zpow,
      inv_neg_one]), show N.b ^ (-2 * jm + 1 : ℤ) = (env "b" ^ (2 * jm : ℤ))⁻¹ * env "b" ^ (1 : ℤ)
      from (by
          rw [hb, ← zpow_neg, ← zpow_add₀ h0b]
          congr 1
          ring)
      ]; push_cast; field_simp
    have S := fr.substitutedVariableValue_of_eq v (env "b" * (I.fn .csc) u) (env "b" * (I.fn .csc) u) (one_mul _)
    have hy : Function.update env "x" (env "b" * (I.fn .csc) u) "x" = env "b" * (I.fn .csc) u :=
      Function.update_self ..
    have hT : evalWithPowers I P (Function.update env "x" v) (.app2 .mul (.var "b") (.app1 .csc (.app2 .add
      (.var "c") (.app2 .mul (.var "d") (.var "x"))))) = env "b" * (I.fn .csc) u := congrArg (fun w
      => env "b" * (I.fn .csc) w) hφ
    have fx : Function.update env "x" (env "b" * (I.fn .csc) u) "x" = N.monomial 0 1 0 1 :=
      (Function.update_self ..).trans (by simp [MonomialBases.monomial, ha, hb, ht, mul_comm])
    have hq := (TrigPair.csc (P := P) A).square u hsin
    rw [← hc'] at hq
    have q1 : env "b" ^ 2 - (env "b" * (I.fn .csc) u) ^ 2 = N.monomial 1 2 2 0 := N.eq_monomial_of_exponents (by
          rw [ha, hb]
          simp only [zpow_ofNat]
          ring)
      hq
    have vcot : evalWithPowers I P (Function.update env "x" v) (.app1 .cot (.app2 .add (.var "c") (.app2
      .mul (.var "d") (.var "x")))) = N.monomial 0 0 1 0 := (congrArg (I.fn .cot) hφ).trans (by simp
      [MonomialBases.monomial, hc', mul_comm])
    exact MonomialQuotientValue.congr (.div_factor_right (.div_factor_left (.mul_power_left (m := "m") K vcot hm (.of_equalValues (.pow (.app2 _ (S.var
      (by decide)) (.expression_to_variable (hT.trans hy.symm))) (S.var (by decide)) (by decide)))) (.pow K
      (.sub_square_var K hy (S.square (m := "b") K (by decide)) q1) (.half K (.add (S.hasIntegerValue_variable (m :=
      "m") hm (by decide)) (.mul (.lit (-1)) (.lit 1))) (jm) (by ring)))) (.pow K (.var fx) (.lit
      (-1)))) (by ring) (by ring) (by ring) (by ring)

theorem rubi04_05_01_04Rule007CotPowerTimesPowerOfLinearInCscSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi04_05_01_04Rule007CotPowerTimesPowerOfLinearInCscSubstitution .real :=
  rubi04_05_01_04Rule007CotPowerTimesPowerOfLinearInCscSubstitution_holds_of_laws PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_05_01_04Rule007CotPowerTimesPowerOfLinearInCscSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi04_05_01_04Rule007CotPowerTimesPowerOfLinearInCscSubstitution .complex := .of_off_all_cuts (by decide) <|
  rubi04_05_01_04Rule007CotPowerTimesPowerOfLinearInCscSubstitution_holds_of_laws PowerDerivativeLaws.complex TrigAndExpLaws.complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_05_01_04Rule004CotPowerTimesLinearInCscReduction_holds_complex : rubi04_05_01_04Rule004CotPowerTimesLinearInCscReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_05_01_04Rule004CotPowerTimesLinearInCscReductionNondegenerate) rfl []
    (by simp [rubi04_05_01_04Rule004CotPowerTimesLinearInCscReduction, rubi04_05_01_04Rule004CotPowerTimesLinearInCscReductionNondegenerate]) (by simp)
    rubi04_05_01_04Rule004CotPowerTimesLinearInCscReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi04_05_01_04Rule004CotPowerTimesLinearInCscReduction_holds_real : rubi04_05_01_04Rule004CotPowerTimesLinearInCscReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi04_05_01_04Rule004CotPowerTimesLinearInCscReductionNondegenerate) rfl []
    (by simp [rubi04_05_01_04Rule004CotPowerTimesLinearInCscReduction, rubi04_05_01_04Rule004CotPowerTimesLinearInCscReductionNondegenerate]) (by simp)
    rubi04_05_01_04Rule004CotPowerTimesLinearInCscReductionNondegenerate_holds_real.off_all_cuts_real
