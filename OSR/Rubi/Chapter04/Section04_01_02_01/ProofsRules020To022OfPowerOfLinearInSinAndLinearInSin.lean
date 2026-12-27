module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_02_01.StatedRules014To031OfTwoPowersOfLinearInSin
public import OSR.Toolkit.ReductionFormula
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.NonzeroLinears
import OSR.Toolkit.RealRule
import OSR.Toolkit.RealTrigRule
import OSR.Toolkit.TrigReduction
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.2.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus

/-- `rubi4121r21` with the condition `f ≠ 0`. -/
def rubi04_01_02_01Rule021PowerOfLinearInSinTimesLinearInSinReductionNondegenerate : CalculusRule :=
  { rubi04_01_02_01Rule021PowerOfLinearInSinTimesLinearInSinReduction with
    id := rubi04_01_02_01Rule021PowerOfLinearInSinTimesLinearInSinReduction.id ++ "Nondegenerate"
    conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .gt (.int (-1)) (.var "m"),
    .int (.app2 .mul (.int 2) (.var "m"))] ++ [.ne (.var "f") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.1.2.1 #21: raising `m` by 1. -/
theorem rubi04_01_02_01Rule021PowerOfLinearInSinTimesLinearInSinReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_01Rule021PowerOfLinearInSinTimesLinearInSinReductionNondegenerate.conditions
      rubi04_01_02_01Rule021PowerOfLinearInSinTimesLinearInSinReductionNondegenerate.body
        rubi04_01_02_01Rule021PowerOfLinearInSinTimesLinearInSinReductionNondegenerate.result
      rubi04_01_02_01Rule021PowerOfLinearInSinTimesLinearInSinReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_02_01Rule021PowerOfLinearInSinTimesLinearInSinReductionNondegenerate, rubi04_01_02_01Rule021PowerOfLinearInSinTimesLinearInSinReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hba := hF
  obtain ⟨hn1, hn2, hl1, hi1, hn3⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.sin (e + f * x)) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬m + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.cos _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.sin (e + f * v)) hd1.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).const_add _))).mul_const _).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.sin (e + f * t)) (m + 1) = P.pow (a + b * I.sin (e + f * t)) m *
    (a + b * I.sin (e + f * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hd1 h1 hp1
  generalize P.pow (a + b * I.sin (e + f * t)) (m + 1) = W1 at *
  generalize P.pow (a + b * I.sin (e + f * t)) m = W2 at *
  have hsc2 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  generalize hz1 : a + b * sn1 = z1 at *
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : a ^ 2 + -b ^ 2 = w2 at *
  generalize hw3 : m + 1 = w3 at *
  field_simp
  subst hw1 hw2 hw3 hz1
  grind

theorem rubi04_01_02_01Rule021PowerOfLinearInSinTimesLinearInSinReductionNondegenerate_holds_real : rubi04_01_02_01Rule021PowerOfLinearInSinTimesLinearInSinReductionNondegenerate.HoldsForAllExponents .real
  :=
  rubi04_01_02_01Rule021PowerOfLinearInSinTimesLinearInSinReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_01_02_01Rule021PowerOfLinearInSinTimesLinearInSinReductionNondegenerate_holds_off_all_cuts : rubi04_01_02_01Rule021PowerOfLinearInSinTimesLinearInSinReductionNondegenerate.HoldsOffAllCuts
  .complex :=
  rubi04_01_02_01Rule021PowerOfLinearInSinTimesLinearInSinReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_01_02_01Rule021PowerOfLinearInSinTimesLinearInSinReductionNondegenerate_holds_complex : rubi04_01_02_01Rule021PowerOfLinearInSinTimesLinearInSinReductionNondegenerate.HoldsForAllExponents
  .complex := .of_off_all_cuts (by decide) rubi04_01_02_01Rule021PowerOfLinearInSinTimesLinearInSinReductionNondegenerate_holds_off_all_cuts

end

/-! Substitutions with a factor `√(cos² w) / cos w` -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi04_01_02_01Rule022PowerOfLinearInSinTimesLinearInSinSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_02_01Rule022PowerOfLinearInSinTimesLinearInSinSubstitution.heads rubi04_01_02_01Rule022PowerOfLinearInSinTimesLinearInSinSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_02_01Rule022PowerOfLinearInSinTimesLinearInSinSubstitution.heads], fun E _ => real_trig_substitution_holds_away_from_zeros_withHeadInterpretation (a := "e") (b := "f") E .cos (by decide) (by decide) (by decide) (by decide)
    fun env H₀ => by
    have hf₀ : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (e := .var "f") (H₀ _ (List.mem_of_getElem? (i := 6)
      rfl))
    have hc₀ : env "c" ≠ 0 := evalWithPowers_ne_zero_of_condition (e := .var "c") (H₀ _ (List.mem_of_getElem? (i := 8)
      rfl))
    have hq : env "c" ^ 2 + -1 * env "d" ^ 2 = 0 := by
      simpa [ConditionHoldsWithPowers, evalWithPowers, DefinedWithPowers, RealRule.real_extension_pow_eq_rpow] using (H₀ _ (List.mem_of_getElem? (i := 3)
        rfl))
    refine ⟨hf₀, fun σ => env "c" * (env "f")⁻¹ * σ, fun v => Real.sin (env "e" + env "f" * v), fun
      v hc hF => ?_⟩
    dsimp only [rubi04_01_02_01Rule022PowerOfLinearInSinTimesLinearInSinSubstitution, TrigSubstitutionPoint] at hF ⊢
    simp (disch := first | decide | rfl) only [RealRule.definedWithPowers_real_var_iff, RealRule.definedWithPowers_real_int_iff, RealRule.definedWithPowers_real_binary_iff,
      RealRule.definedWithPowers_real_inv_iff, RealRule.definedWithPowers_real_sq_iff, RealRule.definedWithPowers_real_nat_pow_iff, RealRule.definedWithPowers_real_quarter_pow_iff, RealRule.definedWithPowers_real_sqrt_iff,
      RealRule.definedWithPowers_real_unary_iff, RealRule.definedWithPowers_real_trig_ratio_iff, RealRule.definedWithPowers_real_pow_iff, evalWithPowers, RealRule.small_int_casts_real,
      RealRule.real_extension_pow_eq_rpow, RealRule.real_interpretation_function_values, RealRule.real_interpretation_trig_ratio_values, Function.update_self,
      Function.update_of_ne, true_and, and_true, one_mul, mul_one, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true] at hF ⊢
    have hsc := Real.sin_sq_add_cos_sq (env "e" + env "f" * v)
    have hD := RealRule.hasStrictDerivAt_sin_line (env "e") (env "f") v
    obtain ⟨σ, s₀, s₁, s₂, s₃⟩ := RealRule.exists_sign_eq_abs_div hc
    have hc' := abs_pos.2 hc
    have hf₁ : Real.cos (env "e" + env "f" * v) * env "f" ≠ 0 := mul_ne_zero hc hf₀
    obtain ⟨u₁, u₂, u₃⟩ := RealRule.one_add_sin_pos_and_one_sub_sin_pos hc hsc
    have r := RealRule.sqrt_mul_sqrt_eq_abs u₁ u₃
    have r₀ : √(1 + Real.sin (env "e" + env "f" * v)) * √(1 + -1 * Real.sin (env "e" + env "f" * v))
      ≠ 0 := r ▸ hc'.ne'
    obtain ⟨w₁, w₂, w₃⟩ := RealRule.one_add_ratio_mul_sin_pos_and_conjugate hc hsc hc₀ hq
    have t₁ := Real.sqrt_pos.2 w₁
    have t₂ := Real.sqrt_pos.2 w₂
    have t := RealRule.sqrt_mul_sqrt_eq_abs w₁ w₃
    have t₃ := Real.mul_self_sqrt w₁.le
    have eX : env "c" + env "d" * Real.sin (env "e" + env "f" * v) = env "c" * (√(1 + env "d" * (env
      "c")⁻¹ * Real.sin (env "e" + env "f" * v)) * √(1 + env "d" * (env "c")⁻¹ * Real.sin (env "e" +
      env "f" * v))) := by
      rw [t₃]
      field_simp
    rw [s₀, eX]
    refine ⟨fun E hE hx => ?_, by
        (try casesm* _ ∧ _)
        constructorm* _ ∧ _ <;>
          first | assumption | exact .inl (by assumption) | exact le_of_lt (by assumption) |
            positivity |
            (change _ ≠ _; positivity), _, hD, hf₁, ?_⟩
    · rw [hx, hE "c" (by decide) (by decide), hE "e" (by decide) (by decide), hE "f" (by decide) (by
      decide)]
      refine ⟨by
        (try casesm* _ ∧ _)
        constructorm* _ ∧ _ <;>
          first | assumption | exact .inl (by assumption) | exact le_of_lt (by assumption) |
            positivity |
            (change _ ≠ _; positivity), ?_⟩
      rw [mul_assoc (env "f"), r]
      generalize |Real.cos (env "e" + env "f" * v)| = A at *
      rw [s₁]
      field_simp
    · skip
      generalize (env "a" + env "b" * Real.sin (env "e" + env "f" * v)) ^ env "m" = T at *
      generalize √(1 + env "d" * (env "c")⁻¹ * Real.sin (env "e" + env "f" * v)) = X at *
      generalize √(1 + -1 * env "d" * (env "c")⁻¹ * Real.sin (env "e" + env "f" * v)) = Y at *
      generalize |Real.cos (env "e" + env "f" * v)| = A at *
      rw [s₁]
      rw [← t]
      field_simp
      linear_combination -T * s₂⟩

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_01_02_01Rule020PowerOfLinearInSinTimesLinearInSinReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_01Rule020PowerOfLinearInSinTimesLinearInSinReduction.conditions rubi04_01_02_01Rule020PowerOfLinearInSinTimesLinearInSinReduction.body rubi04_01_02_01Rule020PowerOfLinearInSinTimesLinearInSinReduction.result rubi04_01_02_01Rule020PowerOfLinearInSinTimesLinearInSinReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_02_01Rule020PowerOfLinearInSinTimesLinearInSinReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_02_01Rule020PowerOfLinearInSinTimesLinearInSinReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "c" = c,
      env "d" = d at *
  obtain ⟨H1, H2, Hg1, ⟨k1, hi1⟩, H3, H4, H5, H6⟩ := hc
  obtain rfl : m = (k1 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  have hp1 := L.shift (v := a + b * I.sin (e + f * x)) (e := (k1 : 𝕜) / 2 + -1) (r := P.pow
      (a + b * I.sin (e + f * x)) ((k1 : 𝕜) / 2) * (a + b * I.sin (e + f * x))⁻¹) 1 (-1) hF rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := a + b * I.sin (e + f * x)) (e := (k1 : 𝕜) / 2 + -1 * 1) (r := P.pow
      (a + b * I.sin (e + f * x)) ((k1 : 𝕜) / 2) * (a + b * I.sin (e + f * x))⁻¹) 1 (-1) hF rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  have hn1 : (k1 : 𝕜) + 2 ≠ 0 := fun h => O.combination _ _ _ _ 1 1 2 (by decide) Hg1 Hg1
      (by push_cast; linear_combination h)
  have hn2 : f * ((k1 : 𝕜) / 2 + 1) ≠ 0 := by
    rw [show f * ((k1 : 𝕜) / 2 + 1) = (1 / 2) * f * ((k1 : 𝕜) + 2) by (field_simp <;> ring)]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H5)) (hn1)
  have hn3 : (k1 : 𝕜) / 2 + 1 ≠ 0 := by
    rw [show (k1 : 𝕜) / 2 + 1 = (1 / 2) * ((k1 : 𝕜) + 2) by (field_simp <;> ring)]
    exact mul_ne_zero (by norm_num) (hn1)
  refine ⟨hp2.1, ⟨⟨hF, hn2⟩, hn3⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (a + b * I.sin (e + f * x)) ((k1 : 𝕜) / 2) * b * d * (k1 : 𝕜))) /
      (((k1 : 𝕜) + 2) * (a + b * I.sin (e + f * x)))) (L.fn.cos_sq_eq (e + f * x)) ?_
  have hx1 : a + b * I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ hF)
  rw [show (k1 : 𝕜) + 2 = 2 * ((k1 : 𝕜) / 2 + 1) by ring]
  generalize I.sin (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) ((k1 : 𝕜) / 2) = X2 at *
  generalize I.cos (e + f * x) = X3 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : (k1 : 𝕜) / 2 + 1 = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rubi04_01_02_01Rule020PowerOfLinearInSinTimesLinearInSinReduction_holds_real : rubi04_01_02_01Rule020PowerOfLinearInSinTimesLinearInSinReduction.HoldsForAllExponents .real := rubi04_01_02_01Rule020PowerOfLinearInSinTimesLinearInSinReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi04_01_02_01Rule020PowerOfLinearInSinTimesLinearInSinReduction_holds_complex : rubi04_01_02_01Rule020PowerOfLinearInSinTimesLinearInSinReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_01_02_01Rule020PowerOfLinearInSinTimesLinearInSinReduction_holds_of_laws InterpretationLaws.complex .complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_01_02_01Rule021PowerOfLinearInSinTimesLinearInSinReduction_holds_complex : rubi04_01_02_01Rule021PowerOfLinearInSinTimesLinearInSinReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_01_02_01Rule021PowerOfLinearInSinTimesLinearInSinReductionNondegenerate) rfl []
    (by simp [rubi04_01_02_01Rule021PowerOfLinearInSinTimesLinearInSinReduction, rubi04_01_02_01Rule021PowerOfLinearInSinTimesLinearInSinReductionNondegenerate]) (by simp)
    rubi04_01_02_01Rule021PowerOfLinearInSinTimesLinearInSinReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi04_01_02_01Rule021PowerOfLinearInSinTimesLinearInSinReduction_holds_real : rubi04_01_02_01Rule021PowerOfLinearInSinTimesLinearInSinReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi04_01_02_01Rule021PowerOfLinearInSinTimesLinearInSinReductionNondegenerate) rfl []
    (by simp [rubi04_01_02_01Rule021PowerOfLinearInSinTimesLinearInSinReduction, rubi04_01_02_01Rule021PowerOfLinearInSinTimesLinearInSinReductionNondegenerate]) (by simp)
    rubi04_01_02_01Rule021PowerOfLinearInSinTimesLinearInSinReductionNondegenerate_holds_real.off_all_cuts_real
