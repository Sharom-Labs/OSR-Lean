module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_03_07.StatedRules002To023
public import OSR.Rubi.Chapter04.Section04_03_07.StatedRules004To024
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter04.Section04_03_07.ProofsRules004To024OfPowerOfBinomialInTanInUnevaluated -- shake: keep (proof discovery)
import OSR.Toolkit.FreeFactor
import OSR.Toolkit.RealRule
import OSR.Toolkit.RealTrigRule

@[expose] public section
noncomputable section
set_option linter.unusedSimpArgs false

/-! # Cotangent re-expansion and real secant substitution -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The written formula without the RUBI routing restrictions on its powers. -/
def rubi04_03_07Rule017CotPowerTimesPowerOfBinomialInTanRewritingAtArbitraryCofactorOrder : CalculusRule := { rubi04_03_07Rule017CotPowerTimesPowerOfBinomialInTanRewriting with
  id := "integration.rubi04_03_07Rule017CotPowerTimesPowerOfBinomialInTanRewritingAtArbitraryCofactorOrder"
  legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.7 (d trig)^m (a+b (c tan)^n)^p:10"
  conditions := [.int (.var "n"),
    .int (.var "p")] }

theorem rubi04_03_07Rule017CotPowerTimesPowerOfBinomialInTanRewritingAtArbitraryCofactorOrder_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_07Rule017CotPowerTimesPowerOfBinomialInTanRewritingAtArbitraryCofactorOrder.conditions rubi04_03_07Rule017CotPowerTimesPowerOfBinomialInTanRewritingAtArbitraryCofactorOrder.body rubi04_03_07Rule017CotPowerTimesPowerOfBinomialInTanRewritingAtArbitraryCofactorOrder.result
      rubi04_03_07Rule017CotPowerTimesPowerOfBinomialInTanRewritingAtArbitraryCofactorOrder.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_03_07Rule017CotPowerTimesPowerOfBinomialInTanRewritingAtArbitraryCofactorOrder, rubi04_03_07Rule017CotPowerTimesPowerOfBinomialInTanRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg,
    pow_eq_zero_iff] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p at *
  obtain ⟨⟨n, rfl⟩, ⟨p, rfl⟩⟩ := hc
  obtain ⟨hR, hu⟩ := hF
  have e1 : (n : 𝕜) * p = ((n * p : ℤ) : 𝕜) := by push_cast; ring
  have R0 := right_ne_zero_of_mul (L.pow.ne_zero _ _ hR.2)
  have h0 := L.pow.ne_zero _ _ hR.2
  have d0 := left_ne_zero_of_mul h0
  simp only [e1, sub_eq_add_neg, L.powDefined_add_neg_int_iff, L.pow_add_neg_int h0, L.pow_int_defined_iff_ne_zero, L.pow_int] at hu ⊢
  have S0 := L.fn.cot_ne _ hR.1
  have h1 : I.fn .cot (e + f * x) * I.tan (e + f * x) = 1 := by
    rw [L.fn.cot_eq] at R0
    have C0 := left_ne_zero_of_mul R0
    rw [L.fn.cot_eq, L.fn.tan_eq]
    field_simp
  have h2 : a + b * I.tan (e + f * x) ^ n = (b + a * I.fn .cot (e + f * x) ^ n) * I.tan (e + f * x) ^ n := by
    have h3 : I.fn .cot (e + f * x) ^ n * I.tan (e + f * x) ^ n = 1 := by rw [← mul_zpow, h1, one_zpow]
    linear_combination -a * h3
  rw [h2] at hu ⊢
  replace hu := hu.2
  have h4 := left_ne_zero_of_mul hu
  have h5 : (d * I.fn .cot (e + f * x)) ^ (n * p) * (I.tan (e + f * x) ^ n) ^ p = d ^ (n * p) := by
    rw [← zpow_mul, ← mul_zpow, mul_assoc, h1, mul_one]
  have h6 := zpow_ne_zero (n * p) h0
  have h7 := zpow_ne_zero (n * p) d0
  refine ⟨⟨hR, ⟨hR.1, R0⟩, h4⟩, d0, ?_⟩
  rw [mul_zpow (b + a * _), ← h5]
  field_simp

theorem rubi04_03_07Rule017CotPowerTimesPowerOfBinomialInTanRewritingAtArbitraryCofactorOrder_holds_real : rubi04_03_07Rule017CotPowerTimesPowerOfBinomialInTanRewritingAtArbitraryCofactorOrder.HoldsForAllExponents .real :=
  rubi04_03_07Rule017CotPowerTimesPowerOfBinomialInTanRewritingAtArbitraryCofactorOrder_holds_of_laws InterpretationLaws.real

theorem rubi04_03_07Rule017CotPowerTimesPowerOfBinomialInTanRewritingAtArbitraryCofactorOrder_holds_complex : rubi04_03_07Rule017CotPowerTimesPowerOfBinomialInTanRewritingAtArbitraryCofactorOrder.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_03_07Rule017CotPowerTimesPowerOfBinomialInTanRewritingAtArbitraryCofactorOrder_holds_of_laws InterpretationLaws.complex

/-- The written formula without the RUBI routing restrictions on its powers. -/
def rubi04_03_07Rule023SecPowerTimesPowerOfQuadraticBinomialInTanSubstitutionAtArbitraryRealOrders : CalculusRule := { rubi04_03_07Rule023SecPowerTimesPowerOfQuadraticBinomialInTanSubstitution with
  id := "integration.rubi04_03_07Rule023SecPowerTimesPowerOfQuadraticBinomialInTanSubstitutionAtArbitraryRealOrders"
  legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.7 (d trig)^m (a+b (c tan)^n)^p:25"
  conditions := [.ne (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 0),
    .ne (.var "f") (.int 0)] }

noncomputable def rubi04_03_07Rule023SecPowerTimesPowerOfQuadraticBinomialInTanSubstitutionAtArbitraryRealOrders.heads : List HeadSemantics := []

theorem rubi04_03_07Rule023SecPowerTimesPowerOfQuadraticBinomialInTanSubstitutionAtArbitraryRealOrders_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_03_07Rule023SecPowerTimesPowerOfQuadraticBinomialInTanSubstitutionAtArbitraryRealOrders.heads rubi04_03_07Rule023SecPowerTimesPowerOfQuadraticBinomialInTanSubstitutionAtArbitraryRealOrders .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_03_07Rule023SecPowerTimesPowerOfQuadraticBinomialInTanSubstitutionAtArbitraryRealOrders.heads], fun E _ =>
    substitutionHoldsForAllExponents_of_abstracted_expression (z := "z") (by decide)
      (.args (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (List.mem_of_getElem? (i := 0) rfl)
      (by simp [rubi04_03_07Rule023SecPowerTimesPowerOfQuadraticBinomialInTanSubstitutionAtArbitraryRealOrders, rubi04_03_07Rule023SecPowerTimesPowerOfQuadraticBinomialInTanSubstitution, AbstractableCondition, SubtermCanBeAbstracted, Expr.args]) (by simp [rubi04_03_07Rule023SecPowerTimesPowerOfQuadraticBinomialInTanSubstitutionAtArbitraryRealOrders, rubi04_03_07Rule023SecPowerTimesPowerOfQuadraticBinomialInTanSubstitution, SubtermCanBeAbstracted])
      (by simp [rubi04_03_07Rule023SecPowerTimesPowerOfQuadraticBinomialInTanSubstitutionAtArbitraryRealOrders, rubi04_03_07Rule023SecPowerTimesPowerOfQuadraticBinomialInTanSubstitution, SubtermCanBeAbstracted]) (by simp [rubi04_03_07Rule023SecPowerTimesPowerOfQuadraticBinomialInTanSubstitutionAtArbitraryRealOrders, rubi04_03_07Rule023SecPowerTimesPowerOfQuadraticBinomialInTanSubstitution, SubtermCanBeAbstracted]) (by simp [rubi04_03_07Rule023SecPowerTimesPowerOfQuadraticBinomialInTanSubstitutionAtArbitraryRealOrders, rubi04_03_07Rule023SecPowerTimesPowerOfQuadraticBinomialInTanSubstitution, SubtermCanBeAbstracted])
      (real_trig_substitution_holds_near (a := "e") (b := "f") .cos (by decide) fun env H₀ => by
      have hz₀ : env "z" ≠ 0 := evalWithPowers_ne_zero_of_condition (e := .var "z") (H₀ _ (List.mem_of_getElem? (i := 0)
        rfl))
      have hf₀ : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (e := .var "f") (H₀ _ (List.mem_of_getElem? (i := 1)
        rfl))
      refine ⟨fun σ => env "z" * (env "d" * σ) ^ env "m" * (env "f")⁻¹, fun v => Real.sin (env "e" +
        env "f" * v) * (Real.cos (env "e" + env "f" * v))⁻¹ * (env "z")⁻¹, fun v hF => ?_⟩
      dsimp only [rubi04_03_07Rule023SecPowerTimesPowerOfQuadraticBinomialInTanSubstitutionAtArbitraryRealOrders, rubi04_03_07Rule023SecPowerTimesPowerOfQuadraticBinomialInTanSubstitution, abstractFunctionVariables, TrigSubstitutionPoint] at hF ⊢
      simp (disch := first | decide | rfl) only [RealRule.definedWithPowers_real_var_iff, RealRule.definedWithPowers_real_int_iff,
        RealRule.definedWithPowers_real_binary_iff, RealRule.definedWithPowers_real_inv_iff, RealRule.definedWithPowers_real_sq_iff, RealRule.definedWithPowers_real_nat_pow_iff, RealRule.definedWithPowers_real_quarter_pow_iff,
        RealRule.definedWithPowers_real_sqrt_iff, RealRule.definedWithPowers_real_unary_iff, RealRule.definedWithPowers_real_trig_ratio_iff, RealRule.definedWithPowers_real_pow_iff, evalWithPowers,
        RealRule.small_int_casts_real, RealRule.real_extension_pow_eq_rpow, RealRule.real_interpretation_function_values, RealRule.real_interpretation_trig_ratio_values, Function.update_self,
        Function.update_of_ne, true_and, and_true, one_mul, mul_one, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true] at hF ⊢
      have hc : Real.cos (env "e" + env "f" * v) ≠ 0 := by
        casesm* _ ∧ _
        assumption
      have hsc := Real.sin_sq_add_cos_sq (env "e" + env "f" * v)
      have hD := (RealRule.hasStrictDerivAt_tan_line hc).mul_const (env "z")⁻¹
      have hW : 0 < (Real.cos (env "e" + env "f" * v) ^ 2)⁻¹ := by positivity
      have hD₀ : (Real.cos (env "e" + env "f" * v) ^ 2)⁻¹ * env "f" * (env "z")⁻¹ ≠ 0 := mul_ne_zero
        (mul_ne_zero hW.ne' hf₀) (inv_ne_zero hz₀)
      have z₁ : ∀ q : ℝ, q * env "z" ^ 2 * (Real.sin (env "e" + env "f" * v) * (Real.cos (env "e" +
        env "f" * v))⁻¹ * (env "z")⁻¹) ^ 2 = q * (Real.sin (env "e" + env "f" * v) * (Real.cos (env
        "e" + env "f" * v))⁻¹) ^ 2 := fun q => by field_simp
      have z₃ : env "z" ^ 2 * (Real.sin (env "e" + env "f" * v) * (Real.cos (env "e" + env "f" *
        v))⁻¹ * (env "z")⁻¹) ^ 2 = (Real.sin (env "e" + env "f" * v) * (Real.cos (env "e" + env "f"
        * v))⁻¹) ^ 2 := by field_simp
      have z₄ : ∀ q : ℝ, q * env "z" ^ 4 * (Real.sin (env "e" + env "f" * v) * (Real.cos (env "e" +
        env "f" * v))⁻¹ * (env "z")⁻¹) ^ 4 = q * (Real.sin (env "e" + env "f" * v) * (Real.cos (env
        "e" + env "f" * v))⁻¹) ^ 4 := fun q => by field_simp
      have z₂ : 1 + (Real.sin (env "e" + env "f" * v) * (Real.cos (env "e" + env "f" * v))⁻¹) ^ 2 =
        (Real.cos (env "e" + env "f" * v) ^ 2)⁻¹ := by
        field_simp
        linarith
      obtain ⟨σ, s₀, s₁, s₂, s₃⟩ := RealRule.exists_sign_eq_abs_div hc
      have hd : 0 < env "d" * (Real.cos (env "e" + env "f" * v))⁻¹ ∨ env "d" * (Real.cos (env "e" +
        env "f" * v))⁻¹ ≠ 0 ∧ ∃ k : ℤ, env "m" = k := by
        casesm* _ ∧ _
        assumption
      have hd₀ : env "d" ≠ 0 := by
        rcases hd with h | ⟨h, _⟩
        · exact left_ne_zero_of_mul h.ne'
        · exact left_ne_zero_of_mul h
      have hd₁ := RealRule.div_rpow_eq_mul_sign_rpow_mul hd₀ hc s₁ s₂ s₃ hd
      have k₂ := Real.rpow_pos_of_pos hW (env "m" * 2⁻¹)
      rw [s₀, z₁, z₃, z₂]
      refine ⟨hc, ⟨hc, hz₀⟩, fun E hE hx => ?_, by
          casesm* _ ∧ _
          constructorm* _ ∧ _ <;>
            first | assumption | exact .inl (by assumption), _, hD, hD₀,
                ?_⟩
      · rw [hx, hE "z" (by decide) (by decide), hE "d" (by decide) (by decide), hE "e" (by decide)
        (by decide), hE "f" (by decide) (by decide), hE "m" (by decide) (by decide), inv_pow, hd₁]
        refine ⟨by
          casesm* _ ∧ _
          constructorm* _ ∧ _ <;>
            first | assumption | exact Or.inl (by assumption) | exact mul_ne_zero hf₀ k₂.ne', ?_⟩
        generalize (env "d" * σ) ^ env "m" = Q at *
        generalize (Real.cos (env "e" + env "f" * v) ^ 2)⁻¹ ^ (env "m" * 2⁻¹) = K at *
        field_simp
      · rw [hd₁, Real.rpow_add hW, Real.rpow_neg_one]
        generalize (env "d" * σ) ^ env "m" = Q at *
        generalize (Real.cos (env "e" + env "f" * v) ^ 2)⁻¹ ^ (env "m" * 2⁻¹) = K at *
        generalize (env "a" + env "b" * (Real.sin (env "e" + env "f" * v) * (Real.cos (env "e" + env
          "f" * v))⁻¹) ^ 2) ^ env "p" = T at *
        generalize (Real.cos (env "e" + env "f" * v) ^ 2)⁻¹ = W at *
        field_simp)⟩

theorem rubi04_03_07Rule017CotPowerTimesPowerOfBinomialInTanRewritingAtArbitraryCofactorOrder_instance_real :
    let r := rubi04_03_07Rule017CotPowerTimesPowerOfBinomialInTanRewritingAtArbitraryCofactorOrder
    let E : HeadInterpretation ℝ := { HeadInterpretation.none with fn := fun _ _ => 1, fnDefined := fun _ _ => True }
    let env : String → ℝ := fun s => if s = "e" then Real.pi / 4 else if s = "x" then 0
      else if s = "m" then 1 else if s = "n" then 1 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) env c) ∧
      DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) env r.body := by
  have hcos : Real.cos (Real.pi / 4) ≠ 0 := by rw [Real.cos_pi_div_four]; positivity
  have hc := Real.sin_pi_div_four.trans Real.cos_pi_div_four.symm
  have ht : Real.cot (Real.pi / 4) = 1 := by rw [Real.cot_eq_cos_div_sin, hc, div_self hcos]
  norm_num [rubi04_03_07Rule017CotPowerTimesPowerOfBinomialInTanRewritingAtArbitraryCofactorOrder, rubi04_03_07Rule017CotPowerTimesPowerOfBinomialInTanRewriting, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
    PowerExtension.realWithHeads, PowerExtension.real, DefinedArgumentsWithPowers, evalArgumentsWithPowers,
    hc, hcos, ht, Real.tan_pi_div_four,
    intValue?]

theorem rubi04_03_07Rule017CotPowerTimesPowerOfBinomialInTanRewritingAtArbitraryCofactorOrder_instance_complex :
    let r := rubi04_03_07Rule017CotPowerTimesPowerOfBinomialInTanRewritingAtArbitraryCofactorOrder
    let E : HeadInterpretation ℂ := { HeadInterpretation.none with fn := fun _ _ => 1, fnDefined := fun _ _ => True }
    let env : String → ℂ := fun s => if s = "e" then ((Real.pi / 4 : ℝ) : ℂ) else if s = "x" then 0
      else if s = "m" then 1 else if s = "n" then 1 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env c) ∧
      DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env r.body := by
  have h0 : Real.cos (Real.pi / 4) ≠ 0 := by rw [Real.cos_pi_div_four]; positivity
  have hC := Complex.ofReal_ne_zero.mpr h0
  have hT := congrArg Complex.ofReal Real.tan_pi_div_four
  have hS := congrArg Complex.ofReal (Real.sin_pi_div_four.trans Real.cos_pi_div_four.symm)
  push_cast at hC hT hS
  have hcot : Complex.cot (↑Real.pi / 4) = 1 := by
    rw [Complex.cot, hS, div_self hC]
  norm_num [rubi04_03_07Rule017CotPowerTimesPowerOfBinomialInTanRewritingAtArbitraryCofactorOrder, rubi04_03_07Rule017CotPowerTimesPowerOfBinomialInTanRewriting, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
    PowerExtension.complexWithHeads, PowerExtension.complex, DefinedArgumentsWithPowers, evalArgumentsWithPowers,
    RealFunctions.sec, hS, hcot, intValue?, Complex.one_mem_slitPlane, hC, hT, Complex.cpow_neg_one]

theorem rubi04_03_07Rule023SecPowerTimesPowerOfQuadraticBinomialInTanSubstitutionAtArbitraryRealOrders_instance_real :
    let r := rubi04_03_07Rule023SecPowerTimesPowerOfQuadraticBinomialInTanSubstitutionAtArbitraryRealOrders
    let E : HeadInterpretation ℝ := { HeadInterpretation.none with fn := fun _ _ => 1, fnDefined := fun _ _ => True }
    let env : String → ℝ := fun s => if s = "e" then Real.pi / 4 else if s = "x" then 0
      else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) env c) ∧
      DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) env r.body := by
  have hcos : Real.cos (Real.pi / 4) ≠ 0 := by rw [Real.cos_pi_div_four]; positivity
  norm_num [rubi04_03_07Rule023SecPowerTimesPowerOfQuadraticBinomialInTanSubstitutionAtArbitraryRealOrders, rubi04_03_07Rule023SecPowerTimesPowerOfQuadraticBinomialInTanSubstitution, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
    PowerExtension.realWithHeads, PowerExtension.real, DefinedArgumentsWithPowers, evalArgumentsWithPowers,
    RealFunctions.sec, hcos, Real.tan_pi_div_four,
    intValue?]

end OSR.Rubi
