module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_12.StatedAbsoluteValues
public import OSR.Rubi.Chapter01.Section01_01_02_12.StatedRules001To016
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.RealRootSigns
import OSR.Toolkit.RealRule

@[expose] public section

/-!
# Polynomial-weighted quadratic factorizations on their source domains
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- On the positive quadratic chart the absolute affine factors allow every defined split order. -/
def rubi01_01_02_12Rule009LinearPowerTimesPolynomialTimesQuadraticBinomialPowerRewritingCorrectedWithAnyDefinedSplit : CalculusRule := { rubi01_01_02_12Rule009LinearPowerTimesPolynomialTimesQuadraticBinomialPowerRewritingCorrected with
  id := "integration.rubi01_01_02_12Rule009LinearPowerTimesPolynomialTimesQuadraticBinomialPowerRewritingCorrectedWithAnyDefinedSplit"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.9 P(x) (d+e x)^m (a+b x+c x^2)^p:14"
  conditions := [.eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .nint (.var "p"),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .defined (.fn "k" (.args [(.var "p")]))] }

noncomputable def rubi01_01_02_12Rule009LinearPowerTimesPolynomialTimesQuadraticBinomialPowerRewritingCorrectedWithAnyDefinedSplit.heads : List HeadSemantics := []

theorem rubi01_01_02_12Rule009LinearPowerTimesPolynomialTimesQuadraticBinomialPowerRewritingCorrectedWithAnyDefinedSplit_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_12Rule009LinearPowerTimesPolynomialTimesQuadraticBinomialPowerRewritingCorrectedWithAnyDefinedSplit.heads rubi01_01_02_12Rule009LinearPowerTimesPolynomialTimesQuadraticBinomialPowerRewritingCorrectedWithAnyDefinedSplit .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_12Rule009LinearPowerTimesPolynomialTimesQuadraticBinomialPowerRewritingCorrectedWithAnyDefinedSplit.heads, Heads.isPolynomial], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).reduction_holds_of_factor_values (by decide) fun env hc t _ => ?_
  simp only [rubi01_01_02_12Rule009LinearPowerTimesPolynomialTimesQuadraticBinomialPowerRewritingCorrectedWithAnyDefinedSplit, rubi01_01_02_12Rule009LinearPowerTimesPolynomialTimesQuadraticBinomialPowerRewritingCorrected, ConditionHoldsWithPowers, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "c" = c, env "p" = p at *
  generalize (FieldInterpretation.real.withHeadInterpretation E).ext.fn "k" [p] = k at *
  simp [DefinedWithPowers, evalWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers] at hc
  simp only [realWithHeads_pow_eq, realWithHeads_pow_defined_iff, withHeadInterpretation_abs, withHeadInterpretation_abs_defined, root_two_eq_sqrt_withHeadInterpretation, root_two_defined_iff_nonneg_withHeadInterpretation, true_and, and_true] at hc ⊢
  obtain ⟨c0, c2, c3, c4, hK⟩ := hc
  refine ⟨Real.exp (0), .of_forall fun x hF => ?_⟩
  casesm* _ ∧ _
  have w2 : d + e * x ≠ 0 := ne_zero_of_rpow_defined (by assumption)
  have hQ0 : 0 < a + c * x ^ 2 :=
    RealRule.pos_of_not_int (p := p) (fun ⟨j, hj⟩ => c2 j hj) (by assumption)
  have e0 : a + c * x ^ 2 = (d + e * x) * (a * d⁻¹ + c * x * e⁻¹) := by
    have hv0 : a = ((-1) * c * d ^ 2) / (e ^ 2) := by
      rw [eq_div_iff ((pow_ne_zero 2 c4))]; linear_combination c0
    rw [hv0]
    first | (field_simp; done) | (field_simp; ring)
  have v3 : a * d⁻¹ + c * x * e⁻¹ ≠ 0 := by
    intro h0
    have h1 := hQ0.ne'
    simp [e0, h0] at h1
  have l0 : Real.log (a + c * x ^ 2) = (Real.log (d + e * x) + Real.log (a * d⁻¹ + c * x * e⁻¹)) := by
    rw [e0]
    exact ((Real.log_mul w2 v3).trans (congrArg₂ (· + ·) rfl rfl))
  have ax : ∀ {v : ℝ}, v ≠ 0 → 0 < |v| := abs_pos.2
  refine ⟨?_, ?_, ?_, ?_⟩
  · repeat' apply And.intro
    all_goals first | assumption | exact .inl (ax (by assumption))
  · repeat' apply And.intro
    all_goals first | assumption | exact .inl hQ0 |
      exact .inl (ax (by assumption)) | positivity
  · simp only [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hQ0, abs_rpow_eq_exp w2, abs_rpow_eq_exp v3, ← Real.exp_neg, ← Real.exp_add, l0]
    first | done | (congr 1; ring)
  · have core : Real.exp (0) * (|d + e * x| ^ p * |a * d⁻¹ + c * x * e⁻¹| ^ p) = (a + c * x ^ 2) ^ p := by
      simp only [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hQ0, abs_rpow_eq_exp w2, abs_rpow_eq_exp v3, ← Real.exp_neg, ← Real.exp_add, l0]
      first | done | (congr 1; ring)
    linear_combination ((d + e * x) ^ m * ((FieldInterpretation.real.withHeadInterpretation E).ext.fn "Pq" [x])) * core

theorem rubi01_01_02_12Rule009LinearPowerTimesPolynomialTimesQuadraticBinomialPowerRewritingCorrectedWithAnyDefinedSplit_instance_real :
    let E : HeadInterpretation ℝ := { HeadInterpretation.none with
      fn := fun h _ => if h = "k" then 1/3 else 1, fnDefined := fun _ _ => True }
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env : String → ℝ := fun k => if k = "a" then -1 else if k = "p" then 1/2 else 1
    (∀ c ∈ rubi01_01_02_12Rule009LinearPowerTimesPolynomialTimesQuadraticBinomialPowerRewritingCorrectedWithAnyDefinedSplit.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 2) rubi01_01_02_12Rule009LinearPowerTimesPolynomialTimesQuadraticBinomialPowerRewritingCorrectedWithAnyDefinedSplit.body := by
  norm_num [rubi01_01_02_12Rule009LinearPowerTimesPolynomialTimesQuadraticBinomialPowerRewritingCorrectedWithAnyDefinedSplit, rubi01_01_02_12Rule009LinearPowerTimesPolynomialTimesQuadraticBinomialPowerRewritingCorrected, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    DefinedArgumentsWithPowers, evalArgumentsWithPowers, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
    PowerExtension.realWithHeads, PowerExtension.real, Function.update, Complex.mem_slitPlane_iff, intValue?_eq_some_iff]
  intro j hj
  have h : (2 : ℝ) * (j : ℝ) = 1 := by linarith
  have h' : (2 : ℤ) * j = 1 := by exact_mod_cast h
  omega

/-- For integer quadratic order the two affine powers factor without polynomial or weight selectors. -/
def rubi01_01_02_12Rule008LinearPowerTimesPolynomialTimesQuadraticBinomialPowerRewritingAtAnyWeightOrder : CalculusRule := { rubi01_01_02_12Rule008LinearPowerTimesPolynomialTimesQuadraticBinomialPowerRewriting with
  id := "integration.rubi01_01_02_12Rule008LinearPowerTimesPolynomialTimesQuadraticBinomialPowerRewritingAtAnyWeightOrder"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.9 P(x) (d+e x)^m (a+b x+c x^2)^p:12"
  conditions := [.eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .int (.var "p"), .ne (.var "d") (.int 0), .ne (.var "e") (.int 0)] }

noncomputable def rubi01_01_02_12Rule008LinearPowerTimesPolynomialTimesQuadraticBinomialPowerRewritingAtAnyWeightOrder.heads : List HeadSemantics := []

section
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

private theorem rubi01_01_02_12Rule008LinearPowerTimesPolynomialTimesQuadraticBinomialPowerRewritingAtAnyWeightOrder_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_12Rule008LinearPowerTimesPolynomialTimesQuadraticBinomialPowerRewritingAtAnyWeightOrder.conditions rubi01_01_02_12Rule008LinearPowerTimesPolynomialTimesQuadraticBinomialPowerRewritingAtAnyWeightOrder.body rubi01_01_02_12Rule008LinearPowerTimesPolynomialTimesQuadraticBinomialPowerRewritingAtAnyWeightOrder.result rubi01_01_02_12Rule008LinearPowerTimesPolynomialTimesQuadraticBinomialPowerRewritingAtAnyWeightOrder.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_12Rule008LinearPowerTimesPolynomialTimesQuadraticBinomialPowerRewritingAtAnyWeightOrder, rubi01_01_02_12Rule008LinearPowerTimesPolynomialTimesQuadraticBinomialPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.and_false, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "c" = c, env "p" = p at *
  obtain ⟨hq1, ⟨k1, rfl⟩, H1, H2⟩ := hc
  have hn1 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H2
  obtain rfl : a = -(c * d ^ 2) / e ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨⟨H7, H8⟩, H9⟩ := hF
  have hn2 : -d + e * x ≠ 0 := fun h => (L.pow.ne_zero _ _ H9) (by
    rw [show -(c * d ^ 2) / e ^ 2 + c * x ^ 2 = (-d + e * x) * (c * (d + e
        * x) / e ^ 2) by (field_simp; ring), h, zero_mul])
  have hz1 : e ^ (-(2 * k1)) = ((e ^ k1) ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) H2 (-2) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  have hp1 := L.pow_eq_of_zpow_eq (v := -(c * d ^ 2) / e ^ 2 + c * x ^ 2) (e := (k1 : 𝕜)) (r := c ^ k1
      * (-d + e * x) ^ k1 * (d + e * x) ^ k1 * ((e ^ k1) ^ 2)⁻¹) k1 (L.pow.ne_zero _ _ H9)
      (by ring) (by
      rw [show -(c * d ^ 2) / e ^ 2 + c * x ^ 2 = c * (-d + e * x) * (d + e * x)
          * e ^ (-2 : ℤ) by (field_simp; ring), mul_zpow, mul_zpow, mul_zpow, ← zpow_mul e,
          show (-2 : ℤ) * k1 = -(2 * k1) by ring, hz1])
  have hb1 : (d + e * x) ^ k1 = (d + e * x) ^ k1 := rfl
  have hp2 := L.shift (v := d + e * x) (e := m + (k1 : 𝕜)) (r := P.pow (d + e * x) m * (d + e
      * x) ^ k1) 1 k1 H7 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  have H5 : c ≠ 0 := by
    rintro rfl
    exact L.pow.ne_zero _ _ H9 (by simp)
  have hn3 : -(c * d ^ 2) / e ^ 2 * d⁻¹ + c * e⁻¹ * x ≠ 0 := by
    rw [show -(c * d ^ 2) / e ^ 2 * d⁻¹ + c * e⁻¹ * x = (c * (-d + e
        * x)) / (e ^ 2) by (field_simp)]
    exact div_ne_zero (mul_ne_zero (H5) (hn2)) (pow_ne_zero _ H2)
  have hp3 := L.pow_eq_of_zpow_eq (v := -(c * d ^ 2) / e ^ 2 * d⁻¹ + c * e⁻¹
      * x) (e := (k1 : 𝕜)) (r := c ^ k1 * (-d + e * x) ^ k1 * ((e ^ k1) ^ 2)⁻¹) k1 (hn3)
      (by ring) (by
      rw [show -(c * d ^ 2) / e ^ 2 * d⁻¹ + c * e⁻¹ * x = c * (-d + e * x)
          * e ^ (-2 : ℤ) by (field_simp), mul_zpow, mul_zpow, ← zpow_mul e,
          show (-2 : ℤ) * k1 = -(2 * k1) by ring, hz1])
  simp only [hp1.2, hp2.2, hp3.2]
  refine ⟨⟨⟨hp2.1, ⟨H1, H2⟩, hp3.1⟩, H8⟩, ?_⟩
  ring

theorem rubi01_01_02_12Rule008LinearPowerTimesPolynomialTimesQuadraticBinomialPowerRewritingAtAnyWeightOrder_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_12Rule008LinearPowerTimesPolynomialTimesQuadraticBinomialPowerRewritingAtAnyWeightOrder.heads rubi01_01_02_12Rule008LinearPowerTimesPolynomialTimesQuadraticBinomialPowerRewritingAtAnyWeightOrder .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_12Rule008LinearPowerTimesPolynomialTimesQuadraticBinomialPowerRewritingAtAnyWeightOrder.heads, Heads.isPolynomial], fun E _ => rubi01_01_02_12Rule008LinearPowerTimesPolynomialTimesQuadraticBinomialPowerRewritingAtAnyWeightOrder_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_01_02_12Rule008LinearPowerTimesPolynomialTimesQuadraticBinomialPowerRewritingAtAnyWeightOrder_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_12Rule008LinearPowerTimesPolynomialTimesQuadraticBinomialPowerRewritingAtAnyWeightOrder.heads rubi01_01_02_12Rule008LinearPowerTimesPolynomialTimesQuadraticBinomialPowerRewritingAtAnyWeightOrder .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_12Rule008LinearPowerTimesPolynomialTimesQuadraticBinomialPowerRewritingAtAnyWeightOrder.heads, Heads.isPolynomial], fun E _ => rubi01_01_02_12Rule008LinearPowerTimesPolynomialTimesQuadraticBinomialPowerRewritingAtAnyWeightOrder_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

end

theorem rubi01_01_02_12Rule008LinearPowerTimesPolynomialTimesQuadraticBinomialPowerRewritingAtAnyWeightOrder_instance_real :
    let E : HeadInterpretation ℝ := { HeadInterpretation.none with
      fn := fun h _ => if h = "k" then 1/3 else 1, fnDefined := fun _ _ => True }
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env : String → ℝ := fun k => if k = "a" then -1 else if k = "m" then 0 else 1
    (∀ c ∈ rubi01_01_02_12Rule008LinearPowerTimesPolynomialTimesQuadraticBinomialPowerRewritingAtAnyWeightOrder.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 2) rubi01_01_02_12Rule008LinearPowerTimesPolynomialTimesQuadraticBinomialPowerRewritingAtAnyWeightOrder.body := by
  norm_num [rubi01_01_02_12Rule008LinearPowerTimesPolynomialTimesQuadraticBinomialPowerRewritingAtAnyWeightOrder, rubi01_01_02_12Rule008LinearPowerTimesPolynomialTimesQuadraticBinomialPowerRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    DefinedArgumentsWithPowers, evalArgumentsWithPowers, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
    PowerExtension.realWithHeads, PowerExtension.real, Function.update, Complex.mem_slitPlane_iff, intValue?_eq_some_iff]

theorem rubi01_01_02_12Rule008LinearPowerTimesPolynomialTimesQuadraticBinomialPowerRewritingAtAnyWeightOrder_instance_complex :
    let E : HeadInterpretation ℂ := { HeadInterpretation.none with
      fn := fun h _ => if h = "k" then 1/3 else 1, fnDefined := fun _ _ => True }
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    let env : String → ℂ := fun k => if k = "a" then -1 else if k = "m" then 0 else 1
    (∀ c ∈ rubi01_01_02_12Rule008LinearPowerTimesPolynomialTimesQuadraticBinomialPowerRewritingAtAnyWeightOrder.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 2) rubi01_01_02_12Rule008LinearPowerTimesPolynomialTimesQuadraticBinomialPowerRewritingAtAnyWeightOrder.body := by
  norm_num [rubi01_01_02_12Rule008LinearPowerTimesPolynomialTimesQuadraticBinomialPowerRewritingAtAnyWeightOrder, rubi01_01_02_12Rule008LinearPowerTimesPolynomialTimesQuadraticBinomialPowerRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    DefinedArgumentsWithPowers, evalArgumentsWithPowers, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
    PowerExtension.complexWithHeads, PowerExtension.complex, Function.update, Complex.mem_slitPlane_iff, intValue?_eq_some_iff]

end OSR.Rubi
