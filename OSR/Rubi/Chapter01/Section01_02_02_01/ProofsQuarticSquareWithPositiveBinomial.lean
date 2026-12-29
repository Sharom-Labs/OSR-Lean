module

public import OSR.Rubi.Chapter01.Section01_02_02_01.ProofsRules004To005OfFunctionAndBinomialPowerByRewriting
import OSR.Toolkit.EvenPower
import OSR.Toolkit.Hypergeometric2F1Real

@[expose] public noncomputable section

/-! # Quartic square rewriting with arbitrary real binomial order -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- On the positive binomial chart, the square identity can be used at every real order. -/
def rubi01_02_02_01Rule005FunctionTimesBinomialPowerTimesPowerOfXPowerSumRewritingCorrectedOnPositiveBinomial : CalculusRule := { rubi01_02_02_01Rule005FunctionTimesBinomialPowerTimesPowerOfXPowerSumRewritingCorrected with
  id := "integration.rubi01_02_02_01Rule005FunctionTimesBinomialPowerTimesPowerOfXPowerSumRewritingCorrectedOnPositiveBinomial"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.1 (a+b x^2+c x^4)^p.m:5"
  conditions := rubi01_02_02_01Rule005FunctionTimesBinomialPowerTimesPowerOfXPowerSumRewritingCorrected.conditions.take 3 ++
    [.gt (.var "c") (.int 0), .gt (.var "e") (.int 0), .ge (.var "d") (.int 0),
      .or (.nint (.var "n")) (.int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))))] }

noncomputable def rubi01_02_02_01Rule005FunctionTimesBinomialPowerTimesPowerOfXPowerSumRewritingCorrectedOnPositiveBinomial.heads : List HeadSemantics := rubi01_02_02_01Rule005FunctionTimesBinomialPowerTimesPowerOfXPowerSumRewritingCorrected.heads

/-- Reassociate the real powers only after showing all three relevant bases are positive. -/

private theorem positive_square_power_identity {C E L T p q : ℝ} (hc : 0 < C) (he : 0 < E) (hl : 0 < L)
    (h : E ^ 2 * T = C * L ^ 2) :
    E ^ (q - 1) * (C ^ ((q - 1) * (2 : ℝ)⁻¹))⁻¹ *
      (L * T ^ (p + (q - 1) * (2 : ℝ)⁻¹)) = L ^ q * T ^ p := by
  have hT : T = C * (L / E) ^ 2 := by
    apply (mul_right_inj' (pow_ne_zero 2 he.ne')).1
    rw [h]; field_simp
  have ht : 0 < T := by rw [hT]; positivity
  have hhalf : T ^ ((q - 1) * (2 : ℝ)⁻¹) = C ^ ((q - 1) * (2 : ℝ)⁻¹) *
      (L ^ (q - 1) / E ^ (q - 1)) := by
    conv_lhs => rw [hT]
    rw [Real.mul_rpow hc.le (sq_nonneg _), ← Real.rpow_natCast _ 2,
      ← Real.rpow_mul (div_nonneg hl.le he.le), Nat.cast_ofNat, show (2 : ℝ) * ((q - 1) * (2 : ℝ)⁻¹) = q - 1 by ring,
      Real.div_rpow hl.le he.le]
  rw [Real.rpow_add ht, hhalf]
  conv_rhs => rw [show q = (q - 1) + 1 by ring, Real.rpow_add_one hl.ne']
  field_simp [ne_of_gt (Real.rpow_pos_of_pos hc ((q - 1) * (2 : ℝ)⁻¹)),
    ne_of_gt (Real.rpow_pos_of_pos he (q - 1))]

theorem rubi01_02_02_01Rule005FunctionTimesBinomialPowerTimesPowerOfXPowerSumRewritingCorrectedOnPositiveBinomial_holds_real :
    rubi01_02_02_01Rule005FunctionTimesBinomialPowerTimesPowerOfXPowerSumRewritingCorrectedOnPositiveBinomial.HoldsForAllExponentsWithHeads rubi01_02_02_01Rule005FunctionTimesBinomialPowerTimesPowerOfXPowerSumRewritingCorrectedOnPositiveBinomial.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_01Rule005FunctionTimesBinomialPowerTimesPowerOfXPowerSumRewritingCorrectedOnPositiveBinomial.heads, rubi01_02_02_01Rule005FunctionTimesBinomialPowerTimesPowerOfXPowerSumRewritingCorrected.heads], fun I _ => ?_⟩
  let L := InterpretationLaws.realWithHeads I
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_01Rule005FunctionTimesBinomialPowerTimesPowerOfXPowerSumRewritingCorrectedOnPositiveBinomial, rubi01_02_02_01Rule005FunctionTimesBinomialPowerTimesPowerOfXPowerSumRewritingCorrected, List.take_succ_cons, List.take_zero, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
    FieldInterpretation.toInt?_eq, intValue?_eq_some_iff, pow_realWithHeads] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "n" = n, env "q" = q, env "a" = a, env "b" = b, env "c" = c, env "n2" = n2, env "p" = p at *
  obtain ⟨rfl, hb, hd, hc, he, hdp, hn⟩ := hc
  obtain ⟨⟨hu, hx, hE⟩, hx2, hT⟩ := hF
  have hc : 0 < c := hc
  have he : 0 < e := he
  have hd0 : 0 ≤ d := hdp.elim le_of_lt (fun h => h.ge)
  have hxpos : 0 < x ^ n := rpow_pos_of_even (L.pow.ne_zero _ _ hx)
    (hn.imp (fun h => pos_of_pow_defined hx (fun k hk => h ⟨k, hk⟩)) id)
  have h2 := L.pow_two_mul hx
  change x ^ (2 * n) = (x ^ n) ^ 2 at h2
  rw [h2] at hT ⊢
  generalize x ^ n = X at *
  have hL : 0 < d + e * X := by positivity
  have h4 : c * d ^ 2 = a * e ^ 2 := by
    refine mul_left_cancel₀ (mul_ne_zero (by norm_num : (4 : ℝ) ≠ 0) hc.ne') ?_
    linear_combination (2 * c * d + b * e) * hd + e ^ 2 * hb
  have h5 : e ^ 2 * (a + b * X + c * X ^ 2) = c * (d + e * X) ^ 2 := by
    linear_combination -h4 - e * X * hd
  have hTpos : 0 < a + b * X + c * X ^ 2 := by
    apply pos_of_mul_pos_left _ (sq_nonneg e)
    rw [mul_comm, h5]; positivity
  refine ⟨⟨⟨hu, hx⟩, hx2, Or.inl hTpos⟩, ⟨Or.inl he, Or.inl hc, ?_⟩, ?_⟩
  · exact (Real.rpow_pos_of_pos hc _).ne'
  · have hp := positive_square_power_identity (p := p) (q := q) hc he hL h5
    simp only [neg_mul, one_mul, sub_eq_add_neg] at hp ⊢
    linear_combination (I.fn "u" [x]) * hp

/-- The example `d + e x² = 1 + x²` permits `q = 2`. -/
theorem rubi01_02_02_01Rule005FunctionTimesBinomialPowerTimesPowerOfXPowerSumRewritingCorrectedOnPositiveBinomial_instance_real :
    let E : HeadInterpretation ℝ := { HeadInterpretation.none with
      fn := fun _ _ => 1, fnDefined := fun _ _ => True }
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env : String → ℝ := fun k =>
      if k = "q" || k = "n" || k = "b" then 2 else if k = "n2" then 4 else 1
    (∀ c ∈ rubi01_02_02_01Rule005FunctionTimesBinomialPowerTimesPowerOfXPowerSumRewritingCorrectedOnPositiveBinomial.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 1) rubi01_02_02_01Rule005FunctionTimesBinomialPowerTimesPowerOfXPowerSumRewritingCorrectedOnPositiveBinomial.body := by
  norm_num [rubi01_02_02_01Rule005FunctionTimesBinomialPowerTimesPowerOfXPowerSumRewritingCorrectedOnPositiveBinomial, rubi01_02_02_01Rule005FunctionTimesBinomialPowerTimesPowerOfXPowerSumRewritingCorrected,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, DefinedArgumentsWithPowers,
    evalArgumentsWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real,
    PowerExtension.realWithHeads, Function.update, intValue?_eq_some_iff]

end OSR.Rubi
