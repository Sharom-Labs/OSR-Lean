module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_04_03.StatedAbsoluteValues
public import OSR.Rubi.Chapter01.Section01_01_04_03.StatedRules002To008
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.BasePowers
import OSR.Toolkit.LocallyConstantFactor
import OSR.Toolkit.RealRootSigns
import OSR.Toolkit.RealRule

@[expose] public section

/-! # Improper binomial products: splits on their defined charts -/

noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

private theorem monomialDefined_of_compatible_scale (L : InterpretationLaws I P)
    (A : NonintegerPowerImpliesAllPowers P) (U : PowerDefinedOfPositiveScaleLaw I P)
    {cs : List Condition} {F : Expr}
    (hb : hasCondition cs (.or (.nint (.var "n")) (.or (.int (.var "m")) (.gt (.var "e") (.int 0)))) = true)
    (hn : Expr.occurs (.pow (.var "x") (.var "n")) F = true)
    (hs : Expr.occurs (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) F = true) :
    MonomialDefined I P cs F "m" := by
  intro env hc x hF
  have hBranch : (¬ ∃ k : ℤ, env "n" = k) ∨ ((∃ k : ℤ, env "m" = k) ∨ I.lt 0 (env "e")) := by
    simpa [ConditionHolds, TermIsDefined, exprValue] using hc.conditionHolds_of_contains_condition hb
  rcases hBranch with hNonint | hScale
  · exact A _ (L.powDefined_x_of_pow_occurs (by decide : "n" ≠ "x") hF hn) hNonint
  · have h := L.termIsDefined_of_occurs (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) hF (by simpa [Expr.isArgList] using hs)
    exact U _ _ _ hScale (by simpa [TermIsDefined, exprValue, Expr.closed] using h)

/-- The printed factor only needs the residual monomial to be defined. -/
def rubi01_01_04_03Rule002XPowerTimesPowerOfXPowerSumTimesBinomialPowerRewritingWithDefinedMonomial : CalculusRule :=
  { rubi01_01_04_03Rule002XPowerTimesPowerOfXPowerSumTimesBinomialPowerRewriting with
    id := "integration.rubi01_01_04_03Rule002XPowerTimesPowerOfXPowerSumTimesBinomialPowerRewritingWithDefinedMonomial"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.4 Improper/1.1.4.3 (e x)^m (a x^j+b x^k)^p (c+d x^n)^q:2"
    conditions := [.int (.fn "k1" (.args [(.var "m")])),
      .ne (.var "e") (.int 0),
      .or (.nint (.var "n")) (.or (.int (.var "m")) (.gt (.var "e") (.int 0)))] }

private theorem rubi01_01_04_03Rule002XPowerTimesPowerOfXPowerSumTimesBinomialPowerRewritingWithDefinedMonomial_holds_of_laws (L : InterpretationLaws I P)
    (A : NonintegerPowerImpliesAllPowers P) (U : PowerDefinedOfPositiveScaleLaw I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_04_03Rule002XPowerTimesPowerOfXPowerSumTimesBinomialPowerRewritingWithDefinedMonomial.conditions rubi01_01_04_03Rule002XPowerTimesPowerOfXPowerSumTimesBinomialPowerRewritingWithDefinedMonomial.body rubi01_01_04_03Rule002XPowerTimesPowerOfXPowerSumTimesBinomialPowerRewritingWithDefinedMonomial.result rubi01_01_04_03Rule002XPowerTimesPowerOfXPowerSumTimesBinomialPowerRewritingWithDefinedMonomial.integrals :=
  L.reductionHolds_scaled_monomial_with_integer_part "e" "m" "k1" [] (by decide) (by decide)
    (monomialDefined_of_compatible_scale L A U (by decide) (by decide) (by decide))

noncomputable def rubi01_01_04_03Rule002XPowerTimesPowerOfXPowerSumTimesBinomialPowerRewritingWithDefinedMonomial.heads : List HeadSemantics := rubi01_01_04_03Rule002XPowerTimesPowerOfXPowerSumTimesBinomialPowerRewriting.heads

theorem rubi01_01_04_03Rule002XPowerTimesPowerOfXPowerSumTimesBinomialPowerRewritingWithDefinedMonomial_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_04_03Rule002XPowerTimesPowerOfXPowerSumTimesBinomialPowerRewritingWithDefinedMonomial.heads rubi01_01_04_03Rule002XPowerTimesPowerOfXPowerSumTimesBinomialPowerRewritingWithDefinedMonomial .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_04_03Rule002XPowerTimesPowerOfXPowerSumTimesBinomialPowerRewritingWithDefinedMonomial.heads, rubi01_01_04_03Rule002XPowerTimesPowerOfXPowerSumTimesBinomialPowerRewriting.heads], fun E _ =>
    rubi01_01_04_03Rule002XPowerTimesPowerOfXPowerSumTimesBinomialPowerRewritingWithDefinedMonomial_holds_of_laws (InterpretationLaws.realWithHeads E)
      (NonintegerPowerImpliesAllPowers.realWithHeads E) PowerDefinedOfPositiveScaleLaw.real⟩

theorem rubi01_01_04_03Rule002XPowerTimesPowerOfXPowerSumTimesBinomialPowerRewritingWithDefinedMonomial_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_04_03Rule002XPowerTimesPowerOfXPowerSumTimesBinomialPowerRewritingWithDefinedMonomial.heads rubi01_01_04_03Rule002XPowerTimesPowerOfXPowerSumTimesBinomialPowerRewritingWithDefinedMonomial .complex :=
  .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_04_03Rule002XPowerTimesPowerOfXPowerSumTimesBinomialPowerRewritingWithDefinedMonomial.heads, rubi01_01_04_03Rule002XPowerTimesPowerOfXPowerSumTimesBinomialPowerRewriting.heads], fun E _ =>
    rubi01_01_04_03Rule002XPowerTimesPowerOfXPowerSumTimesBinomialPowerRewritingWithDefinedMonomial_holds_of_laws (InterpretationLaws.complexWithHeads E)
      (NonintegerPowerImpliesAllPowers.complexWithHeads E) PowerDefinedOfPositiveScaleLaw.complex⟩

/-- Only the split head occurring in the printed formula must be defined. -/
def rubi01_01_04_03Rule009XPowerTimesPowerOfXPowerSumTimesBinomialPowerRewritingCorrectedWithDefinedSplitOrder : CalculusRule :=
  { rubi01_01_04_03Rule009XPowerTimesPowerOfXPowerSumTimesBinomialPowerRewritingCorrected with
    id := "integration.rubi01_01_04_03Rule009XPowerTimesPowerOfXPowerSumTimesBinomialPowerRewritingCorrectedWithDefinedSplitOrder"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.4 Improper/1.1.4.3 (e x)^m (a x^j+b x^k)^p (c+d x^n)^q:9"
    conditions := [.eq (.var "jn") (.app2 .add (.var "j") (.var "n")),
      .defined (.fn "k1" (.args [(.var "p")])), .nint (.var "p")] }

noncomputable def rubi01_01_04_03Rule009XPowerTimesPowerOfXPowerSumTimesBinomialPowerRewritingCorrectedWithDefinedSplitOrder.heads : List HeadSemantics := rubi01_01_04_03Rule009XPowerTimesPowerOfXPowerSumTimesBinomialPowerRewritingCorrected.heads

theorem rubi01_01_04_03Rule009XPowerTimesPowerOfXPowerSumTimesBinomialPowerRewritingCorrectedWithDefinedSplitOrder_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_04_03Rule009XPowerTimesPowerOfXPowerSumTimesBinomialPowerRewritingCorrectedWithDefinedSplitOrder.heads rubi01_01_04_03Rule009XPowerTimesPowerOfXPowerSumTimesBinomialPowerRewritingCorrectedWithDefinedSplitOrder .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_04_03Rule009XPowerTimesPowerOfXPowerSumTimesBinomialPowerRewritingCorrectedWithDefinedSplitOrder.heads, rubi01_01_04_03Rule009XPowerTimesPowerOfXPowerSumTimesBinomialPowerRewritingCorrected.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).reduction_holds_of_factor_values (by decide) fun env hc t _ => ?_
  simp only [rubi01_01_04_03Rule009XPowerTimesPowerOfXPowerSumTimesBinomialPowerRewritingCorrectedWithDefinedSplitOrder, rubi01_01_04_03Rule009XPowerTimesPowerOfXPowerSumTimesBinomialPowerRewritingCorrected, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc ⊢
  generalize env "e" = e, env "m" = m, env "a" = a, env "j" = j, env "b" = b, env "jn" = jn, env "p" = p, env "c" = c, env "d" = d, env "n" = n, env "q" = q at *
  generalize (FieldInterpretation.real.withHeadInterpretation E).ext.fn "k1" [p] = k1 at *
  simp only [realWithHeads_pow_eq, realWithHeads_pow_defined_iff, withHeadInterpretation_abs, withHeadInterpretation_abs_defined, root_two_eq_sqrt_withHeadInterpretation, root_two_defined_iff_nonneg_withHeadInterpretation, true_and, and_true] at hc ⊢
  obtain ⟨c0, c2, c3⟩ := hc
  subst c0
  refine ⟨Real.exp (0), .of_forall fun x hF => ?_⟩
  casesm* _ ∧ _
  have m0 : 0 < x ∨ x ≠ 0 ∧ ∃ κ : ℤ, n = κ := by assumption
  have m1 : 0 < x ∨ x ≠ 0 ∧ ∃ κ : ℤ, j = κ := by assumption
  have m2 : 0 < x ∨ x ≠ 0 ∧ ∃ κ : ℤ, j + n = κ := by assumption
  have m0n : x ^ n ≠ 0 := rpow_ne_zero_of_defined m0
  have m1n : x ^ j ≠ 0 := rpow_ne_zero_of_defined m1
  have m2n : x ^ (j + n) ≠ 0 := rpow_ne_zero_of_defined m2
  have hx : x ≠ 0 := ne_zero_of_rpow_defined m0
  obtain ⟨q0, q0e⟩ := rpow_eq_rpow_mul_rpow_mul_zpow (y := j + n) m0 m1 (1) (1) (0) (by push_cast; ring)
  simp only [zpow_zero, mul_one, zpow_one, zpow_neg, zpow_ofNat, Int.reduceNeg] at q0e
  have hQ0 : 0 < a * x ^ j + b * x ^ (j + n) :=
    RealRule.pos_of_not_int (p := p) c3 (by assumption)
  have e0 : a * x ^ j + b * x ^ (j + n) = x ^ j * (a + b * x ^ n) := by
    simp only [q0e]
    field_simp
  have v1 : a + b * x ^ n ≠ 0 := by
    intro h0; have h1 := hQ0.ne'; rw [e0] at h1; simp [h0] at h1
  have l0 : Real.log (a * x ^ j + b * x ^ (j + n)) = ((j * Real.log (x)) + Real.log (a + b * x ^ n)) := by
    rw [e0]
    exact ((Real.log_mul (rpow_ne_zero_of_defined m1) v1).trans (congrArg₂ (· + ·) ((log_rpow_of_defined m1).trans (congrArg ((j) * ·) rfl)) rfl))
  have ax : ∀ {v : ℝ}, v ≠ 0 → 0 < |v| := abs_pos.2
  refine ⟨?_, ?_, ?_, ?_⟩
  · repeat' apply And.intro
    all_goals first | assumption | exact .inl (ax (by assumption))
  · repeat' apply And.intro
    all_goals first | assumption | exact .inl hQ0 | exact .inl (ax (by assumption)) | positivity
  · simp only [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hQ0, abs_rpow_eq_exp hx, abs_rpow_eq_exp v1, ← Real.exp_neg, ← Real.exp_add, l0]
    first | done | (congr 1; ring)
  · have core : Real.exp (0) * (|x| ^ (j * p) * |a + b * x ^ n| ^ p) = (a * x ^ j + b * x ^ (j + n)) ^ p := by
      simp only [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hQ0, abs_rpow_eq_exp hx, abs_rpow_eq_exp v1, ← Real.exp_neg, ← Real.exp_add, l0]
      first | done | (congr 1; ring)
    linear_combination ((e * x) ^ m * (c + d * x ^ n) ^ q) * core

end OSR.Rubi
