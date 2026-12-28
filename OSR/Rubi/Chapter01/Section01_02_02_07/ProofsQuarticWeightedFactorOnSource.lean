module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_07.StatedAbsoluteValues
public import OSR.Rubi.Chapter01.Section01_02_02_07.StatedRules029To055AndUnreleasedRules041To042AndVersion4_16Rules002To004
public import OSR.Toolkit.LinearCombination
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.RealRootSigns
import OSR.Toolkit.RealRule

@[expose] public section

/-! # Weighted factorization at the written quartic divisors -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The normalized factors use only the written coefficient divisors and the power-domain conditions. -/
def rubi01_02_02_07Version4_16Rule003PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingAtWrittenScales : CalculusRule := { rubi01_02_02_07Version4_16Rule003PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting with
  id := "integration.rubi01_02_02_07Version4_16Rule003PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingAtWrittenScales"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p:3"
  conditions := [.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .int (.var "p"),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0)] }

noncomputable def rubi01_02_02_07Version4_16Rule003PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingAtWrittenScales.heads : List HeadSemantics := rubi01_02_02_07Version4_16Rule003PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting.heads

theorem rubi01_02_02_07Version4_16Rule003PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingAtWrittenScales_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_07Version4_16Rule003PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingAtWrittenScales.conditions rubi01_02_02_07Version4_16Rule003PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingAtWrittenScales.body rubi01_02_02_07Version4_16Rule003PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingAtWrittenScales.result rubi01_02_02_07Version4_16Rule003PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingAtWrittenScales.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_07Version4_16Rule003PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingAtWrittenScales, rubi01_02_02_07Version4_16Rule003PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.and_false, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "b" = b, env "c" = c,
      env "p" = p at *
  obtain ⟨hbal, ⟨j, rfl⟩, hd, he⟩ := hc
  obtain ⟨⟨hW, hL⟩, hQ⟩ := hF
  let B := d + e * x ^ 2
  let C := a * d⁻¹ + c * e⁻¹ * x ^ 2
  have H : a + b * x ^ 2 + c * x ^ 4 = B * C := by
    dsimp [B, C]
    field_simp
    linear_combination -x ^ 2 * hbal
  have hC := right_ne_zero_of_mul (H ▸ L.pow.ne_zero _ _ hQ)
  have h1 := L.pow_eq_of_zpow_eq (e := (j : 𝕜)) j hC rfl rfl
  have h2 := L.shift (v := B) (e := (j : 𝕜) + q) 1 j hL rfl (by push_cast; ring) rfl
  refine ⟨⟨⟨hW, h2.1⟩, ⟨hd, he⟩, h1.1⟩, ?_⟩
  rw [h2.2, h1.2, H, L.pow.pow_int, mul_zpow, zpow_one]
  ring

theorem rubi01_02_02_07Version4_16Rule003PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingAtWrittenScales_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_07Version4_16Rule003PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingAtWrittenScales.heads rubi01_02_02_07Version4_16Rule003PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingAtWrittenScales .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_07Version4_16Rule003PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingAtWrittenScales.heads, rubi01_02_02_07Version4_16Rule003PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting.heads], fun E _ => rubi01_02_02_07Version4_16Rule003PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingAtWrittenScales_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_02_02_07Version4_16Rule003PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingAtWrittenScales_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_07Version4_16Rule003PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingAtWrittenScales.heads rubi01_02_02_07Version4_16Rule003PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingAtWrittenScales .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_07Version4_16Rule003PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingAtWrittenScales.heads, rubi01_02_02_07Version4_16Rule003PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting.heads], fun E _ => rubi01_02_02_07Version4_16Rule003PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingAtWrittenScales_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The normalized factors use only the written coefficient divisors and the power-domain conditions. -/
def rubi01_02_02_07Version4_16Rule004PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingAtWrittenScales : CalculusRule := { rubi01_02_02_07Version4_16Rule004PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting with
  id := "integration.rubi01_02_02_07Version4_16Rule004PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingAtWrittenScales"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p:4"
  conditions := [.eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .int (.var "p"),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0)] }

noncomputable def rubi01_02_02_07Version4_16Rule004PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingAtWrittenScales.heads : List HeadSemantics := rubi01_02_02_07Version4_16Rule004PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting.heads

theorem rubi01_02_02_07Version4_16Rule004PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingAtWrittenScales_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_07Version4_16Rule004PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingAtWrittenScales.conditions rubi01_02_02_07Version4_16Rule004PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingAtWrittenScales.body rubi01_02_02_07Version4_16Rule004PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingAtWrittenScales.result rubi01_02_02_07Version4_16Rule004PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingAtWrittenScales.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_07Version4_16Rule004PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingAtWrittenScales, rubi01_02_02_07Version4_16Rule004PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.and_false, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "c" = c, env "p" = p at *
  obtain ⟨hbal, ⟨j, rfl⟩, hd, he⟩ := hc
  obtain ⟨⟨hW, hL⟩, hQ⟩ := hF
  let B := d + e * x ^ 2
  let C := a * d⁻¹ + c * e⁻¹ * x ^ 2
  have H : a + c * x ^ 4 = B * C := by
    dsimp [B, C]
    field_simp
    linear_combination -x ^ 2 * hbal
  have hC := right_ne_zero_of_mul (H ▸ L.pow.ne_zero _ _ hQ)
  have h1 := L.pow_eq_of_zpow_eq (e := (j : 𝕜)) j hC rfl rfl
  have h2 := L.shift (v := B) (e := (j : 𝕜) + q) 1 j hL rfl (by push_cast; ring) rfl
  refine ⟨⟨⟨hW, h2.1⟩, ⟨hd, he⟩, h1.1⟩, ?_⟩
  rw [h2.2, h1.2, H, L.pow.pow_int, mul_zpow, zpow_one]
  ring

theorem rubi01_02_02_07Version4_16Rule004PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingAtWrittenScales_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_07Version4_16Rule004PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingAtWrittenScales.heads rubi01_02_02_07Version4_16Rule004PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingAtWrittenScales .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_07Version4_16Rule004PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingAtWrittenScales.heads, rubi01_02_02_07Version4_16Rule004PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting.heads], fun E _ => rubi01_02_02_07Version4_16Rule004PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingAtWrittenScales_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_02_02_07Version4_16Rule004PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingAtWrittenScales_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_07Version4_16Rule004PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingAtWrittenScales.heads rubi01_02_02_07Version4_16Rule004PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingAtWrittenScales .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_07Version4_16Rule004PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingAtWrittenScales.heads, rubi01_02_02_07Version4_16Rule004PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting.heads], fun E _ => rubi01_02_02_07Version4_16Rule004PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingAtWrittenScales_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The normalized factors use only the written coefficient divisors and the power-domain conditions. -/
def rubi01_02_02_07Version4_16Rule005PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingCorrectedWithDefinedIntegerPart : CalculusRule := { rubi01_02_02_07Version4_16Rule005PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingCorrected with
  id := "integration.rubi01_02_02_07Version4_16Rule005PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingCorrectedWithDefinedIntegerPart"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p:5"
  conditions := [.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .or (.int (.fn "k" (.args [(.var "p")]))) (.nint (.fn "k" (.args [(.var "p")]))),
    .nint (.var "p"),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0)] }

noncomputable def rubi01_02_02_07Version4_16Rule005PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingCorrectedWithDefinedIntegerPart.heads : List HeadSemantics := rubi01_02_02_07Version4_16Rule005PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingCorrected.heads

theorem rubi01_02_02_07Version4_16Rule005PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingCorrectedWithDefinedIntegerPart_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_07Version4_16Rule005PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingCorrectedWithDefinedIntegerPart.heads rubi01_02_02_07Version4_16Rule005PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingCorrectedWithDefinedIntegerPart .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_07Version4_16Rule005PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingCorrectedWithDefinedIntegerPart.heads, rubi01_02_02_07Version4_16Rule005PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingCorrected.heads, Heads.isPolynomial], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).reduction_holds_of_factor_values (by decide) fun env hc t _ => ?_
  simp only [rubi01_02_02_07Version4_16Rule005PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingCorrectedWithDefinedIntegerPart, rubi01_02_02_07Version4_16Rule005PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingCorrected, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc ⊢
  generalize env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  generalize (FieldInterpretation.real.withHeadInterpretation E).ext.fn "k" [p] = k at *
  simp only [realWithHeads_pow_eq, realWithHeads_pow_defined_iff, withHeadInterpretation_abs, withHeadInterpretation_abs_defined, root_two_eq_sqrt_withHeadInterpretation, root_two_defined_iff_nonneg_withHeadInterpretation, true_and, and_true] at hc ⊢
  obtain ⟨c0, c1, c2, c3, c4⟩ := hc
  have hkdef := c1.elim And.left And.left
  refine ⟨Real.exp (0), .of_forall fun x hF => ?_⟩
  try casesm* _ ∧ _
  have w2 : d + e * x ^ 2 ≠ 0 := ne_zero_of_rpow_defined (by assumption)
  have hQ0 : 0 < a + b * x ^ 2 + c * x ^ 4 :=
    RealRule.pos_of_not_int (p := p) c2 (by assumption)
  have e0 : a + b * x ^ 2 + c * x ^ 4 = (d + e * x ^ 2) * (a * d⁻¹ + c * x ^ 2 * e⁻¹) := by
    have hv0 : a = (d * (b * e + (-1) * c * d)) / (e ^ 2) := by
      rw [eq_div_iff ((pow_ne_zero 2 c4))]; linear_combination c0
    rw [hv0]
    first | (field_simp; done) | (field_simp; ring)
  have v3 : a * d⁻¹ + c * x ^ 2 * e⁻¹ ≠ 0 := by
    intro h0; have h1 := hQ0.ne'; rw [e0] at h1; first | (simp [h0] at h1; done) | (rw [h0] at h1; simp at h1)
  have l0 : Real.log (a + b * x ^ 2 + c * x ^ 4) = (Real.log (d + e * x ^ 2) + Real.log (a * d⁻¹ + c * x ^ 2 * e⁻¹)) := by
    rw [e0]
    exact ((Real.log_mul w2 v3).trans (congrArg₂ (· + ·) rfl rfl))
  have ax : ∀ {v : ℝ}, v ≠ 0 → 0 < |v| := abs_pos.2
  refine ⟨?_, ?_, ?_, ?_⟩
  · repeat' apply And.intro
    all_goals first
      | assumption
      | trivial
      | exact abs_nonneg _
      | exact .inl hQ0
      | exact hQ0.le
      | exact .inl (ax (by first | assumption | simp [*]))
      | exact .inr ⟨by first | assumption | simp [*], by assumption⟩
      | (show _ ≠ (0 : ℝ); positivity)
      | (simp [*]; done)
      | (intro h0; simp only [h0, mul_zero, zero_mul, inv_zero, eq_self, not_true_eq_false] at *)
  · repeat' apply And.intro
    all_goals first
      | assumption
      | trivial
      | exact abs_nonneg _
      | exact .inl hQ0
      | exact hQ0.le
      | exact .inl (ax (by first | assumption | simp [*]))
      | exact .inr ⟨by first | assumption | simp [*], by assumption⟩
      | (show _ ≠ (0 : ℝ); positivity)
      | (simp [*]; done)
      | (intro h0; simp only [h0, mul_zero, zero_mul, inv_zero, eq_self, not_true_eq_false] at *)
  · simp only [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hQ0, abs_rpow_eq_exp w2, abs_rpow_eq_exp v3, ← Real.exp_neg, ← Real.exp_add, l0]
    first | done | (congr 1; ring)
  · have core : Real.exp (0) * (|d + e * x ^ 2| ^ p * |a * d⁻¹ + c * x ^ 2 * e⁻¹| ^ p) = (a + b * x ^ 2 + c * x ^ 4) ^ p := by
      simp only [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hQ0, abs_rpow_eq_exp w2, abs_rpow_eq_exp v3, ← Real.exp_neg, ← Real.exp_add, l0]
      first | done | (congr 1; ring)
    first
      | linear_combination (((FieldInterpretation.real.withHeadInterpretation E).ext.fn "Px" [x]) * (d + e * x ^ 2) ^ q) * core
      | (simp only [mul_inv] at core ⊢; linear_combination (((FieldInterpretation.real.withHeadInterpretation E).ext.fn "Px" [x]) * (d + e * x ^ 2) ^ q) * core)
      | (rw [← core]; ring)

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The normalized factors use only the written coefficient divisors and the power-domain conditions. -/
def rubi01_02_02_07Version4_16Rule006PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingCorrectedWithDefinedIntegerPart : CalculusRule := { rubi01_02_02_07Version4_16Rule006PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingCorrected with
  id := "integration.rubi01_02_02_07Version4_16Rule006PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingCorrectedWithDefinedIntegerPart"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p:6"
  conditions := [.eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .or (.int (.fn "k" (.args [(.var "p")]))) (.nint (.fn "k" (.args [(.var "p")]))),
    .nint (.var "p"),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0)] }

noncomputable def rubi01_02_02_07Version4_16Rule006PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingCorrectedWithDefinedIntegerPart.heads : List HeadSemantics := rubi01_02_02_07Version4_16Rule006PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingCorrected.heads

theorem rubi01_02_02_07Version4_16Rule006PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingCorrectedWithDefinedIntegerPart_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_07Version4_16Rule006PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingCorrectedWithDefinedIntegerPart.heads rubi01_02_02_07Version4_16Rule006PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingCorrectedWithDefinedIntegerPart .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_07Version4_16Rule006PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingCorrectedWithDefinedIntegerPart.heads, rubi01_02_02_07Version4_16Rule006PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingCorrected.heads, Heads.isPolynomial], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).reduction_holds_of_factor_values (by decide) fun env hc t _ => ?_
  simp only [rubi01_02_02_07Version4_16Rule006PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingCorrectedWithDefinedIntegerPart, rubi01_02_02_07Version4_16Rule006PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingCorrected, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc ⊢
  generalize env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "c" = c, env "p" = p at *
  generalize (FieldInterpretation.real.withHeadInterpretation E).ext.fn "k" [p] = k at *
  simp only [realWithHeads_pow_eq, realWithHeads_pow_defined_iff, withHeadInterpretation_abs, withHeadInterpretation_abs_defined, root_two_eq_sqrt_withHeadInterpretation, root_two_defined_iff_nonneg_withHeadInterpretation, true_and, and_true] at hc ⊢
  obtain ⟨c0, c1, c2, c3, c4⟩ := hc
  have hkdef := c1.elim And.left And.left
  refine ⟨Real.exp (0), .of_forall fun x hF => ?_⟩
  try casesm* _ ∧ _
  have w2 : d + e * x ^ 2 ≠ 0 := ne_zero_of_rpow_defined (by assumption)
  have hQ0 : 0 < a + c * x ^ 4 :=
    RealRule.pos_of_not_int (p := p) c2 (by assumption)
  have e0 : a + c * x ^ 4 = (d + e * x ^ 2) * (a * d⁻¹ + c * x ^ 2 * e⁻¹) := by
    have hv0 : a = ((-1) * c * d ^ 2) / (e ^ 2) := by
      rw [eq_div_iff ((pow_ne_zero 2 c4))]; linear_combination c0
    rw [hv0]
    first | (field_simp; done) | (field_simp; ring)
  have v3 : a * d⁻¹ + c * x ^ 2 * e⁻¹ ≠ 0 := by
    intro h0; have h1 := hQ0.ne'; rw [e0] at h1; first | (simp [h0] at h1; done) | (rw [h0] at h1; simp at h1)
  have l0 : Real.log (a + c * x ^ 4) = (Real.log (d + e * x ^ 2) + Real.log (a * d⁻¹ + c * x ^ 2 * e⁻¹)) := by
    rw [e0]
    exact ((Real.log_mul w2 v3).trans (congrArg₂ (· + ·) rfl rfl))
  have ax : ∀ {v : ℝ}, v ≠ 0 → 0 < |v| := abs_pos.2
  refine ⟨?_, ?_, ?_, ?_⟩
  · repeat' apply And.intro
    all_goals first
      | assumption
      | trivial
      | exact abs_nonneg _
      | exact .inl hQ0
      | exact hQ0.le
      | exact .inl (ax (by first | assumption | simp [*]))
      | exact .inr ⟨by first | assumption | simp [*], by assumption⟩
      | (show _ ≠ (0 : ℝ); positivity)
      | (simp [*]; done)
      | (intro h0; simp only [h0, mul_zero, zero_mul, inv_zero, eq_self, not_true_eq_false] at *)
  · repeat' apply And.intro
    all_goals first
      | assumption
      | trivial
      | exact abs_nonneg _
      | exact .inl hQ0
      | exact hQ0.le
      | exact .inl (ax (by first | assumption | simp [*]))
      | exact .inr ⟨by first | assumption | simp [*], by assumption⟩
      | (show _ ≠ (0 : ℝ); positivity)
      | (simp [*]; done)
      | (intro h0; simp only [h0, mul_zero, zero_mul, inv_zero, eq_self, not_true_eq_false] at *)
  · simp only [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hQ0, abs_rpow_eq_exp w2, abs_rpow_eq_exp v3, ← Real.exp_neg, ← Real.exp_add, l0]
    first | done | (congr 1; ring)
  · have core : Real.exp (0) * (|d + e * x ^ 2| ^ p * |a * d⁻¹ + c * x ^ 2 * e⁻¹| ^ p) = (a + c * x ^ 4) ^ p := by
      simp only [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hQ0, abs_rpow_eq_exp w2, abs_rpow_eq_exp v3, ← Real.exp_neg, ← Real.exp_add, l0]
      first | done | (congr 1; ring)
    first
      | linear_combination (((FieldInterpretation.real.withHeadInterpretation E).ext.fn "Px" [x]) * (d + e * x ^ 2) ^ q) * core
      | (simp only [mul_inv] at core ⊢; linear_combination (((FieldInterpretation.real.withHeadInterpretation E).ext.fn "Px" [x]) * (d + e * x ^ 2) ^ q) * core)
      | (rw [← core]; ring)

end OSR.Rubi
