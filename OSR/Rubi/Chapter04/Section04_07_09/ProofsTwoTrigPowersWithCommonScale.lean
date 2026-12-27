module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_07_09.StatedRules003To104
public import OSR.Toolkit.ImaginaryVariable
public import OSR.Toolkit.ReductionScale
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ExponentialForm

@[expose] public section

/-! # Rubi §4.7.9: expanding two trigonometric powers using a common positive scale -/

noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- A common positive scaling of two bases factors as one power at the sum
of the exponents. Definedness comes from the two original powers. -/
private theorem common_positive_power_scale {𝕜 : Type} [NontriviallyNormedField 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I}
    (A : PowerAlgebraLaws I P) (S : PositiveScaleLaws I P) {c u v p q : 𝕜}
    (hc : I.lt 0 c) (hc0 : c ≠ 0) (hp : P.powDefined u p) (hq : P.powDefined v q) :
    P.powDefined (c * v) q ∧ P.powDefined (c * u) p ∧
      P.powDefined c (p + q) ∧ P.pow c (p + q) ≠ 0 ∧
      (P.pow c (p + q))⁻¹ * (P.pow (c * v) q * P.pow (c * u) p) =
        P.pow u p * P.pow v q := by
  have hu := S.scale c u p (.inr hc) hc0 hp
  have hv := S.scale c v q (.inr hc) hc0 hq
  obtain ⟨h1, e1⟩ := A.mul_base c u p (.inr hc) hu hp
  obtain ⟨h2, e2⟩ := A.mul_base c v q (.inr hc) hv hq
  obtain ⟨hd, e⟩ := A.add c p q h1 h2
  have h0 := A.ne_zero c (p + q) hd
  refine ⟨hv, hu, hd, h0, ?_⟩
  rw [e1, e2]
  calc
    _ = (P.pow c (p + q))⁻¹ * (P.pow c (p + q) * (P.pow u p * P.pow v q)) := by
      rw [e]; ring
    _ = _ := inv_mul_cancel_left₀ h0 _


variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- Expand the two trigonometric factors using a common positive factor of two. -/
def rubi04_07_09Rule039TwoSinPowersRewritingWithPositiveScale : CalculusRule := { rubi04_07_09Rule039TwoSinPowersRewriting with
  id := "integration.rubi04_07_09Rule039TwoSinPowersRewritingWithPositiveScale"
  conditions := [] }

/-- The expansion uses the interpreted imaginary unit. -/
noncomputable def rubi04_07_09Rule039TwoSinPowersRewritingWithPositiveScale.heads : List HeadSemantics := rubi04_07_09Rule039TwoSinPowersRewriting.heads

theorem rubi04_07_09Rule039TwoSinPowersRewritingWithPositiveScale_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (H : EulerFormulaLaw I)
    (S : PositiveScaleLaws I P) (S2 : I.lt 0 2) :
    ReductionHoldsForAllExponents I P "x" (rubi04_07_09Rule039TwoSinPowersRewritingWithPositiveScale.withImaginaryVariable "ι").conditions
      (rubi04_07_09Rule039TwoSinPowersRewritingWithPositiveScale.withImaginaryVariable "ι").body (rubi04_07_09Rule039TwoSinPowersRewritingWithPositiveScale.withImaginaryVariable "ι").result
      (rubi04_07_09Rule039TwoSinPowersRewritingWithPositiveScale.withImaginaryVariable "ι").integrals := by
  refine L.reduction_holds (derivative% (rubi04_07_09Rule039TwoSinPowersRewriting.withImaginaryVariable "ι")) rfl (by decide)
    fun env hc x hF => ?_
  simp only [CalculusRule.withImaginaryVariable, substituteImaginaryVariable, substituteImaginaryVariableInCondition, and_self, rubi04_07_09Rule039TwoSinPowersRewritingWithPositiveScale, rubi04_07_09Rule039TwoSinPowersRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg, pow_eq_zero_iff, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "p" = p, env "c" = c, env "d" = d, env "q" = q, env "ι" = ι at *
  have hι := hc
  obtain ⟨hp, hq⟩ := hF
  obtain ⟨X0, E0⟩ : ∃ X, ExponentialForm I ι (a + b * x) X := ⟨_, L.exponentialForm_exp_imaginary_mul H hι _⟩
  have X00 := E0.ne
  have s0 := E0.sin (a + b * x) rfl
  have c0 := E0.cos (a + b * x) rfl
  have x0 := E0.exp (1) (ι * (a + b * x)) (by push_cast; ring)
  obtain ⟨X1, E1⟩ : ∃ X, ExponentialForm I ι (c + d * x) X := ⟨_, L.exponentialForm_exp_imaginary_mul H hι _⟩
  have X10 := E1.ne
  have s1 := E1.sin (c + d * x) rfl
  have c1 := E1.cos (c + d * x) rfl
  have x1 := E1.exp (1) (ι * (c + d * x)) (by push_cast; ring)
  have b0 : (ι * X0⁻¹ - ι * X0) = 2 * I.sin (a + b * x) := by rw [s0]; ring
  have b1 : (ι * X1⁻¹ - ι * X1) = 2 * I.sin (c + d * x) := by rw [s1]; ring
  rw [x0, x1]
  simp only [zpow_neg, zpow_one, zpow_ofNat, Int.reduceNeg, pow_one]
  rw [b0, b1]
  obtain ⟨hq2, hp2, hs, hs0, eq⟩ := common_positive_power_scale L.alg S S2 two_ne_zero hp hq
  exact ⟨⟨⟨X10, hq2⟩, ⟨X00, hp2⟩⟩, ⟨hs, hs0⟩, eq⟩

theorem rubi04_07_09Rule039TwoSinPowersRewritingWithPositiveScale_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_09Rule039TwoSinPowersRewritingWithPositiveScale.heads rubi04_07_09Rule039TwoSinPowersRewritingWithPositiveScale .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_09Rule039TwoSinPowersRewritingWithPositiveScale.heads, rubi04_07_09Rule039TwoSinPowersRewriting.heads, Heads.imaginaryUnit], fun E hE =>
    reductionHoldsForAllExponents_imaginary_complex (z := "ι") hE (by simp [rubi04_07_09Rule039TwoSinPowersRewritingWithPositiveScale.heads, rubi04_07_09Rule039TwoSinPowersRewriting.heads]) rubi04_07_09Rule039TwoSinPowersRewritingWithPositiveScale (by decide)
      (by decide) (rubi04_07_09Rule039TwoSinPowersRewritingWithPositiveScale_holds_of_laws (InterpretationLaws.complexWithHeads E) (EulerFormulaLaw.complexWithHeads E) (PositiveScaleLaws.complexWithHeads E) (by simp [FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation]))⟩

/-- Expand the two trigonometric factors using a common positive factor of two. -/
def rubi04_07_09Rule040TwoCosPowersRewritingWithPositiveScale : CalculusRule := { rubi04_07_09Rule040TwoCosPowersRewriting with
  id := "integration.rubi04_07_09Rule040TwoCosPowersRewritingWithPositiveScale"
  conditions := [] }

/-- The expansion uses the interpreted imaginary unit. -/
noncomputable def rubi04_07_09Rule040TwoCosPowersRewritingWithPositiveScale.heads : List HeadSemantics := rubi04_07_09Rule040TwoCosPowersRewriting.heads

theorem rubi04_07_09Rule040TwoCosPowersRewritingWithPositiveScale_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (H : EulerFormulaLaw I)
    (S : PositiveScaleLaws I P) (S2 : I.lt 0 2) :
    ReductionHoldsForAllExponents I P "x" (rubi04_07_09Rule040TwoCosPowersRewritingWithPositiveScale.withImaginaryVariable "ι").conditions
      (rubi04_07_09Rule040TwoCosPowersRewritingWithPositiveScale.withImaginaryVariable "ι").body (rubi04_07_09Rule040TwoCosPowersRewritingWithPositiveScale.withImaginaryVariable "ι").result
      (rubi04_07_09Rule040TwoCosPowersRewritingWithPositiveScale.withImaginaryVariable "ι").integrals := by
  refine L.reduction_holds (derivative% (rubi04_07_09Rule040TwoCosPowersRewriting.withImaginaryVariable "ι")) rfl (by decide)
    fun env hc x hF => ?_
  simp only [CalculusRule.withImaginaryVariable, substituteImaginaryVariable, substituteImaginaryVariableInCondition, and_self, rubi04_07_09Rule040TwoCosPowersRewritingWithPositiveScale, rubi04_07_09Rule040TwoCosPowersRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg, pow_eq_zero_iff, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "p" = p, env "c" = c, env "d" = d, env "q" = q, env "ι" = ι at *
  have hι := hc
  obtain ⟨hp, hq⟩ := hF
  obtain ⟨X0, E0⟩ : ∃ X, ExponentialForm I ι (a + b * x) X := ⟨_, L.exponentialForm_exp_imaginary_mul H hι _⟩
  have X00 := E0.ne
  have s0 := E0.sin (a + b * x) rfl
  have c0 := E0.cos (a + b * x) rfl
  have x0 := E0.exp (-1) (-(ι * (a + b * x))) (by push_cast; ring)
  have x1 := E0.exp (1) (ι * (a + b * x)) (by push_cast; ring)
  obtain ⟨X1, E1⟩ : ∃ X, ExponentialForm I ι (c + d * x) X := ⟨_, L.exponentialForm_exp_imaginary_mul H hι _⟩
  have X10 := E1.ne
  have s1 := E1.sin (c + d * x) rfl
  have c1 := E1.cos (c + d * x) rfl
  have x2 := E1.exp (-1) (-(ι * (c + d * x))) (by push_cast; ring)
  have x3 := E1.exp (1) (ι * (c + d * x)) (by push_cast; ring)
  have b0 : (X0⁻¹ + X0) = 2 * I.cos (a + b * x) := by rw [c0]; ring
  have b1 : (X1⁻¹ + X1) = 2 * I.cos (c + d * x) := by rw [c1]; ring
  rw [x0, x1, x2, x3]
  simp only [zpow_neg, zpow_one, zpow_ofNat, Int.reduceNeg, pow_one]
  rw [b0, b1]
  obtain ⟨hq2, hp2, hs, hs0, eq⟩ := common_positive_power_scale L.alg S S2 two_ne_zero hp hq
  exact ⟨⟨hq2, hp2⟩, ⟨hs, hs0⟩, eq⟩

theorem rubi04_07_09Rule040TwoCosPowersRewritingWithPositiveScale_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_09Rule040TwoCosPowersRewritingWithPositiveScale.heads rubi04_07_09Rule040TwoCosPowersRewritingWithPositiveScale .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_09Rule040TwoCosPowersRewritingWithPositiveScale.heads, rubi04_07_09Rule040TwoCosPowersRewriting.heads, Heads.imaginaryUnit], fun E hE =>
    reductionHoldsForAllExponents_imaginary_complex (z := "ι") hE (by simp [rubi04_07_09Rule040TwoCosPowersRewritingWithPositiveScale.heads, rubi04_07_09Rule040TwoCosPowersRewriting.heads]) rubi04_07_09Rule040TwoCosPowersRewritingWithPositiveScale (by decide)
      (by decide) (rubi04_07_09Rule040TwoCosPowersRewritingWithPositiveScale_holds_of_laws (InterpretationLaws.complexWithHeads E) (EulerFormulaLaw.complexWithHeads E) (PositiveScaleLaws.complexWithHeads E) (by simp [FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation]))⟩

/-- Expand the two trigonometric factors using a common positive factor of two. -/
def rubi04_07_09Rule041SinPowerTimesCosPowerRewritingWithPositiveScale : CalculusRule := { rubi04_07_09Rule041SinPowerTimesCosPowerRewriting with
  id := "integration.rubi04_07_09Rule041SinPowerTimesCosPowerRewritingWithPositiveScale"
  conditions := [] }

/-- The expansion uses the interpreted imaginary unit. -/
noncomputable def rubi04_07_09Rule041SinPowerTimesCosPowerRewritingWithPositiveScale.heads : List HeadSemantics := rubi04_07_09Rule041SinPowerTimesCosPowerRewriting.heads

theorem rubi04_07_09Rule041SinPowerTimesCosPowerRewritingWithPositiveScale_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (H : EulerFormulaLaw I)
    (S : PositiveScaleLaws I P) (S2 : I.lt 0 2) :
    ReductionHoldsForAllExponents I P "x" (rubi04_07_09Rule041SinPowerTimesCosPowerRewritingWithPositiveScale.withImaginaryVariable "ι").conditions
      (rubi04_07_09Rule041SinPowerTimesCosPowerRewritingWithPositiveScale.withImaginaryVariable "ι").body (rubi04_07_09Rule041SinPowerTimesCosPowerRewritingWithPositiveScale.withImaginaryVariable "ι").result
      (rubi04_07_09Rule041SinPowerTimesCosPowerRewritingWithPositiveScale.withImaginaryVariable "ι").integrals := by
  refine L.reduction_holds (derivative% (rubi04_07_09Rule041SinPowerTimesCosPowerRewriting.withImaginaryVariable "ι")) rfl (by decide)
    fun env hc x hF => ?_
  simp only [CalculusRule.withImaginaryVariable, substituteImaginaryVariable, substituteImaginaryVariableInCondition, and_self, rubi04_07_09Rule041SinPowerTimesCosPowerRewritingWithPositiveScale, rubi04_07_09Rule041SinPowerTimesCosPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg, pow_eq_zero_iff, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "p" = p, env "c" = c, env "d" = d, env "q" = q, env "ι" = ι at *
  have hι := hc
  obtain ⟨hp, hq⟩ := hF
  obtain ⟨X0, E0⟩ : ∃ X, ExponentialForm I ι (a + b * x) X := ⟨_, L.exponentialForm_exp_imaginary_mul H hι _⟩
  have X00 := E0.ne
  have s0 := E0.sin (a + b * x) rfl
  have c0 := E0.cos (a + b * x) rfl
  have x0 := E0.exp (1) (ι * (a + b * x)) (by push_cast; ring)
  obtain ⟨X1, E1⟩ : ∃ X, ExponentialForm I ι (c + d * x) X := ⟨_, L.exponentialForm_exp_imaginary_mul H hι _⟩
  have X10 := E1.ne
  have s1 := E1.sin (c + d * x) rfl
  have c1 := E1.cos (c + d * x) rfl
  have x1 := E1.exp (-1) (-(ι * (c + d * x))) (by push_cast; ring)
  have x2 := E1.exp (1) (ι * (c + d * x)) (by push_cast; ring)
  have b0 : (ι * X0⁻¹ - ι * X0) = 2 * I.sin (a + b * x) := by rw [s0]; ring
  have b1 : (X1⁻¹ + X1) = 2 * I.cos (c + d * x) := by rw [c1]; ring
  rw [x0, x1, x2]
  simp only [zpow_neg, zpow_one, zpow_ofNat, Int.reduceNeg, pow_one]
  rw [b0, b1]
  obtain ⟨hq2, hp2, hs, hs0, eq⟩ := common_positive_power_scale L.alg S S2 two_ne_zero hp hq
  exact ⟨⟨hq2, ⟨X00, hp2⟩⟩, ⟨hs, hs0⟩, eq⟩

theorem rubi04_07_09Rule041SinPowerTimesCosPowerRewritingWithPositiveScale_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_09Rule041SinPowerTimesCosPowerRewritingWithPositiveScale.heads rubi04_07_09Rule041SinPowerTimesCosPowerRewritingWithPositiveScale .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_09Rule041SinPowerTimesCosPowerRewritingWithPositiveScale.heads, rubi04_07_09Rule041SinPowerTimesCosPowerRewriting.heads, Heads.imaginaryUnit], fun E hE =>
    reductionHoldsForAllExponents_imaginary_complex (z := "ι") hE (by simp [rubi04_07_09Rule041SinPowerTimesCosPowerRewritingWithPositiveScale.heads, rubi04_07_09Rule041SinPowerTimesCosPowerRewriting.heads]) rubi04_07_09Rule041SinPowerTimesCosPowerRewritingWithPositiveScale (by decide)
      (by decide) (rubi04_07_09Rule041SinPowerTimesCosPowerRewritingWithPositiveScale_holds_of_laws (InterpretationLaws.complexWithHeads E) (EulerFormulaLaw.complexWithHeads E) (PositiveScaleLaws.complexWithHeads E) (by simp [FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation]))⟩

/-- Expand the two trigonometric factors using a common positive factor of two. -/
def rubi04_07_09Rule042CosPowerTimesSinPowerRewritingWithPositiveScale : CalculusRule := { rubi04_07_09Rule042CosPowerTimesSinPowerRewriting with
  id := "integration.rubi04_07_09Rule042CosPowerTimesSinPowerRewritingWithPositiveScale"
  conditions := [] }

/-- The expansion uses the interpreted imaginary unit. -/
noncomputable def rubi04_07_09Rule042CosPowerTimesSinPowerRewritingWithPositiveScale.heads : List HeadSemantics := rubi04_07_09Rule042CosPowerTimesSinPowerRewriting.heads

theorem rubi04_07_09Rule042CosPowerTimesSinPowerRewritingWithPositiveScale_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (H : EulerFormulaLaw I)
    (S : PositiveScaleLaws I P) (S2 : I.lt 0 2) :
    ReductionHoldsForAllExponents I P "x" (rubi04_07_09Rule042CosPowerTimesSinPowerRewritingWithPositiveScale.withImaginaryVariable "ι").conditions
      (rubi04_07_09Rule042CosPowerTimesSinPowerRewritingWithPositiveScale.withImaginaryVariable "ι").body (rubi04_07_09Rule042CosPowerTimesSinPowerRewritingWithPositiveScale.withImaginaryVariable "ι").result
      (rubi04_07_09Rule042CosPowerTimesSinPowerRewritingWithPositiveScale.withImaginaryVariable "ι").integrals := by
  refine L.reduction_holds (derivative% (rubi04_07_09Rule042CosPowerTimesSinPowerRewriting.withImaginaryVariable "ι")) rfl (by decide)
    fun env hc x hF => ?_
  simp only [CalculusRule.withImaginaryVariable, substituteImaginaryVariable, substituteImaginaryVariableInCondition, and_self, rubi04_07_09Rule042CosPowerTimesSinPowerRewritingWithPositiveScale, rubi04_07_09Rule042CosPowerTimesSinPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg, pow_eq_zero_iff, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "p" = p, env "c" = c, env "d" = d, env "q" = q, env "ι" = ι at *
  have hι := hc
  obtain ⟨hp, hq⟩ := hF
  obtain ⟨X0, E0⟩ : ∃ X, ExponentialForm I ι (c + d * x) X := ⟨_, L.exponentialForm_exp_imaginary_mul H hι _⟩
  have X00 := E0.ne
  have s0 := E0.sin (c + d * x) rfl
  have c0 := E0.cos (c + d * x) rfl
  have x0 := E0.exp (1) (ι * (c + d * x)) (by push_cast; ring)
  obtain ⟨X1, E1⟩ : ∃ X, ExponentialForm I ι (a + b * x) X := ⟨_, L.exponentialForm_exp_imaginary_mul H hι _⟩
  have X10 := E1.ne
  have s1 := E1.sin (a + b * x) rfl
  have c1 := E1.cos (a + b * x) rfl
  have x1 := E1.exp (-1) (-(ι * (a + b * x))) (by push_cast; ring)
  have x2 := E1.exp (1) (ι * (a + b * x)) (by push_cast; ring)
  have b0 : (ι * X0⁻¹ - ι * X0) = 2 * I.sin (c + d * x) := by rw [s0]; ring
  have b1 : (X1⁻¹ + X1) = 2 * I.cos (a + b * x) := by rw [c1]; ring
  rw [x0, x1, x2]
  simp only [zpow_neg, zpow_one, zpow_ofNat, Int.reduceNeg, pow_one]
  rw [b1, b0]
  obtain ⟨hq2, hp2, hs, hs0, eq⟩ := common_positive_power_scale L.alg S S2 two_ne_zero hp hq
  exact ⟨⟨⟨X00, hq2⟩, hp2⟩, ⟨hs, hs0⟩, eq⟩

theorem rubi04_07_09Rule042CosPowerTimesSinPowerRewritingWithPositiveScale_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_09Rule042CosPowerTimesSinPowerRewritingWithPositiveScale.heads rubi04_07_09Rule042CosPowerTimesSinPowerRewritingWithPositiveScale .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_09Rule042CosPowerTimesSinPowerRewritingWithPositiveScale.heads, rubi04_07_09Rule042CosPowerTimesSinPowerRewriting.heads, Heads.imaginaryUnit], fun E hE =>
    reductionHoldsForAllExponents_imaginary_complex (z := "ι") hE (by simp [rubi04_07_09Rule042CosPowerTimesSinPowerRewritingWithPositiveScale.heads, rubi04_07_09Rule042CosPowerTimesSinPowerRewriting.heads]) rubi04_07_09Rule042CosPowerTimesSinPowerRewritingWithPositiveScale (by decide)
      (by decide) (rubi04_07_09Rule042CosPowerTimesSinPowerRewritingWithPositiveScale_holds_of_laws (InterpretationLaws.complexWithHeads E) (EulerFormulaLaw.complexWithHeads E) (PositiveScaleLaws.complexWithHeads E) (by simp [FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation]))⟩

private theorem sin_one_slit : Complex.sin 1 ∈ Complex.slitPlane := by
  rw [← Complex.ofReal_one, ← Complex.ofReal_sin, Complex.ofReal_mem_slitPlane]
  exact Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])

private theorem cos_one_slit : Complex.cos 1 ∈ Complex.slitPlane := by
  rw [← Complex.ofReal_one, ← Complex.ofReal_cos, Complex.ofReal_mem_slitPlane]
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩

example :
    let env : String → ℂ := fun k => if k = "a" ∨ k = "c" then 1
      else if k = "p" then 1/2 else if k = "q" then 1/3 else 0
    AllConditionsHold .complex .complex env rubi04_07_09Rule039TwoSinPowersRewritingWithPositiveScale.conditions ∧
      TermIsDefined .complex .complex env rubi04_07_09Rule039TwoSinPowersRewritingWithPositiveScale.body := by
  norm_num [rubi04_07_09Rule039TwoSinPowersRewritingWithPositiveScale, rubi04_07_09Rule039TwoSinPowersRewriting,
    AllConditionsHold, ConditionHolds, TermIsDefined, DefinedWithPowers,
    evalWithPowers, exprValue, FieldInterpretation.complex, PowerExtension.complex,
    sin_one_slit, cos_one_slit]

example :
    let env : String → ℂ := fun k => if k = "a" ∨ k = "c" then 1
      else if k = "p" then 1/2 else if k = "q" then 1/3 else 0
    AllConditionsHold .complex .complex env rubi04_07_09Rule040TwoCosPowersRewritingWithPositiveScale.conditions ∧
      TermIsDefined .complex .complex env rubi04_07_09Rule040TwoCosPowersRewritingWithPositiveScale.body := by
  norm_num [rubi04_07_09Rule040TwoCosPowersRewritingWithPositiveScale, rubi04_07_09Rule040TwoCosPowersRewriting,
    AllConditionsHold, ConditionHolds, TermIsDefined, DefinedWithPowers,
    evalWithPowers, exprValue, FieldInterpretation.complex, PowerExtension.complex,
    sin_one_slit, cos_one_slit]

example :
    let env : String → ℂ := fun k => if k = "a" ∨ k = "c" then 1
      else if k = "p" then 1/2 else if k = "q" then 1/3 else 0
    AllConditionsHold .complex .complex env rubi04_07_09Rule041SinPowerTimesCosPowerRewritingWithPositiveScale.conditions ∧
      TermIsDefined .complex .complex env rubi04_07_09Rule041SinPowerTimesCosPowerRewritingWithPositiveScale.body := by
  norm_num [rubi04_07_09Rule041SinPowerTimesCosPowerRewritingWithPositiveScale, rubi04_07_09Rule041SinPowerTimesCosPowerRewriting,
    AllConditionsHold, ConditionHolds, TermIsDefined, DefinedWithPowers,
    evalWithPowers, exprValue, FieldInterpretation.complex, PowerExtension.complex,
    sin_one_slit, cos_one_slit]

example :
    let env : String → ℂ := fun k => if k = "a" ∨ k = "c" then 1
      else if k = "p" then 1/2 else if k = "q" then 1/3 else 0
    AllConditionsHold .complex .complex env rubi04_07_09Rule042CosPowerTimesSinPowerRewritingWithPositiveScale.conditions ∧
      TermIsDefined .complex .complex env rubi04_07_09Rule042CosPowerTimesSinPowerRewritingWithPositiveScale.body := by
  norm_num [rubi04_07_09Rule042CosPowerTimesSinPowerRewritingWithPositiveScale, rubi04_07_09Rule042CosPowerTimesSinPowerRewriting,
    AllConditionsHold, ConditionHolds, TermIsDefined, DefinedWithPowers,
    evalWithPowers, exprValue, FieldInterpretation.complex, PowerExtension.complex,
    sin_one_slit, cos_one_slit]

end OSR.Rubi
