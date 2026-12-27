module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter02.Section02_03.StatedRules077To111AndUnreleasedRule090OfExpOfPowersOfLinearInLogAndGeneralForms
public import OSR.Rubi.Chapter02.Section02_03.StatedVersion4_16Rules001To061WithExp
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.ExponentialBases
import OSR.FractionalPower.RealCounterexample

@[expose] public section
noncomputable section

/-! # Rubi section 2.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus Filter Topology

end

section
open OSR OSR.Calculus Filter Topology

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 2.3 #88: rewriting as the same integral. -/
theorem rubi02_03Rule110PowerOfLinearInExpOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi02_03Rule110PowerOfLinearInExpOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticUnevaluated.conditions
      rubi02_03Rule110PowerOfLinearInExpOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticUnevaluated.body rubi02_03Rule110PowerOfLinearInExpOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticUnevaluated.result
      rubi02_03Rule110PowerOfLinearInExpOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi02_03Rule110PowerOfLinearInExpOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "A" = A, env "B" = B, env "C" = C, env "F" = F, env "a" = a, env "b" = b, env
    "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi02_03Rule110PowerOfLinearInExpOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticUnevaluated_holds_real : rubi02_03Rule110PowerOfLinearInExpOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticUnevaluated.HoldsForAllExponents .real :=
  rubi02_03Rule110PowerOfLinearInExpOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi02_03Rule110PowerOfLinearInExpOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticUnevaluated_holds_complex : rubi02_03Rule110PowerOfLinearInExpOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticUnevaluated.HoldsForAllExponents .complex := OSR.FractionalPower.holdsForAllExponents_of_doubled_exponents ["F"] ["c"] (by decide) <|
  rubi02_03Rule110PowerOfLinearInExpOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- 2.3 #89: rewriting as the same integral. -/
theorem rubi02_03Rule111PowerOfLinearInExpOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi02_03Rule111PowerOfLinearInExpOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialUnevaluated.conditions
      rubi02_03Rule111PowerOfLinearInExpOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialUnevaluated.body rubi02_03Rule111PowerOfLinearInExpOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialUnevaluated.result
      rubi02_03Rule111PowerOfLinearInExpOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi02_03Rule111PowerOfLinearInExpOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "A" = A, env "C" = C, env "F" = F, env "a" = a, env "b" = b, env "c" = c, env
    "d" = d, env "e" = e, env "f" = f, env "g" = g, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi02_03Rule111PowerOfLinearInExpOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialUnevaluated_holds_real : rubi02_03Rule111PowerOfLinearInExpOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialUnevaluated.HoldsForAllExponents .real :=
  rubi02_03Rule111PowerOfLinearInExpOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi02_03Rule111PowerOfLinearInExpOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialUnevaluated_holds_complex : rubi02_03Rule111PowerOfLinearInExpOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialUnevaluated.HoldsForAllExponents .complex := OSR.FractionalPower.holdsForAllExponents_of_doubled_exponents ["F"] ["c"] (by decide) <|
  rubi02_03Rule111PowerOfLinearInExpOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

end

end OSR.Rubi

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi02_03Version4_16Rule061FunctionOverLinearInExpRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi02_03Version4_16Rule061FunctionOverLinearInExpRewriting.conditions rubi02_03Version4_16Rule061FunctionOverLinearInExpRewriting.body rubi02_03Version4_16Rule061FunctionOverLinearInExpRewriting.result rubi02_03Version4_16Rule061FunctionOverLinearInExpRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi02_03Version4_16Rule061FunctionOverLinearInExpRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.and_false, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "F" = F, env "v0" = v0, env "v1" = v1, env "c" = c at *
  obtain ⟨H1, H2, H3, H4, H5⟩ := hc
  obtain ⟨H6, ⟨H7, H8⟩, H9⟩ := hF
  have hp1 := L.shift (v := F) (e := -1 * (v0 + v1 * x)) (r := (P.pow F (v0 + v1
      * x))⁻¹) (-1) 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp2 := L.shift (v := F) (e := 2 * (v0 + v1 * x)) (r := P.pow F (v0 + v1 * x) ^ 2) 2 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  simp only [hp1.2, hp2.2] at H9 ⊢
  have hx1 : P.pow F (v0 + v1 * x) ≠ 0 := (L.pow_ne H7)
  have hn1 : P.pow F (v0 + v1 * x) ^ 2 * b + P.pow F (v0 + v1 * x) * a + c ≠ 0 := fun h => H9 (by
    rw [show a + b * P.pow F (v0 + v1 * x) + c * (P.pow F (v0 + v1 * x))⁻¹ = (P.pow F (v0 + v1
        * x) ^ 2 * b + P.pow F (v0 + v1 * x) * a + c) * (1 / P.pow F (v0 + v1
        * x)) by (generalize P.pow F (v0 + v1 * x) = X1 at *; field_simp; ring), h, zero_mul])
  have hn2 : c + a * P.pow F (v0 + v1 * x) + b * P.pow F (v0 + v1
      * x) ^ 2 ≠ 0 := fun h => hn1 (by linear_combination h)
  refine ⟨⟨⟨H6, H7⟩, ⟨H7, hp2.1⟩, hn2⟩, ?_⟩
  generalize P.pow F (v0 + v1 * x) = X1 at *
  generalize I.ext.fn "u" [x] = X2 at *
  generalize eD1 : c + a * X1 + b * X1 ^ 2 = D1 at *
  generalize eD2 : a + b * X1 + c * X1⁻¹ = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rubi02_03Version4_16Rule061FunctionOverLinearInExpRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi02_03Version4_16Rule061FunctionOverLinearInExpRewriting.heads rubi02_03Version4_16Rule061FunctionOverLinearInExpRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi02_03Version4_16Rule061FunctionOverLinearInExpRewriting.heads], fun E _ => rubi02_03Version4_16Rule061FunctionOverLinearInExpRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi02_03Version4_16Rule061FunctionOverLinearInExpRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi02_03Version4_16Rule061FunctionOverLinearInExpRewriting.heads rubi02_03Version4_16Rule061FunctionOverLinearInExpRewriting .complex := OSR.FractionalPower.holdsForAllExponentsWithHeads_of_doubled_exponents ["F"] ["v0", "v1"] (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi02_03Version4_16Rule061FunctionOverLinearInExpRewriting.heads], fun E _ => rubi02_03Version4_16Rule061FunctionOverLinearInExpRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

end

end OSR.Rubi
