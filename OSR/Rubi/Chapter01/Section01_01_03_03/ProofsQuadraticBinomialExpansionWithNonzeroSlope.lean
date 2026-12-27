module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_03.StatedRules004To067
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # Expansion over a quadratic binomial -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- The written result divides by `d`; no other parameter condition is used. -/
def rubi01_01_03_03Rule034QuadraticBinomialPowerOverQuadraticBinomialExpansionNonzeroSlope : CalculusRule := { rubi01_01_03_03Rule034QuadraticBinomialPowerOverQuadraticBinomialExpansion with
  id := "integration.rubi01_01_03_03Rule034QuadraticBinomialPowerOverQuadraticBinomialExpansionNonzeroSlope"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q:24"
  conditions := [.ne (.var "d") (.int 0)] }

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_03_03Rule034QuadraticBinomialPowerOverQuadraticBinomialExpansionNonzeroSlope_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_03Rule034QuadraticBinomialPowerOverQuadraticBinomialExpansionNonzeroSlope.conditions rubi01_01_03_03Rule034QuadraticBinomialPowerOverQuadraticBinomialExpansionNonzeroSlope.body rubi01_01_03_03Rule034QuadraticBinomialPowerOverQuadraticBinomialExpansionNonzeroSlope.result rubi01_01_03_03Rule034QuadraticBinomialPowerOverQuadraticBinomialExpansionNonzeroSlope.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_03Rule034QuadraticBinomialPowerOverQuadraticBinomialExpansionNonzeroSlope, rubi01_01_03_03Rule034QuadraticBinomialPowerOverQuadraticBinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "p" = p, env "c" = c, env "d" = d at *
  have H5 := hc
  obtain ⟨H6, H7⟩ := hF
  have hp1 := L.shift (v := a + b * x ^ 2) (e := p + -1 * 1) (r := P.pow (a + b * x ^ 2) p
      * (a + b * x ^ 2)⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2]
  refine ⟨⟨hp1.1, hp1.1, H7⟩, ⟨H5, H5⟩, ?_⟩
  have hx1 : a + b * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H6)
  generalize P.pow (a + b * x ^ 2) p = X1 at *
  generalize eD1 : a + b * x ^ 2 = D1 at *
  generalize eD2 : c + d * x ^ 2 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_01_03_03Rule034QuadraticBinomialPowerOverQuadraticBinomialExpansionNonzeroSlope_holds_real : rubi01_01_03_03Rule034QuadraticBinomialPowerOverQuadraticBinomialExpansionNonzeroSlope.HoldsForAllExponents .real :=
  rubi01_01_03_03Rule034QuadraticBinomialPowerOverQuadraticBinomialExpansionNonzeroSlope_holds_of_laws InterpretationLaws.real

theorem rubi01_01_03_03Rule034QuadraticBinomialPowerOverQuadraticBinomialExpansionNonzeroSlope_holds_complex : rubi01_01_03_03Rule034QuadraticBinomialPowerOverQuadraticBinomialExpansionNonzeroSlope.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_03_03Rule034QuadraticBinomialPowerOverQuadraticBinomialExpansionNonzeroSlope_holds_of_laws InterpretationLaws.complex

end OSR.Rubi
