module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter02.Section02_03.StatedRule095
public import OSR.Toolkit.ExponentialBase
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.ExponentialBases
import OSR.Toolkit.BranchCutLogarithm
import OSR.Toolkit.BranchCutShapes
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.ReductionExponent
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Rubi section 2.3: proofs of the rules with wider conditions -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi02_03Rule095LogOfBinomialInExpReductionAnyCoefficients_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) (K : ExponentialBaseLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi02_03Rule095LogOfBinomialInExpReductionAnyCoefficients.conditions rubi02_03Rule095LogOfBinomialInExpReductionAnyCoefficients.body rubi02_03Rule095LogOfBinomialInExpReductionAnyCoefficients.result rubi02_03Rule095LogOfBinomialInExpReductionAnyCoefficients.integrals := by
  refine L.reduction_holds_with_exponentials (derivative% rubi02_03Rule095LogOfBinomialInExpReductionAnyCoefficients) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi02_03Rule095LogOfBinomialInExpReductionAnyCoefficients, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero, IsDifferentiableTerm,
    IsDifferentiableExponentialTerm] at hc hF hN ⊢
  generalize env "a" = a, env "b" = b, env "F" = F, env "e" = e, env "c" = c, env "d" = d,
      env "n" = n at *
  obtain ⟨H1, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨⟨H7, H8⟩, H9⟩ := hF
  have hp1 := L.shift (v := P.pow F (e * (c + d * x))) (e := n + -1) (r := P.pow (P.pow F (e
      * (c + d * x))) n * (P.pow F (e * (c + d * x)))⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2]
  have hn1 : d * e ≠ 0 := by
    rw [show d * e = d * e by ring]
    exact mul_ne_zero (H4) (H3)
  obtain ⟨hb1, hb1p⟩ := K.defined F (c * e) (d * e) 0 x
      (hN.mono fun v hv => Eq.mp (congrArg (P.powDefined _) (by ring)) hv.1.1) (Or.inl hn1)
  refine ⟨⟨⟨H7, H8⟩, ⟨H7, H8⟩, (lc.ln_ne _ H9)⟩, ⟨⟨⟨⟨H7, H8⟩, H9⟩, hb1⟩,
      ⟨fun _ => FunctionHasDerivativeAt.ln lc H9 rfl, fun h => absurd h (by decide)⟩, fun _ => ⟨rfl, hb1, hb1p⟩,
      fun h => absurd h (by decide)⟩, ?_⟩
  have hx1 : P.pow F (e * (c + d * x)) ≠ 0 := (L.pow.ne_zero _ _ H8)
  have hx2 : a + b * P.pow (P.pow F (e * (c + d * x))) n ≠ 0 := (lc.ln_ne _ H9)
  generalize P.pow F (e * (c + d * x)) = X1 at *
  generalize P.pow X1 n = X2 at *
  generalize I.ln (a + b * X2) = X3 at *
  generalize I.ln F = X4 at *
  generalize eD1 : a + b * X2 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi02_03Rule095LogOfBinomialInExpReductionAnyCoefficients_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi02_03Rule095LogOfBinomialInExpReductionAnyCoefficients.heads rubi02_03Rule095LogOfBinomialInExpReductionAnyCoefficients .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi02_03Rule095LogOfBinomialInExpReductionAnyCoefficients.heads], fun E _ =>
    rubi02_03Rule095LogOfBinomialInExpReductionAnyCoefficients_holds_of_laws (InterpretationLaws.realWithHeads E) (LogDerivativeLaws.real_with_heads E) (ExponentialBaseLaws.real E)⟩

theorem rubi02_03Rule095LogOfBinomialInExpReductionAnyCoefficients_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi02_03Rule095LogOfBinomialInExpReductionAnyCoefficients.heads rubi02_03Rule095LogOfBinomialInExpReductionAnyCoefficients .complex := OSR.FractionalPower.holdsForAllExponentsWithHeads_of_doubled_exponents ["F"] ["e"] (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi02_03Rule095LogOfBinomialInExpReductionAnyCoefficients.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi02_03Rule095LogOfBinomialInExpReductionAnyCoefficients_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E) (ExponentialBaseLaws.complex_away_from_log_cut E)

end OSR.Rubi
