module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_08.StatedLocallyConstantFactor
public import OSR.Toolkit.LinearCombinationNear
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # Full-domain normalized factors for common-root quadratic rewrites -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- Normalize by the common nonzero affine constant, not by its slope. -/
private theorem normalized_quadratic [CharZero 𝕜] {a b c d x : 𝕜}
    (hc : c ≠ 0) (h : b * c ^ 2 + a * d ^ 2 = 0) :
    a + b * x ^ 2 = a * ((1 + d * x * c⁻¹) * (1 + -1 * (d * x * c⁻¹))) := by
  field_simp
  linear_combination x ^ 2 * h

/-- Normalize only the quadratic power; keep the affine power unseparated. -/
def rubi01_01_02_08Rule073XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingWithNormalizedFactors : CalculusRule :=
  { rubi01_01_02_08Rule073XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting with
    id := "integration.rubi01_01_02_08Rule073XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingWithNormalizedFactors"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.8 (e x)^m (c+d x)^n (a+b x^2)^p:135"
    offCutComplex := []
    result := (.app2 .mul (.pow (.var "a") (.var "p")) (.var "I1"))
    integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.app2 .mul (.pow (.app2 .add (.int (1)) (.app2 .mul (.app2 .mul (.var "d") (.var "x")) (.pow (.var "c") (.int (-1))))) (.var "p")) (.pow (.app2 .add (.int (1)) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "d") (.var "x")) (.pow (.var "c") (.int (-1)))))) (.var "p")))))]
    conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int (2)))) (.app2 .mul (.var "a") (.pow (.var "d") (.int (2))))) (.int (0)),
      .ne (.var "c") (.int 0), .or (.int (.var "p")) (.gt (.var "a") (.int 0))] }

theorem rubi01_01_02_08Rule073XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingWithNormalizedFactors_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) [PowerOfConjugatesLaw I P] :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule073XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingWithNormalizedFactors.conditions
      rubi01_01_02_08Rule073XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingWithNormalizedFactors.body rubi01_01_02_08Rule073XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingWithNormalizedFactors.result rubi01_01_02_08Rule073XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingWithNormalizedFactors.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_08Rule073XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingWithNormalizedFactors, rubi01_01_02_08Rule073XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined,
    TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "c" = c, env "d" = d,
    env "n" = n, env "a" = a, env "b" = b, env "p" = p at *
  obtain ⟨⟨hX, hL⟩, hQ⟩ := hF
  obtain ⟨hrel, hc, hp⟩ := hc
  have hfac := normalized_quadratic (x := x) hc hrel
  rw [hfac] at hQ ⊢
  obtain ⟨ha, hUV, hval⟩ := L.scale a _ p hp hQ
  have h1 : I.lt 0 (1 : 𝕜) := by simpa using L.lt_nat 1 (by decide)
  have h := L.conj (1 + d * x * c⁻¹) (1 + -1 * (d * x * c⁻¹)) 1 1 p
    (.inr ⟨h1, h1⟩) (by ring)
  obtain ⟨hu, hv⟩ := h.1.mp hUV
  refine ⟨⟨⟨hX, hL⟩, ⟨hc, hu⟩, hc, hv⟩, ha, ?_⟩
  rw [hval, h.2 hUV]
  ring


theorem rubi01_01_02_08Rule073XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingWithNormalizedFactors_holds_real :
    rubi01_01_02_08Rule073XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingWithNormalizedFactors.HoldsForAllExponents .real :=
  rubi01_01_02_08Rule073XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingWithNormalizedFactors_holds_of_laws InterpretationLawsNearPoint.real

example :
    let env : String → ℝ := fun k => if k = "a" then 1 else if k = "b" then -1 else if k = "c" then -1 else if k = "x" then (1/2) else if k = "n" then 0 else if k = "p" then 1 else 1
    AllConditionsHold .real .real env rubi01_01_02_08Rule073XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingWithNormalizedFactors.conditions ∧
    TermIsDefined .real .real env rubi01_01_02_08Rule073XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingWithNormalizedFactors.body := by
  norm_num [rubi01_01_02_08Rule073XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingWithNormalizedFactors, rubi01_01_02_08Rule073XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting, AllConditionsHold, ConditionHolds, TermIsDefined,
    exprValue, Expr.closed, FieldInterpretation.real, PowerExtension.real, Complex.mem_slitPlane_iff]
  exact ⟨0, by norm_num⟩

theorem rubi01_01_02_08Rule073XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingWithNormalizedFactors_holds_complex :
    rubi01_01_02_08Rule073XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingWithNormalizedFactors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_02_08Rule073XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingWithNormalizedFactors_holds_of_laws InterpretationLawsNearPoint.complex

example :
    let env : String → ℂ := fun k => if k = "a" then 1 else if k = "b" then -1 else if k = "c" then -1 else if k = "x" then (1/2) else if k = "n" then 0 else if k = "p" then 1 else 1
    AllConditionsHold .complex .complex env rubi01_01_02_08Rule073XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingWithNormalizedFactors.conditions ∧
    TermIsDefined .complex .complex env rubi01_01_02_08Rule073XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingWithNormalizedFactors.body := by
  norm_num [rubi01_01_02_08Rule073XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingWithNormalizedFactors, rubi01_01_02_08Rule073XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting, AllConditionsHold, ConditionHolds, TermIsDefined,
    exprValue, Expr.closed, FieldInterpretation.complex, PowerExtension.complex, Complex.mem_slitPlane_iff]
  exact ⟨0, by norm_num⟩

/-- Transfer one integer power of the common affine factor, instead of evaluating a varying branch quotient. -/
def rubi01_01_02_08Rule074XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingWithIntegerFactorTransfer : CalculusRule :=
  { rubi01_01_02_08Rule074XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting with
    id := "integration.rubi01_01_02_08Rule074XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingWithIntegerFactorTransfer"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.8 (e x)^m (c+d x)^n (a+b x^2)^p:136"
    offCutComplex := []
    result := (.var "I1")
    integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "n") (.int (1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.pow (.var "c") (.int (-1)))) (.app2 .add (.int (1)) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "d") (.var "x")) (.pow (.var "c") (.int (-1))))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int (2))))) (.app2 .add (.var "p") (.int (-1)))))))]
    conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int (2)))) (.app2 .mul (.var "a") (.pow (.var "d") (.int (2))))) (.int (0)),
      .ne (.var "c") (.int 0)] }

theorem rubi01_01_02_08Rule074XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingWithIntegerFactorTransfer_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule074XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingWithIntegerFactorTransfer.conditions
      rubi01_01_02_08Rule074XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingWithIntegerFactorTransfer.body rubi01_01_02_08Rule074XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingWithIntegerFactorTransfer.result rubi01_01_02_08Rule074XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingWithIntegerFactorTransfer.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_08Rule074XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingWithIntegerFactorTransfer, rubi01_01_02_08Rule074XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined,
    TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "c" = c, env "d" = d,
    env "n" = n, env "a" = a, env "b" = b, env "p" = p at *
  obtain ⟨⟨hX, hL⟩, hQ⟩ := hF
  obtain ⟨hrel, hc⟩ := hc
  have fac : a + b * x ^ 2 = (c + d * x) * (a * c⁻¹ * (1 + -1 * (d * x * c⁻¹))) := by
    rw [normalized_quadratic (x := x) hc hrel]
    field_simp
  have hl := L.pow.ne_zero _ _ hL
  have hq := L.pow.ne_zero _ _ hQ
  refine ⟨⟨⟨hX, L.pow.defined_add_one hL⟩, ⟨⟨hc, hc⟩, L.pow.defined_add_neg_one hQ⟩⟩, ?_⟩
  rw [L.pow_add_one hl, L.pow.pow_add_neg_one p hq]
  generalize P.pow (c + d * x) n = U, P.pow (a + b * x ^ 2) p = V
  have h : (c + d * x) * (a * c⁻¹ * (1 + -1 * (d * x * c⁻¹))) * (V / (a + b * x ^ 2)) = V := by
    rw [← fac]
    field_simp
  linear_combination (P.pow (e * x) m * U) * h


theorem rubi01_01_02_08Rule074XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingWithIntegerFactorTransfer_holds_real :
    rubi01_01_02_08Rule074XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingWithIntegerFactorTransfer.HoldsForAllExponents .real :=
  rubi01_01_02_08Rule074XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingWithIntegerFactorTransfer_holds_of_laws InterpretationLaws.real

example :
    let env : String → ℝ := fun k => if k = "a" then -1 else if k = "e" then -1 else if k = "x" then -2 else if k = "p" then 1 else 1
    AllConditionsHold .real .real env rubi01_01_02_08Rule074XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingWithIntegerFactorTransfer.conditions ∧
    TermIsDefined .real .real env rubi01_01_02_08Rule074XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingWithIntegerFactorTransfer.body := by
  norm_num [rubi01_01_02_08Rule074XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingWithIntegerFactorTransfer, rubi01_01_02_08Rule074XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting, AllConditionsHold, ConditionHolds, TermIsDefined,
    exprValue, Expr.closed, FieldInterpretation.real, PowerExtension.real, Complex.mem_slitPlane_iff]
  exact ⟨1, by norm_num⟩

theorem rubi01_01_02_08Rule074XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingWithIntegerFactorTransfer_holds_complex :
    rubi01_01_02_08Rule074XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingWithIntegerFactorTransfer.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_02_08Rule074XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingWithIntegerFactorTransfer_holds_of_laws InterpretationLaws.complex

example :
    let env : String → ℂ := fun k => if k = "a" then -1 else if k = "e" then -1 else if k = "x" then -2 else if k = "p" then 1 else 1
    AllConditionsHold .complex .complex env rubi01_01_02_08Rule074XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingWithIntegerFactorTransfer.conditions ∧
    TermIsDefined .complex .complex env rubi01_01_02_08Rule074XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingWithIntegerFactorTransfer.body := by
  norm_num [rubi01_01_02_08Rule074XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingWithIntegerFactorTransfer, rubi01_01_02_08Rule074XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting, AllConditionsHold, ConditionHolds, TermIsDefined,
    exprValue, Expr.closed, FieldInterpretation.complex, PowerExtension.complex, Complex.mem_slitPlane_iff]
  exact ⟨1, by norm_num⟩

end OSR.Rubi
