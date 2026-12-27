module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_06.StatedRules001To018OfExpOfArctanAndPowersOfQuadraticBinomial
public import OSR.Rubi.Chapter05.Section05_03_06.StatedRules019To040OfExpOfArctanTimesXPowersOrOfLinear
import OSR.Toolkit.InverseSecantSubstitution

@[expose] public section

/-! # Normalizing the real quadratic weight of an exponential of arctangent -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

private theorem real_positive_quadratic_scale (E : HeadInterpretation ℝ) (c v p : ℝ) (hv : 0 < v)
    (h : (PowerExtension.realWithHeads E).powDefined (c * v) p) :
    let P := PowerExtension.realWithHeads E
    P.powDefined c p ∧ P.powDefined v p ∧ P.pow (c * v) p = P.pow c p * P.pow v p := by
  let L := InterpretationLaws.realWithHeads E
  have hc := pow_defined_scale_real (E := E) v⁻¹ (c * v) p (inv_pos.2 hv) h
  rw [mul_left_comm, inv_mul_cancel₀ hv.ne', mul_one] at hc
  have hV : (PowerExtension.realWithHeads E).powDefined v p := .inl hv
  refine ⟨hc, hV, ?_⟩
  rw [mul_comm c v, mul_comm ((PowerExtension.realWithHeads E).pow c p)]
  exact (L.alg.mul_base v c p (.inr hv) ((mul_comm c v) ▸ h) hc).2

def rubi05_03_06Rule018QuadraticBinomialPowerTimesExpOfArctanRewritingRealNormalizedQuadratic : CalculusRule := { rubi05_03_06Rule018QuadraticBinomialPowerTimesExpOfArctanRewriting with
  id := "integration.rubi05_03_06Rule018QuadraticBinomialPowerTimesExpOfArctanRewritingRealNormalizedQuadratic"
  legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent:18"
  offCutComplex := []
  result := .app2 .mul (.pow (.var "c") (.var "p")) (.var "I1")
  conditions := [.eq (.var "d") (.app2 .mul (.pow (.var "a") (.int 2)) (.var "c"))] }

def rubi05_03_06Rule018QuadraticBinomialPowerTimesExpOfArctanRewritingRealNormalizedQuadratic.heads : List HeadSemantics := []

theorem rubi05_03_06Rule018QuadraticBinomialPowerTimesExpOfArctanRewritingRealNormalizedQuadratic_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_06Rule018QuadraticBinomialPowerTimesExpOfArctanRewritingRealNormalizedQuadratic.heads rubi05_03_06Rule018QuadraticBinomialPowerTimesExpOfArctanRewritingRealNormalizedQuadratic .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi05_03_06Rule018QuadraticBinomialPowerTimesExpOfArctanRewritingRealNormalizedQuadratic.heads], fun E _ => ?_⟩
  let L := InterpretationLaws.realWithHeads E
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi05_03_06Rule018QuadraticBinomialPowerTimesExpOfArctanRewritingRealNormalizedQuadratic, rubi05_03_06Rule018QuadraticBinomialPowerTimesExpOfArctanRewriting] at hc hF ⊢
  read_rule at hc hF ⊢
  simp [assignmentWithIntegrals, TermIsDefined, exprValue]
  have eq : env "c" + env "d" * x ^ 2 = env "c" * (1 + env "a" ^ 2 * x ^ 2) := by rw [hc]; ring
  rw [eq] at hF ⊢
  have hv : 0 < 1 + env "a" ^ 2 * x ^ 2 := by positivity
  obtain ⟨hC, hV, hEq⟩ := real_positive_quadratic_scale E (env "c") _ (env "p") hv hF.1
  refine ⟨by tauto, by tauto, ?_⟩
  rw [hEq]
  ring

def rubi05_03_06Rule028XPowerTimesQuadraticBinomialPowerTimesExpOfArctanRewritingRealNormalizedQuadratic : CalculusRule := { rubi05_03_06Rule028XPowerTimesQuadraticBinomialPowerTimesExpOfArctanRewriting with
  id := "integration.rubi05_03_06Rule028XPowerTimesQuadraticBinomialPowerTimesExpOfArctanRewritingRealNormalizedQuadratic"
  legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent:27"
  offCutComplex := []
  result := .app2 .mul (.pow (.var "c") (.var "p")) (.var "I1")
  conditions := [.eq (.var "d") (.app2 .mul (.pow (.var "a") (.int 2)) (.var "c"))] }

def rubi05_03_06Rule028XPowerTimesQuadraticBinomialPowerTimesExpOfArctanRewritingRealNormalizedQuadratic.heads : List HeadSemantics := []

theorem rubi05_03_06Rule028XPowerTimesQuadraticBinomialPowerTimesExpOfArctanRewritingRealNormalizedQuadratic_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_06Rule028XPowerTimesQuadraticBinomialPowerTimesExpOfArctanRewritingRealNormalizedQuadratic.heads rubi05_03_06Rule028XPowerTimesQuadraticBinomialPowerTimesExpOfArctanRewritingRealNormalizedQuadratic .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi05_03_06Rule028XPowerTimesQuadraticBinomialPowerTimesExpOfArctanRewritingRealNormalizedQuadratic.heads], fun E _ => ?_⟩
  let L := InterpretationLaws.realWithHeads E
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi05_03_06Rule028XPowerTimesQuadraticBinomialPowerTimesExpOfArctanRewritingRealNormalizedQuadratic, rubi05_03_06Rule028XPowerTimesQuadraticBinomialPowerTimesExpOfArctanRewriting] at hc hF ⊢
  read_rule at hc hF ⊢
  simp [assignmentWithIntegrals, TermIsDefined, exprValue]
  have eq : env "c" + env "d" * x ^ 2 = env "c" * (1 + env "a" ^ 2 * x ^ 2) := by rw [hc]; ring
  rw [eq] at hF ⊢
  have hv : 0 < 1 + env "a" ^ 2 * x ^ 2 := by positivity
  obtain ⟨hC, hV, hEq⟩ := real_positive_quadratic_scale E (env "c") _ (env "p") hv hF.1.2
  refine ⟨by tauto, by tauto, ?_⟩
  rw [hEq]
  ring

end OSR.Rubi
