module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Semantics
public import OSR.Rubi.Chapter01.Section01_01_02_08.StatedRules001To022WithPowersOfLinear
import OSR.Toolkit.LocalSubstitution
import OSR.Toolkit.RealRootSigns
import OSR.Toolkit.SignedSquareCoordinate
import OSR.Toolkit.SubstitutionDomain

/-! # Signed square-root substitutions with every power kept on its original base -/

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The signed square-root coordinate keeps the rule valid on both sides of the affine zero. -/
def rubi01_01_02_08Rule002XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitutionSignedSquareCoordinate : CalculusRule := { rubi01_01_02_08Rule002XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitution with
  id := "integration.rubi01_01_02_08Rule002XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitutionSignedSquareCoordinate"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.8 (e x)^m (c+d x)^n (a+b x^2)^p:73"
  result := (.app2 .mul (.app2 .mul (.int 2) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app1 .abs (.var "x")) (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.app2 .mul (.pow (.var "d") (.int (-1))) (.app2 .add (.app2 .mul (.int (-1)) (.var "c")) (.app2 .mul (.var "x") (.app1 .abs (.var "x")))))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app2 .mul (.pow (.var "d") (.int (-1))) (.app2 .add (.app2 .mul (.int (-1)) (.var "c")) (.app2 .mul (.var "x") (.app1 .abs (.var "x"))))))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .mul (.pow (.var "d") (.int (-1))) (.app2 .add (.app2 .mul (.int (-1)) (.var "c")) (.app2 .mul (.var "x") (.app1 .abs (.var "x"))))) (.int 2)))) (.var "p")))))]
  substs := [("I1", (.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.pow (.app2 .root (.app1 .abs (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.int 2)) (.int (-1)))))]
  conditions := [.ne (.var "d") (.int 0)] }

theorem rubi01_01_02_08Rule002XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitutionSignedSquareCoordinate_holds_real :
    rubi01_01_02_08Rule002XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitutionSignedSquareCoordinate.HoldsForAllExponents .real := by
  have L := InterpretationLaws.real
  refine L.substitution_holds_with_locally_constant_factor (fun _ => True) (by decide)
    (fun ρ h => ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩)
    (fun ρ => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1) fun env hc t hF => ?_
  simp only [rubi01_01_02_08Rule002XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitutionSignedSquareCoordinate, rubi01_01_02_08Rule002XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitution] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "c" = c, env "d" = d, env "n" = n, env "a" = a, env "b" = b, env "p" = p at hc hF ⊢
  refine ⟨2 * d⁻¹, fun v => d * 2⁻¹ * |(c + d * v) * (√|c + d * v|)⁻¹|⁻¹, ?_⟩
  filter_upwards [hF] with v hv
  have u0 : c + d * v ≠ 0 := L.pow.ne_zero _ _ hv.1.2
  obtain ⟨r0, y0, yback, hd⟩ := signed_square_coordinate_linear u0
  have back : d⁻¹ * (-1 * c + (c + d * v)) = v := by
    rw [neg_one_mul, neg_add_cancel_left, inv_mul_cancel_left₀ hc]
  simp only [real_interpretation_abs_eq, real_abs_defined, real_root_two, real_root_defined_two,
    true_and, and_true, yback, back, hc, not_false_eq_true]
  refine ⟨⟨?_, hd, mul_ne_zero (mul_ne_zero hc (by norm_num)) (inv_ne_zero (abs_ne_zero.mpr y0))⟩,
    hv, ?_⟩
  · exact ⟨abs_nonneg _, r0⟩
  · generalize (c + d * v) * (√|c + d * v|)⁻¹ = y at y0 ⊢
    have hy := abs_ne_zero.mpr y0
    field_simp

example :
    let env : String → ℝ := fun k => if k = "c" then -3 else 1
    AllConditionsHold .real .real env rubi01_01_02_08Rule002XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitutionSignedSquareCoordinate.conditions ∧
      TermIsDefined .real .real env rubi01_01_02_08Rule002XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitutionSignedSquareCoordinate.body := by
  norm_num [rubi01_01_02_08Rule002XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitutionSignedSquareCoordinate, rubi01_01_02_08Rule002XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitution, AllConditionsHold,
    ConditionHolds, TermIsDefined, exprValue, Expr.closed, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]; exact ⟨1, by norm_num⟩

/-- The signed square-root coordinate keeps the rule valid on both sides of the affine zero. -/
def rubi01_01_02_08Rule003XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitutionSignedSquareCoordinate : CalculusRule := { rubi01_01_02_08Rule003XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitution with
  id := "integration.rubi01_01_02_08Rule003XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitutionSignedSquareCoordinate"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.8 (e x)^m (c+d x)^n (a+b x^2)^p:74"
  result := (.app2 .mul (.app2 .mul (.int 2) (.pow (.var "e") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app1 .abs (.var "x")) (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.app2 .mul (.pow (.var "e") (.int (-1))) (.app2 .mul (.var "x") (.app1 .abs (.var "x"))))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app2 .mul (.pow (.var "e") (.int (-1))) (.app2 .mul (.var "x") (.app1 .abs (.var "x")))))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .mul (.pow (.var "e") (.int (-1))) (.app2 .mul (.var "x") (.app1 .abs (.var "x")))) (.int 2)))) (.var "p")))))]
  substs := [("I1", (.app2 .mul (.app2 .mul (.var "e") (.var "x")) (.pow (.app2 .root (.app1 .abs (.app2 .mul (.var "e") (.var "x"))) (.int 2)) (.int (-1)))))]
  conditions := [.ne (.var "e") (.int 0)] }

theorem rubi01_01_02_08Rule003XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitutionSignedSquareCoordinate_holds_real :
    rubi01_01_02_08Rule003XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitutionSignedSquareCoordinate.HoldsForAllExponents .real := by
  have L := InterpretationLaws.real
  refine L.substitution_holds_with_locally_constant_factor (fun _ => True) (by decide)
    (fun ρ h => ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩)
    (fun ρ => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1) fun env hc t hF => ?_
  simp only [rubi01_01_02_08Rule003XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitutionSignedSquareCoordinate, rubi01_01_02_08Rule003XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitution] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "c" = c, env "d" = d, env "n" = n, env "a" = a, env "b" = b, env "p" = p at hc hF ⊢
  refine ⟨2 * e⁻¹, fun v => e * 2⁻¹ * |(e * v) * (√|e * v|)⁻¹|⁻¹, ?_⟩
  filter_upwards [hF] with v hv
  have u0 : e * v ≠ 0 := L.pow.ne_zero _ _ hv.1.1
  obtain ⟨r0, y0, yback, hd⟩ := by
    simpa only [zero_add] using signed_square_coordinate_linear (a := 0) (b := e) (v := v) (by simpa using u0)
  have back : e⁻¹ * (e * v) = v := inv_mul_cancel_left₀ hc v
  simp only [real_interpretation_abs_eq, real_abs_defined, real_root_two, real_root_defined_two,
    true_and, and_true, yback, back, hc, not_false_eq_true]
  refine ⟨⟨?_, hd, mul_ne_zero (mul_ne_zero hc (by norm_num)) (inv_ne_zero (abs_ne_zero.mpr y0))⟩,
    hv, ?_⟩
  · exact ⟨abs_nonneg _, r0⟩
  · generalize (e * v) * (√|e * v|)⁻¹ = y at y0 ⊢
    have hy := abs_ne_zero.mpr y0
    field_simp

example :
    let env : String → ℝ := fun k => if k = "x" then -1 else if k = "c" then 2 else 1
    AllConditionsHold .real .real env rubi01_01_02_08Rule003XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitutionSignedSquareCoordinate.conditions ∧
      TermIsDefined .real .real env rubi01_01_02_08Rule003XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitutionSignedSquareCoordinate.body := by
  norm_num [rubi01_01_02_08Rule003XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitutionSignedSquareCoordinate, rubi01_01_02_08Rule003XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitution, AllConditionsHold,
    ConditionHolds, TermIsDefined, exprValue, Expr.closed, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]; exact ⟨1, by norm_num⟩

end OSR.Rubi
