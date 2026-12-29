module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_04.StatedRules001To079AndVersion4_16Rules029To051
import OSR.FractionalPower.WithExt
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.AffineSubstitution
import OSR.Toolkit.RealPowerValues
import OSR.Toolkit.RealRule

@[expose] public section
noncomputable section

/-! # The affine two-binomial substitution at its real scale domain -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- Positive real slopes admit all orders; a negative slope needs an integral order. -/
def rubi01_01_03_04Rule077XPowerTimesTwoPowersOfBinomialInLinearSubstitutionWithDefinedRealScale : CalculusRule :=
  { rubi01_01_03_04Rule077XPowerTimesTwoPowersOfBinomialInLinearSubstitution with
    id := "integration.rubi01_01_03_04Rule077XPowerTimesTwoPowersOfBinomialInLinearSubstitutionWithDefinedRealScale"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:67"
    conditions := [.defined (.pow (.var "v1") (.var "m"))] }

/-- The heads `rubi01_01_03_04Rule077XPowerTimesTwoPowersOfBinomialInLinearSubstitutionWithDefinedRealScale` uses, with their registered meanings. -/
noncomputable def rubi01_01_03_04Rule077XPowerTimesTwoPowersOfBinomialInLinearSubstitutionWithDefinedRealScale.heads : List OSR.HeadSemantics := []

private theorem affine_scale_domain {E : HeadInterpretation ℝ} {env : String → ℝ}
    (h : ConditionHoldsWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) env
      (.defined (.pow (.var "v1") (.var "m")))) :
    (PowerExtension.realWithHeads E).powDefined (env "v1") (env "m") := by
  simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, Expr.closed] using h

private theorem affine_real_scaled_monomial {E : HeadInterpretation ℝ} {env : String → ℝ} (v : ℝ)
    (hs : (PowerExtension.realWithHeads E).powDefined (env "v1") (env "m")) :
    EqualValuesUpToFactor (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E)
      (((PowerExtension.realWithHeads E).pow (env "v1") (env "m" + 1))⁻¹ * env "v1")
      (Function.update env "x" v) (Function.update env "x" (env "v0" + env "v1" * v))
      (.pow (.var "x") (.var "m"))
      (.pow (.app2 .add (.var "x") (.app2 .mul (.int (-1)) (.var "v0"))) (.var "m")) := by
  have K := PowerDerivativeLaws.realWithHeads E
  have hs0 := K.ne_zero _ _ hs
  have hmul := K.pow_add_int (env "v1") (env "m") 1 hs0
  have hvalue : (PowerExtension.realWithHeads E).pow (env "v1") (env "m" + 1) =
      (PowerExtension.realWithHeads E).pow (env "v1") (env "m") * env "v1" := by simpa using hmul
  intro hv
  have hv' : (PowerExtension.realWithHeads E).powDefined v (env "m") := by
    simpa [DefinedWithPowers, evalWithPowers, Expr.closed] using hv
  have hprod := RealRule.mul_rpow ((realWithHeads_pow_defined_iff E _ _).1 hs) ((realWithHeads_pow_defined_iff E _ _).1 hv')
  simp only [DefinedWithPowers, evalWithPowers, Function.update_self, Function.update_of_ne (by decide : "v0" ≠ "x"),
    Function.update_of_ne (by decide : "m" ≠ "x"), Int.cast_neg, Int.cast_one, neg_mul, one_mul, add_neg_cancel_comm,
    Expr.closed, Bool.and_false, Bool.false_eq_true, false_or, true_and, realWithHeads_pow_eq, realWithHeads_pow_defined_iff]
  refine ⟨.inr hprod.1, ?_⟩
  rw [hprod.2]
  change env "v1" ^ (env "m" + 1) = env "v1" ^ env "m" * env "v1" at hvalue
  rw [hvalue]
  have h0 := rpow_ne_zero_of_defined ((realWithHeads_pow_defined_iff E _ _).1 hs)
  field_simp [hs0, h0]

theorem rubi01_01_03_04Rule077XPowerTimesTwoPowersOfBinomialInLinearSubstitutionWithDefinedRealScale_holds_real :
    rubi01_01_03_04Rule077XPowerTimesTwoPowersOfBinomialInLinearSubstitutionWithDefinedRealScale.HoldsForAllExponentsWithHeads rubi01_01_03_04Rule077XPowerTimesTwoPowersOfBinomialInLinearSubstitutionWithDefinedRealScale.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_04Rule077XPowerTimesTwoPowersOfBinomialInLinearSubstitutionWithDefinedRealScale.heads], fun E _ => ?_⟩

  let rule := rubi01_01_03_04Rule077XPowerTimesTwoPowersOfBinomialInLinearSubstitutionWithDefinedRealScale
  have scale (env : String → ℝ) (hc : ∀ c ∈ rule.conditions, ConditionHoldsWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) env c) :=
    affine_scale_domain (hc _ (List.mem_of_getElem? (i := 0) rfl))
  refine substitutionHoldsForAllExponents_affine_const (cs := rule.conditions) "v0" "v1" ?_ ?_ ?_
  · intro env Φ v _ hc
    have K := PowerDerivativeLaws.realWithHeads E
    have hs : (PowerExtension.realWithHeads E).powDefined (env "v1") (env "m" + 1) :=
      K.defined_of_eq_add_int 1 (scale env hc) (by simp)
    simp [DefinedWithPowers, evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers,
      hs, rpow_ne_zero_of_defined ((realWithHeads_pow_defined_iff E _ _).1 hs),
      show rubi01_01_03_04Rule077XPowerTimesTwoPowersOfBinomialInLinearSubstitutionWithDefinedRealScale.x = "x" from rfl, realWithHeads_pow_eq]
  · exact fun env hc => (PowerDerivativeLaws.realWithHeads E).ne_zero _ _ (scale env hc)
  · intro env hc _ v
    have hm : EqualValuesUpToFactor
        (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E)
        ((((PowerExtension.realWithHeads E).pow (env "v1") (env "m" + 1))⁻¹) * env "v1")
        (Function.update env "x" v) (Function.update env "x" (env "v0" + env "v1" * v))
        (.pow (.var "x") (.var "m"))
        (.pow (.app2 .add (.var "x") (.app2 .mul (.int (-1)) (.var "v0"))) (.var "m")) :=
      affine_real_scaled_monomial v (scale env hc)
    exact .mul_right (.mul_right (by
      simpa [evalWithPowers, (PowerDerivativeLaws.realWithHeads E).pow_neg_one,
        show rubi01_01_03_04Rule077XPowerTimesTwoPowersOfBinomialInLinearSubstitutionWithDefinedRealScale.x = "x" from rfl] using hm)
      (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl)
        (.pow .of_linear_substitution (.var rfl) (by decide)))) (.var rfl) (by decide)))
      (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl)
        (.pow .of_linear_substitution (.var rfl) (by decide)))) (.var rfl) (by decide))

/-- A square-root monomial is allowed when the affine slope is positive. -/
example :
    let env : String → ℝ := fun k => if k = "m" then 1 / 2 else if k = "v1" then 2 else 1
    ConditionHoldsWithPowers .real .real env
      (.defined (.pow (.var "v1") (.var "m"))) := by
  norm_num [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, Expr.closed,
    real_pow_defined_iff]

end OSR.Rubi
