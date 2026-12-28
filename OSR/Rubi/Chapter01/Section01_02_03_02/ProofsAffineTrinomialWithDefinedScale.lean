module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_02.StatedRules005To041AndVersion4_16Rule006
import OSR.FractionalPower.WithExt
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.AffineSubstitution
import OSR.Toolkit.RealRule

@[expose] public section
noncomputable section

/-! # The affine trinomial substitution at its real scale domain -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- Positive real slopes admit all orders; a negative slope needs an integral order. -/
def rubi01_02_03_02Rule041XPowerTimesPowerOfTrinomialInLinearSubstitutionWithDefinedRealScale : CalculusRule :=
  { rubi01_02_03_02Rule041XPowerTimesPowerOfTrinomialInLinearSubstitution with
    id := "integration.rubi01_02_03_02Rule041XPowerTimesPowerOfTrinomialInLinearSubstitutionWithDefinedRealScale"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.2 (d x)^m (a+b x^n+c x^(2 n))^p:29"
    conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
      .defined (.pow (.var "v1") (.var "m"))] }

/-- The heads `rubi01_02_03_02Rule041XPowerTimesPowerOfTrinomialInLinearSubstitutionWithDefinedRealScale` uses, with their registered meanings. -/
noncomputable def rubi01_02_03_02Rule041XPowerTimesPowerOfTrinomialInLinearSubstitutionWithDefinedRealScale.heads : List OSR.HeadSemantics := []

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

theorem rubi01_02_03_02Rule041XPowerTimesPowerOfTrinomialInLinearSubstitutionWithDefinedRealScale_holds_real :
    rubi01_02_03_02Rule041XPowerTimesPowerOfTrinomialInLinearSubstitutionWithDefinedRealScale.HoldsForAllExponentsWithHeads rubi01_02_03_02Rule041XPowerTimesPowerOfTrinomialInLinearSubstitutionWithDefinedRealScale.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_02Rule041XPowerTimesPowerOfTrinomialInLinearSubstitutionWithDefinedRealScale.heads], fun E _ => ?_⟩
  let rule := rubi01_02_03_02Rule041XPowerTimesPowerOfTrinomialInLinearSubstitutionWithDefinedRealScale
  have scale (env : String → ℝ) (hc : ∀ c ∈ rule.conditions, ConditionHoldsWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) env c) :=
    affine_scale_domain (hc _ (List.mem_of_getElem? (i := 1) rfl))
  refine substitutionHoldsForAllExponents_affine_const (cs := rule.conditions) "v0" "v1" ?_ ?_ ?_
  · intro env Φ v _ hc
    have K := PowerDerivativeLaws.realWithHeads E
    have hs : (PowerExtension.realWithHeads E).powDefined (env "v1") (env "m" + 1) :=
      K.defined_of_eq_add_int 1 (scale env hc) (by simp)
    simp [DefinedWithPowers, evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers,
      hs, rpow_ne_zero_of_defined ((realWithHeads_pow_defined_iff E _ _).1 hs),
      show rubi01_02_03_02Rule041XPowerTimesPowerOfTrinomialInLinearSubstitutionWithDefinedRealScale.x = "x" from rfl, realWithHeads_pow_eq]
  · exact fun env hc => (PowerDerivativeLaws.realWithHeads E).ne_zero _ _ (scale env hc)
  · intro env hc _ v
    refine .mul_right (by simpa [evalWithPowers, (PowerDerivativeLaws.realWithHeads E).pow_neg_one, show rubi01_02_03_02Rule041XPowerTimesPowerOfTrinomialInLinearSubstitutionWithDefinedRealScale.x = "x" from rfl] using
      affine_real_scaled_monomial v (scale env hc)) (.pow
      (.app2 _ (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.pow .of_linear_substitution (.var rfl) (by decide))))
      (.app2 _ (.var rfl) (.pow .of_linear_substitution (.var_of_eq (hc _ (List.mem_of_getElem? (i := 0) rfl)) (by
      decide) rfl (by simp [DefinedWithPowers]) (by simp [evalWithPowers, show rubi01_02_03_02Rule041XPowerTimesPowerOfTrinomialInLinearSubstitutionWithDefinedRealScale.x = "x" from rfl])) (by decide)))) (.var rfl) (by decide))

end OSR.Rubi
