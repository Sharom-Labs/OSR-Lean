module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Toolkit.LocallyConstantFactor
import OSR.Toolkit.LocallyConstantPowers
import OSR.Toolkit.LogarithmicDerivative
import OSR.Toolkit.ReciprocalQuadratic

@[expose] public section
noncomputable section

/-!
# Normalizing a real scaled monomial through its magnitude

`(c x)^m / |x|^m` is defined near every interior source point and has
zero derivative there. It retains the sign of an integral power of a
negative scaled base without asking a fractional power of negative `x`
to have a real value. The other factors are never moved across powers.
-/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- The powered scaled factor of the source, with its original branch. -/
def scaledMonomialFactor (scale : String) : Expr :=
  .pow (.app2 .mul (.var scale) (.var "x")) (.var "m")

/-- The new residual monomial has a positive base at every source point. -/
def absoluteMonomialFactor : Expr := .pow (.app1 .abs (.var "x")) (.var "m")

/-- A ratio with a positive denominator and the original signed numerator. -/
def absoluteMonomialCoefficient (scale : String) : Expr :=
  .app2 .mul (scaledMonomialFactor scale) (.pow absoluteMonomialFactor (.int (-1)))

/-- Replace the scaled factor in the residual, leaving every other factor intact. -/
def absoluteMonomialRewrite (r : CalculusRule) (scale : String) (H : Expr) : CalculusRule :=
  {r with
    id := r.id ++ "AbsoluteMonomialRatio"
    conditions := []
    result := .app2 .mul (absoluteMonomialCoefficient scale) (.var "I1")
    integrals := [("I1", H)] }

/-- The absolute monomial ratio is a locally constant factor without a parameter guard. -/
theorem absolute_monomial_reduction_holds (E : HeadInterpretation ℝ) {scale : String}
    (hscale : scale ≠ "x" ∧ scale ≠ "I1") {F H : Expr} {B : List Expr}
    (hF : (factorsOfProduct F).Perm (scaledMonomialFactor scale :: B))
    (hH : (factorsOfProduct H).Perm (absoluteMonomialFactor :: B)) :
    ReductionHoldsForAllExponents (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) "x" [] F
      (.app2 .mul (absoluteMonomialCoefficient scale) (.var "I1")) [("I1", H)] := by
  let L := InterpretationLaws.realWithHeads E
  refine L.reduction_holds_of_factor_derivative_zero ⟨by decide, ?_⟩ fun env _ t ht => ?_
  · simp [absoluteMonomialCoefficient, scaledMonomialFactor, absoluteMonomialFactor,
      containsNoIntegral, Expr.varList, hscale.2]
  have hterms := (termIsDefined_factors _ _).1 ht.self_of_nhds
  have dF : (PowerExtension.realWithHeads E).powDefined (env scale * t) (env "m") := by
    simpa [scaledMonomialFactor, TermIsDefined, exprValue, Expr.closed, hscale.1] using
      hterms _ (hF.mem_iff.2 (List.mem_cons_self ..))
  obtain ⟨hc, hx⟩ := mul_ne_zero_iff.mp (L.pow.ne_zero _ _ dF)
  have dH := pow_defined_abs (E := E) hx (env "m")
  have d0 := L.alg.ne_zero _ _ dH
  have sF : HasLogarithmicDerivativeAt (fun v => env scale * v) t⁻¹ t :=
    ⟨mul_ne_zero hc hx, ((hasDerivAt_id' t).const_mul (env scale)).congr_deriv (by field_simp)⟩
  have sH := (hasLogarithmicDerivativeAt_id hx).abs E
  have dC := L.hasDerivAt_pow_div_pow_eq_zero sF sH dF dH rfl
  refine ⟨⟨(termIsDefined_factors _ _).2 fun a ha => ?_, trivial⟩, ?_, ?_, ?_⟩
  · rcases List.mem_cons.mp (hH.mem_iff.mp ha) with rfl | hb
    · simpa [absoluteMonomialFactor, TermIsDefined, exprValue, Expr.closed,
        FieldInterpretation.withHeadInterpretation, FieldInterpretation.real] using dH
    · exact hterms _ (hF.mem_iff.mpr (List.mem_cons_of_mem _ hb))
  · simp [absoluteMonomialCoefficient, scaledMonomialFactor, absoluteMonomialFactor,
      TermIsDefined, exprValue, Expr.closed, hscale.1, dF, dH, d0,
      FieldInterpretation.withHeadInterpretation, FieldInterpretation.real] at *
  · simpa [absoluteMonomialCoefficient, scaledMonomialFactor, absoluteMonomialFactor,
      exprValue, Expr.closed, hscale.1, FieldInterpretation.withHeadInterpretation,
      FieldInterpretation.real] using dC
  · rw [exprValue_eq_prod_factorsOfProduct _ H, exprValue_eq_prod_factorsOfProduct _ F,
      (hH.map _).prod_eq, (hF.map _).prod_eq]
    simp only [List.map_cons, List.prod_cons, absoluteMonomialCoefficient, scaledMonomialFactor,
      absoluteMonomialFactor, exprValue, Function.update_self,
      Function.update_of_ne hscale.1, Function.update_of_ne (by decide : "m" ≠ "x"), zpow_neg_one]
    rw [show (FieldInterpretation.real.withHeadInterpretation E).fn .abs t = |t| from rfl]
    simp only [mul_assoc, inv_mul_cancel_left₀ d0]

/-- A real rewrite applies on the whole source domain when the source has no
real cuts or excluded points. The input must be a recursive antiderivative
rule with `x` as integration variable. -/
theorem absolute_monomial_rewrite_holds {r : CalculusRule} {scale : String} {H : Expr} {B : List Expr}
    (hr : r.shape = .antiderivRec ∧ r.x = "x" ∧ r.offCutReal = [] ∧ r.excluded = [])
    (hscale : scale ≠ "x" ∧ scale ≠ "I1")
    (hF : (factorsOfProduct r.body).Perm (scaledMonomialFactor scale :: B))
    (hH : (factorsOfProduct H).Perm (absoluteMonomialFactor :: B)) :
    (absoluteMonomialRewrite r scale H).HoldsForAllExponentsWithHeads [] .real := by
  obtain ⟨hs, hx, hcuts, he⟩ := hr
  refine ⟨by simp [AllHeadsHaveMeaning], fun E _ => ?_⟩
  simpa only [absoluteMonomialRewrite, hs, hx, hcuts, he,
    CalculusRule.HoldsOffBranchCutsWithPowers, CalculusRule.HoldsAwayFromExcludedPointsWithPowers,
    CalculusRule.HoldsForIntegrandWithPowers] using absolute_monomial_reduction_holds E hscale hF hH

end OSR.Toolkit
